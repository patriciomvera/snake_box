import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2467373 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3277083) (lf 286739) (lf 286739)) (node (lf 10920724715757726105608) (lf 131954818023496) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 106115691421881) (lf 53332689952801)) (node (node (lf 3422740499) (lf 3539273) (lf 3422740499) (lf 3422740499)) (lf 3154468903) (lf 12101424440460528091144) (lf 13355929156955920744490)) (node (node (lf 32437673631771) (lf 3424627) (lf 32437673631771) (lf 32437673631771)) (lf 846777897163456660) (lf 7449731143) (lf 62129856946225)) (node (node (lf 35736342732825) (lf 2031633) (lf 35736342732825) (lf 35736342732825)) (lf 68723839311925) (lf 123709622493337) (lf 141304359002305))) (node (node (node (lf 1220741) (lf 3522857) (lf 1220741) (lf 1220741)) (node (lf 8560118009301034123400) (lf 126458870415456) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 7121298999747529801888) (lf 1013431976446263456)) (node (node (lf 46732801187861) (lf 3490133) (lf 46732801187861) (lf 46732801187861)) (lf 1450033) (lf 8560226109437932765320) (lf 7315742765)) (node (node (lf 120407194820755) (lf 1089543) (lf 120407194820755) (lf 120407194820755)) (lf 4362543129) (lf 53331750395977) (lf 132506789224625)) (node (node (lf 8265006124671624741008) (lf 17046896664) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 139100906021021) (lf 12765570287955625000986) (lf 9482770506747171569856))) (node (node (node (lf 79791760605864921497911300) (lf 3359031) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 129205167055019) (lf 17047617648) (lf 129205167055019) (lf 129205167055019)) (lf 4899512387) (lf 195720318058532)) (node (node (lf 2080579607) (lf 3408225) (lf 2080579607) (lf 2080579607)) (lf 132504104607913) (lf 120410416439491) (lf 1135039063399416012)) (node (node (lf 10537361557) (lf 2031749) (lf 10537361557) (lf 10537361557)) (lf 864792845361676440) (lf 8855446076609906966672) (lf 17249018089)) (node (node (lf 3557072931) (lf 116560312827956) (lf 3557072931) (lf 3557072931)) (lf 35738356244527) (lf 51133398294557) (lf 3514795))) (node (node (node (lf 1695903) (lf 3408193) (lf 1695903) (lf 1695903)) (lf 11879686315) (lf 1630279) (lf 136905372803273)) (node (node (lf 10330428900450345598984) (lf 3539303) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 33538661834773) (lf 14027432139) (lf 132507192058063)) (node (node (lf 86441664369572614550798358) (lf 15435874311) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 104466222637210) (lf 1531274456545656852) (lf 140754468831420)) (node (node (lf 56627600613411) (lf 131953878499386) (lf 56627600613411) (lf 56627600613411)) (lf 1144019871287689374) (lf 6510338079) (lf 3293455)))) (node (node (node (node (lf 1204359) (lf 3178785) (lf 1204359) (lf 1204359)) (node (lf 128104447402149) (lf 119860995244116) (lf 128104447402149) (lf 128104447402149)) (lf 106115691389105) (lf 1585320401457348640)) (node (node (lf 10134659219) (lf 3260747) (lf 10134659219) (lf 10134659219)) (lf 7449600047) (lf 128106595147973) (lf 130857723322570)) (node (node (lf 32437673615379) (lf 3252619) (lf 32437673615379) (lf 32437673615379)) (lf 4228276263) (lf 16040730831) (lf 1657386792662171696)) (node (node (lf 87046200935750735069642768) (lf 2080913) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 68723570810909) (lf 136904298930377) (lf 141304358772929))) (node (node (node (lf 73735) (lf 3309867) (lf 73735) (lf 73735)) (node (lf 58827831894059) (lf 17047486560) (lf 58827831894059) (lf 58827831894059)) (lf 9445602264933327044768) (lf 1153045214162190496)) (node (node (lf 117108257235091) (lf 3424599) (lf 117108257235091) (lf 117108257235091)) (lf 62126769446957) (lf 1663051) (lf 7584194605)) (node (node (lf 981871590655615122) (lf 11275378728) (lf 981871590655615122) (lf 981871590655615122)) (lf 31339638497305) (lf 101553901283135817486237712) (lf 8892402629997261095088)) (node (node (lf 2885984291) (lf 116559507521576) (lf 2885984291) (lf 2885984291)) (lf 139101174472877) (lf 122610245001371) (lf 3162371))) (node (node (node (lf 7379454313395251101828) (lf 3506487) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1053944578930204834) (lf 5167980613) (lf 1612349146651181094)) (node (node (lf 188435) (lf 3514795) (lf 188435) (lf 188435)) (lf 8855301943827497287824) (lf 981897982156300482) (lf 1135039063399170220)) (node (node (lf 12684861589) (lf 2080901) (lf 12684861589) (lf 12684861589)) (lf 1116998273120665752) (lf 5704933443) (lf 16712016057)) (node (node (lf 3557138469) (lf 128654940913716) (lf 3557138469) (lf 3557138469)) (lf 4228341807) (lf 68725987057749) (lf 3211529))) (node (node (node (lf 270353) (lf 3547567) (lf 270353) (lf 270353)) (lf 11879686309) (lf 56630151028807) (lf 1117024664621465800)) (node (node (lf 88520954912905) (lf 3457387) (lf 88520954912905) (lf 88520954912905)) (lf 33538661720085) (lf 15906513101) (lf 131407411994831)) (node (node (lf 14966595743) (lf 2031623) (lf 14966595743) (lf 14966595743)) (lf 1548349) (lf 14497259668) (lf 17249067247)) (node (node (lf 56628003266595) (lf 109964048269376) (lf 56628003266595) (lf 56628003266595)) (lf 35738356260913) (lf 123710025195727) (lf 3178773)))) (node (node (node (node (lf 1597587) (lf 3178789) (lf 1597587) (lf 1597587)) (node (lf 128105521160359) (lf 16644735060) (lf 128105521160359) (lf 128105521160359)) (lf 106115557171377) (lf 123710025179345)) (node (node (lf 1220629) (lf 3178833) (lf 1220629) (lf 1220629)) (lf 16040468655) (lf 128107132035269) (lf 130857655943338)) (node (node (lf 10404368998033204142098) (lf 3375485) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1396146674166186006) (lf 14966972615) (lf 132507192107217)) (node (node (lf 123708011454623) (lf 105563317338136) (lf 123708011454623) (lf 123708011454623)) (lf 106115557187765) (lf 1008925627771322520) (lf 141304224686305))) (node (node (node (lf 1122439) (lf 3244337) (lf 1122439) (lf 1122439)) (node (lf 10994736881380318609451) (lf 138553901154406) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 5570601027) (lf 811043)) (node (node (lf 117108525703317) (lf 3359067) (lf 117108525703317) (lf 117108525703317)) (lf 97318524526761) (lf 12175256455500821782594) (lf 8389500973)) (node (node (lf 2214830101) (lf 13422862408) (lf 2214830101) (lf 2214830101)) (lf 136902151184565) (lf 132505178595529) (lf 811091)) (node (node (lf 11208532131) (lf 128654135607336) (lf 11208532131) (lf 11208532131)) (lf 7084401006900703232156) (lf 14698496154) (lf 3227907))) (node (node (node (lf 1679533) (lf 3440955) (lf 1679533) (lf 1679533)) (lf 7315234859) (lf 112713432342723) (lf 15503777959)) (node (node (lf 86871620378758) (lf 3457381) (lf 86871620378758) (lf 86871620378758)) (lf 3557187603) (lf 5167996997) (lf 62129856897103)) (node (node (lf 4228128799) (lf 11275395112) (lf 4228128799) (lf 4228128799)) (lf 11584834534455804051498) (lf 679955) (lf 2072701)) (node (node (lf 99517413499043) (lf 17047126068) (lf 99517413499043) (lf 99517413499043)) (lf 106115691405471) (lf 68725718556749) (lf 3244301))) (node (node (node (lf 1319057) (lf 3195205) (lf 1319057) (lf 1319057)) (lf 15906218149) (lf 113812943986883) (lf 1117024664621220008)) (node (node (lf 101715631349897) (lf 3375473) (lf 101715631349897) (lf 101715631349897)) (lf 11363464594523139899412) (lf 5436465227) (lf 140203773452463)) (node (node (lf 12819095703) (lf 2080775) (lf 12819095703) (lf 12819095703)) (lf 68723839311931) (lf 5570617367) (lf 141304358756543)) (node (node (lf 127004935774371) (lf 131954281152576) (lf 127004935774371) (lf 127004935774371)) (lf 35738222010401) (lf 140202833862815) (lf 3375385)))) (node (node (node (node (lf 172037) (lf 3375401) (lf 172037) (lf 172037)) (node (lf 6789194545579406164104) (lf 126458467762266) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 141300197728433) (lf 141302345490593)) (node (node (lf 46732801122323) (lf 3375445) (lf 46732801122323) (lf 46732801122323)) (lf 12819226791) (lf 128106595131529) (lf 62129722712141)) (node (node (lf 102814874558611) (lf 3473789) (lf 102814874558611) (lf 102814874558611)) (lf 4362543157) (lf 1712209) (lf 132507057856721)) (node (node (lf 123708011454617) (lf 123155503644696) (lf 123708011454617) (lf 123708011454617)) (lf 103916399665325) (lf 1794139) (lf 141303956250817))) (node (node (node (lf 1122313) (lf 3424565) (lf 1122313) (lf 1122313)) (node (lf 129204227498147) (lf 138554169589866) (lf 129204227498147) (lf 129204227498147)) (lf 13624713411) (lf 7315431461)) (node (node (lf 7822122132367603810436) (lf 3277149) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 132504104607919) (lf 129206509478091) (lf 139104127639757)) (node (node (lf 6241361941) (lf 15436128358) (lf 6241361941) (lf 6241361941)) (lf 106115288604825) (lf 132506252353741) (lf 2089209)) (node (node (lf 1351717) (lf 17047027752) (lf 1351717) (lf 1351717)) (lf 9298010295745849426076) (lf 68725987057755) (lf 3350935))) (node (node (node (lf 1302663) (lf 3277117) (lf 1302663) (lf 1302663)) (lf 4094009381) (lf 918844288368394372) (lf 132506789404841)) (node (node (lf 18143619768329) (lf 3408231) (lf 18143619768329) (lf 18143619768329)) (lf 3959840803) (lf 6241755205) (lf 140203907735787)) (node (node (lf 6375596059) (lf 13422878792) (lf 6375596059) (lf 6375596059)) (lf 103916399583387) (lf 46734814781461) (lf 1711436585126035516)) (node (node (lf 810742502000967812) (lf 119859250413626) (lf 810742502000967812) (lf 810742502000967812)) (lf 140200551866543) (lf 6510338139) (lf 3162383))) (node (node (node (lf 1812111379) (lf 3408201) (lf 1812111379) (lf 1812111379)) (lf 3288719403) (lf 1035941177416278150) (lf 13355938164705535475786)) (node (node (lf 7969822186296669536392) (lf 3482023) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 103366442524836) (lf 5302214727) (lf 9372026984762097385646)) (node (node (lf 1318945) (lf 13422362641) (lf 1318945) (lf 1318945)) (lf 68723570860077) (lf 188022797156374) (lf 1153061708313116862)) (node (node (lf 1035923583082487942) (lf 116561655005256) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 11806208975238779568160) (lf 1144037465621381278) (lf 3522841))))) (node (node (node (node (node (lf 548883) (lf 3490077) (lf 548883) (lf 548883)) (node (lf 10920724719606218145800) (lf 16644636744) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 106115691421873) (lf 53332555735073)) (node (node (lf 3422773267) (lf 3162443) (lf 3422773267) (lf 3422773267)) (lf 4228243499) (lf 1477224663142154248) (lf 131407546245323)) (node (node (lf 50029859676187) (lf 3473779) (lf 50029859676187) (lf 50029859676187)) (lf 3825623063) (lf 7449862223) (lf 62129856716849)) (node (node (lf 53330676293661) (lf 2031761) (lf 53330676293661) (lf 53330676293661)) (lf 68723839311917) (lf 136903762026697) (lf 141304358969569))) (node (node (node (lf 1351813) (lf 3162411) (lf 1351813) (lf 1351813)) (node (lf 8560118009301034107016) (lf 131956428636256) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 9445602264933595545776) (lf 1153045214564909216)) (node (node (lf 83417800140907063963435012) (lf 3539285) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 62126769446959) (lf 8560262138234951729288) (lf 68726792478797)) (node (node (lf 120409073901723) (lf 1089553) (lf 120409073901723) (lf 120409073901723)) (lf 3825541145) (lf 62128917192781) (lf 141303419117745)) (node (node (lf 8265006124671490523280) (lf 98967321215016) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 106115557138605) (lf 12765570287955624935450) (lf 9482770506746634698944))) (node (node (node (lf 110512261243017) (lf 3408183) (lf 110512261243017) (lf 110512261243017)) (node (lf 129205167022243) (lf 16913465468) (lf 129205167022243) (lf 129205167022243)) (lf 46734412128323) (lf 1892455)) (node (node (lf 204823) (lf 3440993) (lf 204823) (lf 204823)) (lf 7084346957107568115856) (lf 129206509461699) (lf 1135039063399415980)) (node (node (lf 12684861595) (lf 16912449541) (lf 12684861595) (lf 12684861595)) (lf 1116998273120764072) (lf 8855446076609906933904) (lf 17249018073)) (node (node (lf 29140078370853) (lf 119858847760436) (lf 29140078370853) (lf 29140078370853)) (lf 35738356244511) (lf 68725718605901) (lf 3547567))) (node (node (node (lf 1695919) (lf 3440961) (lf 1695919) (lf 1695919)) (lf 11611234469) (lf 4899528771) (lf 136905372803241)) (node (node (lf 10330428900450345582600) (lf 3359083) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 29140480991253) (lf 13758980293) (lf 140203907735759)) (node (node (lf 10805829787) (lf 15436144742) (lf 10805829787) (lf 10805829787)) (lf 855787295844155546) (lf 119311307415701) (lf 17181941948)) (node (node (lf 3154452519) (lf 16644522042) (lf 3154452519) (lf 3154452519)) (lf 1144019871287591070) (lf 6376087631) (lf 3326223)))) (node (node (node (node (lf 1335431) (lf 3277089) (lf 1335431) (lf 1335431)) (node (lf 101716705222823) (lf 123159530176596) (lf 101716705222823) (lf 101716705222823)) (lf 106115691389089) (lf 12986944728738600452128)) (node (node (lf 10403094675) (lf 3293515) (lf 10403094675) (lf 10403094675)) (lf 11879702699) (lf 128107132035271) (lf 130857723322538)) (node (node (lf 50031738740763) (lf 3449251) (lf 50031738740763) (lf 50031738740763)) (lf 3422871575) (lf 13893198023) (lf 1657386792661942320)) (node (node (lf 123705863954589) (lf 92369177608216) (lf 123705863954589) (lf 123705863954589)) (lf 95507501207548606221221916) (lf 123709622395033) (lf 141304224751857))) (node (node (node (lf 188423) (lf 3457325) (lf 188423) (lf 188423)) (node (lf 58827831861283) (lf 128658296356966) (lf 58827831861283) (lf 58827831861283)) (lf 9445602263833815416992) (lf 843875)) (node (node (lf 117108525670547) (lf 3473751) (lf 117108525670547) (lf 117108525670547)) (lf 62126769446953) (lf 58829979623499) (lf 68727060930637)) (node (node (lf 1286173) (lf 12080685108) (lf 1286173) (lf 1286173)) (lf 35737953443865) (lf 101553901350691461298487312) (lf 9445818464107209818288)) (node (node (lf 2886000675) (lf 119858042454056) (lf 2886000675) (lf 2886000675)) (lf 139101174472861) (lf 14899962058) (lf 3187075))) (node (node (node (lf 9887797121271134814212) (lf 3522871) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 1417261) (lf 5704851525) (lf 1612345298024710182)) (node (node (lf 253975) (lf 3375461) (lf 253975) (lf 253975)) (lf 434227) (lf 1053955576194228418) (lf 1957999)) (node (node (lf 846764701413228692) (lf 1105937) (lf 846764701413228692) (lf 846764701413228692)) (lf 1531963) (lf 5704933395) (lf 16711884985)) (node (node (lf 88253503491431971867082756) (lf 131953475846196) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 4228341791) (lf 53332555767837) (lf 3227913))) (node (node (node (lf 401425) (lf 3424579) (lf 401425) (lf 401425)) (lf 12685025453) (lf 6912811079) (lf 1117024664621465768)) (node (node (lf 101715631349909) (lf 3506539) (lf 101715631349909) (lf 101715631349909)) (lf 11363464596172608782372) (lf 15906480325) (lf 131407411994799)) (node (node (lf 10671579287) (lf 2031751) (lf 10671579287) (lf 10671579287)) (lf 35738222026805) (lf 118761551593620) (lf 17249067231)) (node (node (lf 6912532515) (lf 119859653066816) (lf 6912532515) (lf 6912532515)) (lf 35738356260897) (lf 140202833862875) (lf 3195157)))) (node (node (node (node (lf 1597603) (lf 3227941) (lf 1597603) (lf 1597603)) (node (lf 128104447402121) (lf 138552693194836) (lf 128104447402121) (lf 128104447402121)) (lf 106115557171361) (lf 141302345490649)) (node (node (lf 29138736029715) (lf 3211601) (lf 29138736029715) (lf 29138736029715)) (lf 11745452199) (lf 114912455598217) (lf 1941613)) (node (node (lf 10404369013426501156891) (lf 3391869) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 1396149973103722518) (lf 16040714439) (lf 141303419363561)) (node (node (lf 106113677893785) (lf 109961363914776) (lf 106113677893785) (lf 106113677893785)) (lf 106115557187757) (lf 1117015867454554264) (lf 141304224686273))) (node (node (node (lf 1237127) (lf 3309873) (lf 1237127) (lf 1237127)) (node (lf 102816082665643) (lf 17047535718) (lf 102816082665643) (lf 102816082665643)) (lf 6644342851) (lf 7181492323)) (node (node (lf 117110136316053) (lf 3391835) (lf 117110136316053) (lf 117110136316053)) (lf 132503030849709) (lf 12175328513094859710530) (lf 139104396091627)) (node (node (lf 4093911069) (lf 14228168788) (lf 4093911069) (lf 4093911069)) (lf 101716973658265) (lf 132506252353743) (lf 811059)) (node (node (lf 11476967587) (lf 131952670539816) (lf 11476967587) (lf 11476967587)) (lf 9298023808194401697964) (lf 122060489179290) (lf 3260675))) (node (node (node (lf 918828892453732484) (lf 3506491) (lf 918828892453732484) (lf 918828892453732484)) (lf 3288703013) (lf 117111478853827) (lf 1071984270166769830)) (node (node (lf 86871553228934) (lf 3506533) (lf 86871553228934) (lf 86871553228934)) (lf 483379) (lf 6241755211) (lf 62129856897071)) (node (node (lf 6375612447) (lf 12080701492) (lf 6375612447) (lf 6375612447)) (lf 11584834534455804051482) (lf 6107586627) (lf 208915598770268)) (node (node (lf 99517413531813) (lf 105565599039546) (lf 99517413531813) (lf 99517413531813)) (lf 140200686117051) (lf 68725718556701) (lf 3260685))) (node (node (node (lf 1450129) (lf 3227973) (lf 1450129) (lf 1450129)) (lf 15906349229) (lf 127007083520195) (lf 1925227)) (node (node (lf 6789122479188201341064) (lf 3408241) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 11363464596172608667668) (lf 5436465223) (lf 9372026984762366017742)) (node (node (lf 14966579351) (lf 2080903) (lf 14966579351) (lf 14966579351)) (lf 33539064504365) (lf 188022797254726) (lf 17114718399)) (node (node (lf 127005338443943) (lf 16644571200) (lf 127005338443943) (lf 127005338443943)) (lf 35737953509409) (lf 140202699612367) (lf 3408153)))) (node (node (node (node (lf 303109) (lf 3408169) (lf 303109) (lf 303109)) (node (lf 8560118009301034123428) (lf 16644784218) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 141300197728417) (lf 123709622460577)) (node (node (lf 29139004497941) (lf 3391829) (lf 29139004497941) (lf 29139004497941)) (lf 16040452263) (lf 128107668971721) (lf 62129722712109)) (node (node (lf 120407060603027) (lf 3506557) (lf 120407060603027) (lf 120407060603027)) (lf 3825639465) (lf 53331750412365) (lf 141303419347153)) (node (node (lf 7084274890716363292816) (lf 126454038577176) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 103916399665309) (lf 52233044189259) (lf 141303956119745))) (node (node (node (lf 40134926082057) (lf 3473717) (lf 40134926082057) (lf 40134926082057)) (node (lf 129205167038635) (lf 17047568490) (lf 129205167038635) (lf 129205167038635)) (lf 13624729795) (lf 195720318304324)) (node (node (lf 7822230220957683957892) (lf 3162463) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 106114751766697) (lf 120410282221763) (lf 139104127639725)) (node (node (lf 6241624093) (lf 15704563818) (lf 6241624093) (lf 6241624093)) (lf 136902151184553) (lf 132506252353737) (lf 2040039)) (node (node (lf 29139809902627) (lf 102266661453876) (lf 29139809902627) (lf 29139809902627)) (lf 9298023808193998979228) (lf 53332555816989) (lf 3416479))) (node (node (node (lf 1433735) (lf 3277119) (lf 1433735) (lf 1433735)) (lf 7315234853) (lf 954873085387358340) (lf 136904835915977)) (node (node (lf 10330320810210796666888) (lf 3424615) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 3959840787) (lf 7315497029) (lf 132507192090831)) (node (node (lf 4228112407) (lf 14228185172) (lf 4228112407) (lf 4228112407)) (lf 105015911211163) (lf 1531274456545771588) (lf 1711436585126035516)) (node (node (lf 810742502202318980) (lf 123157785346106) (lf 810742502202318980) (lf 810742502202318980)) (lf 140200551866527) (lf 53332690034767) (lf 3211535))) (node (node (node (lf 3422724115) (lf 3424585) (lf 3422724115) (lf 3422724115)) (lf 3288719399) (lf 1035941177349128326) (lf 13355938164705535475754)) (node (node (lf 7969822190145161576584) (lf 3506545) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 103366442524820) (lf 6375989323) (lf 9372022478413690945710)) (node (node (lf 35736342749213) (lf 14630469649) (lf 35736342749213) (lf 35736342749213)) (lf 68723570860061) (lf 1540282755110715414) (lf 141304359002361)) (node (node (lf 1035923583015338118) (lf 119860189937736) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 11806208975238779502624) (lf 1843297) (lf 3162395))))) (node (node (node (node (node (lf 548899) (lf 3408159) (lf 548899) (lf 548899)) (node (lf 10920724719606218129416) (lf 138551887888456) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 106115691421857) (lf 1585320401457348688)) (node (node (lf 5570256915) (lf 3195211) (lf 5570256915) (lf 5570256915)) (lf 4228243495) (lf 1477224663142137864) (lf 130307900137643)) (node (node (lf 32437539397651) (lf 3506547) (lf 32437539397651) (lf 32437539397651)) (lf 4228325399) (lf 14027448523) (lf 62129722499121)) (node (node (lf 53330676293657) (lf 16912449553) (lf 53330676293657) (lf 53330676293657)) (lf 68723839311901) (lf 119311307448473) (lf 141304358904033))) (node (node (node (lf 1613957) (lf 3195179) (lf 1613957) (lf 1613957)) (node (lf 1400875) (lf 16644833376) (lf 1400875) (lf 1400875)) (lf 9445602264933595545760) (lf 1153045214564843680)) (node (node (lf 83418980732527781374738436) (lf 3359063) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 35737416605737) (lf 8560262142083443769480) (lf 8389533805)) (node (node (lf 120409073868947) (lf 1187973) (lf 120409073868947) (lf 120409073868947)) (lf 35737953542185) (lf 62128917192777) (lf 9445818464107210014928)) (node (node (lf 1335331) (lf 102265856147496) (lf 1335331) (lf 1335331)) (lf 106115557138589) (lf 12765561280206010400794) (lf 9482770504547611443392))) (node (node (node (lf 6198790635083801870468) (lf 3424567) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 837765199746654370) (lf 2081016) (lf 837765199746654370) (lf 837765199746654370)) (lf 5704818755) (lf 61029808136231)) (node (node (lf 2080563219) (lf 3473761) (lf 2080563219) (lf 2080563219)) (lf 8855234388183685070992) (lf 129207314800843) (lf 1080994218401956012)) (node (node (lf 10805813397) (lf 16912523388) (lf 10805813397) (lf 10805813397)) (lf 1116998273120764056) (lf 696403) (lf 17249018041)) (node (node (lf 3020234789) (lf 123157382692916) (lf 3020234789) (lf 3020234789)) (lf 4362592303) (lf 68725718605853) (lf 3383707))) (node (node (node (lf 927837191354318982) (lf 3473729) (lf 927837191354318982) (lf 927837191354318982)) (lf 12684992683) (lf 56629748359235) (lf 132506789159081)) (node (node (lf 119307280507029) (lf 3391851) (lf 119307280507029) (lf 119307280507029)) (lf 33538930286629) (lf 15906480331) (lf 140203907735727)) (node (node (lf 10805829783) (lf 15704580202) (lf 10805829783) (lf 10805829783)) (lf 103366643761306) (lf 14497259716) (lf 140754468831420)) (node (node (lf 56628003282983) (lf 138550948364346) (lf 56628003282983) (lf 56628003282983)) (lf 1144019321196232862) (lf 6376087583) (lf 3391763)))) (node (node (node (node (lf 1597575) (lf 3391779) (lf 1597575) (lf 1597575)) (node (lf 128104984289447) (lf 126458065109076) (lf 128104984289447) (lf 128104984289447)) (lf 141300197744825) (lf 1585320401457250336)) (node (node (lf 10403111059) (lf 3342667) (lf 10403111059) (lf 10403111059)) (lf 11879702695) (lf 128107668906183) (lf 1071986469458493610)) (node (node (lf 50031738707987) (lf 3187075) (lf 50031738707987) (lf 50031738707987)) (lf 1396149973103820838) (lf 14966972619) (lf 1657386792527724592)) (node (node (lf 106113677910169) (lf 98966247473176) (lf 106113677910169) (lf 106113677910169)) (lf 95509714830349899919622172) (lf 136904298930329) (lf 141304224751841))) (node (node (node (lf 319495) (lf 3178801) (lf 319495) (lf 319495)) (node (lf 10994520702001000833058) (lf 131956831289446) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 4765294659) (lf 876643)) (node (node (lf 117110136283283) (lf 3490135) (lf 117110136283283) (lf 117110136283283)) (lf 91880723694654925561987088) (lf 58829979639883) (lf 68727060930605)) (node (node (lf 2214830107) (lf 12483338298) (lf 2214830107) (lf 2214830107)) (lf 106115288703145) (lf 114912858317001) (lf 9445818464106941382832)) (node (node (lf 6644129827) (lf 123156577386536) (lf 6644129827) (lf 6644129827)) (lf 139100905971885) (lf 14899962010) (lf 3195139))) (node (node (node (lf 1417373) (lf 3359035) (lf 1417373) (lf 1417373)) (lf 3288703019) (lf 5704884293) (lf 16040927463)) (node (node (lf 87421443301523) (lf 3391845) (lf 87421443301523) (lf 87421443301523)) (lf 3959857203) (lf 1679437) (lf 62129856929895)) (node (node (lf 1302559) (lf 1187975) (lf 1302559) (lf 1302559)) (lf 33539064487963) (lf 745555) (lf 141303956185305)) (node (node (lf 95119098552483) (lf 16644472884) (lf 95119098552483) (lf 95119098552483)) (lf 11732417495893935505438) (lf 68725987057741) (lf 3178765))) (node (node (node (lf 663569) (lf 3490115) (lf 663569) (lf 663569)) (lf 15906250925) (lf 6912794691) (lf 1080992019110232232)) (node (node (lf 119307817394325) (lf 3539307) (lf 119307817394325) (lf 119307817394325)) (lf 11363464596172608782356) (lf 1062963875027697860) (lf 140203773485263)) (node (node (lf 12819095707) (lf 16912449543) (lf 12819095707) (lf 12819095707)) (lf 35738222026797) (lf 14295793812) (lf 17249067199)) (node (node (lf 6912598055) (lf 126456722931776) (lf 6912598055) (lf 6912598055)) (lf 35738356162593) (lf 123710025195679) (lf 3227925)))) (node (node (node (node (lf 873787397950718084) (lf 3309861) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 128104984289445) (lf 17047388244) (lf 128104984289445) (lf 128104984289445)) (lf 141300197728441) (lf 123710025179297)) (node (node (lf 46730922074131) (lf 3244369) (lf 46730922074131) (lf 46730922074131)) (lf 12819226795) (lf 128107668906181) (lf 7584194667)) (node (node (lf 102815008792731) (lf 3416479) (lf 102815008792731) (lf 102815008792731)) (lf 1396149972701069334) (lf 16040845519) (lf 132507191877809)) (node (node (lf 123705863938201) (lf 116558433779736) (lf 123705863938201) (lf 123705863938201)) (lf 106115557187741) (lf 1117012018828214424) (lf 141304224555201))) (node (node (node (lf 1368199) (lf 3375413) (lf 1368199) (lf 1368199)) (node (lf 129204361732267) (lf 131957099724906) (lf 129204361732267) (lf 129204361732267)) (lf 97322144410151951708749891) (lf 6913024067)) (node (node (lf 117110136348821) (lf 3440987) (lf 117110136348821) (lf 117110136348821)) (lf 106114751783081) (lf 12175328519692063703115) (lf 132507057873101)) (node (node (lf 6241394717) (lf 15033475168) (lf 6241394717) (lf 6241394717)) (lf 136901614280873) (lf 123709085556937) (lf 679987)) (node (node (lf 11476983971) (lf 16644374568) (lf 11476983971) (lf 11476983971)) (lf 9298023808194401697948) (lf 53332555817045) (lf 3293443))) (node (node (node (lf 647199) (lf 3522875) (lf 647199) (lf 647199)) (lf 4094042157) (lf 117111747289283) (lf 136905372803303)) (node (node (lf 1253401) (lf 3539301) (lf 1253401) (lf 1253401)) (lf 417827) (lf 5436448837) (lf 61030076833871)) (node (node (lf 2080595991) (lf 12483354682) (lf 2080595991) (lf 2080595991)) (lf 11584825526706189451290) (lf 6107586579) (lf 208915598770236)) (node (node (lf 774711505958748292) (lf 109963645616186) (lf 774711505958748292) (lf 774711505958748292)) (lf 140200686117039) (lf 105180088500219139439820828) (lf 3293453))) (node (node (node (lf 1712273) (lf 3342661) (lf 1712273) (lf 1712273)) (lf 8707709976289488486564) (lf 127007486189767) (lf 59930565173291)) (node (node (lf 7969714099905612644488) (lf 3441009) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 103916265447573) (lf 6376005711) (lf 9372026984762366017710)) (node (node (lf 14966841503) (lf 10201735192) (lf 14966841503) (lf 14966841503)) (lf 33539064504349) (lf 188022797254678) (lf 17114587327)) (node (node (lf 127005338427555) (lf 138551351017536) (lf 127005338427555) (lf 127005338427555)) (lf 96716463925156082222497824) (lf 140202699612319) (lf 3424537)))) (node (node (node (node (lf 565253) (lf 3424553) (lf 565253) (lf 565253)) (node (lf 8560081976655523119240) (lf 138553095848026) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 106115288670369) (lf 141302345375905)) (node (node (lf 46731190542357) (lf 3424597) (lf 46731190542357) (lf 46731190542357)) (lf 16040583343) (lf 8560262142083443769540) (lf 8389501035)) (node (node (lf 120409073885339) (lf 3539325) (lf 120409073885339) (lf 120409073885339)) (lf 3825639449) (lf 53331750412361) (lf 141303419314385)) (node (node (lf 8264866511433774596240) (lf 131951596797976) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 139100906021045) (lf 51133398278219) (lf 141303419248833))) (node (node (node (lf 79790579942186610048679940) (lf 3506485) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 102816082649251) (lf 16644964464) (lf 102816082649251) (lf 102816082649251)) (lf 111063963566275) (lf 195720318304292)) (node (node (lf 1237015) (lf 3318163) (lf 1237015) (lf 1237015)) (lf 132503030833321) (lf 129206375243971) (lf 139104396091597)) (node (node (lf 85837127663781805736280084) (lf 16107217008) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 136902151184537) (lf 8265082710607389065360) (lf 2089191)) (node (node (lf 2751766563) (lf 105565196386356) (lf 2751766563) (lf 2751766563)) (lf 1564735) (lf 51133398294605) (lf 3449251))) (node (node (node (lf 1695879) (lf 3350935) (lf 1695879) (lf 1695879)) (lf 7315365933) (lf 954875284410613892) (lf 136904835915945)) (node (node (lf 10330428900450345598996) (lf 3457383) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 1482805) (lf 7315628109) (lf 132507192090799)) (node (node (lf 6375596055) (lf 14630469639) (lf 6375596055) (lf 6375596055)) (lf 855787295844155546) (lf 1531274456545771540) (lf 141304224653501)) (node (node (lf 1368103) (lf 126456320278586) (lf 1368103) (lf 1368103)) (lf 864796144299262110) (lf 53332690034719) (lf 3244303))) (node (node (node (lf 5570207763) (lf 3457353) (lf 5570207763) (lf 5570207763)) (lf 4228259887) (lf 1646665) (lf 109411845445267746617638954)) (node (node (lf 7969822190145161560200) (lf 3359091) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 101167217803412) (lf 7449731147) (lf 1974385)) (node (node (lf 35736342749209) (lf 15033573472) (lf 35736342749209) (lf 35736342749209)) (lf 35738221977645) (lf 123709622493385) (lf 141304359002353)) (node (node (lf 1384489) (lf 123158724870216) (lf 1384489) (lf 1384489)) (lf 11806208975238511067168) (lf 53332690051153) (lf 3195163))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3490079) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 97318121824421) (lf 17047289928) (lf 97318121824421) (lf 97318121824421)) (lf 141300197744829) (lf 12986944728738600452128)) (node (node (lf 82814444134824463330082835) (lf 3244363) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 7449468967) (lf 119310502125765) (lf 131407411765419)) (node (node (lf 50031738724379) (lf 3539315) (lf 50031738724379) (lf 50031738724379)) (lf 3825524759) (lf 14966989007) (lf 1657386792662171728)) (node (node (lf 87045020344130017658339344) (lf 2080785) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 68723570810925) (lf 136903762026649) (lf 141304358904001))) (node (node (node (lf 1105927) (lf 3244331) (lf 1105927) (lf 1105927)) (node (lf 58827831877675) (lf 138553498501216) (lf 58827831877675) (lf 58827831877675)) (lf 9445602264933595480224) (lf 9445746397715736690848)) (node (node (lf 99516071190675) (lf 3408215) (lf 99516071190675) (lf 99516071190675)) (lf 62125695672361) (lf 8560262142083443753096) (lf 7584194637)) (node (node (lf 837756402579759250) (lf 10201636888) (lf 837756402579759250) (lf 837756402579759250)) (lf 35737953542169) (lf 101553310987325458780586000) (lf 9445818464107210014896)) (node (node (lf 2617548835) (lf 109962437656616) (lf 2617548835) (lf 2617548835)) (lf 139101174472885) (lf 12765570287405265141786) (lf 9482761497348356702400))) (node (node (node (lf 7379382255801213173892) (lf 3473719) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1053937981860438178) (lf 17047715964) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 46734412161093) (lf 1612349146651181126)) (node (node (lf 2080563219) (lf 3490145) (lf 2080563219) (lf 2080563219)) (lf 8855301943827497320592) (lf 129207314768067) (lf 1135037413930401964)) (node (node (lf 12684894365) (lf 2080773) (lf 12684894365) (lf 12684894365)) (lf 1116994424494424216) (lf 6107603027) (lf 16712016089)) (node (node (lf 3557105701) (lf 126455917625396) (lf 3557105701) (lf 3557105701)) (lf 4362592287) (lf 53332555767885) (lf 3178761))) (node (node (node (lf 139273) (lf 3522881) (lf 139273) (lf 139273)) (lf 15906218155) (lf 5302198343) (lf 136904835670185)) (node (node (lf 119307817394327) (lf 3441003) (lf 119307817394327) (lf 119307817394327)) (lf 33538930286613) (lf 14027432133) (lf 140203773485287)) (node (node (lf 12819112095) (lf 16107233392) (lf 12819112095) (lf 12819112095)) (lf 104466155389082) (lf 118761551593620) (lf 16980476092)) (node (node (lf 6912548903) (lf 17047175226) (lf 6912548903) (lf 6912548903)) (lf 1581121) (lf 12913153249393756454942) (lf 3522835)))) (node (node (node (node (lf 1335443) (lf 3457315) (lf 1335443) (lf 1335443)) (node (lf 101716168335497) (lf 131955623329876) (lf 101716168335497) (lf 101716168335497)) (lf 106115691323553) (lf 1585320401323032608)) (node (node (lf 84672462880915) (lf 3490125) (lf 84672462880915) (lf 84672462880915)) (lf 12819243183) (lf 119311039013061) (lf 129758144315562)) (node (node (lf 10404224882845128286226) (lf 3219847) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1396149973103820822) (lf 16040714443) (lf 132507192107241)) (node (node (lf 123705863954585) (lf 102264782405656) (lf 123705863954585) (lf 123705863954585)) (lf 95509714816837451367415836) (lf 136903761928345) (lf 141304224751809))) (node (node (node (lf 581639) (lf 3211569) (lf 581639) (lf 581639)) (node (lf 10994736874783114616866) (lf 16644882534) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 5033730115) (lf 811075)) (node (node (lf 99516339658901) (lf 3539287) (lf 99516339658901) (lf 99516339658901)) (lf 91882494582086001678942224) (lf 58829979607107) (lf 8389501005)) (node (node (lf 1946378261) (lf 12885991488) (lf 1946378261) (lf 1946378261)) (lf 106115288703129) (lf 123709085573321) (lf 9445818463007429755056)) (node (node (lf 87650737709102135901454371) (lf 126455112319016) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 139100905971869) (lf 122060489179290) (lf 3219847))) (node (node (node (lf 1679517) (lf 3391803) (lf 1679517) (lf 1679517)) (lf 3020251173) (lf 97926090784102505085681668) (lf 16040911015)) (node (node (lf 83573018345606) (lf 3424613) (lf 83573018345606) (lf 83573018345606)) (lf 3557187619) (lf 5436448843) (lf 62129856929839)) (node (node (lf 2214846487) (lf 10201653272) (lf 2214846487) (lf 2214846487)) (lf 94902964506261946789871642) (lf 680003) (lf 1153058409375531192)) (node (node (lf 99517145063587) (lf 138550545711156) (lf 99517145063587) (lf 99517145063587)) (lf 106115691405487) (lf 68725987057693) (lf 3195149))) (node (node (node (lf 1187977) (lf 3178821) (lf 1187977) (lf 1187977)) (lf 12684992677) (lf 6912860231) (lf 1117020816129196200)) (node (node (lf 119309428007061) (lf 3285391) (lf 119309428007061) (lf 119309428007061)) (lf 11363446580124630417428) (lf 1695823) (lf 140203773485231)) (node (node (lf 14966579355) (lf 16912539772) (lf 14966579355) (lf 14966579355)) (lf 35738222026781) (lf 6376022087) (lf 141304358887647)) (node (node (lf 96218610196643) (lf 128655746220096) (lf 96218610196643) (lf 96218610196643)) (lf 35738222010417) (lf 140202833862863) (lf 3277077)))) (node (node (node (node (lf 73733) (lf 3326245) (lf 73733) (lf 73733)) (node (lf 101716705222793) (lf 123159932829786) (lf 101716705222793) (lf 101716705222793)) (lf 106115557105825) (lf 123710025113761)) (node (node (lf 46731190509587) (lf 3342673) (lf 46731190509587) (lf 46731190509587)) (lf 16040452267) (lf 119310502109321) (lf 68727060930667)) (node (node (lf 120407194837147) (lf 3441021) (lf 120407194837147) (lf 120407194837147)) (lf 1515577) (lf 8781650092566125297862) (lf 141303419347177)) (node (node (lf 123708011454621) (lf 119856968712216) (lf 123708011454621) (lf 123708011454621)) (lf 139101174472891) (lf 1117015867454455960) (lf 141303956250849))) (node (node (node (lf 1630343) (lf 3391797) (lf 1630343) (lf 1630343)) (node (lf 102815948431523) (lf 16644915306) (lf 102815948431523) (lf 102815948431523)) (lf 13356277955) (lf 7315677253)) (node (node (lf 6641530511650192507012) (lf 3490139) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 132503030849705) (lf 120410416455883) (lf 132507057873069)) (node (node (lf 4093878293) (lf 15435874309) (lf 4093878293) (lf 4093878293)) (lf 136901614280857) (lf 132505178579145) (lf 203416228479026)) (node (node (lf 93469629776035) (lf 138549740404776) (lf 93469629776035) (lf 93469629776035)) (lf 9298023808194401632412) (lf 53332555817037) (lf 3326211))) (node (node (node (lf 9961593105864873607174) (lf 3178813) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 7315267629) (lf 117111747322053) (lf 132506789404873)) (node (node (lf 18143619768341) (lf 3359079) (lf 18143619768341) (lf 18143619768341)) (lf 417811) (lf 6241787981) (lf 61030076833839)) (node (node (lf 4228112411) (lf 12886007872) (lf 4228112411) (lf 4228112411)) (lf 105016045559963) (lf 1744981) (lf 208915598639164)) (node (node (lf 810740302977712260) (lf 116560715481146) (lf 810740302977712260) (lf 810740302977712260)) (lf 140200686117023) (lf 1826911) (lf 3326221))) (node (node (node (lf 1204243) (lf 3375433) (lf 1204243) (lf 1204243)) (lf 1433647) (lf 1035937878814244998) (lf 59930564976683)) (node (node (lf 7969822190145161576596) (lf 3457393) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 103915996881045) (lf 7449747535) (lf 8855513644349823500462)) (node (node (lf 8191210140627843104918) (lf 12080783412) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723570860085) (lf 188021991850006) (lf 140203773386943)) (node (node (lf 1035920284480454790) (lf 17047224384) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 11806208975238779568176) (lf 1008928926708908190) (lf 3490073)))) (node (node (node (node (lf 1122437) (lf 3457321) (lf 1122437) (lf 1122437)) (node (lf 8560118005452542083208) (lf 17047437402) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 141300197630113) (lf 1153045214564909264)) (node (node (lf 46732801155093) (lf 3473749) (lf 46732801155093) (lf 46732801155093)) (lf 8781505959783715651750) (lf 7969930299079227113608) (lf 7315742797)) (node (node (lf 102815008776339) (lf 3383707) (lf 102815008776339) (lf 102815008776339)) (lf 4362543145) (lf 62128917192783) (lf 141303419314353)) (node (node (lf 8265006124671624773776) (lf 16644243480) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 139100906021037) (lf 12765570287955625001034) (lf 9482770506747171700960))) (node (node (node (lf 79791760533807327459983364) (lf 3522869) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 129204361715875) (lf 138554572243056) (lf 129204361715875) (lf 129204361715875)) (lf 1613893) (lf 195719646969892)) (node (node (lf 1677910035) (lf 3375457) (lf 1677910035) (lf 1677910035)) (lf 132504104607917) (lf 129207314784459) (lf 139104396091565)) (node (node (lf 10805813403) (lf 2031621) (lf 10805813403) (lf 10805813403)) (lf 136901614182553) (lf 8855378520966094717072) (lf 17047683302)) (node (node (lf 3020202019) (lf 109963242962996) (lf 3020202019) (lf 3020202019)) (lf 4362592315) (lf 68725718605909) (lf 3482023))) (node (node (node (lf 1433759) (lf 3375425) (lf 1433759) (lf 1433759)) (lf 90673421238059478307651620) (lf 954875284611965060) (lf 128108608430249)) (node (node (lf 10330428896601853558792) (lf 3506535) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 33538661834789) (lf 100344827939109294114947140) (lf 140203907735783)) (node (node (lf 6375858207) (lf 15033491552) (lf 6375858207) (lf 6375858207)) (lf 104466222637226) (lf 1531270608053633044) (lf 17181941996)) (node (node (lf 2751782947) (lf 128655343566906) (lf 2751782947) (lf 2751782947)) (lf 1144019871287689390) (lf 6510338127) (lf 3260687))) (node (node (node (lf 1812127763) (lf 3490121) (lf 1812127763) (lf 1812127763)) (lf 7449485359) (lf 1477224663142154308) (lf 13355938164705535279146)) (node (node (lf 1269787) (lf 3391859) (lf 1269787) (lf 1269787)) (lf 103366241058964) (lf 6375989319) (lf 62129856946257)) (node (node (lf 53330676293663) (lf 15435874321) (lf 53330676293663) (lf 53330676293663)) (lf 35738221977629) (lf 136904298930389) (lf 141304359002337)) (node (node (lf 10920724719606218145828) (lf 126457259802696) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 11806208974138999439392) (lf 53332690051105) (lf 3244315))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1a22524c0b30ad5 0x1ef448b4a4b8872 0x15a527c753149b 0x243c3ed4a518fb6) (w 0x294e00380570f5a 0x1d5252ac1eb03da 0x29663528a578702 0x16aa52dc39106c1)) (q (w 0x297e2628a5d8be6 0x298635d86b900a5 0x2242531c8d70c8d 0x18f2532c7d9121a) (w 0x247c4204a678372 0x1ea448687cc94d3 0x29b60038a6b8096 0x1a3a537c0990142))) (q (q (w 0x1ea40034a71898e 0x29ce36686488f53 0x12c3e7c7af0f9d 0x6da3edc7db14eb) (w 0x13940294a778532 0x29e6345869104e6 0x29aa53dc3a114c1 0x298a535c0070392)) (q (w 0x1f1444c4a638f8a 0x1eec41b82ec94fb 0x2a063b4876094ff 0xc3a53eca7d1149) (w 0x1efc4684a838186 0x16b2543c63b150b 0x5d42d64a89824a 0x2442ae4a8b86c2)))) (q (q (q (w 0x2a3e47c88dc951b 0x32452a4a91908e 0x13943af4a938196 0x2a5e27285b0952b) (w 0x2a66272826700a5 0x2444471c91f11c5 0x18b434e86789537 0x18b434a867a953b)) (q (w 0x2a861218690953f 0x2a8e441890d10dd 0x1a552c2790459 0x1ebe3d787ad0c5e) (w 0x18f2553c5470e6d 0x112c31f4aa98c56 0x2ab648f88d69557 0x79c177864b106a))) (q (q (w 0xbaa557c2cb0636 0x191a558c2cd06ee 0x2ace23786330daa 0x15342f1846f0ae5) (w 0x15cc2818646956b 0x1f0443f4ab788de 0x2ae63c0875e90ff 0x18fa426c7c51099)) (q (w 0x11a43234abb8c56 0x2afe2dc8756957b 0x18fc560ca851075 0x2b1648a889a9587) (w 0x232441e4ac790f2 0xbbc565c8a11593 0x234447c889e959b 0x2282568c55f159f))))) (q (q (q (q (w 0xea402947c18f82 0xcec16082208753 0x20fe3e1883e95a7 0x1eec46c4ad585de) (w 0x2b661e98a5a95af 0x80256dca691069 0x2b7642087c51032 0x159256fc9151225)) (q (w 0x247c47e4ae188aa 0x207a571c737106a 0xdc43ab481f8f7e 0x2b9e2a2855e95cb) (w 0x10a2574c01d0032 0x1a945544aeb8582 0x1ff648787fc95db 0x1fea577c17507c5))) (q (q (w 0x247c42f47fb921a 0x115c2b24af19082 0x1fde46487f695e7 0x233257ac6bf00a5) (w 0x2bde43c88cd922a 0xe3241bc915106d 0x20dc430438d90ae 0x2be614c806490af)) (q (w 0x192a57dc8cd1035 0x18ac3234afd8c56 0x2c06526889c95ff 0x2bd2581ca4d1071) (w 0x6c55d4af58d7a 0x2b445554b05803a 0x2c265818756960f 0x208240ec90b1039)))) (q (q (q (w 0xe9c3b148218f86 0x2c3609283669617 0x157a587c6a50ea5 0x24544604b118e6a) (w 0x2bdc242489b9136 0x15342ec85a095ef 0x235c48f88769627 0x2c5e292860c962b)) (q (w 0x1f8a58cc37706a5 0x10823dcc0570f72 0xbe23f1c32d0582 0x243445d4b1b8722) (w 0x2c761968aea9177 0xdc458fc6a50ea9 0x2c8e23586469643 0x23bc42d4b258c66))) (q (q (w 0x2ab4465485b8fbe 0x2ca61558204964f 0x2292595c739128d 0x29f42b94b2d923e) (w 0x2cc648588a8965f 0x20e43de891714b1 0x2cae595893e8f7b 0x227c3df88d10c7d)) (q (w 0x21f647c887c8f7f 0x234639782910e49 0xbea599c7311555 0x162c3134b35874e) (w 0xce40cc80fa966f 0x1b8c298872c9673 0x143c282872c9677 0x2cfe1d58762967b)))))) (q (q (q (q (q (w 0x1d7c35f86bd00a6 0xea61d583a89683 0xeca5a0c7931681 0x11721d9c3b5009a) (w 0x220a1dac43909c6 0x12ac5364883921a 0x167c083810d095e 0x2d0e113822b0b42)) (q (w 0x112c31d8acf0ab5 0x18ec52788ce968b 0xbb25a4c44b168f 0xe043ab4b4b813e) (w 0x246c3e0855c969b 0x2d4634e8752969f 0x1ea25a9c46b0ae5 0x2b4431d47a98f56))) (q (q (w 0x2d5616887a88f57 0x15725abc44b0c75 0x2d6e2a28b59813e 0xfe23e6c7cd0095) (w 0x27c5734b5d86d6 0x2d7e04d82ec95cf 0x2d860bf83c707f9 0x14943838a6311e1)) (q (w 0x94c1ff4a6388d6 0x30c2bb4b6384b2 0x1f6e3ed805696cb 0x3723d6c90f0f59) (w 0x18ea5b3c1810136 0x1cda5b4c62d0d2a 0x1e2c3af4b6b85a6 0x2dbe34e875496db)))) (q (q (q (w 0x2106420891f0fe1 0x113431d4b7181c2 0x29b234fc62d0d3e 0x192a5b9c5490a96) (w 0x1a4c3b34b7583ce 0x2de621f856c96ef 0xc3a5bdc5c90ea5 0x2dfe0618b7d877e)) (q (w 0x18ea5c0c54f0f51 0x2cc17f4b838892 0x2e1e235864a970b 0x1c1a5c4c5250e19) (w 0x29344674b8b8a4a 0x2daa5c6cb6f149b 0x18f25c7c7c511fa 0x1f0c4334b919196))) (q (q (w 0x219e3be875e8f87 0x18f25c9c4cb0b65 0x15142ae4b958c5a 0x2e665968834972f) (w 0x14945cdc5d90c09 0x2e7e2a2855a973b 0x1c225d0c0c30ae9 0x2e641764ba38556)) (q (w 0x1f1445285749733 0x18225d2c8990186 0x22fc3044ba7830a 0x15d4452c8a50f8a) (w 0x80a5d4c0c3030a 0x1ce44c44bab8556 0x2ebe0e38aba975b 0x151404f8ba5172d))))) (q (q (q (q (w 0x2cbe5978b96974b 0x260a5d8c3690ead 0x29f42ad4bad975a 0x1514235844b0ae6) (w 0x229c48a88fe9767 0x1f1447e8736976b 0x212247ec2cb0f8b 0xd4a5dbc8ad1192)) (q (w 0x7ac3244bb986d6 0x2b045554bbb8c56 0x236a5dec1c705d6 0x242c42248db9216) (w 0x2b5e56b88fe908b 0x2efe0f387370c92 0x19225e0c5250c09 0x2ab444c4bc383ce))) (q (q (w 0x1a4c31d4bc58ab6 0x2f263498688978f 0x15aa5e5c1c71551 0x2cc1a44bcd887e) (w 0x2b417f4bcf8686 0x2f4e40e88c297a3 0xbaa5e6c0911799 0x18cc3234bd58596)) (q (w 0x71c1754bd78d9a 0x1eec4898b0e97b3 0x2f6e56f88c0961f 0x8125eec6090eae) (w 0x1be43444bdf9042 0x2f8e48f88f097c3 0x2f9648e883f05d5 0x2dd25f3c757038e)))) (q (q (q (w 0x244c3a94be98c56 0x2cb445f47bb8f76 0x2fae5d883609227 0xbaa5f6c3770ead) (w 0x1a9431d4b099612 0x2fc654d867a97df 0x1d4a5f9c43f0c75 0x23244634bf58d2e)) (q (w 0x23e446e8646918f 0x11ac5fbc5731156 0x23e446e8afe97f3 0x2e8246ec5731156) (w 0x22a6461890b1152 0xc323eec7dd00ad 0x2e525fdc30f1526 0x11ac57f4bfd8d2a))) (q (q (w 0x228456482ec97ff 0x11ac292847e9143 0x23de47c88f69593 0x183a600ca8f1155) (w 0x11fa601c525030a 0x2362602c5250896 0x1a945ab4b0f961e 0x1a943834b578c56)) (q (w 0x212e434884a980f 0x302648b8845061d 0x21ea605c1330c11 0x242c3fa487b9216) (w 0x233e48588ce8feb 0x1eee38387bb11e5 0x293e2ad8a4f1139 0x242c44e4c0d8896))))))) (q (q (q (q (q (q (w 0x30363528c0c913b 0x1c32607c3690eb1 0x1aa431e4c118556 0x30560dc8aa89827) (w 0x112c23f8ac70ab5 0x305e292846b158f 0xbaa3dfc7bf0ab5 0x942b64c19859a)) (q (w 0x2ed42b94c1b8042 0x52457a4c1d8e6e 0x2c9c31d4c1f8042 0x10e42654b278c8e) (w 0x308e56082ea9843 0x1f62543ca871205 0x2b5c32347d9921a 0xb3456bc46b0e6e))) (q (q (w 0x2dac5da8ba0984b 0x2ed60a185b096d7 0x309e315862d1455 0x2f2a614c96b00c9) (w 0x2a9a611c1c71846 0x1efa543c44b150e 0x1cb2553c1c70896 0x2be2615c2b70dca)) (q (w 0x23fc39b4af9806a 0xb4c1df830c91ff 0x18ac5a24c2d863e 0x30be274853c968b) (w 0x149436686970e0d 0x13c02883b09863 0x173c60587569867 0xf7a605c9171186)))) (q (q (q (w 0x14a1efc3e100be 0x16ac1398143152a 0x30d63b183e18b5a 0x30de027804d0d89) (w 0x30e602b87d91059 0x1b0636080510d85 0x1b0e02b87d90f8d 0xd9c1af814314f1)) (q (w 0x1d5456f88f29877 0x18ac3244c3d8e12 0x1e7429d872c987f 0x310e39885769883) (w 0x235a622c54d1411 0x2f8e38388d797c6 0x191a623c6a51879 0x48c0bb4c439886))) (q (q (w 0x4fc0ce4c498322 0xe442124c4b82c6 0x313e121835e989b 0x29962948a6500ad) (w 0xf32628c4bf0b55 0x1b44369805710b6 0x216e2dc8752879b 0x314e021858f01f5)) (q (w 0x284462ac7391429 0x316602180f298af 0x316e04581410175 0x3176333858f0e9d) (w 0xd7a438c90f10e1 0x24244394c5f8482 0x12c3e7882e90e7 0x1eb400347cf855a))))) (q (q (q (q (w 0x318656f88a68f5b 0x5a42144c638eae 0x319e150822298cb 0x31a639384e90e59) (w 0x1cba635c61b0e5d 0x2822636c5ab09ca 0x1a5c3aa4a098b72 0x31c639e866898df)) (q (w 0x1f52639c7310c75 0xbb23eac04b117a 0xa1c18641398272 0xe243ab42898512) (w 0x310a63bc5cf18eb 0x99c1234c4388d6 0x1f663ec805698f3 0x14a63dc23b06bd))) (q (q (w 0xd8263ec6b50d6e 0x4fc2124c7f82de 0x239648a88e49903 0x16c241cc90b1071) (w 0x10c07e4c838d0a 0x23a647c88e8990b 0x145a643c31d1505 0x1ba43444c89898a)) (q (w 0x14243974c8b898a 0x141c39645098e4e 0x64c2154c8d8a2a 0x32462628688991f) (w 0x16aa649c3970ec5 0x10c07d4c95898a 0x326602883ba992f 0x326e0c2832707f1)))) (q (q (q (w 0x1ccc16a81cb0c79 0x73c0e98246993b 0xed601283b4993f 0x316a610c4e31841) (w 0x1c46254c5b8042 0x75e01181d69897 0x7620eac02303a9 0x9422f41d98046)) (q (w 0x1166012845888bf 0x7ea22ec02508b9 0xd40fb41fb806a 0x67e038819e83ef) (w 0xb1a011c02303b5 0xcc06941db80e6 0x7e601a81f881a7 0x342067c033019d))) (q (q (w 0x1c40ce40d18066 0xb1e1268aa4833b 0x68a023c031008d 0xc402241a380e2) (w 0x68603881a0808b 0xb22038c0710335 0x1cc161419b80e6 0x1ce03982c48587)) (q (w 0x2e205dc0210175 0x8405b40b98042 0x2de03a853e8043 0x14f2162c0750a81) (w 0xc402442c980ea 0x96012845a8093 0x11da22dc03708f1 0xdc23d4477806e)))))) (q (q (q (q (q (w 0x11ee03a854288f3 0x2c6a03ac075185d 0x64051453d8662 0x10600b80408147) (w 0x14aa294c06d0a51 0x5c01e452b80da 0xfe00b803e807b 0x113a293c06d0a4d)) (q (w 0x6c0e5444f803a 0xab603582ac8397 0x622052c0190149 0x1a40c3418980d2) (w 0xabe03582ae830f 0x317229fc33f18a5 0x1b345924541867e 0x2a961938b668a87))) (q (q (w 0x2a4a52ac02d14a9 0x18ac5934a938056 0x1ec63d88006964f 0x1a3d9c7b3000d) (w 0x1edc00347b58f6a 0x1ede3e9804a800f 0x12a3e8c7d10095 0x1f7c02b404b8fae)) (q (w 0x15e3f080568fa7 0x21a3ebc7e7010d 0x200c09e40878fca 0x1f7e4028160827b) (w 0x6ba0b0c80702c1 0x203c0d747e1901a 0x97e415825e835f 0x10d23f2c86d0869)))) (q (q (q (w 0x223c26f443590d6 0x1f9e481873689bf 0x1cda401c9010e6d 0x241c39b4805920a) (w 0x6be47c81ae8e6f 0x22b212fc8f904bd 0x232445b48079192 0x4f6464813c901b)) (q (w 0x1f920b0c8c902c1 0x232426f47e59192 0x1fe643487f889bf 0x1f5a407c86910a9) (w 0x247c45847d790d2 0x213e48a884e9057 0x21a42ac9151165 0x24543f04087922a))) (q (q (w 0x21a648a88fe8fc3 0x200a21ac90b0869 0x243441148039216 0x1fae48787ea9047) (w 0x2212412c90f1049 0x24243e5486b921e 0x1fb648487ec8f97 0x1ec2409c9091025)) (q (w 0x23bc44447b19212 0x1ece47787b290db 0x1f4a3dbc8ef0f6d 0x22f444547d391de) (w 0x1ed645e87b4910b 0x205a02bc8bd00ad 0x2174003481790ba 0x12e42e804a800f))))) (q (q (q (q (w 0x52019c0330029 0x9c00a405d80ba 0xc60188014804f 0x5201ac0350029) (w 0x16400a4037806e 0x16e02d801480b3 0x5242ec94b0029 0x255400a4889929a)) (q (w 0x223e4a880149117 0x52456c9630029 0x254c00a48b1929e 0x22de4ac80149167) (w 0x5245ec9650029 0x25ac00a48c992e6 0x23e64af801491df 0x5247fc96f0029))) (q (q (w 0x256c00a490192ae 0x564b380149207 0x192004c00900c9 0x34032400b8016) (w 0x1060148040801b 0xfa01ec0290079 0x19c02040298052 0xf6033803c807f)) (q (w 0x11a014c0670051 0x7c0224041803e 0x11e00f8048808b 0xc2013c921004d) (w 0x248c42e401f803e 0x12649288888063 0x223a032c92d1115 0x24e4456485d9252)))) (q (q (q (w 0x222e49388b09113 0x22da447c92b1165 0x24ec45e48ad9262 0x22ce4a488c89163) (w 0x23e245bc94111dd 0x251447f48bd926a 0x23be49789009193 0x5247cc9331205)) (q (w 0xb2c64e4015927a 0x24060e28aa891ff 0x79c1018ba10051 0x2bc41fb4903863e) (w 0xefc18f81e7061a 0x99c348490585a6 0x131c21e49078d12 0xefc18f83f69213))) (q (q (w 0xb341928bd89217 0x243e0a787d8921b 0xbf417d826f03a9 0x71c5584915815a) (w 0x1a2448386c8923f 0x15c62b883109243 0x1d52491c04f024d 0x1a9448f89259606)) (q (w 0x3c48a492786ee 0x10e422a8920922b 0xc7c190898a9253 0xc440d788469257) (w 0x18b40ef81bd0456 0x1bc02341af85a6 0x1be22b849e808f 0x24b602e80590bf1)))))))) (q (q (q (q (q (q (q (w 0x1be4497c05f0bf1 0x2fa451949318a2a 0x1a7451a49339372 0x18b431d49358d4a) (w 0x18ea49dc8b11273 0x28ea49ecc270d3a 0x5bc09349459272 0x253636686789297)) (q (w 0x253e51d8a411466 0x25144a8c69d1475 0x254e2888478928b 0x3424aac50708f5) (w 0x143421e495782e6 0x241c12249598a22 0x256e031850d0d22 0x1a2a4afcc7d0d11))) (q (q (w 0x6da4b1c24318fa 0x6724b2c2970536 0x16e450f496782d2 0x30c2bc496b9452) (w 0x2d41d282fa92df 0x123c24a872892e7 0x27bc1df83529317 0x147c3ed49df93be)) (q (w 0x90c61d49ef8a46 0x141c28884a4946b 0x28942dc8a1a96cf 0x2fa611a868c97b3) (w 0x287a617c2d30619 0x2432629ca290bb2 0x15342ba490d86d6 0x1ff63fe8a5098bb)))) (q (q (q (w 0x221a64ec62b10d1 0x11342ad4ca18f62 0x1edc4054ca38b8e 0x329e349875e994b) (w 0x1d7c3b183ab14c1 0x97e350825e9953 0x2412655c2cd10d1 0x1ce44f14cad8556)) (q (w 0x1b4034860c995f 0x32ce1df89f69963 0x25244c48a3b1952 0x32a44fb4cb58c5a) (w 0x32de4a489891476 0x32d465cc73b1461 0x329c31e4cb58c56 0x1f144658a47038e))) (q (q (w 0xb342a68cb5194f 0xfdc1558a40996b 0x20dc3af88610d66 0x28ec486832506d6) (w 0x18ac65c862d196e 0x32d4166854d194e 0x4345364ca79372 0x329e65389d0996b)) (q (w 0xdb4152822704bd 0x1ecc3f7425f838a 0x329c50f4cb7814a 0x35e06b8608994f) (w 0x25044c18ca9146d 0x329e6538a449307 0x1d3a65cc69b14e9 0x18cc5fc4cbb867a))))) (q (q (q (q (w 0x27c2da855c997b 0x33064898bc0997f 0x214445a8b4306a1 0x330e44d855a9687) (w 0x15542a9810b14a5 0xdcc0e182ea998b 0xdce29086048387 0x331e0f281e114a5)) (q (w 0x20dc31f8bcd05dd 0x33260e38bcd919a 0x1ea2665c5550f61 0x2d62666c5490a96) (w 0x2432566c09f159a 0x156431f4adb95b6 0x70a2acc2ef0e62 0x171c53a41c3859a))) (q (q (w 0x10e45da4ccf8b96 0x160c275845900a6 0x9cc60d85690ada 0x3346045894a976b) (w 0x5240298a950b62 0x9cc60d8c35176a 0x30825dac7630ebe 0xf843af4c1b8a1a)) (q (w 0x2ed450a43e18ec6 0x329c523834b1312 0x16c4668856c986b 0xeac1d48a9509d6) (w 0x334e0e3864099a3 0x335635385230e0d 0x294266bc03b0909 0x4bc1a94cd9904a)))) (q (q (q (w 0x2401a412f85da 0x30d45224cdb801a 0x337605082ec986b 0x200a66fc2cd06ea) (w 0x338e3158ce18a8a 0xdac672c17f07f1 0x33a62a2857499cf 0xbb2675c2390d15)) (q (w 0x112c320485790ae 0x33be07f85ac99db 0x110e2a484430ab5 0x1f34667844d0ac1) (w 0x7fa678c7d914a2 0x28da679c27f050e 0x171c2214cf58c5a 0x1ffc40087b10f6e))) (q (q (w 0x2e463e28b908fff 0x29840e38a3b0c5a 0x252459f875f0d26 0x2e5a59fc9b91312) (w 0x2cfc6594cf79142 0x2cfa659c545059a 0x1ffc0884b3f8a8a 0x3240ef812d054a)) (q (w 0xd4c67383f907ee 0x1f04430830f061a 0x20f441b8a69109a 0x24341b582cd106a) (w 0xb342cc8b3f13ee 0x26e44c38971128e 0x2cfc4fb42a59966 0xb344dc82a5064a)))))) (q (q (q (q (q (w 0x7fa152cc35194e 0x6d412247ff9036 0x1f346678442967f 0x1f6452887dd0f62) (w 0x15242a587ac8887 0x30d66678b590a93 0xa9651482a5148d 0xf823d7c6310f5d)) (q (w 0x329e3af876319a2 0x247a152c2a513a1 0x2fb4659c9171072 0x2ef267cc5c919a3) (w 0x2a3c3f34cfb8c56 0x152c04c855c99fb 0x33fe3fd87cc8a97 0x33e2680c6b10f99))) (q (q (w 0xa9451489b90636 0x1e4400811099f3 0xb340e182ed0f6e 0x154403f85749a07) (w 0x70c0dd8a6c9a0b 0x19d41174d079832 0x342628e860c8ceb 0x18221b9c5cd06e5)) (q (w 0x4ba685c91b118e 0x245c4888839109a 0x4be166837718ee 0x2172686c00b116d) (w 0x1edc45c4d0f8016 0x1f9440245d58baa 0xa0c11786750cee 0x55e0ab8d028507)))) (q (q (q (w 0x2cc424085fd0ae5 0x55c1aa885110f6 0x341c2a784630506 0x268450380930076) (w 0x15b42c38583087e 0x1f5404888290ad2 0x30640e182ed0376 0x261c4b88947059a)) (q (w 0x1cec5d78a3282af 0x161c0ddc565087e 0x57c2ef8a508507 0x56c0a880e082bf) (w 0x1474233848282a3 0x9f4101446794a2 0xec0a88467050a 0x26840dd8583140e))) (q (q (w 0x25c44a38a750506 0x1fdc3588a15130e 0x20f4542881f10fa 0x1d542e681571076) (w 0x16641bb8bed18ee 0x32cc50a89b9148a 0x33e44dc8a29054a 0x55403f811082a3)) (q (w 0x1edc400830f00ff 0x2fb43aa82510b9a 0x213448e835306a2 0x247c41a883f14d2) (w 0xa941bb8151025e 0x251c5148599059a 0x26e418d89b9130e 0x5462e48a08825f))))) (q (q (q (q (w 0xc6c4dc896b19a1 0x4be152812f1372 0x24006800b111d 0x6141fc415792ee) (w 0x1ac43aa41bb86e2 0xa0e055814a84a3 0x2742152c6b11201 0x894345412f825e)) (q (w 0x120601e848288cf 0x19de166837516bd 0x4e2447cccf14a1 0x16d450d413986ea) (w 0x4e6166813886eb 0x8245cc84f10c1 0x1a224bbc1410116 0x71c1004a098952))) (q (q (w 0x183426b860896bf 0x61c3e9880a9967 0x202e0b785b08fa7 0x326a668c1070b41) (w 0x148c6524cf986d6 0x1824302814f030e 0x32962dd8cd0830f 0x2e5a668c5230c09)) (q (w 0x16aa681c5cb0142 0x252c2d8480b9016 0x19dc0e18a749a0f 0x20ac45f41c38652) (w 0x34462a285728cef 0x31dc3aa85cd1a01 0x2c7a680c37717da 0x2cb443b4b1f86ee)))) (q (q (q (w 0x27be03689ee9a27 0x34565f68bdb0c09 0xa9e15386ad0e11 0xbb268bc54f0ae5) (w 0xca45a54b039606 0x346e18d89269a33 0x28ca0d6c1ad0ce9 0x2442b646758c56)) (q (w 0x347e2318d169a3b 0x348629184db0e0d 0x292691cd1308fd 0x1f2c3e84d25830a) (w 0x20dc430890a9a4f 0x2904155836b121a 0x26e43c789f70f16 0x34a60978a47148a))) (q (q (w 0x1fc31f81ad06a9 0x1594048843f01ba 0x285435885b90ad2 0x281a03fca290b92) (w 0x1fc2c185df1a12 0x6ec1e083c314a2 0x1ac453a8971030a 0x28544a385cd130e)) (q (w 0x28ca03fca290b92 0x10fc55d81ad8e76 0x172450a85870aca 0x1fc4d04d2b9452) (w 0x34043fd88231a56 0x27dc5f68c770eaa 0x1fdc463891d10c2 0x20dc3cc8a85109a))))))) (q (q (q (q (q (q (w 0x20ec41a883d107e 0x249c0e3891f1482 0x261c4a38a29059a 0xc6c4dc8a4506ee) (w 0x1fe09789b91a52 0x4be2d689770ad9 0x249e21c84e308b1 0x31de195818507f9)) (q (w 0x33a2680cbdb0ea5 0x2cc44638b9701ae 0x1ab43aa40d7913a 0x1f32695c3791a53) (w 0x34b64618c0b06e6 0x34be2e7837b0ead 0x1f342e686ab0ea5 0x15ca698cd2b1a5e))) (q (q (w 0x2742699c6470e62 0x27c2af407f80fe 0x34de19289f29a6b 0x34e622686a719a5) (w 0x34ee293804b112d 0x21a269ec52f0c4d 0x1f1c0144d3f8c66 0xac2bb4d418fb2)) (q (w 0x112c5b44d43805e 0x1b4035870a9a8b 0x352654287e69a8f 0x157a6a5c62d1005) (w 0x71c5fe4d4d9596 0x353e13983b097fb 0x188a5a5c3271695 0x1f044024d518332)))) (q (q (q (w 0x3556407891c9aa7 0x355e488882b0b3d 0x8ba6acc7f9115d 0x10926adc1a9049e) (w 0xafc3954d5d8332 0x35862a385a09abf 0x18a26b1c2bf084d 0x340194d658a72)) (q (w 0x18cc5394d678016 0x24c16882ec94e7 0x153c23185768127 0xc3c142831088c7) (w 0xbb4565855c9ad3 0x35ae1bb85bf1597 0x35b631882cf10d1 0x29aa128c38704a1))) (q (q (w 0xb3c4014a6b8382 0x2445e4d6f8c62 0x18ea4bec97d0016 0x13442274d719a92) (w 0x35d60b480709ae7 0x18f46bbc73305d5 0x34ea6bcc8cf1072 0x1d4c1c2838309ae)) (q (w 0xf1c3ec4d3b8eaa 0xffa6bdc30f1ad2 0x2ff26bec3850302 0x23ca6bfc62d1a92) (w 0x360e5d18d81919a 0xe0419281c71af1 0xd9414a8c789b0b 0x6ac1164d8786c2))))) (q (q (q (q (w 0x58c31041ab8502 0x29640618c088503 0xcfc4fb89a1077e 0xddc61189b90676) (w 0xb4c39d8a33062e 0x36261b88cac9813 0xcd46c5c9f71372 0x28cc60489d10662)) (q (w 0x56c1e64c098e76 0x29a43248311061a 0x79c4658381155a 0xb2c3158bcb1846) (w 0x27c2b48a14879b 0x20fc1768d8d8122 0x15ac50a4d8f91aa 0xbb26c8c091013e))) (q (q (w 0x18ec21f8d910f7a 0x27dc4d083811b1e 0xf344dc833b067e 0xc5c4c389711812) (w 0x1cec519862b0e96 0x128c50347bd8596 0x118423580391813 0x2cb43fb857701be)) (q (w 0x363e2a28835107a 0x27dc19d81c71371 0xc5c17782ed0702 0x9941dd4d938596) (w 0x279a132c36106ce 0x28526cac9f7077e 0x291c6c98d8f0aca 0x1cec5198749062e)))) (q (q (q (w 0x1d2c4d08d910186 0x29fe53f88429b27 0xda43b14d97861e 0x26846c8883705da) (w 0x3741f582ec9b33 0xc3c2b28a151b1e 0x36446cc87f31086 0x27dc16589a10186)) (q (w 0x1d2c18b833b067e 0x1cec51987490e8a 0x36463a287629b1f 0x1a4c6c883691845) (w 0xb2c39d8a33062e 0x1d143af8d8f1372 0x11842358c089b1f 0x364606189a09813))) (q (q (w 0x290415086cb0e4d 0x1a4c35281ff0c92 0x207c547862b1846 0x71c1c082eb1076) (w 0xcf44dc89f703ce 0x363c5238d93067e 0x28cc3a48745062e 0x35026c7c2cb0e76)) (q (w 0x11bc14480cb0186 0x1924188820108d6 0x2ab453488211266 0x71c55d88cb11aa) (w 0x261c4b889b903ce 0x806519862b0596 0x20c40c082af07fd 0xe043e487cb14ea)))))) (q (q (q (q (q (w 0x37e18b80de8303 0xb2c18b8ac305d5 0xe04519862b087e 0x210a144ca4713ee) (w 0x13ec6bd8ac390d2 0x153c236857b0fca 0x1abc3e887cd0f62 0x25ba6a0c8070c56)) (q (w 0x15344014d938bbe 0x245c467863a9b33 0x367629d86289b37 0xbb441e87f701bd) (w 0x268406182cb0702 0x80419d89f7067e 0xc5c39d8d8f087e 0x367e21b847881bf))) (q (q (w 0x37a3dec6a50f79 0x8040fe847d007e 0xc5c39d8d8f087e 0x2a942a88d4081bf) (w 0x37c503846b16ca 0x25c44a386af0302 0x7240e081fd130e 0x218441e87f7165a)) (q (w 0x20d45348d69106e 0x28cc1448d8d05da 0x30c16583810e96 0xcec4fb833f1342) (w 0x1cec6c7843f0402 0x37e52387bd062e 0x18ea0c0c53b0949 0xbb441d8a8501be)))) (q (q (q (w 0x27dc4d083811b1a 0x18ac100833b067e 0x1cec519874b062e 0x291c6c7843f0596) (w 0x27c450855e81bf 0x4742d842898a8a 0x32fe2a38cbe8f7b 0x1cec18b833b0401)) (q (w 0x14a6a0cd8f087e 0x1d7c1cf83a109d6 0x2ed46d0c7631b1b 0xefc561830e9b47) (w 0x36946d089e69b4b 0x25246d18a1f0a9a 0x3724c4c62b1312 0x29a43fc830f07d6))) (q (q (w 0xa242af88991146 0x262450a8545013e 0x27dc061843f0596 0x28cc3a283171a82) (w 0x37e06f8d8f0e76 0x268419f843f0401 0x1cec18b8d8f01be 0xeb41d7805281bf)) (q (w 0x11b42378a528403 0x3841f68312875b 0x207c3fc884b0406 0xec5b288ab115e) (w 0x80e0f380c308d6 0x192a1f6cb150905 0x2c562bb89899802 0x3506027804d0d8d))))) (q (q (q (q (w 0xcdc6c7c0b305f5 0x2e560e48b949b43 0x369e35883830eb5 0x16c26d4c169033d) (w 0x1f144884dab8a1a 0x11342228a6c9b5b 0x2f026d8c0a11b5f 0x226c3044d019a02)) (q (w 0x15146608b529b67 0x3e40b2819e9983 0x2e645d04db581fa 0x2d925ccc545013e) (w 0x242a6dbc805100e 0x2494176490b8556 0x18943a68620924b 0x18bc3188a6c9b73))) (q (q (w 0x36f615581fe9b77 0x2aac17787311a99 0x1ea26a6c1c70896 0x156a6dfc62f0c62) (w 0x1d4c56288690c6e 0x904345463795be 0xa1c12d87da9b83 0x4ec09b8b969b87)) (q (w 0x4d40988b969b8b 0x2e7a098cdc507f2 0x339a09ac4d509ae 0x18cc5df44d78786) (w 0xe441af4bbf8d9a 0x250639c894099cf 0x371e1e9839706bd 0x16b26b5c09f1ad5)))) (q (q (q (w 0x17d42d54dc98246 0x1edc42c838a9b97 0x373606585748717 0xc426b5c5471ad5) (w 0x10bc2584dcf9096 0xbfa27ec4fd1ba3 0x247a200c2fd0802 0x1d4a6e9c843106e)) (q (w 0x18ac60e4dd58ba2 0x21663db88589baf 0x1d3a694c3871a51 0x2e7a6ecc7990cc2) (w 0x21041884ddb8b92 0x25064a089489bbb 0x228604f88a116b5 0x2e824a4c5df1a11))) (q (q (w 0x11143d84d098bb2 0x5960b280d29bbf 0x2d7618c83bf16b9 0xc3a66ec37f19b9) (w 0xb2c18c83c70196 0x378e64e88429bc3 0x379612083d906cd 0xf26f3c29d07c5)) (q (w 0x17245a64de99a4e 0x37b62e48bec9bd7 0xd7a6f7c24f14d9 0x14943854df187b2) (w 0x15726fac2ab1be7 0x1d5a6fbc5470b7e 0xe7417f4df98b7e 0x37f60618ce89bf7))))))))) (q (q (q (q (q (q (q (q (w 0x1c16307870507fd 0xa16142827b07ed 0x21826ffc6cd0e11 0x14543444e0195be) (w 0x1a22702c5ab1c07 0x1de2703c4c50db6 0x17642ba45138a26 0x61406e4e098a9a)) (q (w 0x1104317863e9c17 0x35343998aaa9c1b 0xb346114d4d838e 0x17946744e0f86d6) (w 0x17642b94e118182 0x38562358e138a9a 0x385e1be81c905e5 0x2b462258ad11a99))) (q (q (w 0x2b426a6c6630e9d 0x30c06e4ad1813e 0x70416782ee9c33 0x1ec412e87d09c37) (w 0x1ccc1688dc50c7a 0x386c22282ef05e6 0x37162a2855f038e 0x714536c1bd14d9)) (q (w 0x387e3ca8ca89c3b 0x3042ba815301b9 0x79467986489c43 0x7fc12b8a7483cb) (w 0x29b212bccc714a2 0x15d2480caa91202 0x95a27fc57709fe 0x18ac70e890103ca)))) (q (q (q (w 0x11342228a6a84af 0x29b63bf875e94d7 0x1d8a663c9411c3d 0x29841d788b30ef6) (w 0x222a024c9410092 0x22da679c2ab18ee 0x51421340498092 0x388e13182449c3f)) (q (w 0x3896585878f116d 0x1322713c143024d 0x161407a4e2989c6 0x38b62c280209c57) (w 0xf32717c4eb08b1 0x1f2401f43cd8636 0x386c70b80e3186a 0x29ea61ac09f030a))) (q (q (w 0x25045304a7b9282 0x29e64a08a7894c3 0x2a62029c94100a5 0x25045a04a999282) (w 0xea64a083a89683 0x31f257ac94115e9 0x250461d4c7d9282 0xde4a080369877)) (q (w 0x17201ac9410069 0x2504019405d9282 0x1664a080588067 0x24b24afc94112bd) (w 0x250402d492d9282 0x28d64a08a3480b7 0x32a24b1c94112c5 0x25046534ca99282))))) (q (q (q (q (w 0x336e4a08cda994f 0x359a1f0c94107c1 0x25041004d679282 0x36364a08d8c8403) (w 0x345a4a0c9411b45 0xaa43ed442d885a 0x368e0a480209a2f 0x385e0c185cb0c11)) (q (w 0x222a6ebc2cb1bad 0x25d4005800d0012 0x12cc43688009117 0x385c44d8b9690db) (w 0x36ac2d649758142 0x2b405a81289b57 0x7400d86409c37 0x14ec3ce86289c63))) (q (q (w 0x147409987da9c67 0x4ce1b986050c12 0x187a1b9c6af1705 0x18fa71ac53b0afa) (w 0x38de46788391aee 0xebe53083af0ec5 0x1d8c3af83a115e9 0x38ee09f81289c73)) (q (w 0x1282665c5531995 0x11271ec591008a 0x34ca71fc335066e 0x1a2a699caad165a) (w 0x30ea720c2410dde 0x29de341827114ee 0x14a721c27300a5 0xbe4722c3990736)))) (q (q (q (w 0xbe40a48e429c8f 0x90c3474e4385fa 0x15c639a85709c93 0xd7a725c6950cf1) (w 0xb043934e4d873a 0x11e421d86889c9f 0x12946cf84a69ca3 0x395605985689ca7)) (q (w 0x3f407d808901a5 0x21a44218a829caf 0x396e1698cfc9cb3 0x2d2272ec8cd114d) (w 0x360431d4b498b92 0x397e292844b0e0e 0x16c2730c1fb0439 0x17245fa4e63824a))) (q (q (w 0x399e70083f89ccb 0x39a6542891914b1 0x1d4a735c8db0c8d 0x1a5c5274e6d8b7e) (w 0x2d1e3528b46949f 0x165a737c8930a51 0x1a7431e4e718152 0x39d609283649ce7)) (q (w 0x1c043b3836907ed 0x1dfc3b14e778d26 0x2c4604f8b109cf3 0x16aa1f9c3f31711) (w 0x131c2d54b898952 0x13d428187069cf7 0x140e1b8875489eb 0x2ca601d832b1651)))))) (q (q (q (q (q (w 0x39f652b8d85122d 0x167c3a984a91791 0x1ab415487089793 0x345e1518d168d5b) (w 0x111e2e884470ab5 0x39fe1c285d30ead 0xbb2143c28714a1 0x1d7a740c3810596)) (q (w 0x6c40ec4e838d66 0x1f32742c2230442 0x6e417c4e878d52 0x2dbc31e83691d13) (w 0x1822745c69d0c5a 0x8c0db4e8d8b6a 0x3a463e480289d1f 0x321a639cc730ab5))) (q (q (w 0x2b741884c878596 0x3a4e466863a95bb 0xcbc6c74e958c56 0x3a6643488a69d2f) (w 0x69e31881a70c79 0x112c74dc5c9168d 0x3a7e16583109d3b 0x129a750c7811615)) (q (w 0x9f41574ea38cce 0x364a13ec3f907fe 0x1a941e64ea588de 0x16140598c84879b) (w 0x23346394ea78666 0x16142b44c73958a 0x3aae121868a9d53 0xe3a361c6c30079)))) (q (q (q (w 0xe743b3438f90b2 0x3ab60d981d490b3 0x71c6698ac11831 0x15146064cd38636) (w 0x2d263158b48981b 0x2e82757cdcf11c1 0xddc3aa4eb18ae2 0x3ad619982fc9d67)) (q (w 0xdc44854eb78166 0x27c18e82ec9217 0x3aee1bb89249d73 0x35e48b80d71235) (w 0x2e7a447c6d3111d 0xc645ea4ebd958a 0xc4275fc38117ab 0x177c2b94ec185a6))) (q (q (w 0x336e0058cda9d87 0x23ba57ccbad15f1 0x2eb40058009001a 0x24006888891df) (w 0x388a762cbad0016 0xa4c59f4e238366 0x37e39c80de967f 0x256a6b9c42f1ae5)) (q (w 0xc94707495b8a2a 0x392e3168e4a9c1f 0x2e623e9c0690fa5 0xb346b54b99863a) (w 0x32f63668cbc9ad7 0x80a1d6c02f0759 0x6c5354203863e 0x387600d8e1c94d7))))) (q (q (q (q (w 0x1bd20c3ccb1030d 0x14a379c6f300c6 0x2e5237acbad0282 0x19cc49e4b958d42) (w 0x2e661658b98927b 0x336a763c1510ea5 0x3b2614d8cdb975a 0x88a765c0430441)) (q (w 0x139c22e4ecd8086 0x11e4767c4a3094a 0x3400488c89da3 0x2a0a769cbad0016) (w 0x348c5a94a7f94fe 0x1514235844b0a4a 0x11b44258bfa9dab 0x151460e873708de))) (q (q (w 0x51402180f89daf 0x382a76cc19f0342 0x2d62705c09f064e 0x2f5a76dc1851b66) (w 0xed42d54edd99fa 0x141427082c49dbf 0x282c2df8a169dc3 0x18ac31d415182a2)) (q (w 0x2eb40048d66942f 0xc841df81ba9acf 0x26f44c689bb1dc7 0x3b9e0e389a49dcb) (w 0x1514774cdad0ea5 0x3bb62e486a51dd7 0x26ea5bec31916f9 0x15145a24eef85a6)))) (q (q (q (w 0x3bce2358b269de3 0x162430f4ef58896 0x29dc02d4ef78a76 0x12fc08e812500a6) (w 0x8b277ccbad098e 0xd7a77dc7cd1046 0x180409e4efd84de 0x43404b8ca506f6)) (q (w 0x15243d682c70962 0x27bc528882510d6 0x6a4127851f04f2 0x18f43838709088a) (w 0x1a743168b470d3e 0x23dc48b88cf1236 0x2a7c54e89111056 0x17245a8891911d2))) (q (q (w 0x15262548a9c827b 0x19ea0f8c1f1043d 0x31f43954eff844a 0x3c065d68617032e) (w 0x3212781c2610585 0x14643924f05867e 0x10c2c94f078d26 0x3c263da88148b27)) (q (w 0x3c2e1c182a907ed 0x3282786c1311c39 0x5b42d64f0f8456 0x3c4e3328eca9e23) (w 0x3c4278ac11d06c9 0x5140384f1182ea 0x188c38d86209e2f 0x25c08287d68e37))))))) (q (q (q (q (q (q (w 0x16b204bca750f5a 0x2eb425f8053022e 0x4c2618246820b 0x150c60085788faf) (w 0x1e646a64c0188d6 0x1e3c6544d4d8676 0xebc3af4f19975a 0x3403243af975a)) (q (w 0x1965d6800b0012 0x1a3c34482970489 0x3c762f98a469e37 0x15a42b6857d08b1) (w 0x348e69185769e3f 0xfa409b87d90719 0xbbc280815b04aa 0xc440f281ff05d6))) (q (q (w 0x20fc61f864b061a 0x23545568a691042 0x18ac0e3863f1196 0x120a0adc31b03ce) (w 0x31fa1c6c4690a3a 0x34687446982ea 0x29843454501975a 0x17245a84c7f975a)) (q (w 0x2bc19782fa9a1f 0x39165d68e449e43 0x29a45ba87330621 0x17d46144f23955a) (w 0x3432614cbad0be6 0xbfa686cbad001a 0xc9c0494f2584e2 0x3ca613781d89e4f)))) (q (q (q (w 0x363a739c62d1ce5 0x2eb453d4f2b828e 0x29865d68a6094f7 0x14a53ccbad14f1) (w 0x2eb40204053975a 0x1165d680448083 0x2d0254ccbad1531 0x2eb41d44b41975a)) (q (w 0x2bd65d68af48753 0x31f260fcbad183d 0x2eb461d4c7d975a 0x365d6800c9877) (w 0x2a004cbad0011 0x2eb44af400b975a 0x28d65d68a3492bf 0x32a24b1cbad12c5))) (q (q (w 0x2eb46534ca9975a 0x2ed65d68bb4994f 0x8021f0cbad07c1 0x2eb46c64201975a) (w 0x25065d689409b1b 0x38e2663cbad198d 0x2eb471e4e39975a 0x391e5d68e469c7b)) (q (w 0x38fa721cbad1c85 0x2eb453b4e3f975a 0xdd61ba8a2494ef 0xd7a5d6c0a91d51) (w 0x11ac60e4f2d846e 0x2dbc34e8bf09e5f 0x1e4471c4f318c5a 0xbe45e782fe9e67))))) (q (q (q (q (w 0x3cde3be8e389e6b 0x14a79cc4ab0fb5 0x3cf61d08f3b873e 0x3cfe1ca839300a5) (w 0x2a7a0c71d0c45 0x11424f4f43847e 0x24343158ae29e8b 0x3d1e35e820095c7)) (q (w 0xbe27a4c7630ebe 0xaac63b4f4b839e 0x3d365b089ee98ef 0x16d42258cc31735) (w 0x18a46ba861e9987 0x3d3e1cf8c7a9aeb 0x16ac08e84bf00a5 0xe8c0294f518b5a))) (q (q (w 0x1c5c13a4f53874a 0x16fc2d24f558e3e 0x3d5e133835e8b4b 0x3d6636e82b70e51) (w 0xc02082c5ed0209 0x16042b44f5b83aa 0x3d7e13480729ebb 0x76a7b0cadf10b5)) (q (w 0x76e110821f04d2 0xfa677ccef06a5 0x1c27b1c7d90f8e 0xaac61e4f65828e) (w 0x1b7c3c387789ecf 0x3dae40987d09ed3 0x1cb4392826d0585 0x5d414e800a9edb)))) (q (q (q (w 0x344594f6f8a2a 0x145414e8f718012 0x259c2134f7382ea 0x3dbe7b78f729eeb) (w 0x1a227b9c38107f1 0xad410c4f77898e 0x3dee1bb8c6e9ef3 0x3acc6aacd5506a5)) (q (w 0x1a546c14f7d86ee 0x1df47a44f7f97fa 0x3e0e1da84a09f03 0xf265ac1071969) (w 0x6146f44f858f92 0x74c1804de98306 0x3e2616d87c49f0f 0x7c259bc53b166d))) (q (q (w 0x138421e41f1839e 0x16c27c5c4510942 0x3ac27c6cdab1842 0x882758c8a71086) (w 0x3b727c7c2c10cb2 0x1e746b24edd8c66 0x3dc60058f709acb 0x29427c8c8e511b1)) (q (w 0x20121e4c3c90796 0x11ac2a2847f10fe 0x1a543168d709f27 0x5ac04680d29f2b) (w 0x3e5e14c83e2811b 0x31f478ace451e29 0x257a7ccc68b0d6a 0xc327cdc053097e)))))) (q (q (q (q (q (w 0x5241b24f9d94aa 0x321c4cf4f9f823a 0x8340db4fa19086 0x47402981cd04ea) (w 0x3b7c6d5845706b6 0x17cc39e866b0cd2 0x3e8c1ab8daa9f47 0x3e9679e87669f47)) (q (w 0x3e8a527c5c9149d 0x2a144a24fa38e72 0x17245124fa7913e 0xbfc19980b89f53) (w 0x3e8c5224fab85f2 0x392437985169f5b 0x28445278a249f5f 0x376c50a4a4f946e))) (q (q (w 0x293c51e4fb19452 0x3ece0fc81b6949f 0x3e9c7d84fb580c6 0x3ed401188591e3a) (w 0x17a472485b106b6 0x122432d86671f5e 0xed4012805109ce 0x3e8c009843f08ba)) (q (w 0xd6c7d94f1d9f5a 0x32f45194fa78b62 0x32f65038a411476 0x3ebe516846b1401) (w 0x103c29e8e570041 0x18413a819b0812 0xf344e84fb780c6 0x261c4b889b91466)))) (q (q (q (w 0x3eee5208a471f73 0x26dc4e782cb02b5 0x56e4b689851462 0x56c4e7cfb91481) (w 0x15a47dbcfb703a2 0x14c24a84990cce 0x10fc2d584b708b2 0x3e8c1a58013001e)) (q (w 0xd5c3b3811d06b6 0x3eb478e873b1b56 0x25146c08c309f7b 0x28a45038a3b1466) (w 0x360619a82f89863 0x3d2a618cc311481 0x30c45234f4b866a 0x15a47db80529863))) (q (q (w 0x125424c866708ae 0x14342f48e491862 0xd2c007843f1f7a 0x1d9c08e835b1f46) (w 0x3c7439d8dab06ae 0x1e843954f1d9f5a 0x24f451b47a18586 0x17cc39f4fa3919e)) (q (w 0xed401286570b56 0x927d6cf1d0026 0x3c740098fad0cc2 0x25dc0e88e469f5b) (w 0x67c2b48bcf1cae 0x187a7dbc05307a6 0x19947db8fbd8f0a 0x141422c84950932))))) (q (q (q (q (w 0x4c2f98a5d096e 0x29146d5811d00c2 0x1caa7dbcf1d1f5a 0x15e2204c40d0812) (w 0x28cc23589451cba 0x26c27dfca07148e 0x18fc49e89c9038e 0x3efa4e4cc271363)) (q (w 0x18c7d34fc19b22 0x232a7d3c6550cc6 0x79c06183231e46 0x28cc4d0846b127a) (w 0x281c4dc8a3b148e 0x8c6d0cda11e47 0x138c7248a5d1f4e 0x198c32a845900a2))) (q (q (w 0x4c21f8fb70cc2 0x36ac1ab87671e3a 0x49c2d840239f5a 0x4c22e804f1e3b) (w 0x8c03083b5001e 0x3eb62a289d69f4f 0x283a7dbc3a90ecd 0x18cc3244fc38a8a)) (q (w 0x3ec0a280ba9f8b 0xddc6694fc781f2 0x2c661668b1899a7 0x281a7e4c4950ad1) (w 0x36aa5c3ca33170e 0x3c22c804f024e 0x3f2e03080230026 0x279a7e6c141024d)))) (q (q (q (w 0x3f342b44fcf80fe 0x1254030800f1b56 0x8e0118fa71f96 0x16ba6d5c00f1e39) (w 0x36ac78ec17502da 0x1b341b88c469b57 0x28ec4fb8a410556 0x26e45238a3313ce)) (q (w 0xed40278daa9f4f 0x1a2a6d5c01308ba 0x29ca7e5c29d052a 0x25140f388cb155a) (w 0x291c5198a3b1482 0x196c5224fd19372 0x2c1ec8a449fa7 0x28fa7ebc1751fab))) (q (q (w 0x3f6649a8a390d2a 0x19847e888591d1d 0xf647e98fd70cce 0x5d40058af9047a) (w 0x940288e490b56 0x4c21f845d076a 0x2a6d5cdab0046 0x6da747c3d907b6)) (q (w 0x3f5e14c8fd3847a 0x2bda7edc7750b55 0x3e3257bc5250076 0x3c22c804f024e) (w 0x3e327eec05f0026 0x3f7424a85691f9a 0x3f2c02f8dab001e 0x267c0618c009fbb)))))))) (q (q (q (q (q (q (q (w 0x28f45178a03146e 0x3c447ee800a9803 0x3c447ea4fdd8046 0x11627eacfdd0046) (w 0x3f7e330872b09ce 0x115c02981d104e9 0x1d047ef8f4b0cda 0x308a7f0c73b0026)) (q (w 0x2544165831b0702 0x27444dc8a3313ee 0x25127f2c15b1fc7 0x274452089f71cd2) (w 0x39a67f28663148e 0x10fc7ea873b1fc2 0xf3c1478295053a 0xd5c3b3811d0696))) (q (q (w 0x3c4400583d91f1a 0x3f2c7ee80231b56 0x8e0118f110016 0x36ae24484370049) (w 0xede0278051076d 0x117a7eac4e70e55 0x248a7eec49109ce 0x3f86012845f0022)) (q (w 0x28a24a2c945148d 0x291c51989511692 0x140a7f2ca15140e 0x24d43aa4fe7949a) (w 0x3fae20586289fd3 0x1dc47f6c6611489 0xa3c14e8fdd0e56 0x293a7f7c05f1fc2)))) (q (q (q (w 0x293e5088a430a8a 0x3faa7e6c08b1f99 0x199c7e8440d881a 0x29147f8c65b1fd7) (w 0x10fc7f787751fe7 0xed42d88fe10b56 0x1dc43af4fef80be 0xed42d58fef07be)) (q (w 0x101e203876687bf 0x1d7a7fac4050c51 0xf7e7f783df080e 0x2904514862d1d39) (w 0x285451d8a07148e 0x3a7603f89d6880f 0x34004892308b9 0xed452e89238b62))) (q (q (w 0xf7c1da8f1d07ca 0x3fbe49589f287bf 0x3fde39587411489 0x281c4658aad0a85) (w 0x28ec52089451466 0x3fdc522873b1ff3 0x3fdc7f68ff29fef 0x27ca7f6cfdd087e)) (q (w 0x1d9c7f64ff38632 0xf6414785b106ae 0x3fb61ef83b5053a 0x3b147fbc1e714e5) (w 0x196c33380150a02 0x232c5568d0d0cc2 0x94458869d1276 0x297400680091da6))))) (q (q (q (q (w 0x22c61da8f1d087e 0x291249dc0091a19 0x3cc7e04ffb9162 0x14f4204808d18b6) (w 0x1d0439582c3081e 0x16ac28a81d50bae 0x11c00680510b62 0x198c32a802508be)) (q (w 0x3c747ee843f0cc2 0x3fb47fd88b1076a 0x92204c02307be 0x3f9262dc43f1fe2) (w 0x342f4873b1fd6 0x3fec2048edf18b6 0x3c74011843f1162 0x1d9a204cfed076a))) (q (q (w 0xed420485b106ae 0x3f2422c43df87be 0x3f342d584e30872 0x10261ef8f8d02da) (w 0x22c624884e70591 0x102262dc33305f5 0x140c4f944098eea 0x30842d54fc19232)) (q (w 0x3f347c64feb80c6 0x1844309872a9fdb 0x3fb67f685688c27 0x3fb27fdc0630bf1) (w 0x249c2d54fed8afe 0x3ffe7798a329ffb 0x40065238a0712a2 0x290c51e8f7b1399)))) (q (q (q (w 0x25127bdc9e3146e 0x268452089b915ee 0x26ea57bca29140e 0x3fec1f24ee79dce) (w 0x3fb45224ffb9e22 0x10241f28feb1ff6 0x172204c3df1e22 0x75a7f5cc210872)) (q (w 0x39a20ebc6631b42 0x1cec0eb866d03a6 0x11540298275148a 0xf8c147805b08a6) (w 0xd2c788843f1fb6 0xd5c3b3811d06b6 0x8c7c681251fd6 0x30c20ebc3df0812))) (q (q (w 0x14c39d87411abe 0x1454283845308aa 0x368621f85f9125a 0x29146d085e91ee1) (w 0x16ac0eb83cf07a6 0xd5c08e87671fd6 0x3c442048f8d024a 0xf720ebc02307be)) (q (w 0xb345dc43df80c6 0x28ec34b8a408813 0x18cc3668bf69773 0x2904519846b0a8a) (w 0xd4a6d0ca3b140e 0x39a64f189cd059a 0x3df27edcd53173d 0x14347314fed859a)))))) (q (q (q (q (q (w 0x3fac2d54ffb8012 0xa7434450039512 0x248e1da8922a00b 0x4014491895b0b55) (w 0x3fd2491c3b51e3a 0x3f2c0eb495b8f36 0x249c7e68fc89feb 0x1dd4802c5ab0b5a)) (q (w 0x8c0eb89231e22 0x248e7fa8f1107ca 0x401e14e8a4b00b5 0x4026330865b0df1) (w 0x34012805d116e 0x401c34487770a2a 0xed478e8e630b56 0x3c7649181d70046))) (q (q (w 0x3d4411d87730d15 0x3432803c1d71246 0x1a2c02d805d2012 0x16ac11d8927200e) (w 0x8c73d8a891ea2 0x3436788892303ae 0x235472a87c319e5 0x1a941e6863b02ae)) (q (w 0x1984333801510ba 0x25f41de8ed3116e 0x1d7c31580270062 0x249c39e84951d8a) (w 0x17ac4778a4b0d12 0xf4c3b887770be6 0xd2c0eb8023087e 0x248c6868ff51ff6)))) (q (q (q (w 0x1a3a013cf1d1e22 0xc649385b106b6 0x8c01884531165 0x34347fa8ffb03ae) (w 0x9c78e8f111246 0x9e72282fe8047 0x2842018c2d31ae1 0x75e46987c1173e)) (q (w 0x309a1e6c06307c9 0x1e646af485d8e7a 0x25f67a982fa9247 0x292e1bb83711379) (w 0x16a679c2d3177d 0x1841e64d0d836e 0x18cc1668d52879b 0x28bc4e68545173e))) (q (q (w 0x3b4e50889e3146e 0x27444fb8edb1341 0x273276dca29142a 0x1be278ec9e317da) (w 0x8ec345868f098a 0x1b643454ff59f96 0x402e39e866aa00f 0x32262f986ed1911)) (q (w 0x2fbe5208bef148d 0x75c51b8b691479 0x4036330845896d3 0xbea807c5e90a2d) (w 0x3b944e250118662 0x277c5258b6e938b 0x271416589e31496 0x3e8c4288863122e))))) (q (q (q (q (w 0x1caa4e2c0f31486 0x1b9415b89df8ed6 0x372c2d581270012 0x13c27385b114ba) (w 0x1cf449384590cde 0x2a147e089e29dcb 0x404e51b869d127a 0x16ac80280611841)) (q (w 0x290c21f9012a02b 0x17ac7de50178e7a 0x406600481269f7b 0x1caa80dd0151dbd) (w 0x30a4372901d8572 0x124480b87872036 0x405e52288671dca 0x291c4a28a4d16a1))) (q (q (w 0x59407c49459476 0x15ca0b2c0fd122a 0x5bc7e6501f88da 0x408e7c685692043) (w 0xbfa777c2cb1ddd 0x33ac02c50259f9a 0x401437a808b204f 0xa2c78150298b5a)) (q (w 0x15a4814876b0e56 0x1a2434584bf076a 0x124424a90170db2 0x912781cee50cca) (w 0x17d415c868b0016 0x1e1c3bc8d5f0e56 0x297c77284911e06 0x3b9680b86d90046)))) (q (q (q (w 0x3c6a781c3bf13e5 0x405e2d8894b001e 0xed402780510b56 0x40842d8502b88ba) (w 0x3b9452250218b56 0x48481380529dcb 0x2c45b5027822e 0x40be0b9808ea05b)) (q (w 0xd52818cf430d15 0x17d47e6435586ee 0x40ce80a8f8d0ad2 0x2a805cee52015) (w 0x308281ac5ed0bd2 0x408c80a50378a1e 0x402e8058a44a02b 0xed42d585eb149d))) (q (q (w 0x12546385039887e 0x2732819d0392066 0x74c17c503b9fe6 0x3b948198a44a07b) (w 0x40fe5268eb2a067 0x1a3c4058f431e35 0x322c22e83b500a2 0x410e6758052a083)) (q (w 0x4062822c73d1489 0x16c402786eb02de 0x249c22c8ffd0d12 0x3f020b7c65f1916) (w 0x28f461f86a5151e 0x10a44f18a43145e 0x6dc0ee8211041a 0x1a1c02c81cd0ed2))))))) (q (q (q (q (q (q (w 0x1bd404581630d96 0x8c2b490052052 0x19a424a8edf08ae 0x16ac805816f1dca) (w 0x162106d0330b5a 0x8d434546878242 0x17c37c4edf8dde 0x13142b490052052)) (q (w 0xce40cf50478b56 0x6da824ce2b01f2 0x834522504b839a 0x13c0289016841b) (w 0x16a80bc45d076a 0x3acc4e6504da062 0x22dc54280ad1232 0x1a94818863b0ad2))) (q (q (w 0x28bc51e86ef0c56 0x17d44f18c291486 0x1244644843f202e 0x19a424a8489041a) (w 0x40cc805816f1dca 0x83633a8bee82df 0x40120b7c16f1489 0x12441da862102c6)) (q (w 0x3ff42d585ad092a 0xa5c3474bef8bd6 0x2fbc5224c898d12 0x402e2e48a2097df) (w 0x267a80bc76b0ebd 0x405c39f50339732 0x405e0b7901b208a 0x4104802873d0bf1)))) (q (q (q (w 0xca645d0171916 0x1dac3d240898112 0x115c3af90051f6e 0x3b9464586692056) (w 0x2fbe5f7901702de 0x12fc2fa87692051 0x15a43af80611842 0x202c1da8927092a)) (q (w 0x16b2645c16f17de 0x322c3d285ed0502 0xea424a84910ebe 0x308425f89270ece) (w 0x3b945f780611016 0xb4c434416f82de 0x2fbe7b581ca8503 0x308481b85f30ef1))) (q (q (w 0x109c19c8c4a9917 0x36244f94ee58846 0x278c4da8a2f147a 0x387e0a48e1e9b13) (w 0x3dae5068b5313f1 0x32027dbc2d31839 0x1b643bc4c818286 0x46c76f8052a02f)) (q (w 0x1b64813501b8012 0x372c2d684e31842 0x14a6e5c5f500c2 0x17cc6105029822e) (w 0x1be2815c5ad0b62 0x34363458ec91a1a 0x410626285e90b55 0x380a827c26b0771))))) (q (q (q (q (w 0x3d0c6864e03898a 0x38162628e049a1b 0x109a828c0b10ad1 0x151450a50538c2e) (w 0x415e0b585aea0ab 0x41664f986970a05 0x291c4fb8bb90a05 0x5cc82b505b93ce)) (q (w 0x276c2e489d6a0af 0x2a3c5c349e593ca 0x3d4c19682f8a0bb 0xbf420882fea0bf) (w 0x418634b87088823 0x10a2831c5811ca9 0x41743f347218e42 0x415416981e70c66))) (q (q (w 0x279c51d8a331372 0x289c5648a04a0bb 0x274a832ca31147e 0x1d5c52589bb169a) (w 0x30b60f38c2ca0cf 0xbfc17c83370171 0x402e8058a30a0d3 0x41ae51f85c91445)) (q (w 0x383a805d00b1419 0x24344e3506d8d4a 0x334a837c9af13da 0x1ce40b74cd38d4a) (w 0x28cc6c58a40a0e3 0x38145f04d8b93ce 0x1847e64be19912 0x40847c68c2120e7)))) (q (q (q (w 0x41de3a482fca0eb 0x27da6d0cda11429 0x28cc52089b9195a 0x41546b8507993ce) (w 0x290431586a505a6 0x41ee4f38a471466 0x41ea74dc62b1d35 0x196c3309071087e)) (q (w 0x35d283dc16f004a 0x3954248907d8e82 0x41ec2bf8569016a 0x9a417c507f82de) (w 0xcc47a9879b0846 0x8c05a805320fe 0x115c0b7857f0ad2 0x41b44fb507fa0f6))) (q (q (w 0x2742836c9b913a2 0x291c52089b919a6 0x10fc333907f13ce 0x4082669c16f20e2) (w 0x15a4669907f924e 0x334e0b7907b0afe 0x15a4669866120fd 0x334e0b7907b0afe)) (q (w 0x291a83fc8cf1271 0x24c46754d8b9b16 0x334c8389047125a 0x15a405a8053015a) (w 0x41d483d8457092a 0x33ae24a907b0ad2 0x1d2483b826f05f5 0x334c6758fcea08f)))))) (q (q (q (q (q (w 0x334e0b7866720e2 0x1d1c675d0210ad1 0x41ec6699071924e 0x18c4974cd382de) (w 0x334c3309070925f 0x5bc39d816f20f6 0x41c63a0875e99a7 0x28ba0b7c16f19a6)) (q (w 0x31bc48b88db14e6 0x1a2464486f899a7 0x420636c8f9aa0f7 0x3d9a7e9cfd30015) (w 0x27dc51d8bb90d9a 0x291c5198a411372 0x420e2f585aa9ecf 0x42167e981ef1ee1))) (q (q (w 0x421e09185ed0b5d 0x73c379900f2109 0x19ac84188b31c92 0x421c6d58fdd1cc6) (w 0x2912841c16f076a 0x420e8418fdd1f7a 0x10fc45b8e49149d 0x5bc42c83b51cc6)) (q (w 0xa344ef5085a106 0x422600586e51fa6 0x75c5088fa91485 0x6e48444fa98c7e) (w 0x29746e585ab1f52 0x22dc7248c271fba 0x21647319083210a 0x3ea60b783b5087e)))) (q (q (q (w 0x3f4c4b2828d0e55 0x2e3449e50838016 0x3ea67d48a44971b 0x42161da864d0d11) (w 0x216484290391489 0x947d4865702de 0xda41c88f669f53 0x403c7b8823d06be)) (q (w 0x421c4598e490de6 0x3d9e73188590e72 0x544648e9b1179 0x41a200ac8f91112) (w 0x2e8a444c35f0366 0x28fc51c89f50d9a 0x23cc7f489b71462 0x18ec54288cd1232))) (q (q (w 0xda41c88c271fb2 0x3d9c00a8e491112 0x3ea433086670cb6 0x947ee8dab009e) (w 0x398c42c843f08ba 0x560b78023076a 0x117617f80ef05f1 0x5600a84950049)) (q (w 0x14c1af8237116d 0x22f622b88899c8a 0xadc1af82f50431 0x73c005823d03de) (w 0x23262f58a448433 0x291245ec8bd0cd1 0x202c45e821914ba 0x138c22b80410cde))))) (q (q (q (q (w 0x15a405a80ad1112 0x5bc00a80231caa 0x542b480ad116e 0x23247fe4219a08a) (w 0x165a444c219092a 0x22da45ec66f1d6a 0x22f633788bd039e 0x19c24dbc3911d2d)) (q (w 0x73c75a46718f42 0x17e403189b70ce2 0x216439e85970c9a 0x222445e88b71016) (w 0x3ff4731805109ce 0x12542b1892708b2 0x8660b780150432 0x39140298f2d1165))) (q (q (w 0xe4483e464d88ae 0x22cc005823d06be 0x3ff440584e70bd2 0x5bc326892708b2) (w 0x2d4011873920c6 0x8642bf8569015a 0x1ce43264671802a 0xb0a326c0ad016a)) (q (w 0x1d043a48fdf189a 0x17e403185150cc6 0x259c22c80511016 0x1ce47248c31016a) (w 0x15a43268ffd124e 0x21643388e550046 0x86421f816f002a 0x19347fe8739125a)))) (q (q (q (w 0x19c40b782190046 0x1cec00a8569015a 0x5610c87470432 0x31ba10cc24306cd) (w 0x41ac50742c38702 0x19c6104829e8c9b 0x1e8634b8bf118dd 0x29044dc82cb177d)) (q (w 0x27dc10189a09113 0x22f651989b9140e 0x2a4fac237036d 0x2b720facfd303ea) (w 0x28e618d803b0186 0x1d9a56ece63116d 0x334c5214bf1873e 0x14a626ca37147a))) (q (q (w 0x16b42718cd3823a 0x8dc7da4dab8b56 0x3a6e2d58dab1842 0x17ac3b588b12105) (w 0x5bc6e58e9b0be6 0x400c60d8adc9b97 0xe7c6264e9b82de 0x27d41af81dd06d2)) (q (w 0x31366d58237039a 0x3ad651b8b8d1485 0xd7c1b48f67887e 0x31342f9800b047a) (w 0x28427d4d02b0246 0x2344e680f52066 0x14c0cf84570176 0xda47d4839f1b8e)))))))))) (q (q (q (q (q (q (w 0x17ac005823d06be 0x126462685d70be6 0x8c3358669092a 0x3a6c0079045002a) (w 0x5bc815811d0246 0x8dc77e8dca8177 0x12660b780231b56 0x313637287872039)) (q (w 0xda40ad8b8d146d 0x10fc614823d06be 0x8c24c88670696 0x5bc74d9045002a) (w 0xadc14f44998176 0x2c372823d03de 0x1264332892714ba 0x8c81581230176))) (q (q (w 0x411439f8e9b02de 0x12664e48a308177 0x272651d8b8d148d 0x2a6e3c1ef053d) (w 0x9bc45b8a3512ca 0x1314011835f1512 0x8ec2d681230b56 0x259605d816f1ea2)) (q (w 0x17d40928de51ff5 0x16c41ac868e9b97 0x22dc8178ffa9d37 0x8ec12080530292) (w 0x3a6c2d4821906ce 0x3ea62d483609dfb 0x25940b7802315ba 0x2ec0b78023189e)))) (q (q (q (w 0x3a6c2718efc95bb 0x5bc011896515ba 0x398c45940bb8176 0x5bc6278fa912cb) (w 0x2b7605d87390046 0x3d4277ed009124d 0x5bc0118add18f6 0x15a40a4826495bb)) (q (w 0xed44938f3f092a 0x5bc00a84e30b52 0x2b740b78e9b0046 0x1a2a7d4c0bb20e2) (w 0x3bf6262805b1dfa 0x5bc77e81f51a19 0x1ce4271900d098a 0x3d44091835904de))) (q (q (w 0x3ea454485ab0b5a 0x2b7605d816f15ba 0xe1c06586d70fb5 0x27247df90010b9e) (w 0x251c4b88a3b128a 0x25164e88a29130e 0x2354165831b15a9 0x26bc4e38499038e)) (q (w 0x1d1c2b48091128a 0x2c27785e902b6 0x13344b2835f047a 0x198c32a900d004a) (w 0x175c1a5843f0cc2 0x2592012cc1b1016 0x1f047d844999836 0x115c52389b111a6))))) (q (q (q (q (w 0x1cec6188c270cce 0x8f4029800b0bd2 0x9424c835f046e 0x16c408e880b087e) (w 0x1b2c59340259836 0x1ce4012449988d6 0x400c7968daa804b 0x540118767004a)) (q (w 0x5656e80bb02de 0xda439d843f1391 0x1ce405d801515ba 0x5605d90710176) (w 0x202c7028c890019 0xa5c7ea8052804b 0x8cc1af40bb8466 0x2ee14580ba82df))) (q (q (w 0x1336119867104e9 0x2516512869d1691 0x277a4d8c54516a5 0x115433780530562) (w 0x277a56ac6e508a6 0x277e37280530566 0x28bc50189451421 0x277c2288a43146e)) (q (w 0xe045de494595aa 0x22c439e894493bf 0x17ac40585f3001a 0x16c408e8025148a) (w 0x31c24a2c0150872 0x251456ad03908a6 0x5421c8025148a 0x1d9c22a8f3a928b)))) (q (q (q (w 0x27040e389a895bb 0x1d943b784cc977b 0x1144029839f0562 0x1cf479b86690cd6) (w 0x8c52285f3001a 0x16c408e89451016 0x19ba1cfc0150872 0x2344e247658e7a)) (q (w 0x82410882130602 0x1d9432c82b7053e 0x82637280ff087e 0x82432b90131485) (w 0x4084011843f189a 0x134124813f1c4e 0xe7c00885b11296 0x202c0068013004a))) (q (q (w 0x17cc45880150872 0x291456a8a450bd6 0x82600a8439004a 0x1d9a109c5451421) (w 0x8242d8880b1c4e 0x5421c8011073e 0x9267a086208413 0x16aa1cfce272049)) (q (w 0x82600a84390412 0x27223b2cf3f06bd 0x10fc1af88b186d2 0x8c39c8c890caa) (w 0x10e42d8811d0176 0x17a400682090f2e 0x308a05dc0150bda 0x15fc67549458596)))))) (q (q (q (q (w 0x27267f085b0938b 0x10e42f68661138a 0x1d7c00a82090176 0x108a05dc2090f2e) (w 0x1e6479f82bf0e92 0x39547f149c580a6 0x10fc4e28a471e46 0x195433186610046)) (q (w 0x11541048739004a 0x5421c85b1023a 0x27142c38f22938b 0x19543318661087e) (w 0x82421c8739004a 0x1ce47f249c5802a 0x5421c8025138a 0x2ec10486550cc2))) (q (q (w 0x252a05dc20916da 0x13c68349c59902 0x2ec80a4ad588be 0x1d1c00a8439004a) (w 0x19840088ad50412 0x5421c80bb0412 0xd7c14584228177 0x308e39d866c95ab)) (q (w 0xac437988b10999 0x11540298c230cba 0x3f42158c43f08a6 0x1ce4266c43f0e76) (w 0x199c32e8da08de7 0x2ec2eb82b10de6 0x82439c85b1023a 0x17a400680250046)))) (q (q (w 0x8e00a84391016 0xac61c8833115a9 0x199c379c65d1861 0x94104843f099a) (w 0x8c00a84390176 0x32011c2090e72 0x2bda458c5e90bda 0x10fc80a85870de6)) (w 0x2bde45884530de7 0x2bdc2668667080d 0x15fc80a44079162 0x266c4530de6)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,15089733908562725355524),(4,113261375897747),(5,113261375938718),(6,113262785314974),(10,1062977619862528194),(15,106663500726409),(16,810733705035423890),(17,76171034548385752337129659),(18,1062978719374196931),(19,918837140468826260),(20,145140366901257),(24,486442641329258555),(25,106663500767378),(26,106663836401810),(27,109414427410578),(30,145138219417609),(31,145140367032329),(32,13423018121),(34,11275534473),(35,13423149193),(36,76473302905768810835624082),(37,15089778950057228369924),(41,13691617436),(43,14942214005766452543494),(44,106663500832914),(45,106664373272722),(46,113812473921682),(50,927843789497942074),(55,65289853509026811628535944),(56,864779649745649816),(57,1080961229026328744),(58,1067476271016558792),(63,1144037462735388731),(67,126033542186047456325828627),(68,106663500767381),(70,1269911),(73,11363464596172608577555),(75,324044966071572089839918787096436322206920767369691140),(81,10182836931263069331474),(82,10182981046451145187346),(91,1080978823360118984),(92,954848893111279762),(93,8892393621148135022789),(103,10201784466),(104,10604445847),(105,10604437650),(107,14056855885013754486809),(111,16711622709),(130,8670983144969795371167),(151,8191340774156578226328),(152,102770500966292360578662429),(153,32154429949899951024864450106951626647544935792644),(154,186922681638989),(156,11363613216609780801565),(158,20771479618803674140389415926234136580),(168,1008926177526521949),(171,927840490963058740),(173,76170812948735844625711162),(175,118478309418460561077829638),(176,129660762420795607546544150),(178,534854479060395820786889425032),(183,855787295844196525),(192,72846340934460285912662152),(195,479136349937748310582389128704904730435588),(196,10625756950164884652056),(205,1080969475564880040),(206,1008894837821505688),(207,1008911880453079196),(208,1008911880453079192),(209,1008911880453062808),(211,195720317820963),(213,1342104577746755623),(214,17047691366),(215,3947868974940936232982),(221,792319407653467451461401509913),(225,7971749568271073798052581579292676),(229,10773132750418941878306),(234,94569275629730),(235,1607921420640944196),(236,98967590576290),(237,594281343638898662748470952072),(242,886454532439454422123831173156),(248,70126220762172394527023240),(250,8523323606392395554974),(251,126455112851618),(252,126455515512999),(253,126455515504802),(256,139101912670389),(257,3800398614490148839449),(260,1117022465598120133),(262,13135225833341125967940),(265,16644735059),(268,1058450378587398298),(292,8892380105951139266720),(296,208915598319661),(299,2194800032385321308686015562851482927395126465505192361988),(303,15680214383551335211049),(306,76169411041232688092774554),(318,6491123774564741343056225133461536),(320,229254751731771),(321,7859159740101682217107),(322,11806208974138999431207),(323,118478825850720236066701318),(324,25692182694251661986512921),(338,1603350193733214249),(339,13577366650333440614441),(342,11215908654132681343016),(343,11216124826914795126824),(344,77380439803184168775884975),(353,14020088508102268690485),(354,1080987069898670284),(355,1342104578082299938),(356,1008921229322191048),(426,94905288791508336031121434),(441,1603350193397932105),(442,1117015867520688213),(453,1541621604640814286542195166150660),(454,12101528036446701166600),(455,2515206976177037316018260806860804),(463,6863004037123065208978),(468,139101912703165),(470,255037108223340089959562477572),(471,140754468823221),(473,1135012671898730676),(474,14228742341),(475,1135019818925662394),(484,14462598669197799194630),(486,139651869827258),(495,932350688801276062),(496,140754468716763),(502,1616836251590639624),(505,911158025053377604821595922465),(512,869299743591006356),(515,2832537686216335171482956790048149535205048494),(516,11584848046354197815322),(518,8302007725050973118649),(520,869294245764432020),(534,188022797148227),(538,127243058445614023782727747),(545,31057991495132781406228438453275766704082016845828),(547,12544348966810664149065),(551,11953868503918762827842),(556,112163609419970),(557,126457663258823),(558,977384485380456601),(559,116561924391109),(561,188021387845654),(563,130857723322411),(564,122608164495519),(571,126457260597442),(572,126457663250626),(573,1080987069898670280),(576,99141657449598618031161368),(588,1076419691482259524),(614,345768760524454976987665605767477459443898),(619,96717644530287048760139807),(623,129661279064764051601571908),(634,1657386792527847503),(638,12175351037690066329669),(639,188021991923734),(640,7600842277073078861864),(641,1711436585125814331),(644,9445818463007429746864),(649,9445881505703953752254),(659,12396644407632502292552),(660,12396716465226540220488),(661,12396716473473078771788),(670,1121502422638174372),(671,9187383865151929393302),(672,1153058407294771353),(673,1612350796187099209),(676,1630414673927848043),(677,1531274456545533971),(684,881506398395621404264207106084),(696,1396161518982594598),(713,74961665934849711573115017),(722,104576695492558151838416922),(746,1947341606001797778061369811271684),(777,72846562344933715607232688),(795,15385147558010427162674),(806,9298240000219713241181),(824,589329885639389040764133908645),(826,17047535715),(827,2892123),(835,986394981894971547),(847,195720251088973),(854,13577366650333440778285),(864,138554573168874),(865,193132550251319538200571092998),(890,112161730027669),(898,58492522465416862628466331748485496864),(909,8892398120349648748704),(912,633898146491870578942523408544),(923,237501088940082),(946,918840439607877802),(976,37783101322572609528234026),(980,14351864145614343290884),(981,3984938119419493122068),(982,14499438098204019703812),(983,1769969080590188548),(984,14647012050793696116740),(985,14794586003383372529668),(986,14942159955973048942596),(987,14794631044877875544068),(988,15089787958356128956422),(989,4612194985665668808784),(990,120410080764061),(991,3615976216347537866788),(992,3514709),(993,3547457),(994,227055728476210),(997,3252489),(998,14315015698961427202052),(999,1541621601013594069809542570573828),(1000,14610163604140780027908),(1001,193137990638882247014594314246),(1002,14942204997467551956996),(1003,7637866384454172639403),(1004,14351918195407746891782),(1005,1582216129875072045039775274549252),(1006,14610172612439680614406),(1007,125731753507048062728749078),(1008,126034132481866612198375459),(1009,72844901930781155104465056),(1010,129660910084843282132140099),(1011,233103042428978),(1013,3219733),(1014,3252501),(1018,3449113),(1019,3514649),(1020,3547417),(1021,3186971),(1022,10441208451781321949190),(1023,15347943297296510533668),(1025,231453774987314),(1026,235302065684530),(1027,3514711),(1029,14698496159),(1030,3514715),(1031,3547451),(1033,3252517),(1035,3350821),(1038,3449129),(1039,3481897),(1040,3547433),(1041,3186987),(1042,3219755),(1045,3383643),(1051,3416373),(1052,3449141),(1055,3547445),(1056,2547993),(1058,3449143),(1061,3547447),(1062,3383611),(1063,3416379),(1066,3416411),(1067,11843079942089057124372),(1068,139104060137653),(1069,1711436585126076507),(1070,17114677347),(1075,140204713058540),(1076,229254751731762),(1077,3219787),(1078,10441334570166161858626),(1080,3219781),(1081,3252549),(1085,3449161),(1086,3481929),(1087,3514697),(1089,3187019),(1090,3318091),(1092,76775644739347901361831989),(1093,927837191354384408),(1095,1260143206203671173919431755035763291900133380),(1101,2892117),(1102,3449173),(1104,27808430067875769167003673),(1106,1544788004811014176),(1108,194070111207449),(1110,900826588974825544),(1112,1013432526403297454),(1113,139650997174418),(1115,136352462291090),(1116,2629947),(1117,3187039),(1118,76775275948628348853485650),(1123,3514721),(1124,136354543165659),(1126,3416421),(1127,3449189),(1128,9445818463007429755055),(1131,3023207),(1133,3449191),(1134,495452590168490054),(1137,3383659),(1138,3416427),(1140,3481963),(1143,927847088032825408),(1147,3481969),(1148,954869784503271508),(1150,227055728476213),(1151,107605171330657843182632964),(1152,484580037162635844347011856612615077806084),(1153,56830501066711308511976322674972819497),(1154,3800322046149255364649),(1155,130857655943341),(1156,1058466322244468931),(1157,11806479219254303875113),(1158,1387144423317872681),(1159,117570913856781912274763782),(1161,2892119),(1162,959367887847751827),(1167,11363757331797856657449),(1168,9298240007917838893258),(1169,75264524673640661775818925),(1170,37782916629923850497703956),(1171,13624737989),(1172,76171182144862936817508547),(1173,92369177813049),(1174,9371954918369550155922),(1175,139653010940079),(1176,9372026984762097533151),(1177,1612428320011780166),(1178,131957099831405),(1180,195720318378052),(1181,136353267695774),(1182,1603407919570575428),(1184,9445872513348911407301),(1186,3984960623671989674025),(1188,1585320400450560032),(1189,1004404981955256466),(1190,109411956125732189210689610),(1191,896345364087651972124035006538),(1192,139653681225837),(1193,126458804101314),(1194,1080987070838218952),(1195,14966522007),(1196,122609439637699),(1197,75263934278735717098578109),(1199,1085498367852232860),(1201,8892402629444485013660),(1202,9371932388826541416610),(1203,1008928922883293336),(1205,1144037465285173341),(1207,188022797156377),(1209,959372835851509917),(1210,29319919527918514207105053),(1211,98966449619093),(1214,918840439205175444),(1217,1153060609472340074),(1220,1544791303614152742),(1221,72846562344929316084162736),(1240,1540287703718469705),(1243,959372836052836505),(1250,633892704849857214972859474066),(1252,66196510953225289278636190),(1255,76775645018611214795644986),(1263,2535543862396525921737683857981481),(1266,9298167936026860560442),(1271,2292152470062705267505270049783812),(1274,842268249215500451),(1284,130857723322443),(1291,195720318345284),(1306,1071985916682657955),(1308,22064851788041319558184985),(1316,972894630655205529),(1317,864790092890742843),(1318,3121509),(1319,76171477301774766407581764),(1320,14462598659850004201478),(1321,1582191371073917402547305542893572),(1322,255039224581416696507137130500),(1323,1711436585125814325),(1324,1711436585461358645),(1325,869299194237984922),(1326,140202431078602),(1327,140203504918735),(1328,139104127639708),(1329,34156213174254881469112393),(1330,2271830445472209030955562512285702),(1331,195724143591522),(1332,3383607),(1333,210470662604424519479910858758),(1334,140204713017569),(1335,14124589081768713752801872549542674436),(1336,1062978719374139562),(1337,1612350796187099174),(1338,14499483139698522718212),(1339,586854610503392973041473765539),(1340,1071985916615409820),(1341,1139541013624758459),(1342,2810197),(1343,18740564065546316900671508),(1344,1148557009241342140),(1345,1396149973103820825),(1346,3481957),(1347,3984938122718229372978),(1348,122060489056403),(1349,986391685037809818),(1350,1531305793096949842),(1351,3481959),(1352,2941239),(1353,31132717844411217365565444),(1354,140754468577483),(1355,130306826412186),(1356,130305752391836),(1357,3121515),(1358,1630371791967707210),(1359,1630365194897940522),(1360,1071985917487964323),(1361,2711877),(1362,10330469444392132485142),(1363,29622077164319030540410921),(1364,195720318345252),(1365,1603335349118509092),(1366,3383655),(1367,31133455732196262046629908),(1368,11363757331797856657444),(1369,196819762864207),(1370,188023401308239),(1371,13209409044480025837647),(1372,140204713017537),(1373,195719982514212),(1374,13208364209366475857993),(1375,1711436584387829820),(1376,2924853),(1377,170980635459634),(1378,3416405),(1379,3394583760616230035526),(1380,12101573075742717714500),(1381,227806659927713056307292815380),(1382,227806659927695040259314450457),(1383,2924885),(1384,25692699261632521009700889),(1385,75264524646595421894131848),(1386,77378373754336014912389295),(1387,4058747620859293802546),(1388,1148524020402397338),(1389,1400655222199984169),(1390,76473265913203121821540508),(1391,3416445),(1392,118761551667395),(1393,31132865413871204544430121),(1394,1711436584052072507),(1395,1531270607113986073),(1396,22817710085),(1397,77380144655278989221634208),(1398,1603350194404778020),(1399,1144036913785069742),(1400,2629943),(1401,118761551667401),(1402,139104396091548),(1404,113262516822174),(1405,2924841),(1406,196819494158374),(1407,196819964190790),(1408,3121493),(1409,14056689230934203318292),(1410,23891599365),(1411,29621818896386251586568212),(1412,37782326334113491792052260),(1413,140754468479157),(1414,986392784549527699),(1415,197370726719580),(1416,12544168813477774123033),(1417,1558298803558899738),(1418,3800470677032324612118),(1419,12987016787982039982112),(1420,11585118262331840045082),(1421,869297544769216676),(1422,77380144655278989020307616),(1423,1711436585461309493),(1424,1711436585461358651),(1425,1612349146651181129),(1426,1612349146919657545),(1427,495455339551440964),(1428,89464679944441726964629529),(1429,5),(1430,3383639),(1431,3468402263757861470228),(1432,3449175),(1433,1603328202158710820),(1434,1139516820946329748),(1435,77380144799411770624311449),(1436,68010047216050380687458440),(1437,77380661380308926490812592),(1438,9445818460806728736944),(1439,102266125508775),(1440,16980517057),(1441,38365611197765780921311502653806152128594427559940),(1442,3984960641266122113097),(1443,563012082405703748),(1444,4612172463818503004233),(1445,93090424349585941761245209),(1446,1711436584052072501),(1447,1715922041267961876),(1448,208915598762076),(1449,1540287703718445129),(1450,117570471166459236979884036),(1451,13134644792563941941321),(1452,12544200348022960726041),(1453,1531274456545533977),(1454,1441187618846318624),(1455,10920724722354997215240),(1456,11806353092075854364703),(1457,11806208971939237896224),(1458,188021991850009),(1459,8560293671679284551816),(1460,9150666053127594803268),(1461,441404446032224281),(1462,139104932995308),(1463,208915598762044),(1464,11474127033020337799176),(1465,1724210337328127398455371941068804),(1466,1612345298024710185),(1467,16980082797),(1468,14295400517),(1469,1711436585126076501),(1470,11437274092114851282966),(1471,11437274092115052609561),(1472,14351940706808008589316),(1473,1603340847549096009),(1474,959370086870974617),(1475,13209012797538650832934),(1476,14899961931),(1477,13577312605488510935113),(1478,1035896640953155644),(1479,227055728476219),(1480,486442641329111076),(1481,70730351788226115544826010),(1482,195720250826797),(1483,186923151433748),(1484,423385098243973145),(1485,1585320401323122768),(1486,12987016787981905911881),(1487,186923151433796),(1488,188022797254681),(1489,13577312605488510672937),(1490,423388948212391961),(1491,12986944728738600329241),(1492,3579091739247664177177),(1493,89464679908407982143356936),(1494,117111478493331),(1495,1603338096756564009),(1496,208919893876828),(1497,463922444840378441),(1498,9445872513348911407290),(1499,2810167),(1500,1144046262451937389),(1501,196819964190755),(1502,954862088324022309),(1503,4169446102448839475241),(1504,12987016787982040137801),(1505,1612349146651181097),(1506,1616842849465811012),(1507,195728975347780),(1508,7708172375834577044036901709504594),(1509,1603340847884443689),(1510,1032507282617020698194937790500),(1511,9150544432846100299925),(1512,959370086870974611),(1513,2892073),(1514,1387144423384981540),(1515,1612350796187099206),(1516,1117015867520950365),(1517,3121505),(1518,4612122919274463854624),(1519,15975132595802635272200),(1520,76775645045663053291151562),(1521,1616854396015837264),(1522,14056689230934203318308),(1523,37782326334113491792052265),(1524,8781713157803979694253),(1525,14020381282763132608604),(1526,1711436584052023349),(1527,1541591888941272553707278082113540),(1528,139104060137645),(1529,195726291075170),(1530,1711436585461702748),(1531,4058747620860099182662),(1532,4058747620860099182665),(1533,51509674117993261889267648626373476356),(1534,1603343596931948585),(1535,196819964190793),(1536,74962256307231159481466974),(1537,106389641527147772022104089),(1538,12101573072443377524806),(1539,1657393389933281360),(1540,76775349807664434604990535),(1541,1891580569482674205),(1542,563012082002993225),(1543,1711471770639106140),(1544,13577312604387119996969),(1545,1603343596327903268),(1546,195724143591527),(1547,34155954870292205447823433),(1548,11363464597822077575204),(1549,128657827389637),(1550,441404446032314418),(1551,1139543212782231701),(1552,128656686538949),(1554,33249260510079334830530613),(1555,15705358435),(1556,1148554259388391598),(1557,77380661380308926557708457),(1558,1396172513696243753),(1559,1396149973305196582),(1561,923343489412317364),(1562,254446342055318571359233390206430778010831556865736708),(1563,131957302050973),(1564,11252865191024542220294),(1565,1071985916682657962),(1566,4612194985665668546608),(1567,196819964190758),(1568,72846562326919315621159088),(1569,13209409048328652005398),(1570,119860995194963),(1571,563012083210747952),(1572,557140121141952939102823506070),(1573,123156108107928),(1574,9408924974858399916207),(1575,1058450378654703779),(1576,129207516225741),(1577,139653010899039),(1578,16711843924),(1579,1736788),(1580,60755311598650549368701076),(1581,846776247090618516),(1582,188022797328406),(1583,1058450378654703791),(1584,3121495),(1585,188574633525308),(1586,77379480572492335677833375),(1587,8560118005452407636017),(1588,9445818464106941358256),(1589,633898146602654643770208157857),(1590,633898146455035651885119414448),(1591,1711436585461702716),(1593,1878060424416108612),(1594,1711436584051974173),(1595,96718234970215894479085593),(1596,1067481766225600674),(1597,1058450378654703789),(1598,132507057873052),(1599,1139541563380416668),(1600,9445602264933326889115),(1601,1067482319001313434),(1602,65289410679062857581273236),(1603,170428463489049),(1604,129758144315567),(1605,77380661348776582005170366),(1606,9445818460807802511536),(1607,77378373745326615895974041),(1608,1071986469458632911),(1609,140754468479163),(1610,129207516225743),(1611,65289410679062857581273238),(1612,9298082356639026282652),(1613,96717644530288698296016921),(1614,229255087276082),(1615,8633891473697612832933),(1616,12212041833064035303428),(1617,1531277205324841037),(1618,104575662488404121520398365),(1619,9445872496855834173626),(1620,140754468823233),(1621,1878054926186668085),(1622,4169428067158132744233),(1623,17114284090),(1624,193520556818449),(1625,1585320401457225760),(1626,15121510078609214046209153087049875460),(1627,1703885825068828578298268649308164),(1628,973055027054585144357029019652),(1629,9445854489604351598745),(1630,76775645036653103243051090),(1631,12544222869319833788441),(1632,34155954870293305429237833),(1633,3579078224600491491401),(1634,15121652085187000624538223610226065412),(1635,139103993340097),(1636,1032507282617020698194937790505),(1637,14647124667723489001476),(1638,14351949740946371952644),(1639,118780540864369113610452996),(1640,12987016787982040137805),(1641,986400481130938523),(1642,1657386792662081613),(1643,12101424440460393652249),(1644,11031504262140027600902),(1645,113261375971486),(1646,93090424349583742737989661),(1647,11363577187812761837597),(1648,231453775011890),(1649,231454110556210),(1650,96717644530288698296041503),(1651,869299194237984938),(1652,188022797279254),(1653,986407079945781434),(1654,1603340846676647972),(1655,94908868180439524536967218),(1656,3791258727433200855252494780795425303132422148),(1657,4169446102448839548969),(1658,16644915299),(1659,27808430067875769167003668),(1660,96717644530288698228908057),(1661,255041340459950029028301619241),(1662,197368914526258),(1663,10441199443482421362692),(1664,37783101313559912447180873),(1665,1531277205324603421),(1666,188022796804115),(1668,1540284404982235161),(1669,1715924790651093024),(1671,1711436585058967637),(1672,188022797279302),(1673,2810185),(1674,37782510954696409239478325),(1675,18776927656597554358921924727409786884),(1676,93090424327064095132295193),(1677,563012079788138537),(1678,14295793685),(1679,188022797180995),(1680,13577312605487772573765),(1681,3025626356195428696086),(1682,683372221236001323004608028690),(1683,9777116656828877504516),(1684,1711436585461260333),(1685,1711436585461309485),(1686,8519572712786697987837128723267588),(1687,1711436584387567645),(1688,960756323050513461608871755780),(1689,1860047126156525638),(1690,12544168821175362166809),(1691,1116998264529788969),(1692,13134590733973505613865),(1693,63140865368408026115770579546793967620),(1694,77379554490087314904653984),(1695,1878059875398467634),(1696,138554371817629),(1697,22951903239),(1698,1603343596932210761),(1699,202317723713553),(1700,196269402898482),(1701,231454378967090),(1702,1121528812863496361),(1703,8744621485983115149468),(1704,9445746397715736567961),(1705,187473309876274),(1706,14056698240332883968026),(1707,14056842373115293614154),(1708,2810137),(1709,1342130966160039973),(1710,77379554359468630784540825),(1711,77380144857966262831554733),(1712,12765570287955625025562),(1713,77380144655278989490102432),(1714,8892344072205176938656),(1715,113261375897751),(1716,1396146674166259734),(1717,37782289553216984526004249),(1718,229253677752355),(1719,231452701007907),(1720,486442641329258546),(1721,1459212463790161989),(1722,77379554463061318086918296),(1723,11363640238757300838436),(1724,15532644931812305838116),(1725,7890624882221308542129837755727878),(1726,96718677547953526690521113),(1727,4169446090902021226537),(1728,1121499673456353444),(1729,13171484235866900537385),(1730,15532721519394854182953),(1731,8744810636617775857818),(1732,74962256289195869311664253),(1733,76776087785532469500395688),(1734,1153060606049755323),(1735,959370087072440473),(1736,17046896663),(1737,1540284404176830489),(1738,139650863153215),(1739,18740564065546316900646932),(1740,231453775061042),(1741,209464213651524),(1742,9445818456959042003104),(1743,126457663250629),(1744,76775645036653104049225822),(1745,851279295821291666),(1746,29621708139352918277373974),(1747,1711436584052072493),(1748,1008928924963709084),(1749,999919527021469868),(1750,209463542431794),(1751,1724175665335251888982071854546948),(1752,14124447072712326717601454937149063172),(1753,1535780805556273184),(1754,554662426678488025538321612936),(1755,441397848157077529),(1756,9187528011130492027040),(1757,245135098992517561557031370756),(1758,89464679908407982143356964),(1759,1751954682080706564),(1760,1071986469458370735),(1761,151103483226555375015700246368043690672132),(1762,3969995480534465426223052429172059877222170628),(1763,71938096822548198619160739),(1764,122060489056415),(1765,9408897946114548261011),(1766,188022797254687),(1767,1950089428332757014),(1768,12175256455500821782597),(1769,11474437796240113967145),(1770,1711436585125978189),(1771,463922444169166901),(1772,9187564034978299257016),(1773,1531292599292960836),(1774,1265542284972441622),(1775,119989023854011543407607812),(1776,170428664815647),(1777,170980971003954),(1778,1148547110146531482),(1779,1144045709878091934),(1780,1967581918086851471303006681636868),(1781,14020088499304699273269),(1782,14020088499304699224117),(1783,12629004705464568999712994250933190660),(1784,1148521271623278762),(1785,13577312605487772540976),(1786,111225344864155832655814697),(1787,1531292598890307604),(1788,1711436583985127484),(1789,1139513522209980564),(1790,188022797279257),(1791,13577312604388932247600),(1792,3121473),(1793,1062978719642771663),(1794,129758144454863),(1795,1085497268340744399),(1796,188022998654998),(1797,84628386424216047893815318),(1798,195717969240100),(1799,3984960626420970070057),(1800,1540281106044280857),(1801,188022998655046),(1802,1540287703919845449),(1803,12986944728738130567197),(1804,1261038684137005076),(1805,8043739782374401204373),(1806,188186834760201105790816354310),(1807,9445602264932790018197),(1808,103373488123058029636821012),(1809,102266259726501),(1810,9334926305739763105938),(1811,851282594758877330),(1812,981897982089142466),(1813,64382716206256697879199880),(1814,65592084932391524614971538),(1815,130305551278274),(1816,23891640325),(1817,8892344072204908503200),(1818,9445818456959444754633),(1819,15532464787827211018276),(1820,140754468872379),(1821,981873240057274514),(1822,4706073690776835459157389982630040),(1823,136901614280841),(1824,1148547663123669167),(1825,1067465274222354596),(1826,112162871140533),(1827,918837140670292132),(1828,1062978718233223331),(1829,1630365194897940554),(1830,1139515171880214698),(1831,77380144857966264442167465),(1832,8781713157805858996423),(1833,70126184012814281074090120),(1834,118761551470745),(1835,7969822190145497145480),(1836,3615931167705135464473),(1837,197368914526267),(1838,2924887),(1839,34156213174252132622835785),(1840,574473697957081921931403608200),(1841,120410080764051),(1842,14020088508102268952661),(1843,14056711752231344865312),(1844,94909827262577441050689562),(1845,1896075923175522374),(1846,1711436585126027349),(1847,14462751801482010001480),(1848,74961665934850261261656211),(1849,195721459228708),(1850,986391685037899923),(1851,792358093870198121375482757176),(1852,140204712927420),(1853,129207516225731),(1854,563009331411722281),(1855,1711436583582310429),(1856,11363757335096391540756),(1857,140754468872427),(1858,70124486750212318741995656),(1859,117269973957713831009583108),(1860,103366442524709),(1861,14021128878653820608619),(1862,12986944728738533384224),(1863,1148531167496462499),(1864,215509111078921),(1865,229255422951492),(1866,229255422992452),(1867,959372836119945369),(1868,188572821504050),(1869,8707921669113421209787),(1870,76775054641739362137866324),(1871,1396146674367512598),(1872,140204712665269),(1873,75263602201309745218134152),(1874,1540287703919747097),(1875,7859218298442515480729),(1876,117111478493332),(1877,1071986469458370723),(1878,94569476980901),(1879,1616823055907340310),(1880,15348114446727740964889),(1881,1711436585125765173),(1882,9298276034515497943100),(1883,959366237774971033),(1884,11363577188362316300313),(1885,37782916625420250870333460),(1886,229254349103172),(1887,1387177409069359140),(1888,1396148323836280854),(1889,1540284404378230854),(1890,1035941175671111782),(1891,14020507397294648033377),(1892,131405465313438),(1893,70125113957525223174881433),(1894,70125113957525223174865049),(1895,70125667485961969869537416),(1896,574473699432992604957456220296),(1897,614088990132453211450743947332),(1898,4169428084752600703049),(1899,17115798354630369074304859490714959876),(1900,4543794602070552273357612181078166),(1901,5152286700545276938076909480935506),(1902,4169446102448839639090),(1903,1148547663123570861),(1904,131956429430987),(1905,11806479210458210852889),(1906,633893007081312119729128022171),(1907,837768498012176421),(1908,4612172461069388365874),(1909,4612172461069388390450),(1910,4612194979067860787250),(1911,12483723315),(1912,486445390779555913),(1913,495455339551465540),(1914,495455339551563849),(1915,9445854494552758141129),(1916,586854611093760847591421329563),(1917,1541606744826354489052078899593220),(1919,13356212885382383886434),(1920,5192893617573520432040601749684385),(1921,136352327262267),(1922,75263602169766953224446100),(1923,9445818464106940571729),(1924,10810089283462109380612),(1925,96718677764131257546375213),(1926,31060478028222085669409967475018362046593422721030),(1927,819548647207832387062027304964),(1928,14698406047),(1929,72845197051658138817970329),(1930,8080592741425252483229),(1931,864779649745617045),(1932,139104932946113),(1933,8707921659766498492578),(1934,14020642490993509113948),(1935,1013427027838517396),(1936,869298094323507353),(1938,1067456477927940244),(1939,11363487116369768685587),(1940,103915929772194),(1941,7859141737248313286809),(1943,3800470683630199971890),(1944,563010433741979690),(1945,139104395993275),(1946,74961259993876903796998308),(1947,140204713058491),(1948,145655974592827369775372087065332959723524),(1950,139101912670395),(1951,112163139592379),(1953,1058459173606678686),(1954,65289669010057028514939032),(1955,1139543212782231733),(1956,140754468872373),(1957,1121499673456353443),(1958,3568273055513280451850332952877958728884731908),(1959,1139539911093215405),(1960,1058467972921122988),(1961,112163139592373),(1962,77682376290325531360313508),(1963,1067457577909444781),(1964,72846488553457668425375913),(1965,56826302738952798155849876),(1966,123709353566356),(1967,1080961229026295973),(1968,1878069771338784859),(1969,193140408490553001469529890822),(1970,864795043109781656),(1971,9298276034515498999868),(1972,9408924972110560370878),(1973,103371644034197779305365586),(1974,633898146676441610717519790248),(1975,139654017573055),(1976,139651802579102),(1977,96718677547956825762471968),(1978,5192851523077163221408974619508888),(1979,1071986469458632899),(1980,58337459986447837458366600),(1981,114857251139427585899315380),(1982,37782916638932699019886618),(1983,4169459615445604016169),(1984,140204713058485),(1985,70125519893996081396629640),(1986,215506963595273),(1987,6936804533563641110676),(1988,1860040527677186067),(1989,8560212598639050645640),(1990,128657558904986),(1991,72846303896839356083912840),(1992,2974055),(1993,31133455799765102011908146),(1994,508965587268436018),(1995,1144019871287533726),(1996,72846562340426815028764842),(1997,8892402629446632571036),(1998,421967250374600801396880577554948905107460),(1999,986391134141128853),(2000,1873633794629025845),(2001,15533275531429326856260),(2002,139104060276923),(2003,628949711139100025436874686632),(2005,64080005230591513344573586),(2006,116560715472954),(2007,1080990367828803655),(2008,12544930007587377619012),(2009,8486285993711320203427),(2011,441404446032314427),(2012,76775275858543159280541754),(2013,76776087785532468694941754),(2014,9408924968811824349392),(2016,15643955972774793412667),(2017,131955623329875),(2018,1612349146919657510),(2019,534854176828936405283429826696),(2020,1049455824656179348),(2021,129758144225455),(2022,102265185853589),(2023,1144037463138140328),(2027,860290344910356643),(2028,138554573144173),(2029,3615976216347537866802),(2034,76776087758510873883869384),(2035,1607853793696292923),(2036,1711499815500619836),(2037,1053953926456688786),(2038,4612172441275964235802),(2039,1116998271979683897),(2040,628949711471168442563185680452),(2041,136352327213109),(2042,5152326321881675633140641840980141),(2043,1612350796187099177),(2044,76776087785534671073902660),(2045,8228234248008869593235),(2046,122060489162949),(2047,9371981877839135318084),(2049,8634076146023091626146),(2050,70428120333326306072019102),(2051,1148550411970240682),(2053,9298194964223439454301),(2055,71939388288306286689861830),(2056,1121502422705283220),(2059,9445881516151193452734),(2060,7600896323567142273179),(2061,5172598827662191161713734290989203),(2063,1540287703718445123),(2064,120410080755861),(2065,70730388681719761126072506),(2067,589330793994154389098380648603),(2068,986400480124199067),(2070,9150512908747482054802),(2072,8781713157804248031390),(2074,1013432526403125411),(2075,131407344656581),(2077,136352328220729),(2078,846777897163530409),(2079,1607853793696243765),(2080,129207717552335),(2081,8781713157804113813660),(2082,2031847),(2083,1121524412468011156),(2084,304928894237698004548296326711805285138568),(2085,779216205366214819),(2086,589330793994095836804391616658),(2087,9298010295745849467036),(2088,118761551274137),(2089,633893310419657238951633584304),(2090,17047388243),(2091,120410080534679),(2092,114857103313210187050737723),(2093,114857324944418279247052986),(2094,76775423657699924615053480),(2095,918840439003750564),(2096,13577366650333441122352),(2097,123709353795737),(2098,812164836953318288425437069380),(2099,14020390289414376366172),(2100,75263454537274165730443410),(2102,628931575037899221849038708795),(2103,93095774477390448622878779),(2104,139104932954345),(2105,113811936993429),(2106,1053962722549907605),(2107,1121524412467937428),(2108,76775645018617813073723452),(2109,76775645045663053291045066),(2111,231454446280772),(2112,9408924974309382127772),(2115,1013430326239125663)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2467373,get4 s2467373 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2467373 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10fc7f8805f1391 0x82426684070872 0x2ec00a8439004a 0x8e10487390046) (w 0x395205dc57f0491 0x8c2d542498b0e 0x5421c820920e2 0x8e0bf8a50802b)) (q (w 0x269c4ff8c2d13d1 0x2a44616420993aa 0x28ec4fb89e71fee 0x412a203ca331372) (w 0x14cc80744cd83de 0x27260f389a88de7 0x22f24f4ce4520d1 0x358c0294af7a0aa))) (q (q (w 0x1d1c3a086229847 0x27cc1c089cc9863 0x341e372877898e3 0x28bc4da8baf1399) (w 0x343683f8916975f 0x358e00681230b65 0x209a77ec26f0775 0xa5412348278f62)) (q (w 0x32791c36106ca 0x130402e4f2d8982 0x15b405985968983 0x3f2c62f4f3b8aca) (w 0x370636e8dc098bf 0x3d06312849b0c45 0x38b62b68e2d0ac9 0x16ac08e84bb00a5)))) (q (q (q (w 0x2e2433c4fa98b5a 0x1a2c14d86f89f6b 0x392412181b7098a 0xa7c091800a9f7f) (w 0x1b8c3954fd186ce 0x13062608a5c9fa7 0x297637282b9053d 0x27f27eacffb1511)) (q (w 0xeea7eec9f90b92 0x3f745024fdf823a 0x3d5e1c98f569fbb 0x54e0ae815301c1) (w 0x12027f0c0b50ad9 0x18d432344818f96 0x29262c28a489fc7 0x16b27f8c4a90cf1))) (q (q (w 0x2b42b64ffb8bda 0x402625d805aa003 0x152647285490b55 0x15942b6858512ed) (w 0x58c09f8070a01b 0x40560cc8b36a027 0x3a2e4668adf1d15 0x183a80ec4fb1ba1)) (q (w 0x1abc31d50258306 0x98c756502b889a 0xe3c6728a509d5b 0x2f1c00a438f94ea) (w 0x15f42b24bc7887e 0x40be25f84ec99cb 0x8ec02950338d6a 0x14c0cb8f40a073))))) (q (q (q (q (w 0x137626e863aa0d7 0x40ce35a80152065 0xd841af811d2071 0x109a838ce452073) (w 0x1b7415c83cf1e02 0x420e1008766a0fb 0x1402279c4f30c8d 0x1ac1fe45018012)) (q (w 0x115c276406b80d2 0x421635a84bf0a6e 0x3f22844cf3f2071 0x24ea7e4cfe1016a) (w 0x22da845c3cf07a2 0x24ea7bbca351eee 0xb2c401508d9b92 0x424681f8bcaa11f))) (q (q (w 0x9d2849c2010ec5 0xe6415e823b03a6 0x3c5678a8052a12b 0x425e78a84bf0d1d) (w 0x392284cc11d0b65 0x51c312509b897e 0xce40cc842aa13b 0x73411c8274a13f)) (q (w 0x428e36e9030a143 0x2a852c1cf1f55 0x3eaa851ce072146 0xe6481e50a783a6) (w 0x425635b9094a153 0x15842ad80a116e5 0x3a2c46c8b248ac3 0x2e54526825096e7)))) (q (q (q (w 0xe8c3ce842284a3 0x14e481950ab865a 0x42ae15e90aaa067 0x111e1b98731088d) (w 0x120a856c46b12dd 0x19e036806708d6 0x22dc63e84c70f79 0x21a23deca351eee)) (q (w 0x156646688370ab2 0x1c27f8c8e31fe1 0x3d0430f81630b16 0x6647a250af8a76) (w 0x3e342b646158c2a 0x1d7c57a8c1f0286 0xc327a2c7631d06 0x2445cb50b19086))) (q (q (w 0x1c3e3878516a167 0x12a433c8f911649 0x280c517862b0b56 0xae436e8f00a16b) (w 0x12dc38784ec9e03 0x42de25485ae8e1f 0xd8285cc2cd0f89 0x156446c50bb852a)) (q (w 0x422e8458360a17b 0x42fe08e85b10a1a 0x18fe31f8ac117a9 0x427638c909d15e9) (w 0x3dc445982411ce9 0x31f485150c1a146 0x1d8c38b8766a187 0x7540d99096a18b)))))) (q (q (q (q (q (w 0x431e35a909aa12f 0x1ea277dc6d71df5 0x3f6a666cccd1f12 0x1f327c4ca1520aa) (w 0x161472a4ccd999a 0x432e7728360a193 0xbfa866c5350c3d 0xbea7cfcfab1f3e)) (q (w 0x3de2867c145028e 0x40f40294f7983de 0x179c01f8152a1a3 0x1f3453a88bb0f92) (w 0x22ee4838f508bcf 0x2982869c3bd1c99 0x43563b38c5b015e 0x435e25b84bb08f1))) (q (q (w 0x320e08e8c831e29 0x159286cca610ecd 0x6d40fd50db8b0a 0x8ec73a41b58526) (w 0x437e4bb8f8ca1bb 0x18ea870c5690aca 0x1d8a871caa914d6 0x18ac87150e594f6)) (q (w 0x29ac39a8cdca1c7 0x31cc5548b590a96 0xc9c4668ac5106e 0x3744442883298e7) (w 0x439e810856c910b 0xe7410084eb09ca 0x622874c7630ebe 0x26453550eb829e)))) (q (q (q (w 0x437453888b2a1db 0x61c67450ef8476 0x30fc13d8708830f 0x43c654788f70da6) (w 0xf72879c0b11d51 0x1dd42d6902706b6 0xf5c2fa8778a1eb 0x29761ea8a5ca1ef)) (q (w 0x42027e4cfc900a5 0x1db452250f980a2 0x962638024a1f7 0x15b287cc04f21f1) (w 0x16b481390fd9f9a 0x3d5611a8f54a1ff 0x1c7c7aa82350ce1 0x14c055856c8ce3))) (q (q (w 0x16b2338c05b0ce2 0x126c2b2471fa1fa 0x401438f449b989a 0x40162d681171eab) (w 0x16a525ca4b0ea9 0x10a287ec3d9146a 0x19bc0c991018672 0x15b42b484950b2e)) (q (w 0x65c31251039c3e 0x3862883c5eb220b 0x4fc8575109830a 0x42be2f58f410b5a) (w 0x18c37183dd0ef1 0x3d1c86243dd80c2 0x17ac1f04f4790ce 0x442e2a88a54a18b))))) (q (q (q (q (w 0xc2e325830b0f89 0x220c33d84fd0d01 0x9641af87cd044a 0x7426c83690276) (w 0x24f45b7869d1ce6 0x3ff479d425996a2 0x25fc033897889fb 0x25e687b871e80cf)) (q (w 0x109c4b380eb0ad9 0xf5415c91030846 0x1de2886ca450f0e 0x43fa887c5490d96) (w 0x43fe01280150db2 0x199479d83b30ce1 0x1c7438b8015205e 0x243480089cc8ce3))) (q (q (w 0x428c45b8671136a 0x43fc2fa87711852 0x27cc41b8025205e 0x5438e86d913c6) (w 0x7ac3d446718e2e 0x34bc57e86b10f9a 0xdcc2a785510a06 0x233c401891d08d6)) (q (w 0x1994428880f1406 0xefc16989b506a2 0x24fc8038225185a 0x28bc315898112d2) (w 0x278c52189f306e2 0x23644218717144a 0x19c65228a370ce2 0x3f2c87c84c721e9)))) (q (q (q (w 0x401463e868b0d12 0x119a38ec6d90ef2 0x213c28183510d26 0xe32233c37115be) (w 0x7ac54987ad1f0a 0x2bf42bc896f0aa2 0x280c2358b531a3e 0x236461689b50cca)) (q (w 0x119c4218879114e 0x1c742eb83bf05a6 0x291451b86d90ce2 0x28bc4c08969127e) (w 0x28944f98a4313c6 0xefc1698cee871b 0x278c52189f306e2 0x19c636a8a9288cf))) (q (q (w 0x2c942208afd0af2 0x24fc3328a0308d6 0x1dac23347719302 0x2dbc488884d148a) (w 0x290c4f189f306e2 0x5648854467871a 0xb4c3b8880306a6 0x2c942208afd0daa)) (q (w 0x24fc3328a0308d6 0x278c1b8862b1302 0xef446d8b311486 0x21144f18c2d136a) (w 0x79c33289b4909f 0x1b2c59186491406 0x30b44da4f858ef2 0x213c7c285d70ee2))))))) (q (q (q (q (q (q (w 0x2cc446d884d08ce 0x2dbc48b8911108a 0x18ac522838d171a 0x290c4f98371145e) (w 0x15145c7438d93c6 0x28442e487571222 0xdc4517862b071a 0x28944f18a4313e6)) (q (w 0x119e0b6871e871b 0x1a7485a86cb0ef2 0x1c742d58a37124e 0x17ac52185ad1c6a) (w 0x1c76522838d0f0a 0xb4c401885119dd 0x28da427c371077a 0x3e1436c88d9221e))) (q (q (w 0x15144278b8f8ef2 0x17ac3c2871d1422 0x18ac52289f3071a 0xe3652189e3145e) (w 0x295238ecc7d1c0d 0x40162a88e078bc2 0x2a4c59888030af2 0x3ad45b78441122e)) (q (w 0x290c3158981127e 0x401e517846b146e 0xf5c1ea8c291ea9 0x2e3a817c38d148a) (w 0x3b7c8404b8f8c56 0x1e1c15c910318fa 0x2cc46965081948a 0x2a4c3d483790af2)))) (q (q (q (w 0x2bf436a81eb200e 0x26044b4893f164a 0x30742a8854f146e 0x28bc3158a4308d6) (w 0xda4886437985a6 0x233456f8bc716de 0x29146148a2f0c56 0x28941bc8a02964b)) (q (w 0x267c191857086f3 0x10fc48b8a491006 0x290c3158eb516de 0x34b651781e7146e) (w 0x3a5c18b8eb1133d 0x273469683690846 0x26d40f390910c96 0x210c46c83790cca))) (q (q (w 0x420451b869d164a 0xb4c15c85d70c56 0x1e1c8178b8f1852 0x29141c68a2f1486) (w 0x40bc5c785eb13c6 0xe343c38a43145e 0x1a4c6484379948a 0x17246878ee9146e)) (q (w 0x200c48b8a11144a 0x3f342004b259486 0x3acc0dc89cd0b5a 0x1c7451b869d1ce6) (w 0x232c5928533220e 0x1b8c40187c5122e 0xf5449d8c2905a6 0x1e1c4f18a4307ae))))) (q (q (q (q (w 0x2e840a787d28803 0x302c237860919d2 0x25a451285c9183a 0x21a445388031186) (w 0xb4c2f58a110a8a 0x2e3c2eb8c2904ee 0xde450885450802 0x290c1c683e70f0e)) (q (w 0x278c517862b148a 0xe36359886686f3 0x2914200c77d07c1 0xc647a389cc964b) (w 0x2c942eb8d2d9dae 0x25a449f83bd05a6 0x278c517862b1302 0xde43be8f451422))) (q (q (w 0x3e12592c9f3148a 0x3d1450885451cb6 0xb4c6964e5b8efa 0x2c9472d85d7077e) (w 0x26044b4893f13e6 0x28444f18a2f0c56 0x29141bc877d1e8a 0x22ea1bcc3791682)) (q (w 0x10fc68e48bb898a 0x3fcc75a8925164b 0x28dc34e89cd18e2 0x84417c4d1d9486) (w 0x34740e88fb313ea 0xd5c1ad84b700a6 0x16b42d584c1023a 0xf641ed893b1512)))) (q (q (q (w 0x8444fa435b948a 0x14c0e882f91e6a 0x130408e8357096e 0x273454485ad0b56) (w 0x24ec45d835b0596 0x84652283d907b6 0x172450190af1449 0x1a746b88ee90896)) (q (w 0xc7c786435b946e 0x39cc49e89b5088a 0x22743e186652056 0x245c48e8a03119e) (w 0x26044b48b511de2 0x34b634e8a2f0c56 0x14c33781d11f55 0x4741ab84b7215e))) (q (q (w 0x16b42d584c1144a 0x273469685c91512 0x28dc1ad82cb05ae 0x844508854514be) (w 0xf6c49d86e321f6 0x28bc31583bd07b2 0x27cc52283791486 0xd6e73589168423)) (q (w 0x30c0f38ddd1c31 0x267c49589b5030a 0x3cec52480910cca 0x27cc5178d1d0ada) (w 0x239412c4d1d944a 0x442212cc8cd15be 0x19944cf892b0122 0x273479d8a490ada)))))) (q (q (q (q (q (w 0x28944f98d1d0596 0xf141e38a529a3b 0xb5c7d18d2d088a 0x2adc774891705aa) (w 0x28442a285c91a1e 0x1fcc45388d91a3a 0x3ddc51b869d04b2 0x1e143898015144a)) (q (w 0x8445448b8f0e2e 0x25a449f859913e6 0x290c517862b1302 0x2e3a108ca4506f2) (w 0x2914108878707a6 0x8465218379145e 0x1b941ec8dcb0f79 0x4746f247139852))) (q (q (w 0x26d238bcdc118fa 0x2cc446d8d850ee2 0x31c452b8eb5122e 0x28dc34e8a2f139a) (w 0x26d23b8c9f31486 0x19941d68e73037a 0x280c040814f119e 0x15cc3048ee9122e)) (q (w 0x17246878bb319d2 0x260449f8a110a8a 0x229c34e8a250c56 0x39140b747bd9182) (w 0x347400a84eb0d8e 0x1dc412c87f30f7a 0x28bc31589810b32 0x9dc2f585d71486)))) (q (q (q (w 0x30a438b8a3707b2 0x1dc652283790422 0x24942bc83070c95 0x280c048836908d6) (w 0x5424d856d221a 0x1ef446c88a70d3a 0x16644c0862b04b2 0x17ac13b8717146e)) (q (w 0x1dc45178a430bae 0xde41088c2907b2 0x3bc214449b948a 0x1594731802101da) (w 0x1b1c27584e50ada 0x440c4e6849b1eae 0x18ac1ec82590f7a 0x1c5c51b85991302))) (q (q (w 0x175c2f5827706f2 0xae43c38a2f1486 0x29141088c290ee2 0xe444db8f748043) (w 0x273416580208937 0x9643de91030936 0x28dc3b887870572 0x30a413b83d90e2e)) (q (w 0x290c10885d70bd6 0x18ac4c08a450b32 0xde479b8379145e 0x5b47e64021948a) (w 0x14a108c5ad0ada 0x58c7e64379896e 0x58c09f90188937 0x1dc62d686250e2f))))) (q (q (q (q (w 0x2dd23deca8900b1 0x1de24dbcc2d1522 0x28ba5c7c6e507aa 0xaec2104d1d985a) (w 0x9c482f89769a5b 0x159481386f50b0a 0x16b473d8f550ada 0xa026c2c5ab097e)) (q (w 0xcb44be42819f86 0x59c0b880fa92fb 0x2536319894c9b97 0x3776818901b00b5) (w 0x3242082c1050b55 0x17c37b4c918dda 0x102c17d46f780c2 0x16b47a08fcd080a))) (q (q (w 0x12fc53090268817 0x3d5473d85ab022e 0x136426e4e5b8b5a 0x420c25f868889bb) (w 0x3c363c08ca89cd7 0xf827a3c769075d 0x50c0294f758efe 0x1841ef4f7784de)) (q (w 0x221644282ac87bf 0x3e164f88c2d1365 0x3e8e15186d3188d 0x356c2188085104d) (w 0xd4c1a888030352 0x25a449f82d3077e 0x140c1df8d54810b 0x2842218c2d306e2)))) (q (q (q (w 0x233c6708bc71b0a 0x19a43358eb3122e 0x1a944f18a2f0c56 0x2f1e0108a3d1486) (w 0x34b26aac5c91dd5 0x3d547e483d702c6 0x102a6c2cf53065a 0x28943c4877921ee)) (q (w 0x27346c28a111aaa 0xb4c21889f3178e 0x16b42d580ff097e 0x18ac334866b148a) (w 0x290c35289e3145e 0x24ea205c021147a 0x438a5e3c3d507ae 0x21441a941d783ae))) (q (q (w 0x24ea775cce11b0b 0x3baa6eed0271bba 0x28bc31589cd06d6 0xb4c07f8e5b1422) (w 0x16b44f989e3077e 0x73c17f4e5b8816 0x46c45b8e5b0282 0xf846ee8a610eba)) (q (w 0x297c73d80210cd6 0x16ac25f840b0b5a 0x2646cb475d948a 0x3c343ae4d978192) (w 0x3df2205ca450816 0x72c1e1810105a2 0x205c02587b9000e 0x10bc2788dd1111a)))))))) (q (q (q (q (q (q (q (w 0x2bb4383894d09aa 0x233c47b88e90456 0x3ad43d08fa30552 0xdc462389171232) (w 0x25a449f8a430a06 0x28bc366862b1302 0x2fea080ca370d2a 0xb4c236835307de)) (q (w 0x1c1c384851f17ae 0x211446d880f11e6 0x253447388ed11ca 0x16b42d580ff0952) (w 0x1b344c08969127e 0x289451b8695145e 0x27cc0808f751e06 0x28f433581fd0816))) (q (q (w 0x291401089e30b32 0xfbe05090ec8203 0x3fc85b475d8aba 0x203c4748409129a) (w 0x1e8616687370fce 0x3f341eb81630841 0x6e419683690602 0x24645768f7b18de)) (q (w 0x2a7447388e9119e 0xa842d685ab0952 0x1b342a488f30e12 0x290c51e8a370d2a) (w 0xf8240bca2f0f73 0x40440b88ed8f02 0x843358a450816 0x2bb4042863a8203)))) (q (q (q (w 0x24447d188cf109a 0x1a942818371122e 0x844f18a3d1486 0x19cc4f98a2f0c56) (w 0x102e5628b5a810b 0xfdc61f8aad10bd 0x102240bc2a303da 0x284467083bf10a2)) (q (w 0xb342d680ff201a 0x8433489e3139a 0x544f98a2f0c56 0x1a1c2d644098d26) (w 0x3d1c20446879cf6 0x10260428101148a 0x1ec441b8cdf0fa1 0x191c222844d11b2))) (q (q (w 0x28446cb83ad164e 0x92c80683bf102e 0x69402980151fe6 0x1a1c08b84bf0d06) (w 0x25a449f85ad0b56 0x534365862b1302 0xb3437786ed1276 0x28f44f989cd06d6)) (q (w 0x28bc010866913c6 0x3d1c2048101148a 0x2160428101148a 0x253447382d319c1) (w 0x16ac7aa84a91422 0x40437b8a2f0c56 0x28f44f18a370d2a 0x152a042c021010a))))) (q (q (q (q (w 0x29445ca8409999e 0x232c44c846f075a 0x42e476e83c10786 0x1a5431582cd0f42) (w 0x191c2a883ac8787 0x246446d880321e2 0x42841b48755122e 0x14c0d282bb05a6)) (q (w 0x45c25f8683116e 0x39ec2d685ab0242 0x260449f8a430d4a 0x8433589e3147a) (w 0x5343658a2f0c56 0x40437686ef1276 0x29147868085148a 0x94c442414d810a))) (q (q (w 0x11345548709129a 0x23c4473846f21e2 0x3b743f38d711196 0xb4c2a287c51006) (w 0x16643c08ca71422 0x18ac33581fd148a 0xf9c08086cb145e 0x28dc34a89e3010a)) (q (w 0x1ee40108a3d029a 0x29143358085029a 0xc42042ca2f0042 0x267c080c0c30646) (w 0xb4c67e8b74829b 0x1ee618d89cc8f43 0x1de237bc6f721ed 0x25c52848178422)))) (q (q (q (w 0x2eec23781ed1526 0x113422286470c92 0x1f9c39b8d71151e 0x25e169862b0a8a) (w 0x15a2442c7390109 0x16b42bf80bb0936 0x198c330905d0177 0x24ca24dc885010a)) (q (w 0x2fee49e88cb155a 0x24024dbc9b713ed 0x233456f85511a5e 0x2a3c22484410fce) (w 0x24cc5fd82d311b2 0x261c4b889471372 0x28a44f38a0708d6 0x198c3308a3b12a2))) (q (q (w 0x126c4428085184e 0x22145198885148e 0x11ac2a287a08893 0xd224dc9ad1416) (w 0x6e458347a18362 0x112c17d82f90122 0x395c0b88424935b 0x2c1e0cc858d01f6)) (q (w 0x71c3e288cb1555 0x5c43904bfb859a 0x163407d86271cae 0x198c023833d0332) (w 0x2652390c7970cc2 0x27244e08bbd1472 0x3d4c4d649959352 0xb4c6db49a98662)))))) (q (q (q (q (q (w 0x28e65e688d89393 0x2cc19b858702c9 0x279c1698f8882cb 0x1984503844b0c56) (w 0x28545238a290b92 0x26da5dec0850e72 0x285431589b91352 0x27424dbc46b20aa)) (q (w 0x40cc82a89b717f6 0x198c4dc8a15177a 0x18ac4f38661140e 0x112604284490e72) (w 0x26de19180c31b9d 0xb4c0f389a111c2 0x3f3c4dc81651266 0x279c22480bb08d6))) (q (q (w 0x19843318047140e 0x1ce451980850e72 0xb4c6aa40bb810a 0x290450a8a290d4a) (w 0x2ec39c84498c56 0x1ce44f34bbd810a 0x2ef60428bbd179b 0x2d225fdcfe716ad)) (q (w 0x1ce45234c478d4a 0x2ef65de808519bf 0x18ec5ff825b111d 0x21dc4668aad1556) (w 0x2b1c2ef85e110f2 0x11ac2928ed520ca 0x25b44a18a050896 0x15143158a3f130a)))) (q (q (q (w 0x644004425b944e 0x10ac459829d098a 0x29c4345868f0846 0x744131827104d2) (w 0x43348358f5305f2 0x362c2c4879b0662 0x2145de80bb0cda 0x2e8c46b8bc2911f)) (q (w 0x21439c888e9287 0x280462889a8911f 0x25b63158a0f1f86 0x4154503844b0061) (w 0x18ac4b686a5142a 0x279c042888f0cce 0x2fec4fb40318176 0x29043528a15140e))) (q (q (w 0x2ec4f3803112db 0xc6042888f0cce 0x26745b28281114d 0xa064f08fc31f5e) (w 0xc604287390061 0x2e47e680111725 0x10ac1e681990322 0x411c17c82690846)) (q (w 0x43348358f53009a 0x3e9c2c4879b0662 0xc45de80850cda 0x112c7fc43cd8176) (w 0x199c447ca15140e 0xc405d8085079a 0xc60428cdf110a 0xf3650a844b140d))))) (q (q (q (q (w 0x10921f6c3ed0c8d 0x15fc2b24985a19e 0x19b42c185649353 0x390a563c0bb010a) (w 0x115c36482710e92 0x19b40428ac7002a 0x1b3451d4ac78176 0x2b1e56380309727)) (q (w 0x3ff404287470ac9 0x2b1c01880850cce 0x1d1e35290908063 0x2abe0e3809f155d) (w 0x290450a8c0d140d 0x96e12d8a12958f 0x25b44f34ac7958e 0x291c83689e6977b))) (q (q (w 0x346c4e84bfb9482 0x279c5208d1b9372 0x365e01880bb148e 0x193450a8c471451) (w 0x96e563825b1fba 0x3e4c0cc85191b71 0x2804315844b0502 0x112c6b8464d941e)) (q (w 0x1a9450a8a0720aa 0x19345de4a018c56 0x96c5238eef1402 0x96e01880bb010a) (w 0x96a326cd1b13cd 0x1ce40428d970cce 0x249c405425b810a 0x15e2507c9a91eaa)))) (q (q (q (w 0x1b445498a550bc2 0x2c8c5c3854f0aa2 0x245c59888db1006 0x281c5148eb308d6) (w 0x1a944a3898713a2 0x283c777862b1482 0x2ec4f3825b010a 0x2ee4428a470062)) (q (w 0x36e42d681631ea9 0x3f3a248cce50922 0x2ec33384910e72 0xc6042803104b6) (w 0x28ca05dc0991b75 0x3d22018c8850062 0xda43b3425b8f16 0x22163498cad0923))) (q (q (w 0x43c44318f4d1821 0xdbc423884511ee 0x41e4616831f06da 0xdbe155894712e2) (w 0x28a44fb89b9110a 0x1e3c585484793ce 0x1d8c8668200910b 0x2214423878d0b12)) (q (w 0xc412d866d1482 0x1e341f0466d810a 0x283e12d8a40908f 0x2e1c32383071ced) (w 0x233455687c30c76 0x348c43c88771102 0x112c2358525180a 0x28544fb8a291b2a))))))) (q (q (q (q (q (q (w 0x22063158a0720aa 0x1d7c10084e50b55 0xc2563c78d0ec6 0x28ca507c085141e) (w 0x2214440466d8cda 0x19b43338a33177b 0xc40428ac7141e 0x26e482a8aa68cdb)) (q (w 0x3f3a507c9d1140e 0x41546124aa78cda 0x27445c989e7140e 0x2204315878f1952) (w 0x199c3318a331482 0x19b40188085154e 0xea454a85aa9103 0x3d0405b4aa78ec6))) (q (q (w 0x51c2d78625098a 0x30cc1d886c50286 0x1d7c84e8273154e 0x19b4440878d0ec6) (w 0x21439c80850062 0x27c456d8f848cdb 0x26cc4f08a2d1396 0x272e2258fda9103)) (q (w 0x50400a8a6120e9 0x1d342b485ad0aca 0x214018866d176a 0x27f4315849a8063) (w 0x11e4250408593b6 0x263c18d8acc8937 0x3eb44d289bb1dce 0x163c7778e9d00fe)))) (q (q (q (w 0x2b344c7474d8e9e 0x1fc7d689bb1dce 0x36b24edceef1d3a 0x4154572862b05a6) (w 0x279c563ca4713ee 0x281c31589ca984b 0x2aba619d0551397 0x2a3417d4aaf8c56)) (q (w 0x5b42124a8d8e6a 0x311e17d80ed1f9a 0x2e604581410171 0x1c9439782910df5) (w 0x139429b8ca9896e 0x2e417d8f53097e 0x13846544d1b8b22 0x311c7a984bf09ca))) (q (q (w 0x1d3c2d685ab1a36 0x32a63cc80310662 0x285268dc5c91429 0x86a619ceef1866) (w 0x5b41dc8af904de 0x2cf421584290286 0x1d342c782c11896 0x1d363cc874f1866)) (q (w 0x16ac3a68d1b148d 0x28cc0188ca90b5a 0x2cf634987248e9b 0x3e4c31d86cb1e0d) (w 0x1f9c542844b17fe 0x28a2619c5450c56 0x17244ed474d8e9a 0xcf45148e9d148e))))) (q (q (q (q (w 0x32a43a683170676 0x225644a85288e9b 0x291c68d874d1849 0xbf41db8f768e9b) (w 0x28ca1dbc0b905f6 0x2e323a6ca290e9a 0x11244f349db8896 0x1d365198a470e9a)) (q (w 0x30961698ac31859 0x349a654cdad14b1 0x2aaa1b6c03f06da 0x1ce43a64d1b8372) (w 0xc6418e89908e9b 0x33f667e8c329323 0x348e31589930a8a 0x281c4d0846b1391))) (q (q (w 0x186c21449c9a0aa 0x7ec14d82990e5a 0xb0411082230362 0x1ce431589c88c37) (w 0x365e2c685891a4f 0xc43a687970e9e 0x31aa6dbc7391466 0x3ca40ec842b04e2)) (q (w 0xb0411082230362 0x36e631c82f098d7 0x244441a8ae71d66 0xb342a287c51132) (w 0x2b426ddc09f06ee 0x373e2a28ad18652 0x7744668d1b043d 0x2c5445389a51a37)))) (q (q (q (w 0x18ac0618b650406 0x16344c7804108d6 0x1e5c3a7858913aa 0x30c0f38b149bbb) (w 0x274c4ee861b134a 0x2754315846b1bba 0x27744eb898f1f5a 0x16242c680411b6e)) (q (w 0x1d343cb80310e9e 0x26564ca89f893af 0x27e62a2862b1cb1 0x1d326dbc58d1a4d) (w 0x14ec30f4d979b2e 0x1ce44e48ddd8f2e 0x30cc10449c98c56 0x21a442188d91bba))) (q (q (w 0x272419b833f1dde 0x31543cb80310a8a 0x1d344eb8d970c56 0x365e39c8a329393) (w 0x2b9c4dd49c99392 0x26944538335158a 0x112c235820316ca 0x39de2c48ddc9cb7)) (q (w 0x27744c78e5b13aa 0x277c4ea4e5b93a6 0x37744dd8eef134a 0x396c2c68337067e) (w 0x27747d689d30c56 0x275c62a83171392 0x373c4ff49c98e9a 0x274e4e389af1336)))))) (q (q (q (q (q (w 0xf244d381c3137d 0x19c6a18ab71866 0x23644fc902b160a 0x232c41a8877114e) (w 0x15143e288691a46 0x2b444ea40678c56 0x3eb44dd89a5131e 0xcf477789d300ce)) (q (w 0x272477b83310676 0x1e5c4eb831718aa 0x2902033c74d0062 0x245c52581c38d4a) (w 0x263e2a28eef1006 0x127421d850b08f1 0xedc2d649a5876a 0xc43a78783131e))) (q (q (w 0x1d342c48c5500ce 0x263e39c898e876f 0x263c19a87391b15 0xedc3158c5500ce) (w 0xc845bf43b78c56 0x245c422898f85a6 0x266c35283710eaa 0x19c1db8a2d13da)) (q (w 0xcdc39c8bfa876f 0xc44cdc74f067e 0xedc3a6858900ce 0x14fc30e84a6934f) (w 0xed404685890086 0x362c253c5ab0b5a 0x19c01889a70f06 0x1d3a4d3c3b70e9a)))) (q (q (q (w 0x242c4d7833f094e 0x140c48e87c30b12 0x269c51689ed0d4a 0x19c3a68031076e) (w 0x349c2c6899a876f 0xedc033874d0062 0x242c3c1896c9217 0x1e0e1db80670e9a)) (q (w 0x10c41a880791bdd 0x24444268371077e 0x1ccc31786310a06 0x2274676863b0abe) (w 0x174c2e88917119e 0x15142258c0d0a06 0x28b44f689ff0d4a 0x1e0c49b896112fe))) (q (q (w 0x2f3462a8067076e 0x20fc48f89b2876f 0x41544e887370c9a 0xcc419d8eef0e72) (w 0xc42c4874f062e 0x1d341db879b00ce 0x1ce450045d18c56 0xcc419e8eef0502)) (q (w 0xc42e88db70e9e 0x1d341db879b00ce 0x163465d40678c56 0x19c6cb42818f36) (w 0x18ac67e4067979a 0x19c66f43b78a8a 0x1746578898e80cf 0x19366448e230d1d))))) (q (q (q (q (w 0x26408882a30ff9 0x2632088ccf707ee 0x1d3a1fbc9910642 0xcdc3a7468f867e) (w 0x1634347474d8b1a 0x1e0e2c78f048d1f 0x1ff604f831d14fd 0xfea485c5511701)) (q (w 0x2bc464343fb98ce 0x1e2c1f0491f99f2 0x1a5472f493780ce 0x415460b8a0692db) (w 0x290450a8a331452 0x26361f0806692ff 0x1b124cdc50b0949 0x2b0c4c749a789ca))) (q (q (w 0x26844fb905505a6 0x309c3c789af93ce 0x26ce033898d0e72 0x2d741a985ff0221) (w 0x226442f880f0262 0x42e439b85df0bc2 0x18cc18c836b1dae 0x41545208d9513a2)) (q (w 0x261c51d89f71452 0x28cc4f3894712e2 0x1ce42cc8eef142a 0x26343c6878f126e) (w 0x10c604411180ce 0x2ef476e843f0b1e 0x415420386951ae2 0xb4c5198a3b0c66)))) (q (q (q (w 0x26924ddca4113ce 0x26962c785ab1dc2 0x24dc01889bb0221 0x19c4c6878d0f1e) (w 0xdb2088c7391366 0x38409883f918ee 0x2b143fb88631946 0x30c4218849108a)) (q (w 0x279c6ca898f0642 0x27dc0c28987128e 0x28a450a8f1901c3 0x44449b8a4120aa) (w 0x269439c89a100ce 0x446018893708fa 0x18ec5c38dc317fd 0x21dc4668aad1556))) (q (q (w 0x30142ef85e110f2 0x171c2358ed50896 0x4444bf8a070b96 0x261c5148a410c56) (w 0x2854519894712e2 0x802088c739126e 0x211c088413198a2 0x36b4833406780ce)) (q (w 0x37b467189168223 0x27341668a2f1486 0x278c0338a11144a 0x19c508436d80ce) (w 0x26044b48a6a908f 0x11b42ff8572926f 0x1f3441787a904fa 0x24340e481c1199e))))))))) (q (q (q (q (q (q (q (q (w 0x26466e8c190a8a 0x171c166836b05da 0x337404c89371da6 0x24fc37e82ed1832) (w 0x217c1b5898112d2 0x21a445390b9106a 0x18cc4e682cd0a8a 0x27347f98a2f146e)) (q (w 0x289403389f300ce 0x3f12423c067108e 0x278a49bc6d703da 0x2912423c067108e) (w 0x19c1b68847071a 0x25a434a90e286db 0x211e51e8a2f1302 0x24fc42380010785))) (q (q (w 0x232c51e898112d2 0x151451786332172 0x18cc85c88991a06 0x27cc5128a2f146e) (w 0x19c50889cd0a8a 0x10d455b84b48787 0x10d62368b3111b6 0x1f942b985df0969)) (q (w 0x1b4452844b5900e 0x192c32382850fcb 0x218c26b84b511be 0x220c3d4846d086a) (w 0x10d61b587cd14ea 0x10d435385c703ad 0x30640e481c121da 0xdac166854505da)))) (q (q (q (w 0x1b4c142864883af 0x1aa43e687d9050b 0x438c55b8ca309ae 0x2a3c59687c110c2) (w 0x20d441e8837150a 0xdac2a281d71076 0x18e48788cf083af 0xa1467844358392)) (q (w 0x135c21a8aa90d52 0x1f044308ab70abe 0x20dc5428a8f165a 0xbb441d8835107a) (w 0x25a449f81d70132 0x28442a28a2f1302 0x166451e836b059a 0x7a432441d78ce6))) (q (q (w 0x5fc30441e98da6 0x33da21ac5e1050b 0x75a25ac0a10b96 0xf0c81d84b50c56) (w 0x27344f982cd06d6 0x19c5178a11144a 0xce476641d786da 0x15dc060828686db)) (q (w 0x11b44cf864b0c8e 0x1f3416087a906da 0x71c0e489b514ea 0x25a449f81b90382) (w 0x2fb21e1cab71302 0x12d616685c91b5a 0x12d45218b411479 0x33a226bca250a8a))))) (q (q (q (q (w 0x263645385e10196 0x1f3452881e90f51 0x10e471441e994ea 0x26ce0b18e3a8873) (w 0x37423bbc7771edd 0x18c3eb49bb89a2 0x26fe268901c8faf 0x2e3a4e4c5eb1ee9)) (q (w 0xf9c1fb49d38f0e 0xd56166835487ef 0x2df24eac6ef21f9 0xb3475d49d78596) (w 0x27b62da8b9a93bf 0x3c02158c3cf0561 0x172c4ba49f98c32 0x28061218a7692eb))) (q (q (w 0x3be253bc7991ded 0x5c6f44a7f8d0a 0x2df68118564802f 0xa0256ac3cf15a9) (w 0x185c30a47218e42 0x185e71888fe8c2b 0x3d4247fcc912035 0xcbc6234b7f809a)) (q (w 0x2e3e2a28cc29703 0x14a5cdc5852091 0x1e746354bed9906 0x305e1ca90be97f7) (w 0x240a619c06d1a75 0x38c4480490396a6 0x4ce65881329203 0xe3a623cae91b89)))) (q (q (q (w 0xc9c61a406b80d6 0x32c0648f9c871f 0x1e447a44c35861e 0x16962a385a498cf) (w 0x5a635c3a51e41 0xb2c3fe401780d2 0x1ff609088fe80d3 0x75a47fc0431735)) (q (w 0x75e03389e305ba 0x2e6e36981ed0c91 0x31de35481c91551 0x263455b8b9b14a1) (w 0x15144b48981114e 0x2e6e050855c931b 0x328c63b8a75199e 0x32ac46c898d1907))) (q (q (w 0x42e4465889909ae 0x15145178981127e 0x172c2ae44d7944a 0x135c0eb498d8142) (w 0x18ac0338a1113c6 0x1de20ebc067145e 0x291436c8785109e 0x75c51e869d146e)) (q (w 0xb343e289110eaa 0x278c1b58a110a8a 0x1f144888a5900ce 0x278c52182cd0a8a) (w 0x19c4f980671422 0x135e0338a2f0c56 0x135c03389c91489 0xe406d44d783ae)))))) (q (q (q (q (q (w 0x189405f822302f2 0xc5c0dc83c30582 0xbc44da844d0ba6 0x34645738b5b05da) (w 0x405429d899f013e 0x22643ce83b71406 0x2a3c3e287f1106a 0x151443488a70fce)) (q (w 0x42452840bf9422 0x32418a81ed1632 0x29d48718ab70792 0x40ac63b87590ba6) (w 0x229c05f8a3d0d4a 0x2444425880f151e 0x1cdc3f388691196 0x24fc52183770f8a))) (q (q (w 0x151451789691302 0x1f9a05fc2cd1422 0x1e5455340db91d2 0x19c4f1866d017e) (w 0x1cba05fc4d703ae 0x18ac05f4109883a 0x307205fc067145e 0x1c9a0ebc54f08da)) (q (w 0x27bc30642f18cc6 0xf0e27482c4862b 0x32da20ec54b21c5 0xc645ea82ed0382) (w 0x1e5600588f889af 0x24006800b1159 0x22b6366896c909f 0x17e40b981690a7d)))) (q (q (q (w 0x163c021866716ce 0x24006879491f3 0x25b65d089a08f2b 0x3762553cb5b1341) (w 0x25b2573c33d0b1e 0xb342a28869114e 0x1fc47c8a069633 0x2c6443488a71362)) (q (w 0x1ce42eb82dd059a 0x1ce44f38c550a8a 0x1c9a03fcd97017e 0x319203ac72d00ea) (w 0xb0464685f902ea 0x365a58cc7990676 0xbc203fc07f0c56 0x14ec46842f1856e))) (q (q (w 0x281c0e187970cc2 0x26c45258f710d26 0x20143e288071222 0x151416682dd148e) (w 0x27dc5a589a091a3 0x2d2e06f874e9497 0x3532468c8d11429 0x395a5fdc33b17f6)) (q (w 0x3762632c663008e 0x162429d8e330212 0x3acc3498a070f36 0x15141db87c51222) (w 0x264a084c79b059a 0x151460e8dbb08d6 0x4260848661059a 0xcf42c68ae718c9))))) (q (q (q (q (w 0x394a4c9c2810332 0x162429d8d4d008a 0x28544c9810898cb 0x70c759410991a2) (w 0x41543e289110387 0x11ac50348d1859a 0x32462a28c89983a 0x4244684cab859a)) (q (w 0x17b42f485eb0bae 0x2fc03f85eb148e 0x23462c48d9c8213 0x32c616687831495) (w 0x27dc65bcc2d1371 0xd061a0874e9977 0x20d44258cb11975 0x285416687c50e6e))) (q (q (w 0x28546558a150a8a 0xb741d881470292 0x1d7c3b1827306d2 0x444e24cab8f1a) (w 0x199c30a85b108f2 0x18a44ad84130e9e 0x285464885e90b12 0xea44d384eb09d2)) (q (w 0x9cc6558f191682 0x4243c6875f0ec6 0x1fc2f585d7059a 0x1fc2f589e7017e) (w 0x1fc2f58a33017e 0x46c0a54109817e 0x18562f586748827 0x19d619d86670e9d)))) (q (q (q (w 0x2fc03f86150211 0x3fcc1df8ed680ff 0x25a44c0893f0bae 0x2fc51789f3059a) (w 0x42603f8a1113c6 0x12d62a284b51485 0x33a464180cb14a1 0x1f0440388cb08de)) (q (w 0x24fc40287c5183a 0x151451789691302 0x12d45a08a3d04ee 0x291416685d71852) (w 0x278c50880bf0212 0x28bc315807f144a 0x1fc05f88c900fe 0x26842a28b6a817f))) (q (q (w 0x12d61698c908213 0x291c51485c9158d 0x185412d89d08c2b 0x2f6c5e046158e72) (w 0x6143f480a29193 0xb6470b86090f52 0x2e5c6a1842d05b6 0x200c4638ae91bb6)) (q (w 0x245c48d889d1662 0x256e2e4854515ca 0x2b7c4348bb11519 0x2edc4c749a7958a) (w 0x23e46c549c59742 0x19c2eb8109096a 0x2682084c6150e72 0x151423e88f901c2))))))) (q (q (q (q (q (q (w 0x27440848a41177a 0x19c62a86150e72 0x38639c8a29017e 0x101c1b786931cd5) (w 0x24c452089f71372 0x185439c89d10212 0x38405f806718aa 0x365c5e687391452)) (q (w 0x2742070cd970c56 0xb4c79741098e72 0x245c598896c86df 0x12d62a285c90eae) (w 0x151425a8b6b1331 0x1d5c0488b4e896b 0x21402385c901e6 0x175c2a284b515ce))) (q (q (w 0xda452382c100ce 0x5cc0b484250852 0x2214198806702ea 0x21662a87990e72) (w 0x13ac1b4898500a5 0x41720b4ce3d096a 0x5a45738c6b0e3a 0x1d3c6468725057e)) (q (w 0x1e6419885d71632 0x17e428a85070a22 0x19c39c892f07ca 0x3222042cc55010a) (w 0x175c042866105a6 0x31542a2873900ce 0x279c4428739148e 0x291c39c84490e72)))) (q (q (q (w 0x1ce44f388850e72 0x2fc3158d970212 0x28a042cd9701c2 0x14a430781850306) (w 0x224c52887ef1f46 0x112c22287ad0f66 0x328c5cb82db05b2 0x227467088c71bb6)) (q (w 0x177c2f089171236 0xdc44ad85c915ca 0x28bc4b48981127e 0x278c4f98545144a) (w 0x38605f80851422 0x1b4c55481bf0759 0x2a4c0f48c3f0d52 0x33a470b80cb0192))) (q (q (w 0x2a14547846f1946 0x30743e08807118e 0xb4c40287e703ae 0x4c417d41698a8a) (w 0x260449f81688263 0x27cc5128a2f12d2 0x3845218f81147a 0x2fc4e68a1113c6)) (q (w 0x89c04b4169810a 0x25e3668695153e 0xda417b804307f5 0x17fc22587671406) (w 0x2bc2ae855f14c2 0x25c51b81310122 0x263c4da899f0666 0x212c3e188e91a3a))))) (q (q (q (q (w 0x201439b87e70f82 0x260449f82d3077e 0x15144f18a2f12d2 0x175c33685e10bae) (w 0x28f44f98a2502d2 0x28440708a431f02 0x25e04280bf139a 0xc844c788411c31)) (q (w 0xa340fd40e1830a 0x25a098c223043e 0x29140428a2f0c56 0x14643034097810a) (w 0x10c62c84a102f2 0x33a4230899f017a 0x23044538c1d16d6 0x2447ed843f10d2))) (q (q (w 0xb4c3e288990aba 0x3bb451e41698a8a 0x31b20dfca43144a 0x25f40b485370bae) (w 0x24419686650582 0xb4c3e288990aba 0x289452185c90a8a 0x29e451b41699422)) (q (w 0xbec0dc8ead1ce6 0x5341978c6b05fa 0x26d40f386490d96 0x2440df878702d2) (w 0x2264225855d1406 0x3f6c42188d91196 0x290c2e488690f8a 0x18ac5088545144a)))) (q (q (q (w 0x278c5178ea105a6 0x25c04280bf139a 0x2742042c085148a 0x285204bc0670bd6) (w 0x32da0a6c0670bd6 0x1d3443486631086 0x1e5c4fb89af05a6 0x53403385eb0a8a)) (q (w 0x6fe6d6875482d3 0x291c1b886a505a6 0x17ac0b48a4113ee 0x18ac0a6854500ce) (w 0x101c2a089ae829b 0x309c3c68a411b42 0x53412d878d075e 0x25c03385eb0bae))) (q (q (w 0x53603385eb1466 0x14ec3a78e3f1ca5 0x19840b4c7970b12 0x19c2f589e683d3) (w 0x163472b414d829a 0xb6e315836e851b 0x175c2a2836f940e 0x19c2f481e90bd6)) (q (w 0x28cc03385eb142a 0x22ca0f4c0670bd6 0xbe453c80a7047e 0x6e44848c6b20ee) (w 0x28ec4d084610d96 0x2e844998bc315da 0x2364465843f177e 0x35c43a789b9114e)))))) (q (q (q (q (q (w 0x162433a88690f8a 0xdbc31582d30d4a 0x1e6c82a8a471482 0x3dc451988850662) (w 0x17a42f585d703d2 0x3ba2033c0670bda 0x426438e41e98596 0xb8c31e436f898a)) (q (w 0x2d34847891685c7 0x285451485c920aa 0x11261f782ea87f7 0x28cc4fb862b07f5) (w 0x1ce44e88739148e 0x12d63c58e3887f7 0x2bb21fdc08507f6 0x233c44e820d0eba))) (q (q (w 0xe04352875b122e 0x41544fb8a410b92 0x28cc50a8971130e 0x131c348420d9452) (w 0x1316377824113aa 0x1ef4283c4c71ac5 0x48c10c805f0bea 0x13140928de48a2b)) (q (w 0x14561ed8514898b 0x19f455681ab14e5 0x26343d589bf1132 0x209443580a112ea) (w 0x18ac2a28a5113de 0x291a0d5c51f0d9a 0x4241fd8739041a 0xac0168b148213)))) (q (q (q (w 0xa8c384420d805e 0x1fd441c838e8a53 0x5747b1438f913a 0x18243f98e0b01c6) (w 0x17fe0c2809f18e6 0x30fc22280951c0d 0x18ec70c8ba109fe 0x233c3fa8b3111b6)) (q (w 0x150a04ac0c30a8a 0x181e366852517c6 0x269230acd831795 0x2902324c66711f2) (w 0x19f61fd866d8e72 0x19244c3838f1341 0x151410688cf160a 0xe3e23e81fd0c56))) (q (q (w 0x30c7058d5919d1 0xa8c2ff475b9342 0xc9c38387090bfa 0x17f420587f28bff) (w 0xa8c01f870b01c6 0x1f3453a87d90f92 0x177c0c28327013e 0xdfc382440b8bc2)) (q (w 0x17fc354840b0b96 0x18ac2a2820d19aa 0x102e2ef8185064e 0x17fe4668ac51905) (w 0x1f1c01f80e30fe6 0x102c3698a510fb2 0x6143ad85df0bc2 0x261c4d0809f064e))))) (q (q (q (q (w 0x18ac2a2820d128e 0x230c47a864903fa 0x1ce423e838f10c6 0xfe62a867d07f6) (w 0x2ffa1c7c46b1809 0x2ab46418b87050e 0x21e443b88cd158a 0x3b541c785df0bc2)) (q (w 0x8344a38987140e 0xfc143c62b0a8a 0xfe62a867d0e72 0x320c102809f1d21) (w 0x207441c8d39188e 0x151410688cf113a 0x2d521c7c1c70c56 0xa21fdc8691ada))) (q (q (w 0x8146748a510182 0x206c45388d903ca 0x29d43e687c907f6 0x2fdc354851f08da) (w 0x83430a8cd50e16 0x23d40e3862b0a8a 0x25d419282ab071e 0x15cc32281fe83cb)) (q (w 0x232c46a8b2d1042 0x29d4011860c840b 0x2f2c69c8c770dfe 0x79436986d1040a) (w 0x18ac2a2820d12ea 0xaac1c788c3038e 0x12441ff4023864a 0x185438586930c02)))) (q (q (q (w 0x2e5a0f2c2ab064a 0x1f143e083ff05c2 0x232c46985fd0c02 0x18ac2a28bcb1822) (w 0x29d2102c2ab064a 0x1aa437f8ccf204a 0x1b4c52882050d4e 0x8c2ef85e103ca)) (q (w 0xe3c43188c311ea 0x261c4dc83250556 0x18ac2a2820d128e 0x42401f828708fa) (w 0x28a433e8c550e72 0x8e39c8a330e72 0x2744011873913ed 0x209c11640238e72))) (q (q (w 0x42608e8366807f 0x79623684330c8d 0x44a102c46d1fc5 0x37ac52341139002) (w 0x21f424087dc841b 0x3fdc46b8ba2850f 0x28ec4dc8bb91726 0xe3e4fb8a471482)) (q (w 0x3914029811d1e45 0x216435c8bec87f7 0x3fd47a7440b83a6 0x102e20581d504e2) (w 0x102c219c74505f1 0x2f82205c39d075e 0x25642fc4481898e 0x13ac73d880b0923)))))))) (q (q (q (q (q (q (w 0x120626384810d92 0x3912300ca970d91 0x17e483d8469097e 0x4943008f511c06) (w 0x2140e984811166 0x9bc7fa835e8bf3 0x17e40ea8ead04e2 0x380c83d45f9810a)) (q (w 0x22cc09286010b66 0x39141cc84bf0902 0x90478883e28903 0xcdc05c836506c2) (w 0x17e424082f905fe 0x102e04280230816 0x29848348ff5212d 0x39347a58365023a))) (q (q (w 0x1206121800f073a 0x245c4678aa91465 0x313c1b48a470eaa 0x24c42d781231bce) (w 0x3c5434984e51542 0x6e40e781d1212e 0x8c20584810486 0x24c47a84481810a)) (q (w 0x36041cc839b14f2 0xa6c61d45f9810a 0x6dc2fc81f90532 0x8c20582430902) (w 0x9bc73a440b810a 0x16ca240cead03aa 0xbd425f808f12ae 0x102a2fcc1251c8a)))) (q (q (q (w 0x13c838440b8e72 0x185600683e30e3a 0x1852322c757148d 0x8c20580851016) (w 0x9047cc4615898e 0x185445946478dba 0x214011840b0c8e 0x29c066808e8c2b)) (q (w 0x23c4ab8a888cfb 0x11a47a84705824a 0x49433e870505ee 0x1ad425f8e9a88d3) (w 0x3f542348d811c8e 0x191c19a90950c2a 0x11a604280230816 0x398a382c545165d))) (q (q (w 0x2a2a385ce47097e 0x120433e870b0bf2 0x11a430a81251faa 0x8c20580850c8e) (w 0xd948638e4488d3 0x3e6436d800b0246 0x11a22fcc2430c8e 0x8c20585f90e72)) (q (w 0x1244496440b810a 0x13ac27281230b56 0x74c1fd8f2310b2 0x11a6042839d1b02) (w 0x1440268ead13d1 0x2162248cf2306ca 0x47483481d504e2 0xe7420584690922))))) (q (q (q (q (w 0x1d82234c0850046 0x3c8c6c382630866 0x102c23481251cea 0x11a60428023073a) (w 0x285451485c9148d 0x4f42f08ba88923 0x28ec2a08b931342 0x25c44c38a41148e)) (q (w 0x28cc4fb8fe5128e 0x151451487a30922 0xe3c519413d942a 0x11a409ec13d071f) (w 0x2e4c4a144698816 0x28cc4fb8a411372 0xe747a588590d26 0x102c61380850046))) (q (q (w 0x1ce4205813d08d2 0x11a64a88a46827b 0x2e5c0488a6705f9 0x1d4c48b88cf113a) (w 0x309c2348a470b92 0x102c19a8a290c2b 0x2854011813d04b6 0x274480467d8e72)) (q (w 0x1ec4c389b91342 0x328c5cb8d43088a 0x233c44e8b311bb6 0x25446aa8753122e) (w 0x28a430a83370b92 0x28cc5238545184e 0x8c09e825b0816 0x8e62a87390cfa)))) (q (q (q (w 0x156c16b82d51bbd 0x1d4a09ec89d1006 0x2e5c44e89171772 0x43c43ed425b8b92) (w 0x227c2268389070e 0x1eac67b85df0bc2 0x27c18e8ba516b6 0x18ac35286491342)) (q (w 0x261c520897f0596 0x28cc4e7894712e2 0x1514042834b13a2 0x28a450a8a470b92) (w 0x102e39c80231e32 0x21430ac78f1925 0xb8c4e846498046 0x17243a98917119e))) (q (q (w 0x28545238d5504b6 0x309c3248fd91452 0x291a12dc7390816 0xb8e011825b110a) (w 0x227c5428aed1481 0x6e417185c9172e 0xe4417d80910a7a 0x28545148331010a)) (q (w 0x2dea171c02304b6 0x402c3528b971602 0x28545148a2d1462 0xbec048888505c6) (w 0x8c19880850722 0x430212dc73904b6 0x16b435b83930246 0x2c6473d836f1ea2)))))) (q (q (q (w 0x2b9c4d042e38cc6 0xc6c1658a0f159a 0x18ac4e889b9038e 0x21452385c905c6) (w 0x151412d80231682 0xdbe5198a151452 0x281c44c8ae7154d 0x25441658b450f8a)) (q (w 0x309c52385c913a2 0x2d0450a8a290a8a 0x102e1b7802304b6 0x28c434e82cb1aa9) (w 0x283451089c71456 0x2d041b78c270816 0xdbe39c802304b6 0x43ba205c62b1359))) (q (q (w 0x17e417181d50d6e 0x3ab2171c3910a7a 0x102c5034649993e 0x19241b280b915ce) (w 0x1e64158853d05c6 0x2141c882fb04b6 0x15141b780230662 0x8e39c8a33142a)) (w 0x1d7a12dcb030ead 0x13ac22f42e3a1ca 0x117e13983ba86df 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,15089733908562725355524),(4,113261375897747),(5,113261375938718),(6,113262785314974),(10,129758010237125),(11,29319255323512129057988617),(15,106663500726409),(16,1117025214377279707),(17,1121522766086627540),(18,129758144454851),(19,918837140468826260),(20,145140366901257),(24,1049465171914481850),(25,106663500767378),(26,106663836401810),(27,109414427410578),(30,145138219417609),(31,1338782648789837784812605715562500),(32,13423018121),(34,11275534473),(35,13423149193),(36,76473302905768810835624082),(37,15089778950057228369924),(41,13691617436),(43,14942214005766452543494),(44,106663500832914),(45,106664373272722),(46,113812473921682),(50,927843789497942074),(51,5050889511737495192585731386548283),(52,382840057213919257),(53,1961687088985512111901137525291473169937474751491548954628),(55,65289853509026811628535944),(56,864779649745649816),(57,1080961229026328744),(58,633898146676441619514552549552),(63,9187514497032403763253),(66,1035951074296103098),(67,126033542186047456325828627),(68,106663500767381),(70,1269911),(73,11363464596172608577555),(74,4694456606478808658168300274733712297024421892),(75,616563661100768456125718102068),(81,10182836931263069331474),(82,10182981046451145187346),(91,1080978823360118984),(92,116558635663509),(93,16450920640837550181097934330513113092),(95,1035948325047058485),(103,10201784466),(104,10604445847),(105,10604437650),(107,14056855885013754486809),(109,199567937781810),(111,16711622709),(112,436884901942468628),(128,1396143375027322905),(130,8670983146620136554655),(132,986392784549527709),(136,475425196777588976188991881266),(137,14757800614821955338267),(151,8191340774156578226328),(152,70126183868677649702600840),(153,3925101312243646365339898694696243487249055748),(154,186922681638989),(156,11363613216609780801565),(158,1042465502581863159758189543428),(166,616563661100768456126120804404),(168,1008926177526521949),(169,10330604554030355259400),(171,927840490963058740),(173,76170812948735844625711162),(175,118478309418460561077829638),(176,129660762420795607546544150),(178,9187437914945064476808),(180,616566985905076360131951272117),(183,855787295844196525),(192,72846340934460285912662152),(195,3925396679996650583682331044983851143764574212),(196,10625756950164884652056),(205,1080969475564880040),(206,1008894837821505688),(207,1008911880453079196),(208,1008911880453079192),(209,1008911880453062808),(211,195720317820963),(213,1219984077616382659327567794560603259027141850935395645085730167898116),(214,17047691366),(215,3947868974940936232982),(218,15436439719),(221,792319407653467451461401509913),(223,4612172461068717097010),(225,14020669542274395758645),(229,10773132750418941878306),(234,94569275629730),(235,463924643997704242),(236,98967590576290),(237,594281343638898662748470952072),(242,1612349146650943555),(244,4612172461069388365877),(248,70126220762172394527023240),(250,8523323606392395554974),(251,126455112851618),(252,126455515512999),(253,126455515504802),(256,139101912670389),(257,3800398614490148839449),(258,196819964190787),(260,93700237423233158507462728),(262,114857324944339654165405749),(264,8191340774156578316474),(265,16644735059),(268,1058450378587398298),(292,136903493329049),(296,68726657818669),(299,2194800032385321308686015562851482927395126465505192361988),(300,8458334314571693918699694425063440),(301,37782326334113491792052244),(303,15680214383551335211049),(306,76169411041232688092774554),(318,6491123774564741343056225133461536),(320,1121523865665151129),(321,7859159740101682217107),(322,12986944728738600329247),(323,578493317627761946534930953163900851453958),(324,25692182694251661986512921),(326,75263934134594138394534024),(338,1603350193733214249),(339,13577366650333440614441),(342,11215908654132681343016),(343,11216124826914795126824),(344,9445854468161928601775),(353,14020088508102268690485),(354,1080987069898670284),(355,1342104578082299938),(356,1008921229322191048),(365,463922444169191483),(369,140754468823227),(376,77380440019383342457020585),(389,124834799207891881519792151),(394,479136349937748296679004279331625090727940),(416,633900564306647844700418277528),(426,11585118260682169860122),(429,1715931938080702534),(438,70125113998057619821199513),(439,130306356609221),(441,1603350193397932105),(442,1117015867520688213),(444,986402131472122012),(453,1541621604640814286542195166150660),(454,140204713058539),(455,76776087785534671073837224),(463,6863004037123065208978),(468,139101912703165),(470,255037108223340089959562477572),(471,140754468823221),(473,1135012671898730676),(474,14228742341),(475,77380144830871539288711218),(481,1080994217730908366),(484,14462598669197799194630),(486,139652205445189),(494,77380661380303428932599994),(495,113812339941562),(496,140754468716763),(502,33249260510078235318992904),(503,25692219556204164505796614),(505,911158025053377604821595922465),(507,98966247579705),(509,70730241040197231972810914),(512,1148557009375445211),(515,76775423657688928559104113),(516,7971828802781407846060460051922948),(517,56826302738914859434000457),(518,8302007725050973118649),(520,869294245764432020),(521,8080520668986196787347),(526,59157542099120179632244516997193400326),(534,188022797148227),(536,563009331411771418),(537,1157562006049824932),(538,1585320401322909727),(540,119860593516741),(545,31057991495132781406228438453275766704082016845828),(547,13135613073079688339529),(548,51177002013389432873733359235772841990),(551,11953868503918762827842),(556,112163609419970),(557,126457663258823),(558,977384485380456601),(559,9298226471827102138524),(561,188021387845654),(563,67103463621890689568555163),(564,139654890078317),(571,126457260597442),(572,126457663250626),(573,1080987069898670280),(576,8080516169785152913555),(584,1144052858851328093),(588,1076419691482259524),(589,574473699137817675431224557704),(595,42706500259053920180080908728505016473),(602,139104932995259),(608,1148538315395580050),(610,1148547112294113455),(614,788225053955530915),(619,3434429106416450869538842444045957745015308292),(622,195719647174733),(623,129661279064764051601571908),(633,13208364209366475874383),(634,1657386792527847503),(638,74961665957371558806225077),(639,188021991923734),(640,927837192025522216),(641,1711436585125814331),(643,71032583243129772234465454),(644,9445818463007429746864),(649,9445881505703953752254),(650,9408897943914652590239),(659,12396644407632502292552),(660,13577312605488510672943),(661,12396716473473078771788),(670,1121502422638174372),(671,9187383865151929393302),(672,1153058407294771353),(673,1612350796187099209),(676,15385584476995955048555),(677,1531274456545533971),(684,126034132639500296744484900),(688,462799306858620840592785710223284575977476),(696,1396161518982594598),(713,74961665934849711573115017),(722,12765709898993914953754),(744,176475978817561),(746,1947341606001797778061369811271684),(755,209529644796990139315000217110095594032806122173366276),(764,8892389109849510027427),(767,69293980547068557278989774466832269316),(768,9298240007367009075354),(771,4169450608248899772489),(777,72846562344933715607232688),(778,139104932602043),(779,13135396890949443747880),(781,42540184500305487750550506350929322120),(795,15385147558010427162674),(799,3615868118959888179236),(802,1711507513289703484),(803,8892389109849510027439),(806,1062978718233215141),(822,16712073328),(824,274855031287355650559623430148),(826,9445854480807251943593),(827,2892123),(835,1058467972920918175),(839,9445854489604955381913),(847,195720251088973),(854,13577366650333440778285),(864,138554573168874),(865,193132550251319538200571092998),(889,72846562295390820097409222),(890,112161730027669),(891,633902377990606257510164209823),(898,423388948212531220),(903,4888637661641823158758130237096132),(905,77078171670989887604744379),(907,927843789497966747),(909,8892398120349648748704),(911,8191340774156578275486),(912,9187564039927510868121),(923,237501088940082),(931,4612194981814089457705),(934,9445854489604955480217),(946,918840439607877802),(952,633893310382808795047899119790),(955,16040845503),(961,9187383865151929393300),(970,954876382378442836),(976,106663836426386),(980,14351864145614343290884),(981,3984938119419493122068),(982,14499438098204019703812),(983,1769969080590188548),(984,14647012050793696116740),(986,14942159955973048942596),(987,14794631044877875544068),(988,136351521906729),(989,4612194985665668808784),(991,3615976216347537866788),(992,3514709),(993,3547457),(994,227055728476210),(997,3252489),(998,14315015698961427202052),(999,1541621601013594069809542570573828),(1000,14610163604140780027908),(1001,193137990638882247014594314246),(1002,14942204997467551956996),(1003,932356736383549611),(1004,14351918195407746891782),(1006,14610172612439680614406),(1007,125731753507048062728749078),(1008,126034132481866612198375459),(1009,72844901930781155104465056),(1010,970579147049783329211019296774),(1011,233103042428978),(1013,3219733),(1014,3252501),(1019,3514649),(1020,3547417),(1021,3186971),(1022,77077728922101723442667667),(1023,15347943297296510533668),(1025,231453774987314),(1026,235302065684530),(1027,3514711),(1029,14698496159),(1030,3514715),(1031,3547451),(1033,3252517),(1035,633902377916765231972080976058),(1038,3449129),(1039,3481897),(1040,3547433),(1041,3186987),(1045,3383643),(1051,3416373),(1052,3449141),(1055,3547445),(1058,3449143),(1059,7221151909703515380625121229373458),(1061,3547447),(1062,3383611),(1063,927851486079336520),(1066,3416411),(1067,11843079942089057124372),(1068,139104060137653),(1069,1711436585126076507),(1070,17114677347),(1075,140204713058540),(1076,229254751731762),(1077,3219787),(1078,10441334570166161858626),(1080,3219781),(1081,3252549),(1085,3449161),(1086,3481929),(1087,3514697),(1088,72544035543945051993604208),(1089,3187019),(1092,76775644739347901361831989),(1093,927837191354384408),(1095,76776087785534671074001096),(1098,14610325754071686414408),(1101,2892117),(1102,3449173),(1104,27808430067875769167003673),(1106,1544788004811014176),(1108,194070111207449),(1110,34156102471269692228673609),(1112,1013432526403297454),(1113,139650997174418),(1115,136352462291090),(1116,2629947),(1117,8781708647058667856059),(1118,76775275948628348853485650),(1123,3514721),(1124,14056927944257194131529),(1126,3416421),(1127,3449189),(1128,9445854494552757969056),(1133,3449191),(1134,495452590168490054),(1137,3383659),(1138,3416427),(1140,3481963),(1142,1148557008100352193),(1143,927847088032825408),(1147,3481969),(1150,227055728476213),(1151,4543787174429467893747834472808596),(1152,59152836567704570843141095777907113990),(1153,6937317024745032777340859231633449),(1154,3800322046149255364649),(1155,130857655943341),(1156,1058466322244468931),(1157,1751945887061426180),(1158,1387144423317872681),(1159,117570913856781912274763782),(1161,2892119),(1162,959367887847751827),(1167,3578961118364252413977),(1168,9298240007917838893258),(1169,75264524673640661775818925),(1170,37782916629923850497703956),(1171,13624737989),(1172,76171182144862936817508547),(1173,92369177813049),(1175,139653010940079),(1176,9372026984762097533151),(1177,1612428320011780166),(1178,131957099831405),(1179,196819762864175),(1180,195720318378052),(1181,136353267695774),(1182,1603407919570575428),(1184,9445872513348911407301),(1185,34156213174254881468850217),(1186,3984960623671989674025),(1188,1585320400450560032),(1189,1004404981955256466),(1190,13355951675504417628234),(1191,896345364087651972124035006538),(1192,139653681225837),(1193,126458804101314),(1194,1080987070838218952),(1195,14966522007),(1197,309514632083017362537793937460),(1199,1085498367852232860),(1201,8892402629444485013660),(1202,9371932388826541416610),(1203,1008928922883293336),(1205,1144037465285173341),(1206,1540370720738754642),(1207,188022797156377),(1209,959372835851509917),(1210,3579091735398232530973),(1211,98966449619093),(1212,5192928279894140780315287355924666),(1214,918840439003750548),(1215,76775645018635407004860508),(1217,1153060609472340074),(1220,1544791303614152742),(1221,72846562344929316084162736),(1222,12544222866021097578525),(1223,170428664864793),(1224,105563317280821),(1225,9187564039925564424345),(1226,524947029589566522858597417010),(1229,70125667467950870230540424),(1235,1032497610029993780726429556818),(1236,136904298897604),(1240,1540287703718469705),(1241,119857573224594),(1243,1950086129193893913),(1245,1486237360290619461),(1250,423383449312124953),(1252,140204712927451),(1253,76774168707079781273452594),(1255,76775645018611214795644986),(1257,1148550411030372527),(1259,1396151622572613654),(1261,8486065282689391992892),(1263,4612172439626495467540),(1266,9298167936026860560442),(1268,616558220159672806966648078482),(1270,1585320401255964752),(1271,2292152470062705267505270049783812),(1274,842268249215500451),(1276,72846451614928575923609761),(1280,71637525696214962529476771),(1284,130857723322443),(1291,195720318345284),(1306,1071985916682657955),(1308,888906238059916586306639380516),(1316,959377234703327385),(1317,762647838073574096471553646642),(1318,3121509),(1319,76171477301774766407581764),(1320,14462598659850004201478),(1321,1582191371073917402547305542893572),(1322,255039224581416696507137130500),(1323,1711436585125814325),(1324,1711436585461358645),(1325,869299194237984922),(1326,9408924951216685138086),(1327,140203504918735),(1328,139104127639708),(1329,34156213174254881469112393),(1330,2271830445472209030955562512285702),(1332,3383607),(1333,210470662604424519479910858758),(1334,140204713017569),(1335,14124589081768713752801872549542674436),(1336,1062978719374139562),(1337,1612350796187099174),(1338,14499483139698522718212),(1339,9187564039927510933697),(1340,1071985916615409820),(1341,1139541013624758459),(1342,2810197),(1343,71637525768281353465749659),(1344,1148557009241342140),(1345,1396149973103820825),(1346,3481957),(1347,3984938122718229372978),(1348,122060489056403),(1349,986391685037809818),(1350,102765631471777038054629427),(1351,3481959),(1352,2941239),(1353,31132717844411217365565444),(1354,140754468577483),(1355,130306826412186),(1356,130305752391836),(1357,3121515),(1358,1630371791967707210),(1359,1630365194897940522),(1360,1071985917487964323),(1361,2711877),(1362,10330469444392132485142),(1363,12544929967996905627701),(1364,195720318345252),(1365,1603335349118509092),(1366,3383655),(1367,3800412123638958202905),(1368,11363757331797856657444),(1369,196819762864207),(1370,188023401308239),(1371,13209409044480025837647),(1372,140204713017537),(1373,195719982514212),(1374,13208364209366475857993),(1375,1711436584387829820),(1376,2924853),(1377,170980635459634),(1378,3416405),(1380,12101573075742717714500),(1381,227806659927713056307292815380),(1382,227806659927695040259314450457),(1383,2924885),(1384,3136315827835799674905),(1385,75264524646595421894131848),(1386,9445602263834016809135),(1387,4058747620859293802546),(1388,1148524020402397338),(1389,1400655222199984169),(1390,76473265913203121821540508),(1391,3416445),(1392,118761551667395),(1393,31132865413871204544430121),(1394,1711436584052072507),(1395,1121528811856863385),(1396,22817710085),(1397,77380144655278989221634208),(1398,1603350194404778020),(1399,1144036913785069742),(1400,2629943),(1401,118761551667401),(1402,139104396091548),(1403,76775276002675944039186584),(1404,113262516822174),(1405,2924841),(1406,196819494158374),(1407,196819964190790),(1408,3121493),(1411,633900564048289842678300090504),(1412,37782326334113491792052260),(1413,140754468479157),(1414,986392784549527699),(1415,197370726719580),(1416,12544168813477774123033),(1417,1558298803558899738),(1418,3800470677032324612118),(1419,12987016787982039982112),(1421,869297544769216676),(1422,77380144655278989020307616),(1423,1711436585461309493),(1424,1711436585461358651),(1425,1612349146651181129),(1426,14294753301),(1427,495455339551440964),(1428,89464679944441726964629529),(1429,5),(1430,3383639),(1432,3449175),(1433,1603328202158710820),(1434,1139516820946329748),(1435,77380144799411770624311449),(1436,68010047216050380687458440),(1437,77380661380308926490812592),(1438,9445818464106941382765),(1439,102266125508775),(1440,16980517057),(1441,38365611197765780921311502653806152128594427559940),(1442,3984960641266122113097),(1443,563012082405703748),(1444,4612172463818503004233),(1445,1153058409375531061),(1446,1711436584052072501),(1448,208915598762076),(1449,1540287703718445129),(1451,13134644792563941941321),(1452,12544200348022960726041),(1454,1441187618846318624),(1455,10920724722354997215240),(1456,11806353092075854364703),(1457,11806208971939237896224),(1458,188021991850009),(1459,8560293671679284551816),(1460,9150666053127594803268),(1461,441404446032224281),(1462,139104932995308),(1463,208915598762044),(1464,11474127033020337799176),(1465,55617265986638058636501065),(1466,1612345298024710185),(1467,16980082797),(1468,14295400517),(1470,8634080649623994278074),(1471,1058467972921122973),(1472,633890891461118785829641347225),(1473,1603340847549096009),(1474,959370086870974617),(1476,14899961931),(1477,13577312605488510935113),(1478,1035896640953155644),(1479,436899197338910793),(1480,486442641329111076),(1481,1144042955796766823),(1482,195720250826797),(1483,186923151433748),(1484,423385098243973145),(1485,12544200348022960726045),(1486,12987016787981905911881),(1487,186923151433796),(1488,188022797254681),(1489,13577312605488510672937),(1491,12986944728738600329241),(1492,3579091739247664177177),(1493,89464679908407982143356936),(1494,117111478493331),(1495,13135198799644706799684),(1497,463922444840378441),(1498,9445872513348911407290),(1501,196819964190755),(1503,4169446102448839475241),(1504,12987016787982040137801),(1505,1612349146651181097),(1506,1616842849465811012),(1507,1148554258247327935),(1508,7708172375834577044036901709504594),(1509,1603340847884443689),(1510,16711630906),(1511,9150544432846100299925),(1512,959370086870974611),(1513,2892073),(1514,1387144423384981540),(1515,1612350796187099206),(1516,1117015867520950365),(1517,3121505),(1518,4612122919274463854624),(1519,15975132595802635272200),(1520,76775645045663053291151562),(1522,14056689230934203318308),(1523,37782326334113491792052265),(1524,8781713157803979694253),(1525,14020381282763132608604),(1527,1541591888941272553707278082113540),(1528,139104060137645),(1529,195726291075170),(1530,1711436585461702748),(1531,4058747620860099182662),(1532,4058747620860099182665),(1533,616566985905053824539883282568),(1534,1603343596931948585),(1535,196819964190793),(1536,74962256307231159481466974),(1537,106389641527147772022104089),(1539,1657393389933281360),(1540,76775349807664434604990535),(1541,1891580569482674205),(1542,563012082002993225),(1543,1711471770639106140),(1544,13577312604387119996969),(1545,1603343596327903268),(1546,195724143591527),(1547,9150589483686318006429),(1548,11363464597822077575204),(1549,128657827389637),(1550,441404446032314418),(1551,1139543212782231701),(1552,128656686538949),(1553,633898145421887363423929630876),(1554,3800470677031989239849),(1555,15705358435),(1556,1148554259388391598),(1557,77380661380308926557708457),(1558,1396172513696243753),(1559,1396149973305196582),(1560,1121524415421202592),(1561,7707625167041995375460275823583236),(1562,6287802016356599351717242263961604),(1563,131957302050973),(1564,11252865191024542220294),(1565,1071985916682657962),(1566,4612194985665668546608),(1567,196819964190758),(1568,72846562326919315621159088),(1569,13209409048328652005398),(1570,119860995194963),(1572,557140121141952939102823506070),(1573,123156108107928),(1574,9408924974858399916207),(1575,1058450378654703779),(1576,129207516225741),(1577,139653010899039),(1579,1736788),(1580,60755311598650549368701076),(1581,846776247090618516),(1582,188022797328406),(1583,1062978717293699247),(1584,3121495),(1585,188574633525308),(1586,5050916748534385542200944821280920),(1587,139104395993269),(1588,9445818464106941358256),(1591,1711436585461702716),(1592,1116998272784769085),(1594,1711436584051974173),(1595,1603343596663513133),(1596,1067481766225600674),(1597,1058450378654703789),(1598,132507057873052),(1599,1139541563380416668),(1600,9445602264933326889115),(1602,65289410679062857581273236),(1603,170428463489049),(1605,77380661348776582005170366),(1607,77378373745326615895974041),(1609,140754468479163),(1610,129207516225743),(1611,65289410679062857581273238),(1612,9298082356639026282652),(1613,96717644530288698296016921),(1614,229255087276082),(1615,8633891473697612832933),(1616,12212041833064035303428),(1617,1531277205324841037),(1618,104575662488404121520398365),(1619,9445872496855834173626),(1620,37783101268515667889791026),(1622,4169428067158132744233),(1623,17114284090),(1625,1585320401457225760),(1626,15121510078609214046209153087049875460),(1628,973055027054585144357029019652),(1630,76775645036653103243051090),(1631,12544222869319833788441),(1632,34155954870293305429237833),(1634,15121652085187000624538223610226065412),(1635,139103993340097),(1636,1032507282617020698194937790505),(1637,14647124667723489001476),(1638,4605237288308995768375330607679298245719277572),(1639,118780540864369113610452996),(1640,12987016787982040137805),(1641,986400481130938523),(1642,1657386792662081613),(1643,12101424440460393652249),(1644,11031504262140027600902),(1645,113261375971486),(1646,93090424349583742737989661),(1648,231453775011890),(1650,123709353959620),(1651,869299194237984938),(1652,188022797279254),(1653,986407079945781434),(1654,1603340846676647972),(1655,94908868180439524536967218),(1657,4169446102448839548969),(1658,16644915299),(1661,255041340459950029028301619241),(1663,10441199443482421362692),(1664,37783101313559912447180873),(1666,188022796804115),(1667,9445881516150320775343),(1668,1540284404982235161),(1669,1715924790651093024),(1670,209464213725252),(1671,1711436585058967637),(1672,188022797279302),(1673,2810185),(1674,37782510954696409239478325),(1675,18776927656597554358921924727409786884),(1677,8458339264517798297546843941838887),(1678,11438098344855709638697),(1679,188022797180995),(1680,13577312605487772573765),(1682,683372221236001323004608028690),(1684,1711436585461260333),(1685,1711436585461309485),(1686,58337681405931763935813792),(1687,1711436584387567645),(1688,960756323050513461608871755780),(1689,1860047126156525638),(1690,12544168821175362166809),(1691,1116998264529788969),(1694,77379554490087314904653984),(1695,1878059875398467634),(1696,138554371817629),(1698,1603343596932210761),(1699,202317723713553),(1700,196269402898482),(1701,231454378967090),(1702,1121528812863496361),(1703,8744621485983115149468),(1704,9445746397715736567961),(1705,187473309876274),(1706,4612172461069723934770),(1707,14056842373115293614154),(1709,1342130966160039973),(1710,77379554359468630784540825),(1711,77380144857966262831554733),(1712,12765570287955625025562),(1714,8892344072205176938656),(1715,113261375897751),(1716,1396146674166259734),(1717,37782289553216984526004249),(1719,231452701007907),(1720,486442641329258546),(1721,1459212463790161989),(1722,77379554463061318086918296),(1723,11363640238757300838436),(1724,15532644931812305838116),(1725,7890624882221308542129837755727878),(1726,96718677547953526690521113),(1727,4169446090902021226537),(1728,1121499673456353444),(1730,15495544278082228994074),(1732,74962256289195869311664253),(1733,76776087785532469500395688),(1734,1153060606049755323),(1735,959370087072440473),(1736,17046896663),(1737,1540284404176830489),(1738,139650863153215),(1739,16711991398),(1740,231453775061042),(1741,209464213651524),(1742,9445818456959042003104),(1743,126457663250629),(1744,76775645036653104049225822),(1745,851279295821291666),(1746,29621708139352918277373974),(1747,1711436584052072493),(1748,1008928924963709084),(1749,999919527021469868),(1750,209463542431794),(1751,1724175665335251888982071854546948),(1752,14124447072712326717601454937149063172),(1753,1535780805556273184),(1754,554662426678488025538321612936),(1756,93091309811315878329204756),(1758,89464679908407982143356964),(1759,1751954682080706564),(1760,1085497268340482223),(1763,71938096822548198619160739),(1764,122060489056415),(1765,7969853728537095381128),(1766,188022797254687),(1767,382846104058011673),(1769,11474437796240113967145),(1770,1711436585125978189),(1771,463922444169166901),(1772,9187564034978299257016),(1774,9187564039927511056585),(1776,170428664815647),(1777,170980971003954),(1779,1144045709878091934),(1784,1148521271623278762),(1785,13577312605487772540976),(1786,111225344864155832655814697),(1787,1531292598890307604),(1788,1711436583985127484),(1789,1139513522209980564),(1790,188022797279257),(1791,13577312604388932247600),(1792,3121473),(1794,129758144454863),(1796,188022998654998),(1798,195717969240100),(1799,3984960626420970070057),(1800,1540281106044280857),(1801,188022998655046),(1802,1540287703919845449),(1803,12986944728738130567197),(1804,1261038684137005076),(1805,8043739782374401204373),(1806,188186834760201105790816354310),(1807,9445602264932790018197),(1808,103373488123058029636821012),(1810,9334926305739763105938),(1811,851282594758877330),(1813,64382716206256697879199880),(1814,7859218306689590853778),(1815,130305551278274),(1817,8892344072204908503200),(1818,9445818456959444754633),(1819,15532464787827211018276),(1820,140754468872379),(1823,136901614280841),(1824,1148547663123669167),(1825,1067465274222354596),(1826,112162871140533),(1827,918837140670292132),(1828,1062978718233223331),(1829,1630365194897940554),(1831,77380144857966264442167465),(1832,8781713157805858996423),(1833,70126184012814281074090120),(1834,118761551470745),(1835,7969822190145497145480),(1836,3615931167705135464473),(1838,2924887),(1840,574473697957081921931403608200),(1841,120410080764051),(1842,14020088508102268952661),(1843,14056711752231344865312),(1844,94909827262577441050689562),(1846,1711436585126027349),(1847,14462751801482010001480),(1848,74961665934850261261656211),(1849,195721459228708),(1850,986391685037899923),(1851,1121528813467713737),(1852,140204712927420),(1853,129207516225731),(1854,563009331411722281),(1855,1711436583582310429),(1856,11363757335096391540756),(1857,140754468872427),(1858,70124486750212318741995656),(1859,117269973957713831009583108),(1860,103366442524709),(1861,1878102211830980715),(1862,12986944728738533384224),(1863,1148531167496462499),(1865,229255422951492),(1866,229255422992452),(1867,959372836119945369),(1868,188572821504050),(1871,1396146674367512598),(1872,140204712665269),(1873,75263602201309745218134152),(1874,1540287703919747097),(1875,7859218298442515480729),(1876,117111478493332),(1877,1071986469458370723),(1878,11476992165),(1879,1616823055907340310),(1880,15348114446727740964889),(1881,1711436585125765173),(1882,9298276034515497943100),(1883,959366237774971033),(1884,11363577188362316300313),(1886,229254349103172),(1887,1387177409069359140),(1888,1396148323836280854),(1889,1540284404378230854),(1890,1035941175671111782),(1891,14020507397294648033377),(1892,131405465313438),(1893,70125113957525223174881433),(1895,70125667485961969869537416),(1896,574473699432992604957456220296),(1898,4169428084752600703049),(1899,17115798354630369074304859490714959876),(1900,4543794602070552273357612181078166),(1901,5152286700545276938076909480935506),(1902,4169446102448839639090),(1903,1148547663123570861),(1904,131956429430987),(1905,11806479210458210852889),(1906,633893007081312119729128022171),(1908,4612172461069388365874),(1911,12483723315),(1912,486445390779555913),(1913,495455339551465540),(1914,495455339551563849),(1917,151103151426616674620679737151574912401412),(1918,9298023808193998921884),(1919,13356212885382383886434),(1921,136352327262267),(1924,10810089283462109380612),(1925,96718677764131257546375213),(1926,140204713009345),(1927,819548647207832387062027304964),(1928,14698406047),(1929,72845197051658138817970329),(1931,864779649745617045),(1932,139104932946113),(1933,8707921659766498492578),(1934,14020642490993509113948),(1935,1013427027838517396),(1937,8633923006041897058458),(1938,1067456477927940244),(1939,11363487116369768685587),(1940,103915929772194),(1941,7859141737248313286809),(1942,986399931912011934),(1944,563010433741979690),(1945,139104395993275),(1946,74961259993876903796998308),(1947,140204713058491),(1948,145655974592827369775372087065332959723524),(1949,9150593983987880329397),(1950,139101912670395),(1951,112163139592379),(1953,1058459173606678686),(1954,1153060609002791125),(1956,140754468872373),(1957,1121499673456353443),(1958,3568273055513280451850332952877958728884731908),(1960,1058467972921122988),(1961,112163139592373),(1963,1067459227311104173),(1964,72846488553457668425375913),(1965,56826302738952798155849876),(1966,123709353566356),(1967,1080961229026295973),(1968,1878069771338784859),(1970,864795043109781656),(1971,9298276034515498999868),(1972,9408924972110560370878),(1973,103371644034197779305365586),(1974,633898146676441610717519790248),(1976,139651802579102),(1977,96718677547956825762471968),(1978,1148557008301703387),(1980,58337459986447837324140680),(1981,114857251139427585899315380),(1983,4169459615445604016169),(1984,140204713058485),(1985,70125519893996081396629640),(1987,6936804533563641110676),(1988,9371900806447699099698),(1989,8560212598639050645640),(1990,128657558904986),(1991,72846303896839356083912840),(1992,2974055),(1993,31133455799765102011908146),(1994,508965587268436018),(1995,1144019871287533726),(1997,8892402629446632571036),(1999,4442372646602786243497146228965522),(2000,1873633794629025845),(2001,4612194981814492168239),(2002,139104060276923),(2004,999919526887252140),(2005,64080005230591513344573586),(2008,12544930007587377619012),(2009,8486285993711320203427),(2010,109415978015841466134126690),(2011,441404446032314427),(2012,76775275858543159280541754),(2013,76776087785532468694941754),(2014,9408924968811824349392),(2015,5152326321881675633140641572356259),(2016,15643955972774793412667),(2018,1612349146919657510),(2019,534854176828936405283429826696),(2021,129758144225455),(2022,102265185853589),(2023,1144037463138140328),(2024,4827755765672994872631162500858019),(2025,77380661380311125581226160),(2027,860290344910356643),(2028,138554573144173),(2029,3615976216347537866802),(2031,623987975572856566946932818075),(2032,117111143178397),(2036,1711499815500619836),(2037,1053953926456688786),(2038,4612172441275964235802),(2039,1116998271979683897),(2040,15237924896088834007138),(2041,136352327213109),(2042,5152326321881675633140641840980141),(2043,1612350796187099177),(2045,123709756268698),(2046,122060489162949),(2047,9371981877839135318084),(2048,117111143178387),(2049,8634076146023091626146),(2050,2089328378258794144120633433391108),(2052,8080597253820570157202),(2054,959377234703319195),(2055,71939388288306286689861830),(2056,1121502422705283220),(2057,105563922063512),(2059,9445881516151193452734),(2063,1540287703718445123),(2064,120410080755861),(2067,589330793994154389098380648603),(2068,986400480124199067),(2070,9150512908747482054802),(2072,8781713157804248031390),(2073,8892389117548641870029),(2074,1013432526403125411),(2075,131407344656581),(2076,8670956115124821655739),(2077,136352328220729),(2078,846777897163530409),(2079,1607853793696243765),(2080,129207717552335),(2081,8781713157804113813660),(2082,2031847),(2085,779216205366214819),(2086,589330793994095836804391616658),(2087,9298010295745849467036),(2088,118761551274137),(2089,633893310419657238951633584304),(2090,17047388243),(2091,120410080534679),(2092,114857103313210187050737723),(2093,114857324944418279247052986),(2095,918840439003750564),(2096,13577366650333441122352),(2097,123709353795737),(2100,75263454537274165730443410),(2103,93095774477390448622878779),(2104,8670956115124821647541),(2105,113811936993429),(2106,1053962722549907605),(2107,1121524412467937428),(2108,76775645018617813073723452),(2109,76775645045663053291045066),(2110,5192893616666457123424463413010607),(2111,231454446280772),(2113,139104060276917),(2114,8892389109851255054537),(2115,1013430326239125663),(2116,8670956115125022998715),(2117,9150512908198666002586),(2118,9150584980087563051182),(2121,140754468569269),(2125,8707921669113622519971),(2127,77379554359467530467483801),(2128,71335294173751263377039523),(2129,8892393622247377756318),(2130,64080005230591513277464722),(2131,64080005230593712703373458),(2132,842274297536159913),(2133,72846082535913770909540521),(2134,1540287703718371353),(2136,1873531533605093414),(2137,186926976696405),(2140,1860040527677186101),(2141,846779546028302490),(2142,108504708255088173711245348),(2145,8892389109847899226268),(2146,1153061709319774427),(2148,117111478722713),(2149,633893007081312119729866277033),(2152,7527118359970660556956),(2153,1139513522210029631),(2154,9335110950575706284185),(2155,1035948324577435847),(2156,139103993036956),(2157,117111478845593),(2158,8670956106328527184019),(2159,8634062623128440471701),(2160,8634062633576015757464),(2161,7220805245081456353340006162628614),(2163,986405429940093114),(2164,1153060607526346933),(2165,10625756950164750401559),(2168,1914091971288031279),(2169,117111478526105),(2171,9445881514500852031647),(2176,77378373754329416634466457),(2178,9445746397715199697053)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2467373 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28ea148c2910441 0x28a45208a07115a 0x268a324cc271466 0x76a33ec319063e) (w 0x139c162470b99b6 0x4c2162c4a50946 0xda431f41d983b2 0x2814225815a8e3b)) (q (w 0xb2c67d475b9426 0x1ece85d83648ebb 0x42f23dec1fb0441 0x24cc18d81c70596) (w 0x13436447db9372 0x2c3c49947f5809e 0x163403848019482 0x2a54312861f210e))) (q (q (w 0x324c1d08f3d09d2 0x20963c687630ebe 0x141e02f80610a0d 0x48c544821900b1) (w 0xc6412d42198a0e 0x48c7fd425b8596 0x28cc77a8a068a0f 0x210673d88b2904f)) (q (w 0x280462f826f1f7d 0x41047a888410016 0x37244478a890b56 0x3ae2420c023104a) (w 0x22244e848858596 0x3e4433c48899476 0x22b60208222911f 0x2d5a46bc78d05c5)))) (q (q (q (w 0x281c5208b531cba 0x28545238a3320aa 0x8c42085d711ae 0x210642085d71b42) (w 0x23e63cd833d160d 0xa3619e81990519 0x53404b806713cd 0x8c420806780fe)) (q (w 0x25e7d4805a80ff 0x536544823d0466 0x210631290130b59 0x28544e88b991341) (w 0x2566147872c925b 0x33c0bb818b04c9 0x37c4e8418b9512 0x2616283802281bf))) (q (q (w 0x21024ccc45f06bd 0x1a3c4c28f710a66 0x8c03f87970cc6 0x87408e8efc930b) (w 0xa5c764836706be 0x5ba4d2c05f00c6 0x26b608e805308be 0x26941788c690b5a)) (q (w 0x209a4d7c2b70cc6 0x3ccc4d7495192a2 0x1e5c331868f0082 0x26be03f89850046) (w 0x8741388f510d8d 0x379c7cb82f118d2 0x1a3c0208f33135e 0x17c01187970cc6))))) (q (q (q (q (w 0x26be03f8985056e 0x7bc0e98a89012d 0x26bc19a82210446 0x1a3c0208985056e) (w 0x8c03f87970cc6 0xd9c1208d40812f 0xbc463489ad04ca 0x1e5c15b8663134a)) (q (w 0xda449649859e66 0x9c4029811d06ca 0xa541788c69043a 0x1044c28de71f2e) (w 0x17a42f68f71056e 0x198c34780970bae 0x87603f80230f2e 0x884308829b0e59))) (q (q (w 0xadc10e83350e9e 0x25c2f485ed1ee2 0x1e5c331868f0082 0x1bea04bc07f0046) (w 0x55a10ec0610432 0x140442787951b9e 0x17b47b841579116 0x2dfc63e42f18bd2)) (q (w 0x1bce23b86f28c23 0x31e454c80130016 0x21042c6861e8df7 0xe0433e875c8f2b) (w 0x281c4fb89d11372 0xd2c3ad8a33142a 0x8c03f8f33012e 0x210613889e88ebb)))) (q (q (q (w 0x3dc23cac7970f29 0xbc43ca85330a0e 0x31f23cac02300fe 0x35044cc41098212) (w 0x904084868a909f 0x222e1208c3a8213 0x4740928ead20d1 0x28ea496c36106be)) (q (w 0x261650a8a0713b6 0x281c57b83370815 0xda45198a1520aa 0x25c3238a47130a) (w 0x8c79987950eba 0x186c6a6409780fe 0x102205c7970676 0x1e5c3318bfb0d1e))) (q (q (w 0x17a42f681568c37 0x14cc30887248c8f 0x1d76323821902ae 0x1bce7d484b70de5) (w 0x1cb439282bf0d8e 0x33c62481570a66 0xa043238a890eba 0x8c30d8f330f2e)) (q (w 0x1e5681990888ebb 0x1c8639085ed0519 0x11dc0cb870f00a5 0x248c00a8fa90c4a) (w 0x1bca0cbc5330f2e 0x2654506447780a2 0x1bec23b87648de7 0x31240ab81971a82)))))) (q (q (q (q (q (w 0x1c843238a89019e 0x186c023875d0f2a 0x1fc0118f33012e 0x270416586f288ef) (w 0x55c36d89510de7 0x1d6c3908647043a 0x11dc365861b008e 0x8c79980970696)) (q (w 0x11ac3ed421d80fe 0x11de5198a0713a2 0x11da14fc225053d 0x1bcc0848477984e) (w 0x8c30d805f1326 0x42603f8097043a 0x1bcc08486dd08ed 0x87402f89930c36))) (q (q (w 0x42603f8023012e 0x17a4396840f0c49 0x18440cb821d8a66 0x191c37984770db6) (w 0x186c023872102ae 0x1e5c08483d1079e 0x42604b807f0046 0xa0447c8663008d)) (q (w 0x3ab4331840a82af 0x55c02080b906ca 0x14f41c8833105f6 0x8c03f80970212) (w 0x86203fc02300ce 0x14d46ba40978bda 0x1e343b183a11e7a 0xbc441241098b12)))) (q (q (q (w 0x129c81a81fa82af 0x10c347833f03b6 0x55c7dd80230cce 0x55e1a5807f0046) (w 0x4242f681230315 0x11c4796900e8317 0x3d9431041978a5e 0xd84809862083b7)) (q (w 0x3dc42f4852f03b6 0x1fc0ab85890316 0x19f44a241578046 0x28cc4fb89d11372) (w 0x1d7c2a083690d26 0x8c03f878d0ec6 0x394c30e8e568317 0x199c021868f067e))) (q (q (w 0x62c7dd81db8b12 0x18c1a5807f0046 0x179a0abc15700be 0x23dc3fb8c7709ea) (w 0x174c41d883d150a 0x22844428b99089a 0x1a941c082cb0512 0x291c4e889a107ee)) (q (w 0x251c4c38a4113ee 0x17ec2cc81fd1466 0x55c0848a1508fa 0x4247dd802300fe) (w 0xd2c03f802302ae 0xf8c03181da82af 0x1624021833f1b96 0x26841c080688317))))) (q (q (q (q (w 0x291c50a89f713a2 0xef403f80230212 0xd5c54b406982ae 0x1e343b1875f1e7a) (w 0x55c034818b1f76 0x1a61a5807f0046 0xcd43a7878d148d 0x2372084c5890cce)) (q (w 0x1b2c2308a3320aa 0x3dc4275888b093a 0x3d44820907b0bae 0x25c0288535097e) (w 0x8c2c4866720e2 0x76e25d84ec82af 0x127448b843f20fd 0x118423785191866))) (q (q (w 0x23644798bd70e0e 0x27dc51d8b931d16 0x3f6451989471482 0x11f42fd810902ae) (w 0x199c19a874f0f1a 0x1a4011807f0b12 0xf8c2f68f508213 0xf8a0abcfcb1fea)) (q (w 0x12fc36442198a0e 0xa5410d869103a6 0x86414e828f0532 0xe40a9421982ae) (w 0x7741508a550442 0x13fc102906105ae 0x23cc4b68a830626 0x1fcc42188a711b2)))) (q (q (q (w 0x2e4c1908e8b0186 0x29044fb8a3b1342 0x28cc82a8947130e 0xef40c58219148e) (w 0xcd43a7878d0212 0x8c03f85890cce 0x18cc33d410980d2 0x426c01288b282a7)) (q (w 0x22c20c5c4bf1cc6 0x28d44598e7b1116 0x26e431589430d96 0x1a4c5198a4113ee) (w 0xe3c25f8e630316 0x8c496839d1c8a 0x1a420c5c10900d2 0x421c6f383e3052a))) (q (q (w 0x43744204219897e 0x86472286c9009a 0x55e01188d702ae 0x1e3410cc39d0ec5) (w 0x4240c58157071e 0x1cb2034c02300d2 0x198410b8f710dba 0xd0407888d08213)) (q (w 0x17a4729810901e3 0x1d3c29d80971cee 0x162403486610f2e 0xf8a04bc02300fe) (w 0x17b4084cde712b2 0x1e5c29d80971cee 0x8c03f80690cc2 0x1cbc14b884e812f))))))) (q (q (q (q (q (q (w 0x198410b8f710e5a 0x17a42f68e5301e2 0x1d3c799853b1cee 0x162403486610f2e) (w 0x25e04b802300fe 0x4242f681670c4d 0x5a42f48ddc81e3 0x198429d80f1012e)) (q (w 0x1fc2c480690f2e 0xd2c7dd40698046 0x324c03f85890cea 0x25e01180690f36) (w 0x3ab40cc80b906c9 0xac47af842b05f6 0x25c29e83910662 0x1e6c03f85890cea))) (q (q (w 0x29da04bc02300d2 0x2b9c3308c650bd2 0x8c03f8069012e 0x3f7a033c02300ce) (w 0x3f441af836704d6 0x1e5c331868e80d3 0x25e2358dd680ff 0x3c6333833f1d95)) (q (w 0x2682084c73900cd 0x281c4e889b915a2 0x3cb42d54157942a 0x5da0b3c06300c2) (w 0x3262067c0cf0346 0x1adc3454169809e 0x2a9c50a418b8476 0x29045d189b88347)))) (q (q (q (w 0x274464389a0842f 0xa3e39d81088513 0x2dd214cca951cc5 0x79c19180c31d5e) (w 0x368c2b642f188d6 0xd5e87487631282 0x15921b1cda306c5 0x41bc4ee438f9282)) (q (w 0x2a0c57881ba8743 0xbc439a82028377 0xc3c5788f728407 0x103e19a90a88817) (w 0x183223bc9270d21 0x174477144a79226 0x267451189e109eb 0x141e061840a89ff))) (q (q (w 0x2b7c5988eb112dd 0x3b2414845d1922e 0x32b403242918e16 0x18ac10140658a02) (w 0x179e0e0890a8a03 0x71c51c45ed8f9a 0x184631582cb16ea 0x5160cf81450ad1)) (q (w 0x18762f986ed1175 0x15a2313c8cf15d9 0x295474f46478122 0x30c23180c31b26) (w 0x96e1c0825a8d6f 0xb12376c693142d 0x51472b46f39b3e 0x28fc27f89f0828b))))) (q (q (q (q (w 0xfe60c183f889ff 0x273433e8c711249 0x1a74521467d9486 0xb24394470b946e) (w 0x1c3e73885648593 0x27ca390c77d1e89 0x290c4f1875b8862 0x28f43038a2e8ebb)) (q (w 0x1d965018a37144a 0x36343b147959fb2 0x28f434a87648fb7 0x1ce439e85eb146e) (w 0x21063c08ca6904b 0x10a2427cc371a9d 0x2e02450c425209e 0x3a3c1af48b19ea6))) (q (q (w 0x192a45dc00b047a 0x34cc338c5790ce2 0x24442208b3111b6 0x31c452b8eb5122e) (w 0x290c4c0893f139a 0x1c2c2358a370c66 0x19c2468c9f3145e 0x229c46c8ef31a3e)) (q (w 0x24fc79d8259087e 0x28bc23586331302 0xae403a46719406 0x234246ec6e50f0e) (w 0x28dc501870b0ce2 0x24ec1ec88dd1486 0x1cf439c85990042 0x17ac2fa85f30bae)))) (q (q (q (w 0x3cea338c8250e42 0xdc450188d11ece 0x290c4f188dd13e6 0x1cf439c80211276) (w 0x17ac2fa85f30bae 0x19c633888250e42 0xeec0b482b30591 0x4740a6835f08be)) (q (w 0xb26372806307b2 0xd661ac8a990ecd 0x2a74340813b1df5 0x2282412cb6f0d3a) (w 0x159408b897701de 0x1b8c38b871f0ada 0x1e1c39085ad0ef2 0x1ce479d846701df))) (q (q (w 0x363a233c6710b5a 0x74c11148a1862e 0x35436148f9857a 0x18344a489770bc2) (w 0xa8c00b8f3b0ada 0x11fc6f98df5087e 0x236c43f88c711ea 0x1a6c34c83ed11be)) (q (w 0x25a43b2846b0a86 0x289429286331302 0x28bc51e8a370d9a 0x16b447689f31406) (w 0x1cf439c83e10efa 0x378466c42a38ce2 0x2c8c34086d7045a 0x211446d88e9034a)))))) (q (q (q (q (q (w 0x245c48c84ef0982 0xb2452b893b04a2 0x249c79d870b139a 0x16b454484a90246) (w 0x26044b486710b56 0x290c51786331406 0xa8c3ca8021146e 0xd2c39c89f30e7a)) (q (w 0x294428e86048593 0x8a411587ad02be 0x231c1aa8e69086a 0x246c2a78551109a) (w 0x24fc78e81111222 0xdc4512898112d2 0x278c4e682cd13e6 0x29d40af88d08223))) (q (q (w 0x1c2c7f682510782 0x28dc4c08969127e 0x173c4e689f31486 0x16b407f81110b9a) (w 0x18cc5128a030ce2 0x290c39e8a37145e 0x1ce416489e30546 0x19c439c84fc8223)) (q (w 0x1b8c84641118222 0x1e1c4e983d30ef2 0x2cf47f6415f8e72 0x40dc61083bd0a0a) (w 0x16b423380ff1916 0x274c0108a430b56 0x4440af89e30f0e 0x19c439e82a30f2a)))) (q (q (q (w 0x8a639c89cd0e72 0x138c2b488b10b2d 0x16ac2d68f3b20ea 0x4443c3815f0452) (w 0x1ce439e86710f2a 0x22e464d41118546 0x404a114c9cd1cd2 0x16b47de86250b02)) (q (w 0xf6468342a38f0a 0x14e429984cb1e5a 0x48c2d587850546 0xf1c52a42c98b5a) (w 0x1b443258a8306ab 0x310c39887350aa2 0x11ac0618b6508c6 0x1a5c44785428783))) (q (q (w 0x267a1f6c6330d9a 0x2114311898f0b02 0xd4c37288510e2e 0xdc416983bf102e) (w 0xb2429989e31842 0xfb451e87850546 0x28dc5178a4313e6 0x3dd439e87391406)) (q (w 0x16ac25485ad01fe 0x3542151c6710222 0x87461042c98b02 0x1e242d588170ef2) (w 0x14e485586f488cf 0x1dc42b680ef136a 0x1b8c81b877305e2 0x57c4f1846705a6))))) (q (q (q (q (w 0xfb451e802113a6 0x28dc5178a430c66 0x1e24164899f1406 0x16b439e87390546) (w 0x4442d584a91eea 0x298482140ef8ce2 0x12fc05480b100b6 0x159448490210b2e)) (q (w 0x2a4c32541118ada 0x347c2bc86d10e62 0x2ab45968d3316a6 0x3c2a0afc46b10ee) (w 0xf2151cd2b1c02 0x5c3e4840b0186 0x17342e782a314ea 0x24fc4e68d151fe6))) (q (q (w 0x27cc1df8a431302 0x36240fe8f3b05a6 0x11fc21f81111486 0x14944f1815f0906) (w 0x28f426286ef08d6 0x280c6148a25145e 0x175c077893f1302 0x17ac39e85f308b6)) (q (w 0x1c3c2b640178e72 0x57e14587288223 0x446851811100b5 0xffa151c76b0e59) (w 0x3d6415089b51a6e 0x27cc28c86030e52 0x18f40e485ec88cf 0x31f47e0812b150a)))) (q (q (q (w 0x2a141b944e38d26 0x44434984e31f82 0x24fc484862b183a 0x280c235898112d2) (w 0x2a1450b4111859a 0x2eba271c6931f82 0x21f423f85191eb2 0x139c7ac44fd950a)) (q (w 0x233421f8459175e 0x3c74233847f10f2 0x9427e88651232 0x28bc501802109c6) (w 0x278c4e689f306e2 0x116c4e68111087e 0x280c23589e3144a 0x139c0af4111945e))) (q (q (w 0x9449384590d1a 0x44479d843f09c6 0x1c8452185f50bae 0x30a4517871313c6) (w 0x5c36c873d0042 0x1ce407785f30bd6 0x53c06c87d2802f 0x18d40eb40d98c1a)) (q (w 0x15e436880d88223 0x246c5988d33118e 0x120c58f89171222 0x149468a85cf08d6) (w 0x1b44487860c81b3 0x34cc4628d310af2 0x21dc43e8adf165a 0x3cec4e6414f90f2)))))))) (q (q (q (q (q (q (q (w 0x53c23f80d9087e 0x25a449f83e70bae 0x5c7868a431302 0x13144f1846b04ee) (w 0x1cf451780ef1852 0x280c2f58a250a4a 0x8446e40d98e72 0x1ce461480d9147a)) (q (w 0x5c2f585f30e7a 0x3667fe871e802f 0x2fc20a7c4d908fd 0x1da4813415f8d76) (w 0x409a0ebc11714c2 0x16b425f811718fa 0x24ea233ce7b0b56 0x138e30e84838a2a))) (q (q (w 0x13f60778739098a 0x36627e801701b1 0x108409783391f65 0x31fc13682710f4e) (w 0x5b4813877914f2 0x3cec02f84fd0e2e 0x14c11c873d00c2 0x22dc2d584bf022e)) (q (w 0x39ec39c85ad0242 0x36e208bc0ef002e 0x1d9c23f809106d2 0x290c41b887f0ada) (w 0x2ffc35288d911be 0x45c365868314c6 0x3cec23589cd059a 0x5c07785ab1ffa)))) (q (q (q (w 0x289429284fd13c6 0x18ac06c8a03147a 0x45e39e8739145e 0x205c218878913e5) (w 0x13f44f18ffd0d4a 0x290c2d680ff147a 0x1ce408b80171eea 0x1ce449d86ef0243)) (q (w 0x2ffa28ec0ef14be 0x1a943658fc1151e 0x28bc51e89e30242 0x1cf47ba8a431406) (w 0x17c3b887890e72 0x314452f80b70a3a 0x5c08b80ef09fa 0xf543778778822f))) (q (q (w 0x1b6423380d88243 0x5e0778017022e 0x115c272900d0b61 0x3be3b590e881b3) (w 0x395a08bcbf31c59 0x159a20ac4150836 0x147605484fd8b0a 0x15e602784571c59)) (q (w 0x17b633580450941 0x181231ac4730879 0x254a335c4d909aa 0x80479246718876) (w 0x179c85c4683a106 0x9cc36245e78c5a 0x43a43af876301b2 0x16144bb836281b3))))) (q (q (q (q (w 0x26ea1b1c5650ada 0x391445d44f989f2 0x35cc55189ba8d87 0x5c3b580d88e1f) (w 0x23a448c8b6e81b3 0x12a41b0868106d2 0x2c347318125044a 0x305c71647178c5a)) (q (w 0x3cc411283628ecb 0x290c38b801718e2 0xd8e39c8a3d0d2a 0xf6438b8765002d) (w 0xd8c39c86951852 0x290c39e8a2f0d9a 0x1ce451e8c2907b2 0x36639c8a3701b2))) (q (q (w 0x19e4306870307fd 0x20dc47488c710c2 0x614176883b107a 0x267c254836b064e) (w 0x1614048902113e6 0x5c5be856d1082 0x28dc4f182cd0bae 0x179c43743638e72)) (q (w 0x1b3469081e5089e 0x24fc5178b8d0c7a 0x28f434a862d12d2 0x236c47b873d06ee) (w 0x245c48c8911119e 0x278c1b18a431ef6 0x5c23e855701b2 0x28f434a862d144a)))) (q (q (q (w 0x36639c89cd146e 0x9bc52181f51719 0x14c45d83691e7a 0x17cc731811d116e) (w 0x3c3c25841e58bea 0x23cc4a6815319aa 0x15442a7846f11c6 0x1b3459388cb119a)) (q (w 0x1cf4517863b1ae2 0x3e340f289e3059a 0x28944b4893f0b32 0x28dc51e86950c5a) (w 0x114c21f8739139a 0x36460d801708ae 0x14c0ed88b681b3 0x3912137c233047a))) (q (q (w 0xd9c1af85a909da 0x23cc383851904de 0x3bc52186c104b2 0x30a44c0859907b2) (w 0x40047f086950c5a 0x28dc51e8a2f0d9a 0x34ac3e7426f8e72 0x3bc52185031a5e)) (q (w 0x24644798cd50e12 0x17b447488e503fa 0x12a47708671129a 0x1b3413789e32042) (w 0x24fc2b6873d145e 0x30a413b8a251302 0x1ce451b8a3d0d2a 0x3be06c80171492)))))) (q (q (q (q (q (w 0x9be84186830d89 0x6bc2e8890b1a61 0x26d4061832316d6 0x1bc432981dd03e6) (w 0x28f44c08969127e 0x6be521862d144a 0x23cc21382a120c1 0x1dac3ba83691f82)) (q (w 0x2e343668a85119a 0x290c0d78a2f127a 0x33ac243849504de 0x312c0f289e320ea) (w 0x175c8648f8d133e 0x28dc51e86951852 0x114c21f80d90e72 0x3bc60d801708ae))) (q (q (w 0x6141908e1881b3 0x19e454d8fe881df 0x29a42368c34835f 0x18ec36688cb164e) (w 0x3fcc1de8a2f0596 0x3cf4277835f0e7a 0x47421f8c2106b2 0x40342d58a890af2)) (q (w 0x24fc00b85ad11da 0x28f434a862d1302 0x79639c89cd146e 0x2464474870f1539) (w 0xd663168bf5168e 0x2a7447388cf022d 0x16b454484a9023a 0x1cf451786cd0b56)))) (q (q (q (w 0x18b434a81e51486 0x5c39c8a37147a 0x5346f8411781b2 0x82e105904a83cb) (w 0x66a0b7c3d902dd 0x9d472383d30416 0x79411b81d106be 0x115c72290031b56)) (q (w 0x2534517419b802e 0x3bc3f9873d11ca 0x16ac4f980910952 0x1a5451288ed0ada) (w 0x29244cf8a37147a 0x582105c739002e 0x69c3d880c707d2 0x233c3e889ef0716))) (q (q (w 0x239c475825504f6 0x25340d7820514e6 0x16ac2d684a901fe 0xd642e785fd0c06) (w 0x1c243838cd50a3e 0x1b342a488d911e6 0x82c521873d145e 0x5c23e85570b32)) (q (w 0x217416e834b01b2 0x26044b4893f022e 0x28dc51e8695144a 0x3a4c3f941618e72) (w 0x267c341809101de 0x23b48648dab13e6 0x28f434a8a2510ba 0x115c21f8739146e))))) (q (q (q (q (w 0x1b040cd41af802e 0x45c06c8161035e 0x4be86d812e822f 0x5a0b0c339192d) (w 0x66e06c812f825e 0x267c1b58f030451 0x23b475480ff13e6 0x41d406c80170b5a)) (q (w 0x278c4e68a250336 0x3dea0d7c739022e 0x18b434a81af1b36 0x66c21f8a37147a) (w 0x9ba0cdc1170e72 0x24407041afa0ea 0x2894476856d13e6 0x1ce400b8a49133e))) (q (q (w 0xbdc62584208417 0x86c2d682110ada 0x7744da82a1065a 0x29cc7fb870913e6) (w 0x218446c88f31dc6 0x82c5218fd90a92 0x29244cf89e3144a 0x36401880170336)) (q (w 0x1cf451786cd022e 0x82e39c8a3d146e 0x24f44658ff10b55 0x28bc34a8a430d9a) (w 0x115c39e8c27035e 0x28dc51e820b087e 0x1ce406c81170336 0x339400b40d9802e)))) (q (q (q (w 0x3a42b4411781b2 0x12943c4813f00e2 0x14bc285861f0c42 0x45c610801500c2) (w 0x16b47ba85ab0d82 0x5c06c85eb0afa 0x3a63b582e281b3 0x278c4f980e1133d)) (q (w 0x24478680e1944a 0x15942b6858501d2 0x45e06c80170e72 0x1ce40cdc4c51851) (w 0x180481841af81b2 0x25dc716805b009a 0x82e2b285850ada 0x14c21382731dbd))) (q (q (w 0x38405582b512ce 0x17cc39c85ed0416 0x15942c281170bea 0x12fc2638091002e) (w 0x15b481086711dc2 0x364377873d035e 0x1ce461487750ed6 0x1b24263904c8157)) (q (w 0x45e027804d1242 0x82e02d82350999 0x5c39c85ed1852 0x3b84338805301b2) (w 0x15b481084c7097e 0x2ac8648fe12002 0x6bc06c80170e7a 0x49a0d7c12f0157))))))) (q (q (q (q (q (q (w 0x24ea11ac05f098a 0x38212ac7390246 0x74411c8fb320be 0x95438f80590e7a) (w 0x15b40298091046a 0x6bc8648fe12002 0x39ec2d585ad097e 0x36400b873914be)) (q (w 0x145400440ab8156 0x2bfc51841af8c3a 0x18ac1ad875284df 0x7a13dca2f0d4a) (w 0x543b786f32062 0x16148798a610ebe 0x114c39e85f50be6 0x1d8a00fc01701b2))) (q (q (w 0x15a46d183598ed6 0x2ac00f8017092a 0xd8e74a8fa086b7 0x27cc81883bf0d26) (w 0x27344f18a2f116e 0x3821c5c453087e 0xda403243e98122 0x1d8c76288ef1102)) (q (w 0xe2c3b786ef0522 0xd141f48569092e 0x3c34074801f06b6 0x2ac39e85f50be6) (w 0x7e39c801701b2 0x290c517903f142d 0x1a4c032c9cd13c6 0x1bbc02d903101d3)))) (q (q (q (w 0x66c2fa85f31852 0x5c229873d003e 0x1ce406c80ab087e 0x14c0af8126803f) (w 0x28bc78183628337 0x1d9c34989cd13c6 0x66c08e90f30286 0x115c21f80d90e72)) (q (w 0x16b4055873d002e 0x16b40eb801f11da 0x115c22980d907c2 0x66e00b80ab003e) (w 0x1a2a0ebc4c51275 0x2c7a186ef01d2 0x10fc06c81d7116e 0x5c055873d08a6))) (q (q (w 0x16b2074c19b0e72 0x1a9403241d7a052 0x1454032ca3d1486 0x10fc06c819b01d2) (w 0x325439c80ab0e7a 0x247a00fc0d9003e 0x278c4cf89f3077e 0x3c345d68a25139a)) (q (w 0x2426280170e72 0x3642f9801f0bea 0x1ce439e806481d3 0x17d400484c501d2) (w 0x10fc06c85f3003e 0x29843fe40e98156 0x115c06c85ad0236 0x3a400f80170156))))) (q (q (q (q (w 0x66e26281ae81d3 0x1920d7c7fd0b59 0x1cf406c801f0336 0x1ce4055843f01d2) (w 0x1963b583ae803f 0xbfc0ce8427179d 0x1dd472190c90416 0x9cc13881170ed6)) (q (w 0x16c81886c904da 0x17d42f987390dde 0x114c22b801f00ca 0x30a406c80170156) (w 0x104c53040658e72 0x420c1008bad0342 0x3a605680171e1a 0x66e139827117a1))) (q (q (w 0x16a408d805317d2 0x1bbc5d68957011e 0x17d403280ad0012 0x2ac22b80d90be6) (w 0xd22032c01f002e 0x82e17f82fb039e 0x43245308049016a 0x1ce447690830402)) (q (w 0xe7c2d64049802e 0x16c81886c904e2 0x325402f84c50dde 0x5c22984570092) (w 0x83c379429181b2 0xbfc0db8fb30ac6 0x8e40e88a7905f2 0x1640eb8031009a)))) (q (q (q (w 0x1cf439c893b0a2a 0x5c2298457192a 0x7c032829101b2 0x325449d41b78156) (w 0x194148873901b2 0x10c21adc0ab003e 0x278c52189f30d4a 0x3adc06784ff01fe)) (q (w 0x7443b98fb320be 0x1640eb804d0472 0xa440db835b0a2a 0x114c06c8c950092) (w 0x19439e801f08ae 0x12639c80170156 0x33e007868701d1 0x33c0d7819b0d91))) (q (q (w 0x7c02480d900ca 0x7e00b80ab08ae 0x17c37781170469 0x1a4c3ae40499276) (w 0x188c3b48789204e 0x15f4024851502c6 0x16b407f8e7b14be 0x12fc39c80171eea)) (q (w 0x36400f85eb0b56 0x12404585688093 0x17ac00b85ad0afa 0x19f44f9401f803e) (w 0x267c19389de8093 0x278c521870b13e6 0xf5470f4065939a 0x1ecc03287870572)))))) (q (q (q (q (q (w 0x16140488da30282 0x1ce42b28e2d0ada 0x19600f8721002e 0x2ae47f834301ed) (w 0x19639c80651851 0x1ca41a184931cad 0x1a400a82b303de 0x8f422f83bb1b52)) (q (w 0x1ce41ec88bb023a 0x1b942fa85f30e42 0x33ac00b8585003e 0x114c02d8c1b0b0a) (w 0x33e0328f8d002e 0x28dc4cf85d116dd 0x7740f78fef02b6 0xda477e806903ea))) (q (q (w 0xf6445d811d047a 0x17cc2eb87210696 0x7c372843f0bea 0x1d6a034cf8d0e72) (w 0x3664f18a430e16 0x1ce439080cf00d2 0x5c229805b003e 0x1a60328f8d01fe)) (q (w 0x123c3638f5719d5 0xf54010872d0e4e 0x1a439e87870572 0x5c22b87210e72) (w 0x7c37280651836 0x1fca032c7391852 0x27cc4cf80ef04b2 0x260451b8a251486)))) (q (q (q (w 0x2441ec885d0e7a 0x7c390859901c2 0x24400b8a490e72 0x109a034c0650ada) (w 0xae41ea842905ea 0x7c2b680690f0e 0x17d400b8a49033a 0x30a2034c0651fc2)) (q (w 0x1a603480cf8e72 0x123c0e78c4d0691 0x33ac1cf8d4105f6 0x3e34864894b1c4e) (w 0x306c00f87210e72 0x114c02d86c320ea 0x17cc2fa801708ae 0x1ce4614806900ca))) (q (q (w 0x1394626816880cb 0xf641b084cb0a6e 0x1c8400b81251cc6 0x15b2034c011003e) (w 0x19428e80e987d2 0x240348739002e 0x45e2f980650bea 0x8463484cb21cd)) (q (w 0x45c39e87870572 0x1b94008873900d2 0x17cc2fa80650012 0x45e0329001003e) (w 0x33ac24784950545 0xacc0348c1b0dca 0x115c7c6811b00a6 0x1940048017022e))))) (q (q (q (q (w 0x1a600f85f30bea 0x27cc5178e0f1369 0x820adc9cd13c6 0x66c4c541638cae) (w 0x33ac08d80530566 0x1a422b8f8d1cc6 0x2437281171836 0x7c2f985f500ca)) (q (w 0x1a60978065802e 0x2ae0cf85850155 0x45e0c282cb0a0d 0x27cc6388229133d) (w 0x7c3c38978825f 0x1c2c165804882d3 0x12940488043139a 0x15a2024c5850156))) (q (q (w 0xd7c139826b1316 0x400c11b801f002e 0x3fcc08b40ab9b56 0x273452189f3133e) (w 0x25dc05583bd144a 0x474298808d0092 0x16b4610850b0246 0x7c39081630b56)) (q (w 0x19400b80690e72 0x2a24091902c8093 0x40dc37286e30b66 0x19400f87390092) (w 0x12600b806908a6 0x12400f872101b1 0x1ce403285ad01fe 0x2ae0978a248093)))) (q (q (q (w 0x1b1a06cc0431c55 0x14c459d8725057e 0x16ac3c390371842 0x1a422b8049022f) (w 0x5c00f81630e42 0x3912024c0650e72 0x79415b8dc72012 0x435c2504069829a)) (q (w 0x1a472280450a6e 0x1ce439e893b03ca 0x400486485ab003e 0x1a62d68123002e) (w 0x1ce403483d91275 0x2092034c5ad0246 0x2b7c4728b510b9a 0x267c51780ef0fe6))) (q (q (w 0x28dc5128a4313e6 0x694125893f1302 0x12dc39e805d00a6 0x1c8442e806902ce) (w 0x12a439c801f02c6 0x3f8480090c90b56 0xd2c2b68091002e 0x1ce407080650092)) (q (w 0x15b404880172192 0x95407040698092 0x24403486e50dc6 0x16b439c801f0ada) (w 0x12400b90c900ca 0x129410789f480d3 0xbfc17c8f350ac6 0x400c6d58e4503a2))))))))) (q (q (q (q (q (q (q (q (w 0x7c298845702c6 0x16ac0348c210a16 0x1ce4024801700ca 0xaf40078e6081c3) (w 0x49e029812703a6 0x46c7f581cf073d 0x30840318061024e 0xbec48a8e26824f)) (q (w 0x7c39c81270692 0x3084030801708ae 0x15a424b873d20ea 0x432403480e120ea) (w 0x7c0b185ab0b5a 0x1240328739002e 0x1b8c38a849a80d3 0x1de42138f2d008a))) (q (q (w 0xe4409187e31ed2 0x7c3c389d307a6 0x112070c0171492 0x435c39784a10582) (w 0x308a093c53709ca 0x84436f81271ea6 0x16b462580e102d2 0x3f8439c81630b56)) (q (w 0x1e1c00b80491492 0x126032801f00d2 0x1a40248457022d 0x5c39c816300ca) (w 0x108a024c01f0e42 0x122032c42701d6 0x1a639c801f0e26 0xa0a070d0db002d)))) (q (q (q (w 0x38407440eb8236 0x16a070c0690e72 0x3a65d690f32186 0x31f402982b30e4d) (w 0x7bc2498220822f 0x1a4c0ad8c2b056e 0x3ac39e805b2146 0x114c2fa81a1068a)) (q (w 0x1c8403483b301c2 0x1ce40b1876b022e 0x12436c8017210a 0x1dac08b90f3003e) (w 0x58c02490850db2 0x33c00f80170e72 0x14c159898a80d3 0x24144da40cf98fa))) (q (q (w 0xda44f189f3145e 0xa841a4873d05f6 0x15a4247872d1856 0x1dac08b80b51fc2) (w 0x58c84286d92192 0x1a439c8017003e 0x1ce46148049098a 0x15b4247856880d3)) (q (w 0xf5408b872d1c3e 0x5c84286d90572 0x1a4614801f0f0e 0x5c00f81630092) (w 0x3a405540698e72 0x278c52189f3077e 0x17c00b87210e72 0x39ec00f89d3098a))))) (q (q (q (q (w 0x1a42d680ff0092 0x50c105805a8157 0x1c7c2b480cf0236 0x16b47e680ab2192) (w 0x5c84287391cf6 0x1b644e984c500be 0x2ae034801f0092 0x1b6452f84671275)) (q (w 0x1a439c801f0092 0x1e1471a40498156 0x5c00f80490bd6 0x282c4d889fc802f) (w 0x13e449c401f9442 0x213c3af40498cfe 0xa8414f40698ec6 0x122055c7090cf6))) (q (q (w 0x1f544468829045a 0x2e5434f80010096 0x24fc46688e5108e 0x1a5451786cd1302) (w 0x2a4c5394001947a 0x24fc45388d919d2 0x2fdc236846f1302 0x12636685450c66)) (q (w 0x9dc2cc8bf70002 0x28442eb89750a8a 0x28bc3668633002e 0x27cc042834b147a) (w 0x1cf451b8a25139a 0xe741ac40cf802e 0x2b7c5128d0f1486 0x28f451b80850092)))) (q (q (q (w 0x175c51780171422 0x33e39c873d019e 0x267a070c73d0211 0x234450140e996d6) (w 0x33c79b873d0bae 0x3ae39e8017010a 0x4ca08bc0171421 0x230c3ab84350706)) (q (w 0x26c44538b3115be 0x28bc5018a430b92 0x24fc4b48a2513e6 0x1cf413b85d7022e) (w 0x3ae06780eb1f02 0x181421a846f14c9 0x2cc44638ca31a22 0x343c48b891b113a))) (q (q (w 0x284452185c90a8a 0x28dc51289f3145e 0x175c79b89691302 0x33c00b86fd04ee) (w 0x214075847d0e7a 0x33e39c80170e7a 0x122075c7811925 0x289451e8e6515be)) (q (w 0x46e51b8a431422 0x3cfc7ab8cd32115 0xae40108c690e4e 0x3ac08d86e50f0e) (w 0x5c39e8a2f010a 0x33c1ea85f30bae 0x212010c01701c2 0x131400b80cf8e7a)))))) (q (q (q (q (q (w 0x8639c8c290042 0x2070cee11f05 0x792000cac5131a 0x4024411b873a) (w 0x1b341a5854517ee 0x65178633147a 0x6ac4c687c111d5 0x1c1c38482a91a2e)) (q (w 0x29442ff88f319aa 0x1a5400085e10bbe 0x25a449f834b0a8a 0x28bc51e86cd1302) (w 0x289451b811b139a 0x9dc0108599098a 0x5c04281170e7a 0xe5c0f240018e7a))) (q (q (w 0x84200800113e6 0x639e8017010a 0x3b0a024c5e11b99 0x4f402487dd075a) (w 0x245c16b82d51662 0x24fc3858d0f1aaa 0x15142e4898112d2 0x45e5218a370c66)) (q (w 0x28bc0428a11098a 0x5c000873d144a 0x164c24e400184ee 0x46e1da8ee101c2) (w 0x2093c37119dd 0x112c50140018e72 0x4ce1168680825f 0x34420a6c0a70691)))) (q (q (q (w 0x2b3c34f415b8bbe 0x7b461f41639946 0x1c1c09a8d1682cf 0x4d66a38ae90e12) (w 0x294409a86991971 0x2ba42a28049078a 0xaa403541699a8e 0x1c22035ccb307fa)) (q (w 0x56a0cdc2a90d36 0x44c043415b88de 0x1a7c06480990f6e 0x260449f884718ee) (w 0x233437e8545145e 0xd2c2cc80490596 0x2b14512898d010a 0x21e00b8a110a8a))) (q (q (w 0x37841d6840914a1 0x66c5eb89371776 0x22bc47b8a8f1096 0x25a449f80871156) (w 0x5c5088a251302 0x13bc51786cd13e6 0x23d409a4087958a 0x267c2e58185012a)) (q (w 0xbe40488333172e 0x18f44da81b91bf6 0x25a449f86951286 0xe7436686331302) (w 0x236c47a819a812b 0x1410281ed0886 0x1b3461a830d0006 0x284404a8a248227))))) (q (q (q (q (w 0x2564e689f3002e 0x15145178a250092 0x1aa09ac0171422 0x17840bf83c71c2e) (w 0x24fc3a88095126e 0x5c5088a2512d2 0x1f0c461834b13e6 0x22ac4578b31151e)) (q (w 0x23345628087026a 0x13bc00b8085145e 0x1b340b4811280d7 0x15144c682cb0092) (w 0x1a6453a408789de 0x24dc4f78a510e0e 0x337404ac6cd0336 0xb2c04388a3107e))) (q (q (w 0x27cc4c08969127e 0x84000908d09de 0x5c50885450092 0x21e51b8a2f144a) (w 0x3eac61a8c9f21a5 0xeb4095807705ae 0x24dc5dd8205012a 0x27341ce86cd17ae)) (q (w 0x1247fb89b5010e 0x210c45388d911e6 0x26044b4893f00d6 0x28bc4f98a37144a) (w 0x42342778a110a8a 0x439e8017010a 0x73c260406b8042 0xe7462d80a705f2)))) (q (q (q (w 0xc7c4e6899f136a 0x1ac18b8ff30642 0x27cc0008021211a 0x8639e8017010a) (w 0x2140108f371479 0x91a010c73d002e 0x3ac042406b84c6 0x8600b873d0042)) (q (w 0x1d4a042c11d06f1 0x28442e48adf0e16 0x2a72043ca43002e 0x23a45cf88871376) (w 0x245c48c889d027a 0x24fc08b8d0f0dae 0x290c2a285c912d2 0x56c2cc8a370c66))) (q (q (w 0x289404388a7145e 0x5c39e8a110042 0x21e0d881fa8043 0x4271409586da) (w 0x1e1c80b40018042 0x44e36981668043 0x156a09ac09118b1 0x56e56288370892)) (q (w 0x600b8001019d 0x33e166836b069d 0x15da0b3c27b1479 0x1ce40004169900e) (w 0x6760c691008003 0x17ac637836903c9 0x774055419f8002 0x23cc48c8fc511d2))))))) (q (q (q (q (q (q (w 0x166412c819f11b2 0x290c34b86331302 0x1e1451e86cd0efe 0x1cf45178a370002) (w 0x140a055c76907b2 0x2ac4f182d31b5a 0x27cc2a286330d2e 0x28dc5178a43147a)) (q (w 0x1dfc3c487851422 0x2ae39e80170002 0x20cfd0c50001 0x6ae52181a59392) (w 0x24644748b891299 0x28f4517869718de 0xa5c1af8369146e 0x1cf41ec87790dca))) (q (q (w 0x6ac00085eb0156 0xcb41ea8422835f 0x26d41b489f3056a 0x1a5c5df8c6f0a06) (w 0xef409341b185a6 0x1b944e9877913e6 0x244442881b1147a 0x273416987c51006)) (q (w 0x2fc4f185450c66 0x6bc5088a37145e 0x2ac39e80170356 0x3722055c0010bd6) (w 0x16b20d5c0010bd6 0x3042042c5ab010a 0x1aac6ea41af9866 0x42f58fb48363)))) (q (q (q (w 0x42f58084836f 0x2ac0d5893a810b 0x15141698d4a83af 0x5c28189171422) (w 0x28dc3c28a3d0d2e 0x1e244f9877f1486 0x75e0eb89e30002 0x290c51e86f720b1)) (q (w 0x28bc3198803122e 0x28442a28a370e7a 0x278c169819f002e 0x2ac49d81d70356) (w 0x2cdc1db8a0283cb 0xc44c7899f031e 0x34fc42180010bd6 0x151451b873d145e))) (q (q (w 0x278c16980171422 0x2ac49d81d70356 0x2f0c4da418f83ca 0x64487b8b1d0d96) (w 0x7940c789f3178e 0x18cc69f89cd11b2 0x151439e8a2f017e 0x5c51b8a110002)) (q (w 0x75c0d589e305a6 0x6da0c7c0ab1276 0x1a5c0d5c80311ce 0x6de36686330a8a) (w 0x23d40a982c720c1 0x2f5c46c88db11ca 0x1ea423686cd0d2e 0x39fc1c187cd1046))))) (q (q (q (q (w 0x25a40d8cc6f0362 0x6dc16982d505ae 0x1dfc521873d145e 0x1e1451e878913e6) (w 0x5c5088a370002 0x26ea0ebc93f1302 0x79650b82051942 0x81449b86ad007d)) (q (w 0x54c47b891711b6 0x1a5c366891911d2 0x5c73a8f9e807f 0x23a40f2894c83df) (w 0x245c48c88cf11b6 0x13bc4b4859903ae 0xb5416b86cd0d2e 0x290c39e8a2f036e))) (q (q (w 0x43c28a3d0efe 0x5c5088a37031e 0x8940a941d7927e 0x25a449f81b083cb) (w 0x1cf41a58a2f1302 0x69451b8a111486 0xd2c4b4803f002e 0x28bc0db82d505ae)) (q (w 0x28dc0d28a430e7a 0xfe49f80171422 0xf4c3bc850f0b55 0x42f5803f13e6) (w 0x6aa01fc18f03ae 0x18cc01f89e305a6 0x290c34b8a2f0d9a 0x151439e8a37034a)))) (q (q (q (w 0x273201fc0171422 0x4bc0f78d710596 0x199437d827104e6 0x2ac15e872d0e56) (w 0x1cf4517863300c2 0x28dc00b8a110a8a 0x2140cf870b009a 0x63c37180010a66)) (q (w 0x6960eb803f147a 0x22da0d5cd3f2161 0x27d40138e47029a 0x120445b414d80a2) (w 0xb2c4e6814d03a2 0x79c18f81970356 0x7e44da8f6d0cde 0xf4c04289f3034a))) (q (q (w 0x28bc0308a370156 0x28442a285330e7a 0x1b8c3bc83bd002e 0x17ac0c7803f147a) (w 0xf7a042c1d70002 0x1de40428031043a 0x1cf401f8a3d0dc6 0x42f5818f03ae)) (q (w 0x22405c81768063 0x10441978fb314e2 0xaec134826104da 0x5c7a98427084a) (w 0x4140c881210e7a 0x120a01fc0010bd6 0x2e5a042c031098a 0xc844cf40ab913a)))))) (q (q (q (q (q (w 0x18ac35281be820b 0x1cf4517854505a6 0x290c04289e306e2 0x1e243bf8a3d13e6) (w 0x5c50880010f0a 0x1cdc4078126829b 0x28bc4f983bf0c56 0xb4c5218a110a8a)) (q (w 0x5c0cf808513c6 0x42f5814d0e7a 0x48401f893a824f 0x2fc4e68c51178e) (w 0x53439e8017010a 0x49c00085eb0062 0x42f58031192a 0x5e52280018e72))) (q (q (w 0x185a018c12f1421 0xe4242403f9e12 0x2fe82a8048810b 0x326a090c54d1a11) (w 0xa244d0884510c6 0x16e45d4412793a2 0x4be2fd8a1f18a6 0x391c05a827100a5)) (q (w 0xefc093414d85f6 0x5de4f389d106d6 0x1d9c3f986931d25 0x2443158f3d01ba) (w 0x15942b4843f08ae 0x28cc19080230b06 0x27dc0c285fb0186 0x1241d640dd948a)))) (q (q (q (w 0x1cd416b82d50aee 0x65e19a80de831f 0x287a0cfc78d0ebd 0x314c66041a58a8e) (w 0x1cc410141ab8bf6 0x26e439d8a33117a 0x6c650389f71342 0xcdc2c38f2b01f9)) (q (w 0x341470e40fd816a 0x23046b0863d1c2e 0x1114596882b150a 0x58c44c889f158a) (w 0x18b434a855d0f56 0xa3c50f8c530b6a 0x26e451d898712e2 0x27dc5208a150122))) (q (q (w 0x29140598a2920aa 0x1f4466585d482c7 0x137416f838910d2 0x2b7c3168b5116de) (w 0x233473981c1172a 0x6fe2398f8a836f 0x75e066818d18b1 0x8820f7c43f149d)) (q (w 0xcc3d08c59082e 0x293a0fac3390086 0x46c21f84eb1e36 0x3214296858b0942) (w 0x105c00485411d4e 0x10c16082b50832 0xbec1d18391166a 0x2892004c33903ae))))) (q (q (q (q (w 0x29e45088a2f022e 0x162c0fd82770536 0x2cd43c18ea7190a 0xe8c1c88b3f074a) (w 0x34a08bc33905f6 0x31a416284790022 0x46e0fd80630536 0x194466d852d0949)) (q (w 0x10c073811b03e6 0x14b40f784a08237 0x194466d8a7918d2 0xe4459f81f30c9e) (w 0x23fc59a85410746 0xbec20d811b074a 0x73c1038199031a 0x10c19c897d05fa))) (q (q (w 0x42fb87788237 0x7ec031829b0e7e 0x101420d85410236 0x73c17d8199031a) (w 0x45a08dc33905fa 0x45e19c82fd039e 0x1e7c25084eb1315 0xf9466d84290a5a)) (q (w 0x19447c581f503ae 0x45c39e81f30c9e 0x46c3c18c850b16 0x25f459a8043040e) (w 0xbf40e782fb0722 0x1ba40f741178672 0x11d429686530942 0x3340df80328237)))) (q (q (q (w 0x25f459a811b1ace 0xad416082fd039e 0x3cc75384190a82 0x88420b8c850b16) (w 0xce417d8043022e 0x290c0a881668237 0x1de47c586cb08c2 0x5cc39f80330002)) (q (w 0x144a019c58b019a 0x34c008800912a6 0x321408d80331ace 0x100c20c85411d4e) (w 0x25f417e81cf0582 0x105c07982b5166a 0xce417d81170442 0x150408d873f0086))) (q (q (w 0xbec08b82210832 0x14a004c3390086 0x64c2738f531f0e 0x10c64284a50946) (w 0x2be421040338672 0x18c02f82b50442 0x287208dc7bd022f 0x2cd20b3c1510b6a)) (q (w 0x39400441bf8672 0xb4c3158d5483af 0x28f43528a4283df 0x7e60a8875683eb) (w 0x278c51281f503dd 0x19945178a111486 0x16142c7858b03ae 0x38220f7c391074e)))))))) (q (q (q (q (w 0x28bc5128aed1cba 0xbea0faca3d1436 0x396072833903de 0x2cc450d8e091449) (w 0x75a0f7c1f9122e 0x290a072c0e50cbe 0x14b425041d783de 0x8820fcc47503df)) (q (w 0x14a0f9c1f3056a 0x139c101cf531a5a 0x11cc05784a50946 0x5c40c68059190a) (w 0x10c0f880e5019a 0x34a102c65f0672 0x11d40198207814e 0x197c0f982051ace))) (q (q (w 0xce07283390086 0x3d4c02982bb0235 0x2208dc08908a2 0x7d45214205840e) (w 0x1c147db89e483eb 0x1ce46298a150a8a 0x19343b38c2703ea 0x14d4274905706c2)) (q (w 0x118421d80530fc6 0x128c0dc81d305ee 0x2f4044811b0262 0x184729816b02e2) (w 0x24475380330086 0x8140c68c85015e 0x3b4208dc0e50672 0x634753811b0026)))) (q (q (w 0x394021820500c2 0xe9c7d5411b8066 0x14d4310416b839e 0x42941b481d683eb) (w 0x5ac05e83b520ae 0x382448989ec83af 0x1572102ca111436 0x28920b3c54502ce)) (w 0x3b84102d057040a 0x7d40eb849f0a32 0x5cc3338665017a 0xebc1710406)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2089179),(3,15089733908562725355524),(4,70125113998060368600178836),(5,113261375938718),(6,113262785314974),(10,129758010237125),(11,2031835),(15,103371644088247579017216094),(16,9408924974309583626430),(17,1121522766086627540),(18,129758144454851),(19,918837140468826260),(20,145140366901257),(24,136353670561861),(25,69822882543156711306502295),(26,106663836401810),(27,109414427410578),(30,145138219417609),(31,59152836476089451337989124458717167620),(32,13423018121),(34,11275534473),(35,13423149193),(36,188022998581279),(37,15089778950057228369924),(41,13691617436),(43,14942214005766452543494),(44,106663500832914),(45,106664373272722),(46,113812473921682),(50,77378373754336014173937813),(51,1144051209986597076),(52,77380587588830130530107572),(53,1053937981793280162),(55,65289853509026811628535944),(56,864779649745649816),(57,1080961229026328744),(58,633898146676441619514552549552),(63,1121528813467279513),(66,1477255999693332548),(67,126455515504805),(68,106663500767381),(70,1269911),(73,11363464596172608577555),(74,4706088541220902484858987082997913),(75,463922444169191477),(81,10182836931263069331474),(82,10182981046451145187346),(85,231453372358676),(91,1080978823360118984),(92,116558635663509),(93,16450920640837550181097934330513113092),(95,1540370724765311007),(103,94903075195733588503248922),(104,10604445847),(105,10604437650),(107,14056855885013754486809),(108,64382716246792943017574548),(109,199567937781810),(110,5152358506508717897176253880606745),(111,139654688350388),(112,594281344819616400200514977928),(114,65591642174505509195030679),(116,9150269661585676582971),(117,140204712665275),(119,1261061226339966996),(120,9187383869000824176793),(126,9187437914944326279304),(128,1396143375027322905),(130,136349642924089),(132,136904634491092),(136,56631157612594),(137,196820165517359),(139,574462515836017383675710931080),(141,70125113998060368600178839),(144,188022998655001),(147,76773431057995962069270588),(151,76774832888948375197065241),(152,70126183868677649702600840),(153,60153611234756722313895573175625154594),(154,60755311598650549368700949),(156,11363613216609780801565),(158,1042465502581863159758189543428),(162,554662427453287320824640118920),(166,71636714043979869497786549),(167,12101482991104444407878),(168,1008926177526521949),(169,13355938164705535516714),(171,76774611865835098239860818),(173,567606275870284740202235595651944957476870),(175,139103993028781),(176,65289410719595254227607702),(177,5152326321276806723806027538702485),(178,9187437914945064476808),(179,841875397305817554864799653908),(180,235850747658262),(181,626461740068100451349329838226),(183,1148521271623278765),(187,9371783757941390975041),(192,72846340934460285912662152),(195,3925396679996650583682331044983851143764574212),(196,10625756950164884652056),(197,1085498367852109997),(199,846782120289953243903142526980),(203,139654688350377),(205,13577312605488443564077),(206,77378373754329416634458265),(207,139104932954337),(208,1008911880453079192),(209,12544930000986281050165),(210,139652607156307),(211,195720317820963),(213,628939430583570261691243077705),(214,17047691366),(215,517290344743213578144359533134091856977924),(216,9372067495715716530328),(218,15436439719),(219,8458074322074875739739718055673860),(221,309514328670826708680757887001),(223,9334921795542260588692),(225,14020669542274395758645),(229,10773132750418941878306),(234,94569275629730),(235,11701841869563677116564532135811341509975432135563204266967176),(236,574473698252256850358123643016),(237,8707849605472270713027),(242,13356212885382383886439),(244,4612172461069388365877),(247,70125335413043445706031240),(248,70126220762172394527023240),(249,70126220802706440843501704),(251,126455112851618),(252,70126220865768382243831944),(253,126455515504802),(256,139101912670389),(257,505137873709823067874733064348),(258,614085967153776337382636388374),(260,93700237423233158507462728),(262,114857324944339654165405749),(265,16644735059),(267,111230547431491605453701185),(268,140754468430005),(292,136903493329049),(296,68726657818669),(299,2194800032385321308686015562851482927395126465505192361988),(301,563000535318700052),(303,15680214383551335211049),(306,76169411041232688092774554),(311,13209003790334295916614),(318,6491123774564741343056225133461536),(320,1121523865665151129),(322,12986944728738600329247),(323,578493317627761946534930953163900851453958),(324,1396255534542422078),(326,9187491964736991600776),(327,16711901396),(332,9445872496855297253523),(338,1603350193733214249),(339,13577366650333440614441),(342,11215908654132681343016),(343,11216124826914795126824),(344,9445854468161928601775),(353,14020088508102268690485),(354,594281344819634416248291901576),(355,1342104578082299938),(356,9445746397715535241369),(365,463922444169191483),(369,140754468823227),(376,3800470672083180134425),(389,124834799207891881519792151),(394,479136349937748296679004279331625090727940),(416,633900564306647844700418277528),(426,2089281327771924957108632979374084),(427,77380587629354282248241298),(438,70125113998057619821199513),(439,130306356609221),(441,1603350193397932105),(442,1117015867520688213),(454,140204713058539),(455,9445872513348911431893),(464,93095774477393747963609190),(468,139101912703165),(470,255037108223340089959562477572),(471,140754468823221),(473,1135012671898730676),(480,487341180215430467546548775436120790007812),(481,1080994217730908366),(484,14462598669197799194630),(486,139652205445189),(494,77380661380303428932599994),(502,4612194984016065675337),(503,25692219556204164505796614),(505,911158025053377604821595922465),(507,98966247579705),(508,96717644530288698296041501),(509,70730241040197231972810914),(515,76775423657688928559104113),(517,309504657153562302308401020950),(518,8302007725050973118649),(519,1121499123700572329),(522,77681453772978409536954504),(526,59157542099120179632244516997193400326),(534,188022797148227),(536,563009331411771418),(537,1157562006049824932),(538,1585320401322909727),(540,119860593516741),(547,13135613073079688339529),(551,11953868503918762827842),(556,112163609419970),(557,126457663258823),(558,977384485380456601),(561,188021387845654),(564,139654890078317),(571,1071985917353828522),(572,126457663250626),(573,1080987069898670280),(584,1144052858851328093),(588,1076419691482259524),(595,1544788004810915872),(602,139104932995259),(619,3434429106416450869538842444045957745015308292),(622,195719647174733),(623,129661279064764051601571908),(633,13208364209366475874383),(634,563003284097818649),(638,959377234703098004),(640,463910898155986969),(641,1711436585125814331),(644,9445818463007429746864),(659,12396644407632502292552),(660,13577312605488510672943),(661,12396716473473078771788),(670,1121502422638174372),(671,9187383865151929393302),(672,1153058407294771353),(673,1612350796187099209),(677,1531274456545533971),(684,126034132639500296744484900),(688,462799306858620840592785710223284575977476),(696,1396161518982594598),(722,12765709898993914953754),(746,1947341606001797778061369811271684),(764,8892389109849510027427),(771,4169450608248899772489),(776,65289853036074623987785769),(777,72846562344933715607232688),(778,139104932602043),(779,13135396890949443747880),(781,75264524615074074403963049),(787,1896084170183860260),(794,1040442578087477443),(795,15385147558010427162674),(799,3615868118959888179236),(802,1711507513289703484),(803,14497259541),(804,76775645036653104854532181),(821,1585320401457225797),(822,16712073328),(826,9445854480807251943593),(827,2892123),(833,1139522868058890388),(839,9445854489604955381913),(859,31243054253666275664855469986500965748664191549444),(864,138554573168874),(886,195728975388740),(889,4868352778576129060271875627196552),(890,112161730027669),(898,423388948212531220),(901,138555110015085),(903,3320792278522405650501),(909,8892398120349648748704),(910,6973310650013450674212),(923,237501088940082),(931,4612194981814089457705),(934,9445854489604955480217),(955,16040845503),(976,106663836426386),(980,14351864145614343290884),(982,14499438098204019703812),(983,1769969080590188548),(984,14647012050793696116740),(985,103366643802266),(986,14942159955973048942596),(987,14794631044877875544068),(988,136351521906729),(989,4612194985665668808784),(990,574473698252238837059125788808),(991,3615976216347537866788),(992,3514709),(993,3547457),(994,227055728476210),(997,3252489),(998,14315015698961427202052),(999,1541621601013594069809542570573828),(1000,14610163604140780027908),(1002,14942204997467551956996),(1003,932356736383549611),(1004,14351918195407746891782),(1005,140754468511931),(1006,14610172612439680614406),(1007,125731753507048062728749078),(1008,126034132481866612198375459),(1010,970579147049783329211019296774),(1011,233103042428978),(1013,3219733),(1014,3252501),(1018,138554573168797),(1019,3514649),(1020,3547417),(1021,3186971),(1023,15347943297296510533668),(1024,76775645018604614839926854),(1025,231453774987314),(1026,235302065684530),(1027,3514711),(1029,14698496159),(1030,3514715),(1033,3252517),(1038,3449129),(1039,3481897),(1040,3547433),(1041,3186987),(1043,9371981927317293072469),(1045,3383643),(1051,3416373),(1052,3449141),(1055,3547445),(1058,3449143),(1061,3547447),(1062,3383611),(1066,3416411),(1067,11843079942089057124372),(1068,139104060137653),(1069,1711436585126076507),(1075,140204713058540),(1076,229254751731762),(1077,3219787),(1078,10441334570166161858626),(1080,3219781),(1081,3252549),(1085,3449161),(1086,3481929),(1087,3514697),(1089,3187019),(1090,1387155418501259289),(1092,76775645036625613304946770),(1093,1071985916682657967),(1098,14610325754071686414408),(1101,2892117),(1102,3449173),(1104,959370086870884409),(1106,1544788004811014176),(1108,194070111207449),(1110,70125077064037075755761816),(1113,139650997174418),(1115,136352462291090),(1123,3514721),(1124,14056927944257194131529),(1126,3416421),(1127,3449189),(1131,1139547610694820027),(1133,3449191),(1137,3383659),(1138,3416427),(1140,3481963),(1147,3481969),(1148,72846340749793457857699976),(1150,227055728476213),(1152,59152836567704570843141095777907113990),(1153,6937317024745032777340859231633449),(1155,130857655943341),(1158,1387144423317872681),(1161,2892119),(1170,37782916629923850497703956),(1171,13624737989),(1172,76171182144862936817508547),(1173,92369177813049),(1175,139653010940079),(1176,9372026984762097533151),(1177,1612428320011780166),(1178,131957099831405),(1179,196819762864175),(1180,195720318378052),(1181,136353267695774),(1185,34156213174254881468850217),(1188,1585320400450560032),(1190,13355951675504417628234),(1191,896345364087651972124035006538),(1194,1080987070838218952),(1197,309514632083017362537793937460),(1199,1085498367852232860),(1201,8892402629444485013660),(1202,9371932388826541416610),(1205,1144037465285173341),(1206,1540370720738754642),(1209,959372835851509917),(1211,98966449619093),(1215,76775645018635407004860508),(1217,1153060609472340074),(1220,1544791303614152742),(1222,12544222866021097578525),(1223,170428664864793),(1224,105563317280821),(1229,70125667467950870230540424),(1235,1032497610029993780726429556818),(1236,136904298897604),(1241,119857573224594),(1243,1950086129193893913),(1250,423383449312124953),(1253,76774168707079781273452594),(1255,76775645018611214795644986),(1257,1148550411030372527),(1259,1396151622572613654),(1270,1585320401255964752),(1274,842268249215500451),(1276,72846451614928575923609761),(1284,130857723322443),(1291,195720318345284),(1306,1071985916682657955),(1316,959377234703327385),(1317,762647838073574096471553646642),(1318,3121509),(1320,14462598659850004201478),(1321,1582191371073917402547305542893572),(1322,255039224581416696507137130500),(1323,1711436585125814325),(1324,1711436585461358645),(1325,869299194237984922),(1326,9408924951216685138086),(1328,139104127639708),(1332,3383607),(1333,210470662604424519479910858758),(1334,140204713017569),(1335,14124589081768713752801872549542674436),(1337,1612350796187099174),(1338,14499483139698522718212),(1340,1071985916615409820),(1341,1139541013624758459),(1342,2810197),(1343,71637525768281353465749659),(1344,1148557009241342140),(1345,1396149973103820825),(1346,3481957),(1347,3984938122718229372978),(1349,986391685037809818),(1350,102765631471777038054629427),(1351,3481959),(1352,2941239),(1358,1630371791967707210),(1359,1630365194897940522),(1360,1071985917487964323),(1361,2711877),(1362,10330469444392132485142),(1364,195720318345252),(1365,1603335349118509092),(1366,3383655),(1367,3800412123638958202905),(1368,11363757331797856657444),(1369,196819762864207),(1370,188023401308239),(1371,13209409044480025837647),(1372,140204713017537),(1373,195719982514212),(1374,13208364209366475857993),(1375,1711436584387829820),(1376,2924853),(1377,170980635459634),(1378,3416405),(1380,12101573075742717714500),(1381,227806659927713056307292815380),(1382,227806659927695040259314450457),(1383,2924885),(1385,75264524646595421894131848),(1386,9445602263834016809135),(1387,4058747620859293802546),(1388,1148524020402397338),(1389,1400655222199984169),(1390,76473265913203121821540508),(1391,3416445),(1392,118761551667395),(1393,31132865413871204544430121),(1394,1711436584052072507),(1395,1121528811856863385),(1397,77380144655278989221634208),(1398,1603350194404778020),(1399,1144036913785069742),(1401,118761551667401),(1402,139104396091548),(1404,113262516822174),(1405,2924841),(1406,196819494158374),(1407,196819964190790),(1408,3121493),(1412,37782326334113491792052260),(1413,140754468479157),(1416,12544168813477774123033),(1417,1558298803558899738),(1418,3800470677032324612118),(1419,12987016787982039982112),(1421,869297544769216676),(1424,1711436585461358651),(1426,14294753301),(1427,495455339551440964),(1428,89464679944441726964629529),(1429,5),(1430,3383639),(1432,3449175),(1433,1603328202158710820),(1434,1139516820946329748),(1436,68010047216050380687458440),(1440,16980517057),(1441,38365611197765780921311502653806152128594427559940),(1442,3984960641266122113097),(1443,563012082405703748),(1444,4612172463818503004233),(1445,1153058409375531061),(1446,1711436584052072501),(1448,208915598762076),(1449,1540287703718445129),(1452,12544200348022960726041),(1454,1441187618846318624),(1455,10920724722354997215240),(1456,11806353092075854364703),(1457,11806208971939237896224),(1458,188021991850009),(1459,8560293671679284551816),(1460,9150666053127594803268),(1461,441404446032224281),(1462,139104932995308),(1463,208915598762044),(1464,11474127033020337799176),(1465,55617265986638058636501065),(1466,1612345298024710185),(1467,16980082797),(1468,14295400517),(1473,1603340847549096009),(1474,959370086870974617),(1477,13577312605488510935113),(1478,1035896640953155644),(1479,436899197338910793),(1480,486442641329111076),(1481,1144042955796766823),(1482,195720250826797),(1483,186923151433748),(1485,12544200348022960726045),(1486,12987016787981905911881),(1487,186923151433796),(1488,188022797254681),(1489,13577312605488510672937),(1491,12986944728738600329241),(1492,3579091739247664177177),(1493,89464679908407982143356936),(1497,463922444840378441),(1498,9445872513348911407290),(1501,196819964190755),(1503,4169446102448839475241),(1504,12987016787982040137801),(1505,1612349146651181097),(1506,1616842849465811012),(1508,7708172375834577044036901709504594),(1509,1603340847884443689),(1510,16711630906),(1513,2892073),(1514,1387144423384981540),(1515,1612350796187099206),(1516,1117015867520950365),(1517,3121505),(1518,4612122919274463854624),(1519,15975132595802635272200),(1520,76775645045663053291151562),(1522,14056689230934203318308),(1523,37782326334113491792052265),(1525,14020381282763132608604),(1527,1541591888941272553707278082113540),(1530,1711436585461702748),(1531,4058747620860099182662),(1532,4058747620860099182665),(1534,1603343596931948585),(1535,196819964190793),(1536,74962256307231159481466974),(1537,106389641527147772022104089),(1539,1657393389933281360),(1540,76775349807664434604990535),(1541,1891580569482674205),(1542,563012082002993225),(1543,1711471770639106140),(1544,13577312604387119996969),(1545,1603343596327903268),(1546,195724143591527),(1548,11363464597822077575204),(1550,441404446032314418),(1551,1139543212782231701),(1552,128656686538949),(1554,3800470677031989239849),(1555,15705358435),(1557,77380661380308926557708457),(1558,1396172513696243753),(1559,1396149973305196582),(1560,1121524415421202592),(1561,7707625167041995375460275823583236),(1562,6287802016356599351717242263961604),(1563,131957302050973),(1564,11252865191024542220294),(1566,4612194985665668546608),(1567,196819964190758),(1568,72846562326919315621159088),(1570,119860995194963),(1574,9408924974858399916207),(1575,1058450378654703779),(1577,139653010899039),(1579,1736788),(1580,60755311598650549368701076),(1581,846776247090618516),(1582,188022797328406),(1583,1062978717293699247),(1584,3121495),(1585,188574633525308),(1587,139104395993269),(1591,1711436585461702716),(1592,1116998272784769085),(1594,1711436584051974173),(1595,1603343596663513133),(1597,1058450378654703789),(1598,132507057873052),(1600,9445602264933326889115),(1602,65289410679062857581273236),(1607,77378373745326615895974041),(1613,96717644530288698296016921),(1614,229255087276082),(1617,1531277205324841037),(1618,104575662488404121520398365),(1620,37783101268515667889791026),(1623,17114284090),(1626,15121510078609214046209153087049875460),(1630,76775645036653103243051090),(1631,12544222869319833788441),(1634,15121652085187000624538223610226065412),(1635,139103993340097),(1636,1032507282617020698194937790505),(1637,14647124667723489001476),(1638,4605237288308995768375330607679298245719277572),(1639,118780540864369113610452996),(1640,12987016787982040137805),(1642,1657386792662081613),(1643,12101424440460393652249),(1645,113261375971486),(1646,93090424349583742737989661),(1648,231453775011890),(1651,869299194237984938),(1652,188022797279254),(1653,986407079945781434),(1654,1603340846676647972),(1657,4169446102448839548969),(1658,16644915299),(1663,10441199443482421362692),(1664,37783101313559912447180873),(1666,188022796804115),(1669,1715924790651093024),(1670,209464213725252),(1672,188022797279302),(1673,2810185),(1677,8458339264517798297546843941838887),(1678,11438098344855709638697),(1682,683372221236001323004608028690),(1684,1711436585461260333),(1690,12544168821175362166809),(1694,77379554490087314904653984),(1695,1878059875398467634),(1696,138554371817629),(1698,1603343596932210761),(1700,196269402898482),(1702,1121528812863496361),(1705,187473309876274),(1706,4612172461069723934770),(1707,14056842373115293614154),(1709,1342130966160039973),(1710,77379554359468630784540825),(1711,77380144857966262831554733),(1712,12765570287955625025562),(1714,8892344072205176938656),(1716,1396146674166259734),(1717,37782289553216984526004249),(1719,231452701007907),(1720,486442641329258546),(1721,1459212463790161989),(1722,77379554463061318086918296),(1723,11363640238757300838436),(1724,15532644931812305838116),(1725,7890624882221308542129837755727878),(1726,96718677547953526690521113),(1727,4169446090902021226537),(1728,1121499673456353444),(1730,15495544278082228994074),(1733,76776087785532469500395688),(1734,1153060606049755323),(1735,959370087072440473),(1736,17046896663),(1738,139650863153215),(1739,16711991398),(1740,231453775061042),(1742,9445818456959042003104),(1746,29621708139352918277373974),(1747,1711436584052072493),(1750,209463542431794),(1751,1724175665335251888982071854546948),(1752,14124447072712326717601454937149063172),(1753,1535780805556273184),(1754,554662426678488025538321612936),(1758,89464679908407982143356964),(1759,1751954682080706564),(1760,1085497268340482223),(1769,11474437796240113967145),(1772,9187564034978299257016),(1776,170428664815647),(1777,170980971003954),(1779,1144045709878091934),(1786,111225344864155832655814697),(1787,1531292598890307604),(1788,1711436583985127484),(1789,1139513522209980564),(1790,188022797279257),(1791,13577312604388932247600),(1794,129758144454863),(1796,188022998654998),(1798,195717969240100),(1800,1540281106044280857),(1801,188022998655046),(1802,1540287703919845449),(1803,12986944728738130567197),(1805,8043739782374401204373),(1806,188186834760201105790816354310),(1807,9445602264932790018197),(1808,103373488123058029636821012),(1810,9334926305739763105938),(1815,130305551278274),(1817,8892344072204908503200),(1818,9445818456959444754633),(1819,15532464787827211018276),(1820,140754468872379),(1823,136901614280841),(1824,1148547663123669167),(1826,112162871140533),(1827,918837140670292132),(1828,1062978718233223331),(1829,1630365194897940554),(1831,77380144857966264442167465),(1832,8781713157805858996423),(1833,70126184012814281074090120),(1834,118761551470745),(1835,7969822190145497145480),(1836,3615931167705135464473),(1838,2924887),(1842,14020088508102268952661),(1843,14056711752231344865312),(1846,1711436585126027349),(1847,14462751801482010001480),(1849,195721459228708),(1852,140204712927420),(1854,563009331411722281),(1856,11363757335096391540756),(1857,140754468872427),(1858,70124486750212318741995656),(1859,117269973957713831009583108),(1860,103366442524709),(1861,1878102211830980715),(1862,12986944728738533384224),(1867,959372836119945369),(1868,188572821504050),(1871,1396146674367512598),(1872,140204712665269),(1873,75263602201309745218134152),(1874,1540287703919747097),(1877,1071986469458370723),(1878,11476992165),(1880,15348114446727740964889),(1881,1711436585125765173),(1883,959366237774971033),(1886,229254349103172),(1887,1387177409069359140),(1888,1396148323836280854),(1891,14020507397294648033377),(1892,131405465313438),(1895,70125667485961969869537416),(1898,4169428084752600703049),(1899,17115798354630369074304859490714959876),(1900,4543794602070552273357612181078166),(1901,5152286700545276938076909480935506),(1902,4169446102448839639090),(1905,11806479210458210852889),(1906,633893007081312119729128022171),(1908,4612172461069388365874),(1911,12483723315),(1912,486445390779555913),(1913,495455339551465540),(1914,495455339551563849),(1919,13356212885382383886434),(1925,96718677764131257546375213),(1926,140204713009345),(1928,14698406047),(1929,72845197051658138817970329),(1931,864779649745617045),(1932,139104932946113),(1935,1013427027838517396),(1937,8633923006041897058458),(1939,11363487116369768685587),(1940,103915929772194),(1945,139104395993275),(1946,74961259993876903796998308),(1947,140204713058491),(1948,145655974592827369775372087065332959723524),(1950,139101912670395),(1951,112163139592379),(1954,1153060609002791125),(1956,140754468872373),(1957,1121499673456353443),(1958,3568273055513280451850332952877958728884731908),(1960,1058467972921122988),(1961,112163139592373),(1965,56826302738952798155849876),(1966,123709353566356),(1967,1080961229026295973),(1968,1878069771338784859),(1973,103371644034197779305365586),(1976,139651802579102),(1980,58337459986447837324140680),(1983,4169459615445604016169),(1984,140204713058485),(1988,9371900806447699099698),(1990,128657558904986),(1991,72846303896839356083912840),(1993,31133455799765102011908146),(1994,508965587268436018),(1997,8892402629446632571036),(2001,4612194981814492168239),(2002,139104060276923),(2004,999919526887252140),(2005,64080005230591513344573586),(2008,12544930007587377619012),(2011,441404446032314427),(2012,76775275858543159280541754),(2019,534854176828936405283429826696),(2023,1144037463138140328),(2025,77380661380311125581226160),(2027,860290344910356643),(2028,138554573144173),(2029,3615976216347537866802),(2032,117111143178397),(2038,4612172441275964235802),(2043,1612350796187099177),(2047,9371981877839135318084),(2048,117111143178387),(2050,2089328378258794144120633433391108),(2056,1121502422705283220),(2057,105563922063512),(2063,1540287703718445123),(2076,8670956115124821655739),(2077,136352328220729),(2078,846777897163530409),(2080,129207717552335),(2082,2031847),(2088,118761551274137),(2089,633893310419657238951633584304),(2090,17047388243),(2091,120410080534679),(2093,114857324944418279247052986),(2096,13577366650333441122352),(2097,123709353795737),(2104,8670956115124821647541),(2105,113811936993429),(2106,1053962722549907605),(2107,1121524412467937428),(2108,76775645018617813073723452),(2110,5192893616666457123424463413010607),(2113,139104060276917),(2121,140754468569269),(2125,8707921669113622519971),(2127,77379554359467530467483801),(2128,71335294173751263377039523),(2131,64080005230593712703373458),(2132,842274297536159913),(2134,1540287703718371353),(2137,186926976696405),(2148,117111478722713),(2149,633893007081312119729866277033),(2152,7527118359970660556956),(2154,9335110950575706284185),(2156,139103993036956),(2159,8634062623128440471701),(2160,8634062633576015757464),(2161,7220805245081456353340006162628614),(2165,10625756950164750401559),(2168,1914091971288031279),(2178,9445746397715199697053)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2467373 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x146429a84e10409 0x75c0448451093e 0x5c41018667017a 0x108410a8faa8113) (w 0x3b1c13741d7874e 0x226444e8aad122e 0x7d40b38a1083eb 0x296c12286910d96)) (q (w 0x1a4c0eb8a250d82 0x234310905709da 0x80c028817300be 0x1e04522417182e2) (w 0x10ec009817083af 0x1184244848b08f2 0x321404880af0112 0x10c03080cd031a))) (q (q (w 0x199401980e50672 0x3822019c11b0cce 0x286c1ba85d9114a 0x5e40cc8a11144a) (w 0xce402180331cae 0x199c00b80e5017a 0x28da019d0c90236 0x22651e8a2f14e6)) (q (w 0xce405781931909 0x14b41e18766819b 0x1144251849f0cca 0x394853805281cb) (w 0x5ac71283a71672 0x3e405380b3019a 0x46e02183390066 0x1943c0878f0e7d)))) (q (q (q (w 0x3415a8473074e 0x5ac712818d08e2 0x3e405380b3019a 0xcc0b080430672) (w 0x2be40788a4480cb 0x3415a806507aa 0x38940b0818d08e2 0x29c05980cd02d6)) (q (w 0xcc021833901f2 0x40118a4480cb 0x196032811a8047 0x2e0e78f790015) (w 0xdd40b385d91b65 0x3c65128a111436 0x3e405980911672 0x5840bc80430672))) (q (q (w 0x1ef208dc0650066 0x150420a841f1e96 0xce4021811b0cce 0x18c0198161031a) (w 0x74c15d836c8237 0x1294296805302e3 0x334021865f08ea 0x3e4059802283eb)) (q (w 0xcc0218b390672 0x46e0fa811b03ea 0x28542a28fb713cd 0x3c4613873918a6) (w 0x14c1ae84e90d1a 0xbdc57c8ec90526 0x394c098822103a6 0xad423081790122))))) (q (q (q (q (w 0x10ec01189b3001a 0x634005803708e6 0x33405980650236 0xce407c80a71672) (w 0x7d601981610086 0x7d4101c66701e1 0x2ce401b84730046 0x1940bc80b30122)) (q (w 0x5840c6811b0016 0x10c19c80f9014e 0x23e4029400b8066 0x394c25182c509ce) (w 0x3476740378406 0x3e4059865f03e6 0x5840c680430672 0x7d6005811b0066))) (q (q (w 0x2c0fa8023006d 0x2cc0bc80650236 0x2ce406681610122 0xcc19c804301f2) (w 0x128422880348017 0x10c16085371e26 0x163c00b40238672 0x16142c5858f01e2)) (q (w 0x8c02940358016 0x8e19c804311f2 0xad408b82f706d9 0xcc021833901e6) (w 0x10c04a8220806f 0x64c62c40658672 0x2560198339015e 0x216a01bc03700c9)))) (q (q (q (w 0x286c35281671602 0x290c5128a3d1422 0xb04332803680cb 0x162c2c7800100ca) (w 0xd40bc800b0b0a 0xd6005858f148a 0x1144006847103dd 0x1764685885a801b)) (q (w 0x286c52186a506ea 0x5c5128a3d1422 0x31640bc80090cca 0xcc19c80350122) (w 0x2c2c785850b16 0x3b408b81fa802f 0x88400b83a70016 0xdb40e783390086))) (q (q (w 0xd600b8339166a 0x1cfc3c083d70849 0x3b40b58e25001a 0xad402981bf014e) (w 0xce402180350576 0x25400585850b1e 0x10aa006c017074e 0xe9c19c821503ae)) (q (w 0x2cd407683a708ba 0x163c00b800d0672 0x197c0b8400d8016 0x38431a4017801a) (w 0x3432f85850b16 0x163c45b800b0086 0x10c32f81f10016 0x22da01ac00d0672)))))) (q (q (q (q (q (w 0x11cc45b403788a2 0x2c2c78037006a 0xce4021865f03e2 0x25400b8053001a) (w 0x2c05380088017 0x1ca2004c00d0cbe 0x14dc0fc86e109d6 0x8c23987a08017)) (q (w 0x336c0c680f3014e 0xb047c7836d0016 0x7c400b80530012 0x254006865f03e6) (w 0x2619c80430066 0x2e5088375172d 0x287451385b51425 0x161c6c8400d82a2))) (q (q (w 0xc9c5b18bd4802f 0x1a946bc402386fa 0x21141e04033838e 0x279a01ac8db1662) (w 0xe041b58a471e66 0x1fc69a89a0806f 0x287c0e385471372 0x190c31581091556)) (q (w 0x19650a889d119e 0x22744d08b111495 0x35dc55540959072 0x1fc4dc8325038e) (w 0xf9c41c88cf012a 0xdc23e83cd142a 0xba45bb8cec806f 0xda444e88cf0abe)))) (q (q (q (w 0x291c1478a1f0a8e 0x291423e83cd0702 0x1bb451940cd942a 0x71c4dc865d0ebe) (w 0x2542c68b4b17aa 0x1e3466389f7019a 0x28ec23e83cd1072 0x2564678a151a8a)) (q (w 0x1f241b488850079 0x291c2b08ccf0ece 0x251c34986a50d4e 0x20e444e898712e2) (w 0x157c65180ba807b 0xf431d8731131a 0x251c0e381c10392 0x2274467898712e2))) (q (q (w 0x263405d855e807b 0x2aac35386a90e62 0x1494242803d19da 0x22744c38971128e) (w 0xf64678a1510f6 0x18bc0e48a6f0abd 0x18ec32087310c62 0x25452384470d4a)) (q (w 0x251c520803d1452 0x2274467898712e2 0xf623e83cd142a 0xa040e38b3302ad) (w 0x28cc30d86551372 0x233c01b806513ee 0x11f41e68a1505ba 0xa3c50f4037807a))))) (q (q (q (q (w 0x19650a8547007b 0x1942ad85b50079 0x285444e80371452 0x3a1a01bc47d079a) (w 0xdc52240958d4e 0x2ee6cc8a1e806f 0x3362dc88c910b5 0x159421f8a170359)) (q (w 0xdc2c388cf0d4a 0x11ac49940e1948e 0x290439d8d4d1466 0x161c46d89f701c2) (w 0x191c17640e1806e 0x20e407083190702 0x38652282cb148e 0x3c61b5885716b9))) (q (q (w 0x3e62f4852f0c3d 0x3112078c2cb01e1 0x27144f341178a8a 0xd7c0b68de68237) (w 0x408b415186ca 0x16d45d44157a0aa 0x5ae4b58a4682cf 0x26844f3892b0375)) (q (w 0x365451489f7148e 0x287c2a6812e82e3 0x64e75e88a6825f 0x5c64f382d302e1) (w 0x3ea0ddc57f0ad1 0x13ac1d441bf82e6 0x358427d84b283af 0xe00180790b4a)))) (q (q (q (w 0x21a203cc07b0c6d 0x1e405182e11b7e 0x136c3e687b70fde 0x1d4c2ad825d026e) (w 0x2b7c56285471bf2 0x25ec000898680f3 0x7be0128964826f 0x28cc4dc846b0c21)) (q (w 0x2b9c39d8d4d140e 0x162433a41f18b0e 0x1b5433c41f38f36 0x157450a41f5895a) (w 0x187a0fcc0910166 0x27da0fdce5316ce 0x30c208dc9a10236 0x88a101c2810332))) (q (q (w 0x1c8c7898087810e 0x514030805f1ca6 0x161c0218541067e 0x39e41398a6c840b) (w 0x16243308180840f 0x82e3318ad28303 0x812107c7391ee1 0x2ea2108c6610e76)) (q (w 0x57c7a842158bb2 0x8761668ae282bf 0x3102112c20f1275 0x2b32114c2c10cca) (w 0x216a11ac5b50a8e 0x2d42b442378d4a 0x1dec3c789f68473 0x9160218ea2847b))))))) (q (q (q (q (q (q (w 0x2bc0b18a6110b1 0x1e2c1ce833705f6 0x58e3c7877b0f1a 0x1c14021846101c9) (w 0x14c39d874312fe 0x58c7a581d31166 0x2bc04882f918a6 0x16d43c582fb014e)) (q (w 0x363c1478a1f142a 0x1dec5148337073a 0x16410740e58f1a 0x1d8a0b1c05d00b6) (w 0x1bd2072c39d01ca 0x91e2b2856909d6 0x53427587430ac9 0x86442c839d0e8a))) (q (q (w 0x966275856484ab 0x285450f81671341 0xa3c62981171452 0x1e340728255047a) (w 0x1572072c2190ef6 0x101c52041679136 0x8f622985648433 0x95602982590ecd)) (q (w 0x97632186bb0431 0xcc412e87450ec1 0x58c7a581d105f2 0x95405680e5047a) (w 0x58e39c8569016a 0x7464f5890d1355 0x8f6198879b0e9d 0x95629285b90f75)))) (q (q (q (w 0x244212ec33915d5 0x151c77442639056 0x115c05a805284d3 0x1ca135c5650ad2) (w 0x16fc50d407384c2 0x29f44b642619422 0x8820d1c1570346 0x198c2c38041010e)) (q (w 0x6642c58160810f 0x9b675b89a08443 0x291a137c3cd1f61 0x10410f42778ea6) (w 0x17402d822484f7 0x25cc7a990d080b7 0x1cec822405d865a 0x16602c805a8507))) (q (q (w 0xd7a02dc3d10449 0x5cc72b429187a2 0xf5c1ea82248527 0xa7e3ce9104852f) (w 0xa8e2dc8d5710b5 0x279a154c24306c9 0x28cc4fb89b9185a 0x25dc79f83608567)) (q (w 0xad62b2856908ae 0x89215bc28f18a5 0x3b6a16fc3db07b2 0x1072170ca1f0a8e) (w 0x30d217ac8cd158a 0xbde42188a7203e 0x181408784f110d9 0xb2c0ad4343886a))))) (q (q (q (q (w 0x25c418c8ac50aba 0x5b41f14345930e 0x25b20b6c36506be 0xd3e33384a30086) (w 0x2740dc8c130fa1 0x163c4d082e105fa 0x16642b98461069e 0x10fc00e8b31119e)) (q (w 0x15740488987089a 0x27644e85470aae 0xb644e880e513cd 0x200c03d87b11ade) (w 0x111400e809d12e2 0x65c44e85470aba 0x1dec3c7878d140e 0x1e2c3bd8a410c56))) (q (q (w 0x16245a5407b8896 0x155c170409d8f1a 0xb6650f8a290b6a 0x3b6403084790589) (w 0x199c7e3853f0022 0xd12162c58f0086 0x230c187860907d6 0x229c4578b311096)) (q (w 0xc6416280bd0aea 0xb642a0878b0596 0x274404e8a290b6a 0x1cec0848a1f0cce) (w 0x3022162c55707ce 0x18ac7c48c1d087e 0x199c021858f05a6 0xb662ab8a330a8a)))) (q (q (q (w 0x230c44e807b0ab5 0xb644d081850c12 0x4245198a1f0b6a 0x27dc07289e70e76) (w 0x28a42a285570f1e 0x1e342ab82b70f1a 0x58c579820080f7 0x285439d85831466)) (q (w 0x2daa03dc78b00f6 0x55c0848c530c56 0x28cc4d085830b12 0x1ec39d85410e9e) (w 0x199c19a80e513ce 0x1e3c2a081a280f7 0x314c2da82c513ee 0x274404e8a29143e))) (q (q (w 0x155c0ab866700f6 0x68e0cb8557051e 0x35a46f080230629 0x20dc42587c31186) (w 0x229c4578b310b76 0x314c2a681211752 0xb2c4b88947143e 0x28a40c280c30632)) (q (w 0xade03d80de8047 0x268401180dd02ed 0x1e2c520809d1452 0x27445a5878f13ee) (w 0x160c333873b00f6 0x1592011c1a3142a 0x10c0a280610de6 0x1e3c15b873b0046)))))) (q (q (q (q (q (w 0x28542c18b4b0f16 0x1ec4e8809d0346 0x249c5f040238cce 0x287c2b480b114c2) (w 0x2cb42a18e131476 0x10fc23f8877155a 0x290451485250aca 0x161c5038a3308d6)) (q (w 0x16d450f407b8046 0x51608481ab01bb 0x281c519807b142a 0x1ee5208a290046) (w 0xd820bbcdf513ed 0x2bec6de41a392ee 0x2b0c61741ab95da 0x38401b42b785a6))) (q (q (w 0x3042070c917006f 0x1bf410b89b909ee 0x1b442798706858b 0xb866ab875285b3) (w 0xc3e36d86dd0449 0x3b8c4f3840f04d5 0x2f6c5ce426b8b06 0x28a450f816b10b6)) (q (w 0x1e5c5a54315948e 0x5a440243458afe 0x17bc2f8822482d3 0xd663c6868e869f) (w 0xd6e15c83d50851 0xd760cc879d0855 0x285451982d31395 0x37a1b1c9e70046)))) (q (q (q (w 0x69450a436d8e72 0x279c16689d0834b 0x23e047805886eb 0x104717801303b1) (w 0x160c2b6874b0b0e 0xa220ecc73b0ad2 0x212c57a83ab1b2a 0x309c03381170e6e)) (q (w 0x1d8c60f81d90e76 0x1ce47a48eef0d7e 0x2db4359878b1c72 0x7c06e836286f3) (w 0xde41ac8c531ed6 0x19c08b8805100e 0x307c0ec873b184e 0x3d2477786bf0ec6))) (q (q (w 0x1acc3c58e390e72 0x7e39c802316da 0x45c39b884b0565 0x1cec613873900ce) (w 0x161c0d840679dde 0x1ce403385690b06 0xeac7a48e390d66 0x2bd43c58763183e)) (q (w 0x42200fc01f16da 0x7c32a878b1e8a 0x26e410e8a3280cf 0x7664e889e713ee) (w 0x2a3c3158eef0fcd 0x270c0e889d88567 0x236441b82b30a9a 0x25e2a6809683a3))))) (q (q (q (q (w 0x18ac5ba89ab1346 0x19c25a81d108d6 0x309a0e8c01f0cc6 0x153441a87c51d06) (w 0x1e2c0e88a190742 0x7c32a80670cc6 0x378a0e8c4b51dde 0x27ec4ff82090a9a)) (q (w 0x198c25a8eef03a2 0x19c00f86610caa 0x8262a68a1e83a3 0x26ac4cb82f11431) (w 0x1cd4398854d13f6 0x198432a866300ce 0xc6c30842b3803e 0x26ac4e18a190ade))) (q (q (w 0x161c0b2854d03a2 0x11c32a8b410566 0x19c00f86610cc6 0x762159c067022e) (w 0x198c0e88c531e66 0xacc033801f0caa 0x28cc16d89e683a3 0x7c32a8c6718a6)) (q (w 0x74407282b300ce 0x7e00f8661140e 0x7a033c3bf056d 0xea43b1401f8e72) (w 0x7c3c5875f0d7a 0x11ac4c48b52803f 0x7662568f3883a3 0xace1fb89911379)))) (q (q (q (w 0x8d206ec0dd1429 0x1a5c12a42358596 0x287c11a89a084ab 0x2d6211aca29142a) (w 0x26844fb820d1602 0xe040198916841b 0x1832019c32514b2 0xa641ab42db9152)) (q (w 0xe3c3b185871e7a 0xd5e3a18299851e 0x1e3400f873b00f5 0x3dfc5c981ac80f7) (w 0x3e344bb807b1372 0x27441ab85650ad2 0x1ee14c80e50002 0x1ec00f80011481))) (q (q (w 0x1ec0008a3a80f7 0x1ec00089f680f7 0x1d0c2b4407b8c2a 0x6b603d8bb520ea) (w 0x159403d87431769 0x181c519407b835a 0x1ec14741ad940e 0x13c61b908280f7)) (q (w 0x29046bf89b88533 0x3e521abca3b13a2 0x2f921b1ca41079a 0xde652b838107ee) (w 0xe2e0dd90df1351 0x27dc4e8846914ad 0x28a41c08126872f 0xe7e4fb89d1148e)))))))) (q (q (q (q (q (q (q (w 0xe8603d8001148d 0x150c50b82d90e1d 0x28ec5208a33129e 0x233c46d88f711d2) (w 0x16643aa89171232 0x3f64613828f0aae 0x1ec000873b06d2 0x10c4cd43a38742)) (q (w 0xe9e4938c210a0a 0x28cc50386cd1de5 0x186429f8a3b1482 0x3f644bb83a70b56) (w 0x421f81bb0afe 0x3e34046807b0e76 0x162046c28f1352 0x3d2c1fd83a788aa))) (q (q (w 0x3e34045808d207a 0x6ec4d4874f20ea 0x2361d1828f0afe 0x1740568ae100b1) (w 0x6ee7a5874305f6 0x16ba1dac56305f5 0x255423d8fa920e6 0x16402984bb03b6)) (q (w 0xed4800856d1fc2 0x104360813103a6 0x2340dd87a28263 0xe8c000807b051e) (w 0x161c2c181308377 0xe8c7a581bb0e9e 0x1ec39d828f011a 0x28ec0d68a408263)))) (q (q (q (w 0x1ec0d6ca291fb2 0x73411141bb8002 0x16415d804303b7 0x114c37a808b12ee) (w 0x15942b484571f1a 0x6ec2c1874f0f46 0x23403d81310002 0x2d2a046c28f0e76)) (q (w 0xa3c3d181bb0b06 0x23419a89d10676 0xe2c03d873b0002 0xa3c046833f066a) (w 0x1ec4d481ac811b 0x23433380150002 0x1cec147807b0d82 0x21c0318074811b))) (q (q (w 0x35343cc82c10b06 0xe2a031c6630676 0x1d3c147833f066a 0x198c147857f0f2e) (w 0x7241574075811a 0x1f0c1bc883307fe 0x614165838100ae 0x26844fb83c7123a)) (q (w 0x4dc4b8839f072e 0x166436b86d50d3a 0x1ec52381fd1726 0x18c159800113a2) (w 0x190c08486cb011a 0xe5a098c0011476 0x4c41088a0701c2 0x2340318a4713a2))))) (q (q (q (q (w 0x1ec32181090d96 0x15441aa40e18002 0x200c541831108c6 0x1f0c135818f140e) (w 0x245c48e88451662 0x28ec36a86d7128e 0x1bd2098c3210186 0x3d2c81e80ad074e)) (q (w 0xda42b285691f1a 0x26844fb813116de 0x309c2cc81371476 0x190c08482490002) (w 0x2340318a4701c2 0x432181090d96 0x30e415740e180f6 0x326c1ff81c9078e))) (q (q (w 0xb2c1c087c306f2 0x1b5c36a891d030a 0x11a41cb89a113ee 0x274409b8a3b12e2) (w 0xc5c19f8335148e 0x7f45c9859901c2 0x424365808d00c6 0x38603d80010c86)) (q (w 0x2cc41e380930d6d 0x245c1cf8839108a 0x27441cb831d0702 0x251c2cc813708d6) (w 0x27dc2c389a1148e 0x1ec0708583140e 0x1b2c04680630002 0x1f7a049c6430212)))) (q (q (q (w 0x3fc74585e1078e 0x29d47a58f2314a2 0x173c1b4838313ce 0x2d445b785030b9a) (w 0x309c08480c30262 0x251c2cc81370c86 0x1ec2348a4712e2 0x451d86d50dae)) (q (w 0xcd447c8335030a 0x1044d089f70126 0x18c07085870b06 0x424365808d0cc6) (w 0x28a45b986430002 0x45238a3b00ea 0x2cc6da409380f6 0x6c407e858720c6))) (q (q (w 0x4245038093008e 0x1bd2049c0011466 0x15942b48f8d08ae 0x17742aa8ca481c3) (w 0x1f643d4804b058e 0x3f643788751046 0x133c087838319fd 0x245c2cf85a11bf2)) (q (w 0x4c644c889d1056 0x4de1c082cb17cd 0x2e420d6c3d30849 0xbca0d8c2cb038e) (w 0xc7c09b41bb9b62 0x846418827c826f 0x2c6c1588f5f0855 0xc6c5af426b8722)))))) (q (q (q (q (q (w 0xc6c664427d83ce 0x1a22159c2cb0c56 0xbce49389291c5e 0x80a0b2c04702c9) (w 0xcf40cc828d037e 0x18a42f780b6837f 0x17245ac40b78c46 0x51c09f82a88407)) (q (w 0x8562a68214827f 0x34a142c5b50509 0x3c09440d3801e 0x460088128801f) (w 0x16203bc07700b1 0x49402c408b8116 0x29e0538058824b 0x162054c0a900b1))) (q (q (w 0x46402c411f823e 0x16605680588233 0x7d2056c6e70d11 0xc6407841298c66) (w 0x7d63218b8c81e3 0x7ba146c62b1285 0x18ac16c41ef8002 0xb66165840a8553)) (q (w 0x81201ac3210069 0x1b4098420595ce 0x4c631581d080db 0x1e656280791bed) (w 0xc08780550965 0xe2a385a10b3e 0x1566088d7d1e99 0x14ec0e8c6651855)))) (q (q (q (w 0x16fc06b8236867b 0x1e3458540d78bb2 0x1d8c0eb875e86ab 0x75e3c6857f0aca) (w 0x3852188c18f0621 0x38521bcc5d9114a 0x16e41bc438b9226 0xe5e5ef88d486f3)) (q (w 0x9721cfc4611c25 0x159a12ec1990f3a 0x2f344f143a38b02 0xed63c88e82874f) (w 0x1de203ec07d1a49 0x162c71943b7869e 0x1e62df80788777 0x16aa1e0c7871fa5))) (q (q (w 0xf021e1c5110a16 0x171463a43c18a66 0x1c2c39c846887a3 0x5600a89a887b3) (w 0x15d21efce670ead 0x3062a685e50182 0x39621f0c1e700cd 0x139c2b243e38a9a)) (q (w 0x1f921f4c0530c3e 0xcc4dc43eb8da6 0x18ac2df8b468067 0x291c51983cd143e) (w 0x27dc0198a4087ef 0x1ad40f74033948e 0xfee83885f9097e 0x1f721fec5c91599))))) (q (q (q (q (w 0x1f3a200c5e30bca 0x1c1c386825304fe 0x100e0918a8a84ff 0x16b42d8850d0449) (w 0x12ca202c4030f66 0x2c42b344099546 0x10462df803c8817 0x19b46cb87391725)) (q (w 0x2c9466b44138e76 0x14943fb887f01c6 0xee195803b030a 0x15ea071c1931a21) (w 0xb2c1b1419388c2 0x155c20887528657 0xd8e51d8a410d2e 0x26e411e81b113a1))) (q (q (w 0x105631681f30b12 0x26e40d8835513a1 0x28ec3168a410d2a 0x1974333882686ab) (w 0x2904209869506aa 0x3bd451943559476 0x105420bca070e76 0x290420983550d2a)) (q (w 0x104c20b43559476 0x105651d8a410d2a 0x8c4e880e50431 0xd5420a873b013a) (w 0x333204ec557034a 0x8ac26984af0b82 0x2a7c725855b044e 0x232c46988e30f82)))) (q (q (q (w 0x251c4b88d450896 0x3945e6862d130e 0x196c3338406882b 0x28ec0728415140e) (w 0x199c4448a32880f 0x29041aa84070cb6 0x101c4e8832b0826 0x155c51d8a410826)) (q (w 0x287c0d2809d06aa 0x155c1b183a1148e 0x33cc0728bcc813b 0x39941d0432b9112) (w 0x2745148a3b1482 0x29047328a4686ab 0x1cec32443639452 0x86407288888743))) (q (q (w 0x222210cc1a51466 0x8c10c878f1616 0x69439d8a330742 0xcac4dc42198aae) (w 0xd8a195ca3b1482 0x28ec04e83550432 0x5dc01d88fa813b 0x314c5fc403b93ee)) (q (w 0x5de0118a070412 0x1ec10481fd0655 0x5dc4dc42199466 0x1cec51986330432) (w 0x1ee51d841300f6 0x29040468237143d 0x5de03d8a471452 0x3acc10cc73b139d))))))) (q (q (q (q (q (q (w 0x291c34b824913a2 0x285451d8a4100f6 0x3a2a0bbc177013a 0x233c5fe89d10662) (w 0xec5c588f511e6 0xd2c675403b8d2e 0x22342588005058e 0x1f54025851f1052)) (q (w 0xa9c83087070952 0x238c4798a9d153e 0x10fc49c88cb119a 0xec50385830aca) (w 0x173c2e6808d1372 0x104c11b8b51143e 0x28a450a8987128e 0x27403d8a470d2e))) (q (q (w 0x5dc4d08a3b1482 0x67c2758200800b 0x28543c689a90ec6 0x1a201dc005013a) (w 0x1e340eb89a90fb6 0x27450a80050076 0x2b5c3338a068077 0x1cec1048a3306ae)) (q (w 0x54165862d0826 0xb0c4fb879b1696 0x27445238a411476 0x27450a80050afe) (w 0x200a034c03b0d82 0x12bc2ce87a905ae 0x2a740de87cd0baa 0x233c4728e7309ba)))) (q (q (q (w 0x26e410b88f511e6 0x261c4a389710826 0x18b400285fb013a 0xe0c34a87530276) (w 0x27dc5208a3b18de 0x16203dc03b148e 0x26a42b48f4b08aa 0x31bc207836900a6)) (q (w 0x291c51d8a4120b6 0x15fc03482390076 0x4ee04e8a15000a 0x32f402885d707d1) (w 0x4ec3cd81f300ba 0x8e439d80750412 0x2854002857f00d2 0x14f45e6413b813a))) (q (q (w 0x8247398cf30372 0x8f446c8015119a 0x4ec4dc807b1786 0x1b04034873b1466) (w 0x15fc316803b148e 0x104c04e8a15000a 0xfa002ca3b1482 0x12bc12781a905ae)) (q (w 0x54c5768a1f0176 0x291c7ec808d153a 0x3fdc50389b90046 0x1cec51986330a86) (w 0x25c451d8a410826 0x245c46d88cf128e 0x16002891911d2 0x565208ba313ed))))) (q (q (q (q (w 0xee022873b03f5 0x14ec3cb86610b12 0xfc3a6836c807f 0x1e5c2c486610e9e) (w 0x1d3c3a680de807f 0xec034c7390b12 0x29fc008403b8b12 0x3f5c483805f0116)) (q (w 0xd7c0a8816d06ca 0x99c13982ff1b16 0x1b04364804d04e2 0x1ce439d83412126) (w 0xec29a8589007e 0x1ee1c7810880bf 0x128a02fc06900bd 0x1be472886890872))) (q (q (w 0x37c7228e3f18be 0xfc39c80051b16 0xec29785350e9e 0x1a62c4873b00be) (w 0x39142018c5f0449 0x1a40028d8b01be 0x14d43a7803f0e72 0x1cec02f803b0a5e)) (q (w 0xee02f819f0b12 0xb8c5e682090439 0x27dc00280330f1a 0x17e39c8a331372) (w 0xfe01f873913a2 0xdd45e68dd30201 0x26e418d81e705ba 0x14663805e80d3)))) (q (q (q (w 0x291c00f878d00f6 0x17e321858900d2 0x1a600f88d70009 0x22e52382dd139d) (w 0x60450a8461155d 0x1a40458661068a 0x26e4321805f0696 0xa044e889a1008a)) (q (w 0x28cc2c4803b047a 0x1d1c045403b8e76 0x1cec51989b9148e 0x19840028cc71482) (w 0x1ec01f405f8076 0x162416e805f0066 0xfe01d86610e76 0x233c3e18d7d1201))) (q (q (w 0x2474226844505ae 0x9dc5a38ee9122e 0x25c450f81a50b7e 0x291c352862b130e) (w 0x17e50a831f0556 0x10fc23084bd0879 0x26845a38801014e 0x285450f805f0b7e)) (q (w 0x28cc4dc862b0212 0x17e52380051482 0x90c02f90631ae9 0xbe40a4853514f2) (w 0x6e43a490771c8e 0xc7c14681ab0d96 0x16240f389f71b16 0x1a944dc873b1466)))))) (q (q (q (q (q (w 0x274400283af148e 0xec3308a41007e 0x386c07c822480bf 0xd9414881990172) (w 0xe441358ead2022 0x1624198853d0562 0x22e21f89a880f7 0x40442188cd0c76)) (q (w 0x2bb2046d0631342 0x1d6446583691d12 0x2ec2df87c5122e 0x42450a81a5143e) (w 0x1ec5e682d3011a 0x291c352805f0662 0xfc4e881e7075e 0xec3308a41000a))) (q (q (w 0x1cec51989b90c56 0xe1418f83fe8077 0x224c3ec8a7502f6 0x1b4c26a85271122) (w 0x1f0c00a870d058a 0x25c448c891d11ee 0x1a945198987128e 0x29044fb82ab148e)) (q (w 0xda421940159372 0x18ec0dc80150eaa 0x1a943158aed054a 0x17ec23e8a471482) (w 0x1e6c01989d11372 0x28cc01d87970f1a 0xb140d740158e76 0x2a14466891911e6)))) (q (q (q (w 0x11f42fd8947002a 0x1a943cd89f71372 0x1e5c520878d148e 0x1bac7ff40158076) (w 0x281c12084770d96 0x12645194033887e 0x14503873b05e6 0x1d444d4803b887e)) (q (w 0xfe00a86fd0d4a 0xfc50a84111819 0x33a01fc015140e 0x43ac125812d045e) (w 0x52440488290762 0x5e407a87a90f6a 0x78c1fa80bd0192 0x16346ca89d703be))) (q (q (w 0x383459481ff1342 0x207c534884d10c2 0x20ec41a8837150a 0xaac0e38325121a) (w 0x2f344fb836913a2 0x235c6638763075e 0x25c401f8a470f1a 0x26e402385fb128e)) (q (w 0x143398015140e 0x1ccc4db403f8dfa 0x79c5b28b15115e 0xbc202fc0c308d6) (w 0x1ee02f87310e6a 0x28ca046c57f037d 0x268404ec73b00f6 0xf345e289328177))))) (q (q (q (q (w 0x545038a3308d6 0x42450f85bf034a 0x290450a801f148e 0x3afa067c73b007e) (w 0x24cc4fb88d9106e 0x11ac04e89a1011a 0x291c02389d1038e 0x33c39d8a33003e)) (q (w 0x281c4dc803f1482 0x1ec4d0403f802a 0x1cec519803f02ca 0x26e400a8a07019e) (w 0x28a458b8a40802b 0x71c15987fe807f 0x229a023c1e70636 0x42450f8e1500f2))) (q (q (w 0x261c4a389711466 0x1cec00f8a47142a 0x281c00a8a2900f7 0x27614780dc811b) (w 0x33e50a81451465 0x29042928b8f0079 0x545148a07011a 0x86201eca1501aa)) (q (w 0x3c645238fcf0696 0x1400a803d02ca 0x37e5308adc811b 0xaac39d80471465) (w 0x161c520808d13ee 0xf40b289d11372 0x2a484d8458811b 0x5ac01285690aca)))) (q (q (q (w 0x28ec3aa8693026e 0x7c44fb838116de 0x291c7e78037122e 0x274418d808d003e) (w 0x26e401e858702ca 0x281c05d8a07002a 0xe445e640379372 0x2b144348b6b151a)) (q (w 0x37458a8c531d62 0x28cc50a81570212 0xf60618a290662 0x29a459681130621) (w 0x10fc2b2408d955a 0x1a9404688cb142e 0x29040028f19148e 0x79c01e85831bb2))) (q (q (w 0x251c4d083230186 0xdc00a8a29130e 0xcc4519862b1372 0x287c5248108807b) (w 0x244450b885b087e 0x2ee3528a331196 0x3241d682d50f89 0x2cb4315808d0092)) (q (w 0x261c4a38a690ae2 0x432450a40499452 0xc0c0c740f59aaa 0x2cb44c389470092) (w 0x2b9c52086a501ea 0x1b4c514862b148e 0x2ec556864b187e 0x1478c8a471482))))))))) (q (q (q (q (q (q (q (q (w 0x28cc315803d15ce 0x79c00a8a29006e 0x245a01eca331372 0x39452340498c4e) (w 0x314c104812f0236 0x2ee4d089f71452 0x3940b1836920f1 0x160c01e8a33003e)) (q (w 0x1b4c02a40f5806e 0xa34478885f038a 0xaac352808d0356 0x156061831f03ce) (w 0x160c72983c30949 0x892046c6610212 0xd8407082330246 0x3ba07cd03906be))) (q (q (w 0xc4c42487f70c8e 0x14c472280f9077a 0x154520808d0a6e 0x160c07a8a4702e2) (w 0x268406180bb0212 0x261c4a38971008a 0x79c01b80151452 0x27dc4dc831f1466)) (q (w 0x43240844045807a 0x15ac22b8e4480ab 0x3da046c0b31b1e 0x324036817903f2) (w 0x27b470b8609017a 0x229c46080bf19d2 0x269c036ca15128e 0xf845e6808d142a)))) (q (q (q (w 0x18ac5148a4712d6 0xcdc2c789f7063e 0x2361048c53143e 0x23407280671799) (w 0x5402280550412 0x28cc0f3862b006e 0xf44fb89b9063e 0x35c50f403d8e76)) (q (w 0x20e40dd8e36808b 0x245c35882d1059e 0xe045a68e7d1612 0x95a02ac1c7064a) (w 0x2a1440f87f91c42 0x302c2378aad165a 0x228c44e844d088a 0xb443828899113e))) (q (q (w 0x27c65f87bf18a6 0x2b9c4d0832907fa 0x69450f862b038e 0x42406e805513ee) (w 0x261c5198a151452 0x8da046c971128e 0x23452040498092 0x287c51981c70092)) (q (w 0x2f0a046ca290212 0x20640ff88d90e02 0xb2c0f385590362 0x28cc31581c711fa) (w 0x234523801f1482 0x4240d28015006e 0xf44e8873b142a 0xf44e8831b1372))))) (q (q (q (q (w 0x1e645a540159372 0x3acc7dc408d8cc2 0x1a945768a851232 0x1cec51989b9038e) (w 0x542c1808d1482 0x27e01b803d13a2 0x1404f8f19148d 0x160c01e89d1011a)) (q (w 0x11a04fc037002a 0xf44e88a410556 0x160c39d8a331372 0x27c4fb8037002a) (w 0xe423084a2808f 0x207c547827d1266 0x3afc31f883b087e 0x28cc31589b9038e))) (q (q (w 0x7c3308a470702 0x160c04f89f7008e 0xf44e8873b002a 0x5ac3224015806e) (w 0xf62ee8284806f 0x11e28f85db0c09 0x5204fc43d011d 0x10447c40bf832e)) (q (w 0x3a7a06bc6630492 0x88c0ee803916e2 0x114c09281cd13ea 0xef413289770ad6) (w 0x279c20789d105b2 0x30c19084f5030a 0x291c33182051342 0x35344fb8a29057a)))) (q (q (q (w 0x400f80150b06 0x136c26c87588073 0x161c2c188ac81cb 0x3534331833b0582) (w 0x3e639c898681eb 0xb34315811710d1 0x28346fc8a188203 0x1cec56f83770202)) (q (w 0x3d44fb4101851e 0xc7455884f50372 0x26842bf8a29002a 0x20dc56f81c30b0e) (w 0x290404689f6822f 0x33ac35289270632 0x159404882ed1d66 0xd2c08481170ad2))) (q (q (w 0x20dc56f8377059a 0xd12046c73b0002 0xdc3528a410cc6 0xddc3a880151d66) (w 0x1ce4080808d15be 0x40621b8516811b 0x45e4b4893f14a5 0x153439e8c9d145d)) (q (w 0x2340008a1b059a 0x4b62c082128237 0x236046811b1489 0x401208dc29d010d) (w 0x2d9423190ad1d4a 0xc745348b2d1d3e 0x11fa097c46b0186 0x28a4520852516f2)))))) (q (q (q (q (q (w 0x46c211413b8122 0x4ec3cc82c100c6 0x21dc17782eb06d2 0x11ac2c8812f106a) (w 0x28a44a3898708fa 0xc7400a833b0596 0x8d208dca331342 0x5164d0831d0212)) (q (w 0x5142c1811b140d 0x287c0b58b9c8237 0x25dc20241459452 0xddc4f381450ada) (w 0x291c21f82ed06d2 0x4ec2928f1908fe 0x5407a8a41000a 0xc741658a2905ba))) (q (q (w 0x300a07ac46b1342 0x29d41578521029e 0xf1c02b8a511066 0xba409383ff078a) (w 0x3bc5528b631292 0x6e407a89f7030a 0x7f44a38971130e 0xc7451482dd002a)) (q (w 0x314a02bc46b1342 0x1401f85d702be 0x2d7452389e7003e 0x46c4fb81851d7e) (w 0x20d43f8887700ae 0x281c09788bf10be 0x251c4c38583002e 0x5e51989a11452)))) (q (q (q (w 0x3745ce807b0cd9 0x164406a828f143e 0x69202bca071452 0x285439d855b0212) (w 0x230c44e83cd013a 0x11202bca2900ae 0x2a32022ca150212 0x279c56288690722)) (q (w 0x314c0908b6b114e 0x28cc084862b143e 0x55c50a8a290e76 0xcec01184911342) (w 0x18ac47e407b802a 0x1cec0ab809d9466 0x1ec4e882031132 0x26840ab8a151452))) (q (q (w 0x15c0118a470b1e 0x42405d407b802a 0x1ec10689d10e76 0x163c01181570922) (w 0x28a400a8a1500ae 0xfec4978aee80af 0x24c27a89e71ea2 0x6145198379143e)) (q (w 0x28a450389a113ee 0x161c020833511f2 0x5433180570b06 0x175c01f407b948e) (w 0x279c461840f1ea2 0x290400284f5006a 0x291c1bc8a1f00f6 0x281c00a8947130e))))) (q (q (q (q (w 0x27dc0c28a330b06 0x28a402b85871342 0x143a183ae80f7 0xfa03dc07b003e) (w 0x287c6298e151226 0x5c4e8403f9452 0x1ee02b858700f6 0x3d62d584bf00b9)) (q (w 0x233447b827f15d9 0x229c45585cd0b9e 0x3d42eb90ad1a02 0x5c4e886a5062a) (w 0x142928f19148e 0x7f44a389871482 0x161c4d08a29002a 0x15c2c18a071466))) (q (q (w 0x21a00bc07b07ce 0xb0410580630536 0x5403d833b002e 0x15c2c185870082) (w 0x1ddc7cd40178e76 0x2d420783fb1ea2 0x1fcc41b8e8113a2 0x291c514832101de)) (q (w 0x546a689f7003e 0x15e00b85690122 0x90c0918f1106cd 0x38146e080a9041e) (w 0x26848288c7d004a 0x9600b856900ae 0x31f402982bd2141 0x92482880a90766)))) (q (q (q (w 0x35a02bcd4d003e 0x14c39d83350072 0x61407889d1016a 0x12fc26380571342) (w 0x24401289e719d6 0x35344fb8a290ad2 0x2ea012c015002e 0xe600a80171a9a)) (q (w 0xe402bc25b13a1 0x5c6a689f7148e 0x18e00f816b002a 0x24403180b300ad) (w 0x5c6a689f7148e 0x15e00f816b002a 0x9402b80170ad1 0x146c35184de804b))) (q (q (w 0x20b441787d914ea 0x15ac15781d9087e 0xf1c3e183ff16c6 0x26c48d891d078a) (w 0x18c01b83df1612 0x261c50f816b00ae 0x1bf40fe894712e2 0x28a40c280251476)) (q (w 0x35344fb8381064e 0xb2c00f8a47002e 0x274487080151342 0x279a01bc017004a) (w 0x24c27a80e12152 0xdc39d83350072 0x7c5238a291342 0x5400b8d4d13ee))))))) (q (q (q (q (q (q (w 0x10fc0fa4037804a 0x39544e883810aca 0x28ec01b873b1466 0x27dc00f8a47004a) (w 0x9600a80171a9a 0x10fc28c824504dd 0x291c5148fb113da 0xa3c50f8a15003e)) (q (w 0x227400b8015004a 0xde48d88c7122e 0x35344fb8a47169a 0x5c00a801f0922) (w 0x2b940364039804a 0x2744629803700f2 0x25c44c380d50072 0x27dc5238a29128e))) (q (q (w 0x12440cb8a151a9a 0xa3c0d28a1f003e 0xde0128017002a 0xdc10680bb13a1) (w 0x28541478491034a 0x5400f8d4d004a 0x28ca00fc0171452 0x199c32e8a071daa)) (q (w 0x7c5208a29002a 0x8c0228a46804b 0x7c52080cf140e 0x1cec4d080151452) (w 0x245c1f780aa806f 0x18ac11b8049168e 0x291c3d1800913a2 0x1d3c0678a070046)))) (q (q (q (w 0x25c44c38c53004a 0x287c50a801f1482 0x28a400b828f01ba 0x28cc00a8037067e) (w 0x17742d140258e76 0x220c3ec84b30206 0x94c13f82ad105a 0x2a40ed8052806f)) (q (w 0x199c19f90510086 0xef415a89e68073 0x1744e882891d66 0x28a44d080ef13ee) (w 0x159422b85690122 0x11600a8025002e 0xe402982bb0f45 0x115c02290510a82))) (q (q (w 0x24645648a0708a6 0x2a1453487f710fe 0x10fc31d88cb11a6 0x28a400a85650ad2) (w 0x28cc3158025002e 0x7c5208a470d4a 0x1b4c36882868073 0x2fdc0bf81851156)) (q (w 0x824629803f1c2a 0x27dc4b88987143e 0x11ac5208a290a4a 0x2a8406f8124807f) (w 0x16c46758931023a 0xfc2b289270b56 0xe40118f19140e 0x5c00a81fd0c56))))) (q (q (q (q (w 0x28cc012801f000a 0x39240f740178e76 0x202c10780330d26 0x1d4493904119d6) (w 0x5c4d4857f002a 0xb2c0458d70803f 0x28cc3158693002e 0x2d940dc826c804b)) (q (w 0x201446588070c7a 0x96436440338f8a 0xb4c4f38069081e 0x5c2bf80150066) (w 0xce315846b0d26 0x1d540dc83691b01 0xe646589110c7a 0x944e880331465))) (q (q (w 0x1cec503801f0412 0x198c05f874e803f 0x5c2bf80150f2e 0x1a9401d8564804b) (w 0x7c2bf819f148e 0x7e0128a41002e 0x2d9458a8d1b114d 0x11ac4d080410186)) (q (w 0x2902019c62b140e 0xcc03f835907ee 0x2fc50a8017002a 0x28cc00f810902ae) (w 0x1a9477840338e76 0x1bfc543403b8b7e 0xebc1ba8f9315ae 0x1401d8a4711ae)))) (q (q (q (w 0xcc33187411482 0x28cc084862b143e 0x5c00a873b02ae 0x7c1e68a15140e) (w 0xaa425982e0803f 0x1ec447b88870802 0xb5422684451232 0x2d1c3a9811305ae)) (q (w 0xe42df8aad0f8a 0x28541478065143e 0x18ac4a38971130e 0x29040118a470d4a) (w 0x14339873b1466 0x274419a874f0f2e 0x5400f86670b12 0x115c4d44005802e))) (q (q (w 0x29a44c7403380a6 0x279c75b80391342 0x8e401990a903a6 0x18ac52086a5000a) (w 0x1cec3a78a330f2e 0x199c2c489d1066a 0x291c00b81f313ee 0x1600a801f0046)) (q (w 0xe042c486471249 0x27dc00283190596 0x2904352801703e6 0x540128023148e) (w 0x1cec04e4025803e 0x19450f8df91222 0xe040128a15051e 0x8c4fb8a47000a)))))) (q (q (q (q (q (w 0x5400b801f03e6 0x565798052800b 0x1f5200bc57d15e5 0x1d5c3a983850d5e) (w 0x17142e187d4803f 0x3e44c0401f803e 0x9619c8d5c8047 0xb22019c11900a5)) (q (w 0x6641108e5702e6 0x189201cc0430672 0x8a437182250322 0x199429d8c2b069e) (w 0x11644684b2807f 0x47c08a84bd00a5 0x1a2202bc2430476 0x45402b8a611502))) (q (q (w 0x18e1ed835f06c2 0xac017862b1629 0xae4ae854d005a 0xae015800112e1) (w 0xae015873b12c1 0x15948288d8d0761 0x1dfc1038e7920c6 0xe7473c402d8b02)) (q (w 0xae0158968805f 0x6b2032c1990775 0xa2c03940698722 0x3c0538f5a80db) (w 0x108c0c682bf0022 0x2b641e980691902 0x1e1c000832f0722 0x1ce3c3835a80d3)))) (q (q (q (w 0x26d203ac2d313c5 0x28bc4f189f3184a 0x1fe4678aba80f7 0x1f32043c02314a9) (w 0x8c53a408b8046 0x26e01187d08127 0x1f62025c0230095 0x1f7204ec0230056)) (q (w 0x2942054c02b0046 0x1ea2055c02b0046 0xac3d840bb8056 0xac0118cc4817f) (w 0x8c0158b42819f 0x37601587ac81af 0x1ed2003c02b000d 0xac3d740df8056))) (q (q (w 0x3c601183ac81c3 0x3d6011802b1af5 0x3e6011802b04ad 0x40e015802314d5) (w 0x42601580231c39 0x3b5a08ac02b1995 0x32d208dc0230056 0xf2208ec02b0046)) (q (w 0x438a08fc0230056 0xfba091c0230056 0x4f2092c0230056 0xac26b41278056) (w 0x4ee0118c34825f 0x4f6011802b02b5 0xd20a2c02317dd 0xac0db40358046))))) (q (q (q (q (w 0x8c6d7414f8046 0x8c17b41518056 0xac01182f482b7 0x256011809482bf) (w 0x58e011802b03b1 0x3f6015802301f9 0x596015802307d5 0x156011802b00a9)) (q (w 0x1e6015802300f1 0x5ae01580230801 0xda08bc023022d 0x7a015c02b0046) (w 0x964029401f8046 0xde04e808a8047 0xfe20b6c0bb0115 0x12c022417186fe))) (q (q (w 0x5ce39c8004808b 0x26d20bbc30b0aed 0x450d417b8f72 0x6065128a450bb2) (w 0x2ea0c7c0750f89 0x21ac05540c7818e 0x65e8288a608323 0x12ca02cc0590ad1)) (q (w 0xe2c5ce41918322 0x69642a88a6833f 0x1cd45568b2d02ed 0x267c02f8a0282ef) (w 0x1e043b141ab936a 0x6be2538b52835b 0xeda054c7cb0151 0x3f46b941b79116)))) (q (q (q (w 0x25340a98cd50e12 0x1c43a41bb8d9a 0x5241398022837f 0x3c3478c8a448387) (w 0x6761eb819c839b 0x5a446c830715f9 0x166c48b8bf483af 0x5b20ecc3ed006a)) (q (w 0x2a20edc0990142 0x20843e1890316c2 0xc7c46f88e1100e 0x11342de8b9e8153) (w 0x302c694818683df 0x60c5ee4187922e 0x7ce19c8c8e83e3 0x14ec626834f1c69))) (q (q (w 0x7e639c8a2e83eb 0x35aa0fdc173145d 0x284450d89cd063a 0x145a101c99f13c6) (w 0x357c24680530972 0x81663e830f0e4a 0x81e0f683c50619 0x82650885471a7d)) (q (w 0x35a105cadb1a39 0x21545e440d79006 0x6ea106c73115be 0x83e4a68129095e) (w 0x37407084410c75 0x84e1e380aa81c3 0x1d5210bc0c901e1 0x3a5a10cc63d05ca)))))))) (q (q (q (q (q (w 0x6642c08d651ea6 0x1665708058843b 0x886160832d0845 0x274c1ea82b920a5) (w 0x14cc29c82251ea6 0xf3c02d42298f3a 0x12e43eb803280b7 0x90411d8057044a)) (q (w 0x1de483e83b68067 0xcc34440578f3a 0x15f40e185688067 0x7520e1ce7914da) (w 0xe4417f82fb065a 0x8ce335844e845f 0x286a11ac0b318b5 0x24c737423d82e6))) (q (q (w 0x90e36785288483 0x5b625784ab02d9 0x3612002c0051489 0x42e166810b1006) (w 0x15d20a6ce450299 0xd0a122c54d1d32 0x1aa124c42f09a2 0x36b4590406b8366)) (q (w 0x411e41b38c56 0x11ac2a68c1c849f 0x29cc0c8859e84af 0x2364406844d0226) (w 0x46c7ed80cb060e 0x18ac1228869100a 0x3692088c1110b6a 0x41c0b6419185a6)))) (q (q (q (w 0x24fc4f18a37021a 0x1b94112410d82e6 0xb0402b90ca844b 0x15e3c383d3072a) (w 0xeda0dbc785036d 0xcc345425b8f12 0x290c5ec859e8067 0x411e854d0302)) (q (w 0x80c521426582e6 0x1594101c33902e6 0x184c29d82290cde 0x1e140008c4d0e4e) (w 0x8a60b982b90be2 0x15b4009820303ed 0xe9470f84c914ba 0x8a463e86b50d0a))) (q (q (w 0x331c39e80010872 0xae421385ef036e 0xedc01089f900e6 0x27a0fbc7850db2) (w 0xce401f80d108b6 0x984778409f8f0a 0x1945018a431422 0x42b6809f068e)) (q (w 0x3d741b7409f82e6 0x25c4e6420380ca 0xd1c01f81731406 0x387c0a1809f0406) (w 0x8fc34981f9074a 0x7dc348868912be 0x17c415c8073084e 0xedc2eb89f90bde))))) (q (q (q (q (w 0x1cf4000823d0042 0x5cc3c28cc70db2 0x1ce14f8c7c8043 0x14cc3ba82c10782) (w 0x284204bc021052e 0x27e0b98a031de2 0x1dd433780730e49 0xa5c29986d90f0a)) (q (w 0x5cc04b80210e7a 0x187c14f820480e7 0x1dd414b80730a66 0x863c2802107ae) (w 0x23c26184710a2d 0x1c48098f17027e 0x1ce030858b01a2 0x257c01984c3011d))) (q (q (w 0x39c076896318fa 0x17bc01083dd032a 0x40204bc6d90f0a 0x13c2b68f1f124e) (w 0x25c03885951e2e 0xf7430f862500e6 0x1e1403085ef0a66 0x13e0b980210db2)) (q (w 0x1860b980e913c5 0x18ac03a8e59133d 0x1ce2a6807182e6 0x25e0b9810513e5) (w 0x21a40eb407380e6 0x280c2a6846b0c56 0x5cc000823d00ea 0x2ec6ad8e0c81a3)))) (q (q (q (w 0x9341fa40e79046 0x39c404808b0312 0xdcc1a88353020e 0x32443088cb10a2) (w 0x200c0f681eb0196 0xadc0c888690f8a 0x290c2a683710c56 0x1d450189f313c6)) (q (w 0x3542fd80d1127e 0x5cc000823d00e6 0x162c72940738ce6 0x263c4cf86650086) (w 0x18ac434807b1086 0x1d44f989e30a9a 0xb7c74180730a76 0x411e8643009e))) (q (q (w 0x5cc1de80210f0a 0x34639e8a2e809f 0x3a0a027c173009e 0xcf403d40e78f0a) (w 0x15341df862b00e6 0xedc000823d13c6 0x13c0db873d03f6 0x1b643c2802101ce)) (w 0x5cc01089f302e6 0x9f 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2089179),(1,258938084672289295428763177134649706772803397490016277),(2,254),(3,1842008533760098308),(4,905329640121639065),(5,12544902985990016761876),(6,1135030266031145053),(7,981874339568910491),(8,981891931754954907),(10,972894630990676124),(11,123709353992393),(15,122417759324477208761040900),(16,1148550411903049921),(17,1067471873238204572),(18,77379554359468630784417945),(19,918837140468826260),(20,145140366901257),(21,1240299888508299801068020814188795649823502200712427799913206678593540),(22,9408979012006949945497),(23,1148557008301416629),(24,136353670561861),(25,8781713157802972954779),(26,127243611942511277152346116),(27,23576857594774246886965252),(28,633893310161420840716457025689),(29,4612194981816237203529),(30,12986944727088863125535),(31,77380661380305077797396649),(32,13423018121),(34,262466865186226009010262474756),(35,12987016787981905911887),(36,4612194981816639905828),(37,1842014031989407748),(39,140203907703009),(41,13691617436),(42,37782326446708430278565892),(43,631422266597884352719930859677),(44,972894631259185314),(45,113262651236539),(46,959378883769442473),(47,463915846495182873),(48,837753100152062034),(49,9408979017502830321823),(50,1085491218744877209),(51,3615931169354604281894),(52,77077913200373682459181209),(53,128654538793125),(54,131953275003048),(55,65289853509026811628535944),(56,6862873399193665781816),(58,16644522035),(59,13020446739),(60,15385147557460670873604),(62,683372221236082405390422343701),(63,231454110416932),(66,1477255999693332548),(67,31132717844411217835343876),(68,13208985781440727531558),(69,1747438439814627332),(70,229256563482677),(71,873787398487720084),(73,1769956437951479812),(74,1747458785141817348),(75,12886147129),(77,1783467236833591300),(78,213860246470686),(79,954873079413923932),(81,10182836931263069331474),(82,10182981046451145187346),(83,873797844385079445),(84,59651195639226056322354070109649485865),(85,215509513912350),(86,1148547663124029642),(91,633902377990565717415929905312),(92,116558635663509),(93,1751936541212688388),(95,1787965338231652356),(96,188022595510297),(99,14351864145615215845380),(102,37783101313559912447172681),(103,225330175238654026754770034692),(104,17114792038),(105,10940039319),(107,145657137991884338798340874955976585134084),(108,64382716246792943017574548),(109,199567937781810),(110,1769950939722170372),(111,1823994135250616324),(112,118790096345346691827908612),(113,423388948212531268),(114,1711436583045472316),(117,140204712665275),(119,1261061226339966996),(120,31132459499919444575141892),(122,117579473290164895983484950),(124,32705069070835729072779648942522450199650622390276),(126,31608596910420216748407497223438236767691204739076),(129,3136257270044453732370),(132,2804202359321729925138),(133,242663753787876050948525039647),(134,70729023046120027403337755),(136,153824745626336408065105353753023658475524),(137,196820165517359),(138,1787979085415464964),(139,74956278805445373977673746),(140,873801142919995547),(141,255045270243739620958341054468),(142,225328059175747842285173432324),(143,215509514051643),(144,188022998655001),(145,107598382906339412232339474),(146,382843905034723349),(147,127254089670637592743919620),(148,13355929156956256428111),(150,1117016417209884755),(151,419241834279351912785503228032953826295812),(152,463922444169191462),(153,60153611234756722313895573175625154594),(154,60755311598650549368700949),(155,563000535318700073),(156,11363613216609780801565),(157,767553957074780194301421174788),(158,8457992611382674279842311079084053),(162,188182603630526434778720468996),(166,8744716069821694279861),(167,126035128862781461175377924),(168,25692219515670119061798916),(169,13355938164705535516714),(171,1736787),(173,8437737439179970062985419280498692),(175,126034501655466357584994332),(176,65289410719595254227607702),(177,264946674236686412472698241028),(178,1765473183786131486),(179,1589821251701587988),(180,441397848157077526),(181,217709678387246),(182,264946674236677399775751061508),(183,1148521271623278765),(184,96717644530288698027581469),(185,249),(187,1860043277530087475),(189,136351522816057),(192,16644833375),(195,38368343376618192419950068467040466703443319521284),(197,1085498367852109997),(199,1860122998028910674),(200,3615931169354604281878),(201,1540340480276578326),(203,9335119983615833448601),(205,13577312605488443564077),(206,77380661164105355500970137),(207,4169428084752466534473),(208,1008911880453079192),(209,7010609527555993305237),(210,2842967),(211,195720317820963),(213,9150485872854589825106),(214,140204712665276),(215,31133418946810451220570144),(216,486442641329135657),(217,37783101291033666026692658),(218,15436439719),(221,1240306482227077372061270933445048130124329326200811916878740459896836),(223,1463706165060976644),(225,1148557008301629641),(229,10773132750418941878306),(230,16980467905),(232,77380661380295731948413097),(234,94569275629730),(236,20771479611374824905097588593379188740),(237,210472778704296257388619669508),(242,13356212885382383886439),(244,4612172461069388365877),(247,186923084324941),(248,37782510954696408232853533),(249,77378373745322217379700889),(250,633902378027508750107656396993),(253,1884262),(256,139101912670389),(259,11437445232199427571759),(260,126039667234707603188310066),(261,9150620924212320575529),(262,1032513932520806938730809753691),(263,18482006821439823091943128905371548684303678125333748434354180),(264,8032626518523525427445013003173920),(265,1765453939245309998),(266,436899747497254937),(267,31132459499919444575182852),(268,114861087508179586424184885),(270,8892344070555104092313),(272,77380144655278989490167977),(274,1148550412171329694),(279,7121285485099551572116),(281,871607714227388233341081264194),(282,959370086871015577),(283,1711436585461620827),(284,118761551470749),(286,1785946),(288,277323052425806766473933455364),(289,13577312604388931936303),(290,441404446636130326),(291,1067471873238204571),(292,3925075450783760374017280236369367256172552210),(295,2089050),(296,68726657818669),(298,37783101322572609461379145),(299,3800470683630803951666),(300,130306625151181),(301,9408911458011197194414),(302,8892344059559786389657),(303,15680214383551335211049),(305,3121499),(306,1558385675716001866),(308,37782916801080430097506354),(317,70125077064033227263738008),(321,231),(326,4169459615997910065193),(329,67405584265705721651454088),(331,140201558548671),(332,1139542662825025693),(337,37782916796577929981739082),(338,1603350193733214249),(340,13578415989046484197455),(347,3615931167705336840230),(356,9445746397715535241369),(365,3579091733749971550233),(367,140201558532283),(368,37782916783066031587999818),(369,140754468823227),(423,140202833862830),(430,72846082535912671599263897),(441,1603350193397932105),(454,140204713058539),(459,13171227496598783426568),(463,188029843808347),(465,1013427027301310612),(467,1523770),(468,139101912703165),(471,140754468823221),(474,139104396075233),(480,77077913394049358902075568),(488,1711436583984865309),(492,16913350765),(497,3615971700101781798937),(505,911158025053377604821595922465),(516,11990861072357764194370),(517,972894630655008921),(518,8302007725050973118649),(534,188022797148227),(536,563009331411771418),(538,1585320401322909727),(551,11953868503918762827842),(571,1071985917353828522),(638,959377234703098004),(640,463910898155986969),(644,9445818463007429746864),(661,12396716473473078771788),(673,1612350796187099209),(677,1531274456545533971),(722,12765709898993914953754),(771,4169450608248899772489),(779,13135396890949443747880),(827,2892123),(833,1139522868058890388),(864,138554573168874),(909,8892398120349648748704),(910,6973310650013450674212),(923,237501088940082),(993,3547457),(994,227055728476210),(1008,126034132481866612198375459),(1011,233103042428978),(1013,3219733),(1014,3252501),(1018,138554573168797),(1020,3547417),(1021,3186971),(1025,231453774987314),(1026,235302065684530),(1030,3514715),(1033,3252517),(1038,3449129),(1041,3186987),(1045,3383643),(1052,3449141),(1055,3547445),(1058,3449143),(1061,3547447),(1062,3383611),(1066,3416411),(1068,139104060137653),(1069,1711436585126076507),(1075,140204713058540),(1076,229254751731762),(1080,3219781),(1081,3252549),(1086,3481929),(1087,3514697),(1089,3187019),(1098,14610325754071686414408),(1102,3449173),(1104,959370086870884409),(1123,3514721),(1126,3416421),(1127,3449189),(1133,3449191),(1138,3416427),(1140,3481963),(1147,3481969),(1150,227055728476213),(1170,37782916629923850497703956),(1171,13624737989),(1178,131957099831405),(1179,196819762864175),(1180,195720318378052),(1190,13355951675504417628234),(1197,309514632083017362537793937460),(1217,1153060609472340074),(1250,423383449312124953),(1270,1585320401255964752),(1284,130857723322443),(1291,195720318345284),(1306,1071985916682657955),(1318,3121509),(1328,139104127639708),(1334,140204713017569),(1341,1139541013624758459),(1346,3481957),(1350,102765631471777038054629427),(1351,3481959),(1352,2941239),(1359,1630365194897940522),(1364,195720318345252),(1366,3383655),(1369,196819762864207),(1370,188023401308239),(1371,13209409044480025837647),(1372,140204713017537),(1373,195719982514212),(1374,13208364209366475857993),(1375,1711436584387829820),(1376,2924853),(1377,170980635459634),(1378,3416405),(1380,12101573075742717714500),(1381,227806659927713056307292815380),(1383,2924885),(1386,9445602263834016809135),(1387,4058747620859293802546),(1388,1148524020402397338),(1391,3416445),(1394,1711436584052072507),(1398,1603350194404778020),(1401,118761551667401),(1402,139104396091548),(1404,113262516822174),(1405,2924841),(1407,196819964190790),(1417,1558298803558899738),(1418,3800470677032324612118),(1424,1711436585461358651),(1427,495455339551440964),(1429,5),(1430,3383639),(1432,3449175),(1440,16980517057),(1442,3984960641266122113097),(1443,563012082405703748),(1444,4612172463818503004233),(1458,188021991850009),(1460,9150666053127594803268),(1473,1603340847549096009),(1474,959370086870974617),(1480,486442641329111076),(1482,195720250826797),(1485,12544200348022960726045),(1487,186923151433796),(1488,188022797254681),(1491,12986944728738600329241),(1492,3579091739247664177177),(1493,89464679908407982143356936),(1497,463922444840378441),(1501,196819964190755),(1503,4169446102448839475241),(1504,12987016787982040137801),(1505,1612349146651181097),(1509,1603340847884443689),(1513,2892073),(1514,1387144423384981540),(1515,1612350796187099206),(1516,1117015867520950365),(1518,4612122919274463854624),(1525,14020381282763132608604),(1531,4058747620860099182662),(1535,196819964190793),(1536,74962256307231159481466974),(1539,1657393389933281360),(1543,1711471770639106140),(1546,195724143591527),(1548,11363464597822077575204),(1551,1139543212782231701),(1555,15705358435),(1559,1396149973305196582),(1561,7707625167041995375460275823583236),(1566,4612194985665668546608),(1575,1058450378654703779),(1579,1736788),(1581,846776247090618516),(1582,188022797328406),(1584,3121495),(1585,188574633525308),(1587,139104395993269),(1592,1116998272784769085),(1595,1603343596663513133),(1597,1058450378654703789),(1598,132507057873052),(1620,37783101268515667889791026),(1623,17114284090),(1640,12987016787982040137805),(1642,1657386792662081613),(1646,93090424349583742737989661),(1648,231453775011890),(1651,869299194237984938),(1652,188022797279254),(1658,16644915299),(1666,188022796804115),(1670,209464213725252),(1673,2810185),(1694,77379554490087314904653984),(1695,1878059875398467634),(1696,138554371817629),(1700,196269402898482),(1705,187473309876274),(1709,1342130966160039973),(1712,12765570287955625025562),(1714,8892344072205176938656),(1720,486442641329258546),(1721,1459212463790161989),(1722,77379554463061318086918296),(1724,15532644931812305838116),(1735,959370087072440473),(1740,231453775061042),(1742,9445818456959042003104),(1747,1711436584052072493),(1758,89464679908407982143356964),(1776,170428664815647),(1787,1531292598890307604),(1789,1139513522209980564),(1790,188022797279257),(1791,13577312604388932247600),(1800,1540281106044280857),(1801,188022998655046),(1802,1540287703919845449),(1803,12986944728738130567197),(1815,130305551278274),(1824,1148547663123669167),(1829,1630365194897940554),(1831,77380144857966264442167465),(1834,118761551470745),(1836,3615931167705135464473),(1838,2924887),(1846,1711436585126027349),(1849,195721459228708),(1852,140204712927420),(1858,70124486750212318741995656),(1862,12986944728738533384224),(1872,140204712665269),(1877,1071986469458370723),(1878,11476992165),(1881,1711436585125765173),(1887,1387177409069359140),(1888,1396148323836280854),(1902,4169446102448839639090),(1906,633893007081312119729128022171),(1908,4612172461069388365874),(1919,13356212885382383886434),(1925,96718677764131257546375213),(1926,140204713009345),(1939,11363487116369768685587),(1940,103915929772194),(1946,74961259993876903796998308),(1947,140204713058491),(1951,112163139592379),(1961,112163139592373),(1968,1878069771338784859),(1984,140204713058485),(2001,4612194981814492168239),(2002,139104060276923),(2011,441404446032314427),(2029,3615976216347537866802),(2038,4612172441275964235802),(2057,105563922063512),(2077,136352328220729),(2097,123709353795737),(2127,77379554359467530467483801),(2137,186926976696405),(2148,117111478722713),(2154,9335110950575706284185),(2156,139103993036956),(2168,1914091971288031279)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2467373 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x83455f834d10d1 0x1ce42a85a115be 0x8bc019814118f9 0x62c1e98a3515b2) (w 0x904302407b8db2 0x2034504826481cf 0x1b640278075100a 0x18ac000823d0a9a)) (q (w 0x5cc1c6873d145e 0x2014406859e81d3 0x273434482cb0952 0x1b645218bd900f6) (w 0x8f42a6804f0302 0x1cf4517862b0002 0x3a40b9838d13e6 0x2f6403a8ee881d3))) (q (q (w 0x6c44da40ed82e6 0x3b403d8057139a 0x18ac074869318fa 0x290c39e8a2f0a9a) (w 0x1b64000823d13e6 0x15e0b9838d009e 0x28940c082490c75 0x31f4095867302e6)) (q (w 0x231c48b88cf0696 0x168404182651236 0x216c488882b0302 0x2f64774823d144a) (w 0x1a4c02780570002 0x1ee0b9838d1486 0x7240c281150421 0x4dc75f812f0382)))) (q (q (q (w 0xf9c63889cd2076 0x15542a38735127e 0x8f2074c1730aa6 0x342076c0010a9a) (w 0x5cc076807b0c56 0x3460b98a2480f7 0x18ac076c54d1dd1 0x290c5178bd900ea)) (q (w 0xe34349807b02e6 0x1cf4000823d009e 0x9941318ae480f7 0x452189e317b2) (w 0x60c108410182e6 0x7040e480e9022a 0x40ec1658bd51006 0x2734517862b127e))) (q (q (w 0x31c43ab89171072 0x1682074c17307ce 0x2046828805101a 0xa92040cc5d0a9a) (w 0x230a082cda7149a 0x21cc302844f00fe 0x1fe084809b0482 0xa8c46084cf0c09)) (q (w 0x7c2083c6af1ec2 0x397455a4115870a 0x4c4227807f1576 0x153408480bf03c2) (w 0x43a03fc09b10e6 0x230c57285a1086a 0x229c5988adf10aa 0x1fec03f846d1c26))))) (q (q (q (q (w 0x41c08281150116 0x1cc4f1407f8a9a 0x1dc0408eab114e 0x1534315893f00fe) (w 0x6044da8bd902e6 0x7ec2ab8a251486 0x1ce0b98001047a 0x280c1b48c631c29)) (q (w 0x5cc51290c9046a 0x1fc10a899e80ff 0x5cc5128a4317b2 0x21c1e2831280ff) (w 0x1bf403f80728103 0x1cf40fd807b0db2 0x8f4027838d00ae 0x1f0c07440738002))) (q (q (w 0x31c45ec8757123a 0xf9c37e8a251486 0x13c1c680570e7a 0x7f40398001047a) (w 0x2f6409b407f82e6 0x1fc52189b5139a 0x13c02b800100e6 0x2faa039c173071a)) (q (w 0x203401982df1236 0x290c132810117b2 0x130c25480130002 0x1cc019c1730d12) (w 0xe3402780570db2 0x19dc001407380f6 0x2e7c0518445174e 0x28440c08a250016)))) (q (q (q (w 0x2adc073400382e6 0x2b145568b2d1182 0x3aac03b80031132 0x1fec44187ed074e) (w 0x414045809b12b6 0x18ac08a8bb300aa 0xcc50889b5020e 0x28945218a2f0302)) (q (w 0x3411e8673127e 0xe0b981570002 0x2ad43028da70481 0x227459688c1122e) (w 0x1282005c899158a 0x1e402188a7073e 0x18145d38519133e 0x992019c173127e))) (q (q (w 0x215455a8da7008a 0x230c4608b3115be 0x2c5cf84450066 0x4545d98a030cca) (w 0x28bc0c08a11020e 0x1bf449f8a251486 0x55c000800d047a 0x2c5cf403382e6)) (q (w 0x2ecc08a8107087e 0x28bc0c08a110066 0xc49f8a251486 0x1cf4039800d02ae) (w 0x13c1c6805700f6 0x1bf4000823d0db2 0x19a2000c1730ce6 0x5cc39f400382e6)))))) (q (q (q (q (q (w 0x360b9899e8017 0x165a019c1731399 0x5cc501404582e6 0x1560b98a42809f) (w 0x28da02bc1731479 0x5cc3d2407382e6 0x1e60b989f280ef 0xd2203dc1731369)) (q (w 0x5cc4c1407f82e6 0x26e0b98f34810f 0x2da2051c1731801 0x5cc63840e782e6) (w 0xc60b9803081d3 0x33d2044c1730111 0x5cc096410182e6 0x41e0b98116820b))) (q (q (w 0x6aa03ac17300e9 0x5cc0c7410982e6 0x4560b98180821f 0x40ea08bc17302f5) (w 0x5cc104412b82e6 0x4be0b9820a825b 0xfa098c3f10c11 0x6c0a2403f8f0e)) (q (w 0x7600e8150826f 0x5200cc01903b5 0x32c10b40158afa 0xe62c28038827f) (w 0x3f209ec13d1595 0x6c01540fd849a 0xae12780048037 0x8f20a0c6cd04aa)))) (q (q (q (w 0x166400841438bd2 0x3e2cc800e8023 0x5da028c0510d05 0x9e407e41458e66) (w 0x6e00d870c81fb 0xce4215814901ed 0x52618f807a81ef 0x12bc6b981a901f9)) (q (w 0x2a7c0948cd50e12 0x239447a863d0cf2 0x236446d88cd10aa 0x2af207ecbd7164e) (w 0x31a0a8c6330daa 0x2740b58575085a 0x31e2a688111026 0x15a0abcbd31755))) (q (q (w 0x38a0b9c0730d2a 0x219a071c46d088a 0x5ce1ec81730d26 0xde0c1817f006d) (w 0x2bca0b9c1730009 0x3c05341778b0a 0x95c027400f8022 0x69470a4011822a)) (q (w 0x29e12780d104ca 0x5ee319846b02d1 0x18920bfc31d0019 0x188a0a1c5330286) (w 0x89207dc0fb0526 0x1e1c1608e4f0a12 0x6261d581f28303 0x62e15d8273213d))))) (q (q (q (q (w 0x8620c7ce6d18ad 0x3ea0cac8cd15be 0x10c0cc87890b16 0x1cf431581fa81f7) (w 0x2444127854d0f8a 0xb2c02b8055046e 0x3ec068824f0066 0xc5c0958117000a)) (q (w 0x6ae09580051e1a 0x33a42ae80bd0269 0x1ba09ac54d0b6a 0xea405e84e90326) (w 0x315c2c281ad02c2 0x93c2a68043026a 0x6b40bb83a880df 0x5847468c5682c3))) (q (q (w 0x2264453806f02f2 0x200c3e288691186 0xcc16581150a9a 0x4ac08b80fb01a2) (w 0x6ac08086c1062e 0x7ea037c005049e 0x64e2a181618e7a 0x21c08087e7151e)) (q (w 0x15c09587811e1a 0x1bc02780330596 0x332043c24f0a9a 0x13c02b80d1022a) (w 0x160401140cd80aa 0x7ec01d8c568047 0x1e240c5873d0046 0x21c02a87f5019a)))) (q (q (q (w 0x1a4c08b812b049e 0x14037804f00ae 0x32c06481068047 0x21e0bf803280df) (w 0x199474282710445 0x1e4c0c440438086 0x3b20bfc2c115ea 0x93c00085b90202)) (q (w 0xb2c34980d1000a 0x4ac0bf80550066 0x62608b80870046 0x62c6b2840b00a5) (w 0x6243ce81990b02 0xb04021843f0062 0x45c04380230256 0xa5423b4031862e))) (q (q (w 0x2c401083e50ace 0x1b1c79f81750e22 0x3594164862900a6 0x2c60cc879d0b02) (w 0x2be410d80d31e51 0x5d4299871901ee 0x359438d862900a6 0x1e740c5825d0332)) (q (w 0x12069c2c106ba 0x8c0bf8d410042 0x86043812b022e 0x16c7ed85bf0285) (w 0x8463e83b90202 0x2c462b80d3020a 0x66412e835d0316 0xc5c16080430f3a))))))) (q (q (q (q (q (q (w 0x5fc02a80330596 0x4ac08b80870046 0x343442d40218062 0x14127800100e6) (w 0x154018802101a2 0x21c011817f0d26 0x3fb2010c12b022e 0x155406781070796)) (q (w 0x285c08781c10882 0x44c154862b1552 0x2444467828303f6 0x2cac3528eb3122e) (w 0x14127804f00ae 0xe9c04688f311b2 0x29a011c0550066 0xf4c34484a904b6))) (q (q (w 0x16e40cf40319c82 0x65446c81928087 0x13c01980730202 0x15402b86a5000a) (w 0x29e066824e80b7 0xda401886cb1879 0x10a421281fb0542 0x29c0cc87890e7a)) (q (w 0x8c1e986a500b6 0x84043812b062e 0x1402a804f00ae 0x8455c812a8047) (w 0x1d7a011c0050046 0x11bc08840318042 0xc43c0800480b7 0x2b40fd40318256)))) (q (q (q (w 0x994080862b0952 0x15406885b901da 0x8dc488882b049e 0xcc16580210d4a) (w 0xc402a80d100ae 0xe2053c005049e 0x45c09580a70f12 0xe60028023010e)) (q (w 0x227459688c1030d 0x4d2053c899158a 0x2f7456f8179114e 0x29c6fb82e70eae) (w 0x2cac06a83e7022a 0x315c2df80570066 0x3ec068824f00aa 0x21c01180050072))) (q (q (w 0xc418b812b022e 0xf0414b825c8047 0x196408081fb0022 0x1e1c0ce81810cca) (w 0x21c00282c10002 0x8c01982cb0042 0xac010c1170256 0xae2df82688047)) (q (w 0x5cc0fd86cd01f9 0x309c59580d100e6 0xe61e282128063 0x1e2043c5dd0155) (w 0xe746c740a78292 0x3cc21f80848163 0x231c30681790ada 0x2b2042c52510fe))))) (q (q (q (q (w 0x15b43498173124e 0x13c292860d07e6 0x34e4508096815b 0x15c1a9808510a5) (w 0xe9c18280051f02 0x4324068804f00ea 0xda483181150162 0xbf40e7808f01fe)) (q (w 0x80422a80bd062e 0x29c059856d01a6 0x2b40fd4085812e 0x23dc43e88c31592) (w 0x317402b88ab1662 0x10fc08a824f1f02 0x34403c80b30ada 0x25c864804f20c6))) (q (q (w 0x13f2042c005010a 0x115c2b6408f88ae 0x3bc048805100a6 0x22bc29287f9009e) (w 0x454090854d05b6 0x93c03c800d030a 0x3e0414c80d100ae 0x181c0b040ad800a)) (q (w 0x3447c08057009e 0x23c02880528163 0xa6405680b30162 0x147c0817300e6) (w 0xefc1f1800c80a3 0x2cc1d140ad80f2 0x80403a84eb015a 0x29b473c802f195e)))) (q (q (q (w 0x404002824f00a2 0x3e040024051810a 0x15b42298044810b 0x9c0e78119048e) (w 0x68405a807f0296 0x436435d86b9029a 0x9e1ce885900c6 0x342a681151389)) (q (w 0x1e401383a7008b 0x1441d78077049e 0x38bc2b64027810a 0x8d45c281d50026) (w 0x1d9c86c804d0166 0x344c5644013a192 0x1cf421f81fb1c2a 0x23c027824f0ada))) (q (q (w 0x34402b80130402 0xebc03b80270166 0x12009c08500a2 0x1441d780130efe) (w 0x9e02c80528027 0x1360bb81971f49 0xcc165817b02c1 0x30c12780730a9a)) (q (w 0x4c016804f001a 0xefc2c08070805b 0x7ec0a383a7016e 0x1cf45308a7b0d72) (w 0x8c03c854d005a 0x29b473c824f0026 0x140e180050efe 0x1441da802c80a3)))))) (q (q (q (q (q (w 0x15f46ce402d800a 0x14457a8147005a 0x1473c8a6d0efe 0x1463538b82805b) (w 0x1b4c3688c77006d 0x229c5fb85b7119a 0x11ac315819f035e 0x1662a685251c2a)) (q (w 0x582010c021049d 0x34402b811500b2 0xb45958079009e 0x3cdc0098033049e) (w 0x148c01b4059800a 0x18e3048605008e 0x2240cd81a70375 0x2a1447490f1116a))) (q (q (w 0x200c6b888d911e6 0x11b41658d3f0fce 0x1cc01886cd08de 0x15c0688b2b02e6) (w 0x7ec315824f0a9a 0x22c42580f48063 0x30c2db85bb115e 0x1c62a68ba91742)) (q (w 0x1c400685850099 0x1e4595824f08de 0x15c4668c7701a2 0x13600980331e6e) (w 0x2ac2db85bb0125 0x212c4618de100c6 0x22bc59886d30da2 0x2cac0268e1317ee)))) (q (q (q (w 0xb2c315824f0a9a 0x31dc03c802d01a2 0xcc79b8057119a 0xc40fd81150026) (w 0x16423e80790e7a 0x4c00280331e6e 0x1d9a026c557005a 0x16140cb82330e3a)) (q (w 0xe400681c110e2 0x56c1038121027e 0x18ac595847d0aae 0x2ad462e88c11086) (w 0x1534453857308da 0x7ec01882cb009a 0xcc12785570e7a 0x1e402c847d0026))) (q (q (w 0x4540028f3701a2 0x140098021005a 0x13604980868063 0x1660898a91040d) (w 0x183c30685bb0099 0x60c03e4037806e 0x36405e8190809b 0x51c02280110a9a)) (q (w 0x1d8c4338af5183e 0xb3403c824f0efa 0x8c3158033074e 0x1fac0b240458026) (w 0x5c41768aff014a 0x7ac46c813f0192 0x644085885f106a 0x396408782b710d2))))) (q (q (q (q (w 0x18ac1b58b2b0a9a 0xe9c1668059077e 0x1ec022805703f6 0x93c2ab8023025e) (w 0xc41d3802d01a2 0x4c002803300f2 0x285a009c28303f6 0x2740498095089a)) (q (w 0x17045cd402d8156 0x5ac6b040318a8e 0x7405f811d0b82 0x171c6684045888a) (w 0x18f2038ce170116 0x1de31686a1038a 0x72a03ec77f075d 0x54c31e80c7044e))) (q (q (w 0x24dc3668bbb142e 0x7f414181fb156a 0x29b43498b2b05ba 0x200c47388d9114e) (w 0x1f1446583a710d2 0x93c2a3802f00ea 0x1cc63380570202 0x4c62b800500fa)) (q (w 0x35c4064804480ff 0x6440ef81e304be 0x1fc053807b185e 0x210c44c880d03de) (w 0x21a43e288050fce 0xbc1d38075077e 0x1f434980730202 0x151c03c8b2b14da)))) (q (q (q (w 0x14127801318ae 0x4545d98160805f 0x93c0098c570b6a 0x2aa203ec0d1000a) (w 0x2440dc855d159e 0x151c1ce8c5b05f2 0x4c62b80d10b6a 0x7ec1998005049e)) (q (w 0x22fc098811a80ff 0x1d408783bf01ae 0x5cc039807f074e 0x1e45d4800d1656) (w 0x4c62b85b50a8e 0xbc0688005049e 0x435203fc1fb0c56 0x16c7db4089873a))) (q (q (w 0x2241d38075077e 0x18ac03f800100ae 0x34595828303f6 0x151c03c81151752) (w 0x93c0098c570b6a 0x16e01780d1000a 0x59a03fc3970c79 0x7146fd80710122)) (q (w 0x1f24014807f0372 0xb5c16a80dd0176 0x58c2cf407f8556 0x32c70b824300ee) (w 0x230447988cb101a 0x21a43e28805048a 0x15c073844500fe 0x4545d48b2b010a)))))))) (q (q (q (q (q (q (q (w 0x315c2da854700f2 0xbc03e80d10026 0x5cc02d807b014e 0x1412780730202) (w 0x97c226804480ef 0x77c0f180c9101a 0x64440287e71fb6 0x1dc1d3807500ce)) (q (w 0x1e459580730202 0xbc06885b50a8e 0x14127801318ae 0x11602d807b014e) (w 0x1f1c038802902ad 0xb5403f80bb0d52 0x385c07c402985ae 0x206c46580c9089a))) (q (q (w 0x9147ed88c3078e 0x338408d88690f8a 0x38c31585471656 0x1b4405485b503f6) (w 0x1641558547051a 0x18e46de406783f6 0x230c44e881d0ab6 0x16403386a900c6)) (q (w 0x79c2da85471656 0xa403a406383f6 0x18ac0f380e300c6 0x402b828303f6) (w 0x16c053807b008a 0x4545d48b2b00fa 0x315c2da854700f2 0x344002824f0026)))) (q (q (q (w 0x176c0434029805e 0x1163bf82e2805f 0x16e0e4837d17a9 0xc342d381eb02d9) (w 0xe40aa80c502ba 0x22c04980f5013a 0xc40f7812900b6 0x20d440688e9040e)) (q (w 0x20143f388431132 0xa0c0fd812d0f8a 0x315c2a380791656 0xcc16580230026) (w 0x1cc08081730052 0x252018c005049e 0x2646ad81231046 0xbb460c835119ba))) (q (q (w 0xdac465883510a2 0x18ac3e28803077e 0x15c0fd83a700b2 0x19cc000873d008a) (w 0xcc01182cb0062 0x151c03c8b2b0052 0x14127801318ae 0x2841bf8aca8063)) (q (w 0x7ac11887e08073 0x25400e81031046 0x31dc2a5855b06d6 0x2b14096813d02be) (w 0x1643158b2b119a 0x315c2a382cb0072 0x31dc560805a803b 0xb456781ee808b))))) (q (q (q (q (w 0x11c04e80450116 0xe400e88c1007a 0x2cac01182cb00b2 0x7ec62b85b50a8e) (w 0xc4068828300ae 0x93c014803300f2 0x1ca00ec0050026 0x4b2016c1731bfe)) (q (w 0x4c01ec1fb0596 0xa0c0148033049e 0x1400e800100e6 0x16c1208036808b) (w 0x23a441f844d0252 0x1f9c39b80391fb6 0x18ac59582cb040e 0x7ec2da8547168a))) (q (q (w 0x11442188c10046 0x1bf4000817300e6 0xcc1278283003a 0x315c03c80050052) (w 0x4e01880d10026 0x15b200ec0db0cf5 0x149422740298346 0xde0e680128063)) (q (w 0x6b201ccea10025 0x2e5400c82ed06d2 0x2a1441f844d1776 0x1cdc6b888d908da) (w 0x315c01e8edd0fce 0x7ec366862b0026 0x8c127854d00ae 0x6601c80330596)))) (q (q (q (w 0x392c08f88711ae5 0x210c47483a70276 0x155c075846f08da 0x2b5c43487e71ae2) (w 0x8c16580191dba 0x93c2a680390066 0x5cc03986cd000a 0x2cac02b8013006e)) (q (w 0x6614181fb0c56 0x4e00c8b410025 0x14ac220846508fd 0x12c04588970176) (w 0x174c0508aca8033 0x352409140378712 0x151c0fd862b0132 0x354c6fb4039849e))) (q (q (w 0xb2c127854700aa 0x18ac01b80390026 0x154127854703f6 0x4c00082cb02e6) (w 0x315c01980050042 0x7246bc40218506 0x40447e4037870e 0x93c6fb8c568073)) (q (w 0x2bb4092801300aa 0x1d4c48b88cf113a 0x18ac3528033168e 0x315c12785bf03f6) (w 0x1402b801300aa 0x4ca010c0210506 0xf6045816d1046 0x152022c0130d81)))))) (q (q (q (q (q (w 0x4c13240478026 0x4e00980cc8097 0x93c2dc854d03d1 0x40b980470066) (w 0x34400280010202 0x144220801a80ab 0x20c0df401b8a4a 0x2c4c6b9842f1006)) (q (w 0x19cc00d804b0a9a 0x20ac2dc8b2b0aae 0x43c431583e71222 0x1a941548bcb142e) (w 0x70446d891911ee 0x8dc48b88cf15da 0x6e02380d1049e 0x6c0398141041d))) (q (q (w 0x43c45768a170382 0x23dc4678b2b0aae 0x2444415891911d2 0x93c11b8917006e) (w 0x58402386a501a2 0xcc002805500ae 0x10246b9401b8042 0x12c5e084d1085e)) (q (w 0x16e450b82a9022a 0x245c46d88cf0d4a 0x2444415891911ee 0x11c11b891b118e) (w 0x58433980d1049e 0x148c018403780ae 0x21bc017804d0c16 0x154c05d80dd0fd2)))) (q (q (q (w 0x24e412189250aaa 0xdc03982cb0072 0x1e40748d790382 0x2cac01085570036) (w 0x244435285b90066 0x246447b8917119e 0x15c11b891b118e 0x14127804700aa)) (q (w 0x5642cf401b81a2 0x13c79380e0805f 0x2cac2c0857d001a 0xb2c6cc824e8063) (w 0x1400080330202 0x34060809c806f 0xda42e1909f0116 0x245c1e887550ea6))) (q (q (w 0x23640a88937006e 0x13c128814f114e 0x842ab803f0582 0xcc59580470bf6) (w 0x1cc00d8785049e 0xde002800102e6 0x93c0e3854d1721 0xdc03d404d8596)) (q (w 0x5cc0808033009a 0x140b080050002 0x4a401880aa806f 0x7042b282071bc2) (w 0x20d421f884311ce 0x34fc4018b911196 0x842a680391ae2 0xcc165801b049e))))) (q (q (q (q (w 0x40b9810100e6 0xdc0748079000a 0x1439e81fb008e 0x30400640318046) (w 0xdc0b28bfe806f 0x159c2be8581009e 0xbb409c80910126 0x10fc072883f0eb2)) (q (w 0x35c439b81c9122e 0x23642a68b911006 0xb340468377114e 0x1a94315824f1656) (w 0x16042b24037808e 0x1d541b480288073 0xf4c01c8803122e 0x11c3528d71087e))) (q (q (w 0x18ac127854d0596 0x140198037074e 0x8400d803100ae 0xe4c63d401b83f6) (w 0x1439e801a8043 0x2eec116401b8046 0x1b3434b8153126e 0x15343158ca88047)) (q (w 0x6c03c8047049e 0xb2c0fd803100ae 0x1439e80050066 0x9a014c2dd0037) (w 0x9e00d81d3039e 0x187a018c37b0eb1 0x14ec2c581d1069e 0x418c00d40338f0a)))) (q (q (q (w 0x6c00b805c806f 0xc62e280308073 0x6e444c90b30601 0x13600d8b910f8a) (w 0x2b641e987871dc9 0x14600d82c10722 0x1084057818d001d 0x339c756806d0602)) (q (w 0xe441278ad907a6 0x6a007c01b065e 0xcb400d4055865e 0x16e1c8801a80b3) (w 0x6a02ec39b0035 0xbec00d40638732 0x1b617f801a80cf 0x6a038c2f90035))) (q (q (w 0x26c00d40779ea6 0x1fe546801a80fb 0x6a014c029026d 0x8e400d40098012) (w 0x21656c801a8107 0x6a034c0690035 0x339c00d4087a192 0x22e72a801a8113)) (q (w 0x6a046c21d0035 0x88400d408f845e 0x2461b480708037 0x23a049c40d0111) (w 0xf4c05c8021189e 0x1b2047c05b010a 0x1b605c80891d5a 0x3bfa033c0b900cd))))))) (q (q (q (q (q (q (w 0xac62b409591d2 0x18400480108133 0x1cc319805100ea 0x93c2a681fb0002) (w 0x12a008c1150016 0x7140de8b13021a 0x1d44018b91116a 0x3442dc854d02e6)) (q (w 0x2c4a025c047049e 0x3407f8ba1034a 0x1ec0258069010a 0x403986330022) (w 0x16e408a854d03f6 0x11c005824f01a2 0x16c1e9801a8023 0xfc027817b00ea))) (q (q (w 0x1e1c000807303f6 0x34061824f0a9a 0x1d200dc00b0022 0x9c46b880710126) (w 0x5421f807704ce 0x7d4041856504b2 0x17c027857d0a76 0x234006801b00f6)) (q (w 0x4039863302e6 0x93c2a6878703f6 0x3b0200dc00b0022 0x12e1d380751586) (w 0x16c04283d300d9 0x30c0f383230096 0x19401f800d00f6 0x6c62b85bf013e)))) (q (q (q (w 0x5cc127854d0022 0x2c00080730c66 0x13a008c04703f6 0x85470a800d010e) (w 0x1d4c48b8b3100f2 0x7ec06885b90022 0x2c0008173049e 0x49c44a401b808e)) (q (w 0x151c5a481ef13da 0x231c094801b18ae 0x246448d889d11d2 0x5cc37e8753122e) (w 0x7ec00080730c66 0x2c12780d10b72 0xdc00dc0471656 0x15f40418d74807f))) (q (q (w 0x6c3c280110a76 0x5f408340518016 0xe0c129844107ea 0xf473989390252) (w 0x7b4465885f11ca 0x51416a88a70612 0x5ec5b28b1505ae 0x170c028804f08d6)) (q (w 0x30c0c881730b8a 0x1e401f8097001a 0x18cc127854d0022 0x2c0fd800100e6) (w 0x6201ecb2b008e 0x1d640948383070a 0x244443b88e506e6 0x51416a88a71196))))) (q (q (q (q (w 0x11ac0bd8b6505ae 0x30c01e8051009e 0x5cc37e803f001a 0x7ec00080730c66) (w 0x6c2fd801100f2 0x2cac005824f0a9a 0x1d4c0234019808e 0x3c41e38312807b)) (q (w 0xb5c16a844500de 0x24e449b8ab30c96 0x233c42288db1006 0x29c0f3803d122e) (w 0x1cc319817300f6 0x16fc2a6807903f6 0x11c595824f18ae 0xfe04c8046807b))) (q (q (w 0x202028c18f008d 0x384455a816b088a 0x2cc4093855b1bfa 0x14448b889d108a) (w 0x25c061803f05ae 0x27c01e8033001a 0x5cc00c8c570b7e 0x7ec00080730c66)) (q (w 0x153400d801100f2 0x11c595800b049e 0x15c000c0050e7a 0x8dc63081208023) (w 0x1fa00cc011008e 0x1d448b805b113a 0x315c2df802b0ea6 0x3400c80d10072)))) (q (q (q (w 0x1a9402c824f0012 0x87a00dc011008e 0x229c0ee88cd182a 0x1040618b65162a) (w 0x11ac62b8037001a 0x13c00180130076 0x2c127854d0036 0x7ec31586a500b2)) (q (w 0x6e0008011008e 0x43c0268911181d 0x7ec31586a500ea 0x212019c011008e) (w 0x16fc019805b00ce 0x164004803918ae 0x11c005824f0a9a 0x3400780748067))) (q (q (w 0x3442dc801901da 0x11c00086a5049e 0xf4c01040398022 0x3419180c30096) (w 0x5c041808b00a6 0x5e127854d0afa 0x79c00b80370211 0x5e127854d00f6)) (q (w 0x24440dc80910eb1 0x15403a810f1722 0x16fc2a686a5001e 0x18ac01c801718ae) (w 0x2c12781fb0036 0x3e0088001008e 0xc8c061808f0095 0xe400b800f001a)))))) (q (q (q (q (q (w 0x2c127862b0a9a 0x7ec00d807b03ce 0x4402180d0801f 0x240064017808e) (w 0x34400980390032 0xa2004c001049e 0x89c018894d0956 0x2e4448888e70456)) (q (w 0x1d40878803003a 0x1b343198935074e 0x15340fd800f00e6 0x11c008800b049e) (w 0xcc00440198002 0x24d40fd80730c66 0x11c000800b001e 0x22447281e48037))) (q (q (w 0x2f0c03a88d907a6 0x443668633177e 0x6d4035827a803b 0x22456a8003004a) (w 0x16400d805b07a6 0x1e2400e807b0032 0x2c127854d0012 0x3c0398633126a)) (q (w 0xe023800103f6 0xaa41a881a9019d 0x236c47b884d1552 0x24644888fa3119e) (w 0xefc21881b3122e 0xe9c03a8b2106e2 0x1a94001807903f6 0x445958005049e)))) (q (q (q (w 0x2ea40064009808e 0x4c08a80870b72 0x1a94001807901a2 0x11c002824f0a9a) (w 0x34f2005c0110002 0xd3c80982df0eda 0x18c0b7836506be 0xdc04180150476)) (q (w 0x2400280030afa 0x205430b400f8016 0xc24785801f1196 0x2c544318917028a) (w 0x13c235803502d2 0x3404b80c3001e 0x1e40fe800b006e 0x7ec31586a50006))) (q (q (w 0x2cac002824f0a9a 0x6fa007c011008e 0x2d1c6b9842f05ae 0x16e417081bd01da) (w 0x34400b81150092 0x15340fd862b0d4a 0x445958005049e 0x2bec0ff4013808e)) (q (w 0x11c00886a50c7a 0x13c280800c802f 0x18c02e8015006e 0x4c00b81b900fa) (w 0x1ec05382ab03ce 0x18ac0018079001e 0x442ab800903f6 0x9d404a8918801f))))) (q (q (q (q (w 0xb460382a11866 0x18ac46c88f30552 0x1b3400585fb008a 0x1e40fd800f00e6) (w 0x2403186a50006 0x400880471656 0x185c00f88148027 0x4c4668adf10d2)) (q (w 0x20c01380150496 0x14127854d0c56 0x1ec005857d08fa 0x3c03986cd051a) (w 0x1a94001807903f6 0x4e00880471656 0x4c02781d90145 0x1cc0058037001a))) (q (q (w 0xc03c81fb001e 0x440238005049e 0x1692000c0011656 0x11c2df8547005e) (w 0x1b340cd80228017 0xaa4083800b0966 0x43c44158829111a 0x1c46d88f711d2)) (q (w 0x245c48c891101be 0xb5c16a8445089a 0x16fc0158b470ea6 0x241a5800118ae) (w 0x14352862b049e 0x44001807903f6 0x1418b2b008e 0x0)))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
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
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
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
  intro h27 h43 h44 h50 h52 h58 h59 h61 h63 h64 h110 h114 h123 h125 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u91 := (R u27 Z1322 27)
  have u107 := (R u43 Z2170 43)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2467373 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3446,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z975 u52 52),Z4109,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1614,Z2444⟩,⟨⟨(R u1 Z382 1),Z3660,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u7 Z1122 7),(R Z1821 u44 44),(R Z2725 u61 61)⟩,⟨⟨Z583,Z3837,Z583,Z583⟩,(R Z1321 u122 122),(R u7 Z1977 7),Z2863⟩,⟨⟨Z751,(R Z4009 u60 60),Z751,Z751⟩,Z1494,Z2262,Z3294⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3515,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1002,Z4141,Z1002,Z1002⟩,Z1634,(R Z2483 u110 110)⟩,⟨⟨Z440,Z3713,Z440,Z440⟩,Z1163,Z1848,(R u50 Z2760 50)⟩,⟨⟨Z619,Z3897,Z619,Z619⟩,(R u27 Z1381 27),Z2022,Z2904⟩,⟨⟨Z790,(R Z4031 u63 63),Z790,Z790⟩,Z1517,(R Z2299 u61 61),Z3313⟩⟩,⟨⟨⟨Z164,Z3572,Z164,Z164⟩,⟨Z1045,(R Z4164 u63 63),Z1045,Z1045⟩,(R u50 Z1696 50),(R (R (R u50 Z2567 50) u52 52) u58 58)⟩,⟨⟨(R u43 Z481 43),Z3759,(R u43 Z481 43),(R u43 Z481 43)⟩,Z1207,Z1889,(R Z2800 u114 114)⟩,⟨⟨(R u70 Z664 70),(R Z3934 u60 60),(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1422 u91 91),Z2061,(R u123 Z3083 123)⟩,⟨⟨(R u50 Z854 50),Z4052,(R u50 Z854 50),(R u50 Z854 50)⟩,Z1536,Z2336,Z3337⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3615,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1086 70),Z1746,Z2690⟩,⟨⟨(R Z552 u44 44),Z3792,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1275,(R u70 Z1935 70),Z2838⟩,⟨⟨Z709,Z3967,Z709,Z709⟩,(R (R Z1477 u89 89) u125 125),(R (R Z2143 u44 44) u58 58),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z902,Z4086,Z902,Z902⟩,(R Z1583 u91 91),(R u43 Z2389 43),Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3469,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z981,Z4114,Z981,Z981⟩,Z1618,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R u65 Z396 65),Z3666,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1130 7),Z1828,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z592,Z3854,Z592,Z592⟩,(R u27 Z1333 27),(R u71 Z1994 71),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z761,(R Z4014 u63 63),Z761,Z761⟩,Z1500,Z2266,Z3300⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3524,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1019,(R Z4146 u63 63),Z1019,Z1019⟩,Z1638,(R Z2487 u110 110)⟩,⟨⟨Z451,Z3719,Z451,Z451⟩,Z1178,Z1852,(R u50 Z2766 50)⟩,⟨⟨(R Z628 u69 69),Z3906,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1389,Z2034,Z2908⟩,⟨⟨(R u1 Z798 1),Z4037,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1522,Z2317,Z3317⟩⟩,⟨⟨⟨Z190,Z3578,Z190,Z190⟩,(R Z1055 u69 69),(R u50 Z1705 50),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u43 (R u27 Z490 27) 43),Z3763,(R u43 (R u27 Z490 27) 43),(R u43 (R u27 Z490 27) 43)⟩,Z1214,(R Z1900 u69 69),(R Z2805 u114 114)⟩,⟨⟨(R u70 Z676 70),(R Z3938 u63 63),(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1426 u91 91),(R u57 Z2072 57),(R u123 Z3087 123)⟩,⟨⟨(R u50 Z863 50),Z4058,(R u50 Z863 50),(R u50 Z863 50)⟩,(R u27 Z1545 27),Z2341,Z3352⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3620,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u70 Z1095 70),Z1752,(R Z2694 u114 114)⟩,⟨⟨Z564,Z3806,Z564,Z564⟩,Z1286,(R u70 Z1947 70),Z2844⟩,⟨⟨(R u71 Z721 71),(R Z3973 u60 60),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1481,(R (R (R Z2166 u105 105) u110 110) u122 122),(R u123 Z3242 123)⟩,⟨⟨Z911,Z4090,Z911,Z911⟩,Z1589,Z2410,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3488,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z986,(R Z4120 u60 60),Z986,Z986⟩,Z1624,Z2466⟩,⟨⟨Z421,Z3689,Z421,Z421⟩,(R u71 Z1146 71),Z1837,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R Z602 u5 5),Z3873,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R u27 Z1346 27) u59 59),(R u71 Z2002 71),Z2888⟩,⟨⟨Z775,Z4019,Z775,Z775⟩,Z1508,(R Z2271 u107 107),Z3304⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3547,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1028 u5 5),Z4156,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u1 Z1649 1),(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨Z460,Z3733,Z460,Z460⟩,Z1190,(R Z1874 u5 5),(R u50 Z2771 50)⟩,⟨⟨(R u6 Z644 6),Z3916,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1414,Z2043,(R u57 Z2926 57)⟩,⟨⟨(R u65 Z821 65),Z4043,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1528,(R (R (R Z2327 u105 105) u110 110) u125 125),Z3321⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3593,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u6 Z1067 6),Z1720,(R u123 Z2640 123)⟩,⟨⟨(R (R Z525 u91 91) u107 107),Z3780,(R (R Z525 u91 91) u107 107),(R (R Z525 u91 91) u107 107)⟩,(R u57 Z1226 57),(R u6 Z1912 6),Z2812⟩,⟨⟨(R u7 Z694 7),Z3946,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1450 u61 61),(R u57 (R u43 Z2080 43) 57),Z3158⟩,⟨⟨Z876,(R Z4062 u63 63),Z876,Z876⟩,Z1563,Z2346,Z3375⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3633,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u70 Z1102 70),Z1773,(R Z2699 u114 114)⟩,⟨⟨Z570,Z3826,Z570,Z570⟩,(R Z1294 u58 58),(R u7 Z1962 7),Z2850⟩,⟨⟨(R u71 Z729 71),(R Z3977 u63 63),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1485,(R u43 Z2185 43),Z3247⟩,⟨⟨Z928,Z4098,Z928,Z928⟩,Z1599,Z2418,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3508,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z998,Z4134,Z998,Z998⟩,Z1628,Z2471⟩,⟨⟨Z431,Z3707,Z431,Z431⟩,(R u71 Z1153 71),Z1841,Z2756⟩,⟨⟨Z612,Z3877,Z612,Z612⟩,(R u27 Z1376 27),Z2011,Z2897⟩,⟨⟨Z784,Z4024,Z784,Z784⟩,Z1512,Z2276,Z3308⟩⟩,⟨⟨⟨Z141,Z3566,Z141,Z141⟩,⟨Z1037,Z4160,Z1037,Z1037⟩,(R u65 Z1673 65),(R u50 Z2560 50)⟩,⟨⟨Z469,Z3746,Z469,Z469⟩,Z1198,Z1881,Z2787⟩,⟨⟨(R u6 Z651 6),Z3928,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1418,Z2051,(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨Z845,(R Z4047 u63 63),Z845,Z845⟩,Z1532,Z2332,Z3328⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3602,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u6 Z1074 6),(R Z1742 u114 114),Z2680⟩,⟨⟨Z532,Z3786,Z532,Z532⟩,(R u57 Z1234 57),(R u6 Z1923 6),Z2834⟩,⟨⟨(R u7 Z701 7),Z3956,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1462,Z2126,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R Z896 u114 114),Z4081,(R Z896 u114 114),(R Z896 u114 114)⟩,Z1575,(R u43 Z2383 43),Z3382⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3653,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1113 7),(R Z1797 u107 107),(R Z2721 u61 61)⟩,⟨⟨Z577,Z3830,Z577,Z577⟩,(R (R Z1317 u89 89) u122 122),(R u7 Z1971 7),Z2857⟩,⟨⟨Z739,Z3991,Z739,Z739⟩,Z1490,(R (R (R u43 Z2195 43) u44 44) u59 59),(R Z3261 u125 125)⟩,⟨⟨(R Z949 u91 91),Z4102,(R Z949 u91 91),(R Z949 u91 91)⟩,(R Z1610 u64 64),(R Z2433 u107 107),Z3439⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3456,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z976 u52 52),(R Z4110 u60 60),(R Z976 u52 52),(R Z976 u52 52)⟩,Z1615,Z2450⟩,⟨⟨(R u1 Z385 1),Z3661,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u7 Z1124 7),(R (R Z1824 u44 44) u52 52),Z2729⟩,⟨⟨Z584,Z3839,Z584,Z584⟩,(R u27 Z1325 27),(R u7 Z1978 7),Z2869⟩,⟨⟨Z755,(R Z4010 u60 60),Z755,Z755⟩,Z1496,Z2263,Z3296⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3517,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1003,Z4143,Z1003,Z1003⟩,Z1635,(R Z2484 u110 110)⟩,⟨⟨Z442,Z3715,Z442,Z442⟩,Z1172,Z1849,Z2761⟩,⟨⟨Z622,Z3901,Z622,Z622⟩,(R u27 Z1383 27),Z2025,Z2905⟩,⟨⟨Z791,Z4032,Z791,Z791⟩,Z1518,(R Z2300 u61 61),Z3314⟩⟩,⟨⟨⟨Z187,Z3574,Z187,Z187⟩,⟨Z1048,(R Z4165 u60 60),Z1048,Z1048⟩,Z1698,Z2594⟩,⟨⟨(R u43 (R u27 Z484 27) 43),Z3760,(R u43 (R u27 Z484 27) 43),(R u43 (R u27 Z484 27) 43)⟩,Z1210,Z1890,(R Z2801 u114 114)⟩,⟨⟨(R u70 Z667 70),Z3935,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1423 u91 91),Z2062,(R u123 Z3084 123)⟩,⟨⟨Z856,Z4054,Z856,Z856⟩,Z1537,Z2337,Z3339⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3616,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1089 70),(R u43 Z1748 43),Z2691⟩,⟨⟨(R Z553 u44 44),Z3801,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1277,(R u70 Z1938 70),Z2840⟩,⟨⟨(R u71 Z714 71),Z3968,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1478 u125 125),Z2158,(R (R (R Z3207 u110 110) u122 122) u125 125)⟩,⟨⟨(R u27 Z903 27),(R Z4087 u60 60),(R u27 Z903 27),(R u27 Z903 27)⟩,(R Z1585 u91 91),(R u43 Z2393 43),Z3390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3472,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z982,Z4115,Z982,Z982⟩,Z1619,(R Z2459 u64 64)⟩,⟨⟨(R u65 Z399 65),Z3668,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1139 71),Z1831,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z596,Z3861,Z596,Z596⟩,(R u27 Z1336 27),(R u71 Z1997 71),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z769,Z4015,Z769,Z769⟩,Z1502,Z2267,Z3301⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3531,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1022,Z4153,Z1022,Z1022⟩,Z1639,(R u57 (R u50 Z2490 50) 57)⟩,⟨⟨Z454,Z3721,Z454,Z454⟩,Z1181,Z1860,Z2767⟩,⟨⟨Z633,Z3908,Z633,Z633⟩,Z1392,Z2035,Z2909⟩,⟨⟨(R u1 Z804 1),Z4039,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1523,(R (R (R Z2323 u105 105) u110 110) u125 125),Z3318⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3579,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1057,(R u50 Z1707 50),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u43 (R u27 Z493 27) 43),Z3775,(R u43 (R u27 Z493 27) 43),(R u43 (R u27 Z493 27) 43)⟩,(R u57 (R u27 Z1220 27) 57),(R Z1901 u69 69),Z2806⟩,⟨⟨(R Z682 u110 110),Z3941,(R Z682 u110 110),(R Z682 u110 110)⟩,Z1428,(R u57 Z2074 57),(R u123 Z3088 123)⟩,⟨⟨Z866,Z4059,Z866,Z866⟩,(R u27 Z1546 27),Z2342,Z3353⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3625,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u70 Z1097 70),(R u43 Z1754 43),(R Z2695 u114 114)⟩,⟨⟨Z565,Z3808,Z565,Z565⟩,(R Z1291 u58 58),(R u70 Z1950 70),Z2845⟩,⟨⟨(R u71 Z723 71),(R Z3974 u60 60),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1482,(R (R Z2167 u105 105) u122 122),(R u123 Z3243 123)⟩,⟨⟨(R u27 Z913 27),Z4093,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1590,Z2411,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3491,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z987,Z4121,Z987,Z987⟩,Z1625,Z2467⟩,⟨⟨Z424,Z3690,Z424,Z424⟩,(R u71 Z1148 71),Z1838,Z2753⟩,⟨⟨(R Z604 u5 5),Z3874,(R Z604 u5 5),(R Z604 u5 5)⟩,(R (R u27 Z1347 27) u59 59),(R u71 Z2003 71),Z2890⟩,⟨⟨Z777,Z4020,Z777,Z777⟩,Z1509,(R Z2272 u107 107),Z3305⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3550,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1032,(R Z4157 u63 63),Z1032,Z1032⟩,(R u1 Z1650 1),(R u57 Z2499 57)⟩,⟨⟨Z463,Z3735,Z463,Z463⟩,Z1193,(R Z1875 u5 5),Z2781⟩,⟨⟨(R u6 Z647 6),Z3918,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1415,Z2045,(R u57 Z2927 57)⟩,⟨⟨(R u65 Z824 65),Z4044,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1529,(R (R Z2328 u105 105) u125 125),Z3323⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3595,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u6 Z1069 6),Z1721,(R Z2643 u113 113)⟩,⟨⟨(R (R Z526 u91 91) u107 107),Z3782,(R (R Z526 u91 91) u107 107),(R (R Z526 u91 91) u107 107)⟩,(R u57 (R u27 Z1229 27) 57),(R u6 Z1914 6),Z2813⟩,⟨⟨(R u7 Z695 7),Z3948,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1451 u61 61),(R u57 Z2081 57),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z882,Z4077,Z882,Z882⟩,Z1564,Z2348,Z3376⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3635,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u70 Z1103 70),Z1775,Z2700⟩,⟨⟨Z574,Z3827,Z574,Z574⟩,(R Z1295 u58 58),(R u7 Z1965 7),Z2853⟩,⟨⟨(R u71 Z730 71),(R Z3978 u63 63),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1486,(R (R (R u43 Z2191 43) u44 44) u59 59),(R u123 Z3255 123)⟩,⟨⟨Z931,(R Z4099 u60 60),Z931,Z931⟩,Z1604,Z2422,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3509,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z999,(R Z4137 u60 60),Z999,Z999⟩,Z1629,Z2479⟩,⟨⟨Z433,Z3708,Z433,Z433⟩,(R u71 Z1155 71),Z1842,Z2757⟩,⟨⟨Z613,Z3878,Z613,Z613⟩,(R u27 Z1377 27),Z2013,Z2899⟩,⟨⟨Z786,Z4026,Z786,Z786⟩,Z1513,Z2278,Z3309⟩⟩,⟨⟨⟨Z161,Z3568,Z161,Z161⟩,⟨Z1039,(R Z4161 u63 63),Z1039,Z1039⟩,(R u65 Z1679 65),(R (R (R u50 Z2562 50) u52 52) u58 58)⟩,⟨⟨Z472,Z3750,Z472,Z472⟩,Z1200,Z1883,Z2788⟩,⟨⟨(R u6 Z653 6),Z3930,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1419,Z2054,(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨Z847,Z4049,Z847,Z847⟩,Z1533,Z2333,Z3331⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3610,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u6 Z1076 6),(R Z1743 u114 114),Z2681⟩,⟨⟨(R Z549 u44 44),Z3787,(R Z549 u44 44),(R Z549 u44 44)⟩,(R u57 Z1235 57),(R u6 Z1924 6),Z2835⟩,⟨⟨(R u7 Z703 7),Z3958,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1468,(R (R Z2138 u44 44) u58 58),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R Z897 u114 114),Z4082,(R Z897 u114 114),(R Z897 u114 114)⟩,Z1576,Z2384,Z3384⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3654,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u7 Z1116 7),(R Z1798 u107 107),(R Z2722 u61 61)⟩,⟨⟨Z578,Z3831,Z578,Z578⟩,(R (R Z1318 u89 89) u122 122),(R u7 Z1973 7),Z2858⟩,⟨⟨Z742,Z3997,Z742,Z742⟩,Z1491,(R (R u43 Z2196 43) u59 59),Z3291⟩,⟨⟨(R Z950 u91 91),Z4104,(R Z950 u91 91),(R Z950 u91 91)⟩,(R Z1611 u64 64),Z2435,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3462,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z977 u52 52),Z4111,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1616,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R u1 Z386 1),Z3663,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u7 Z1127 7),(R (R Z1825 u44 44) u52 52),Z2736⟩,⟨⟨Z586,Z3840,Z586,Z586⟩,(R u27 Z1328 27),(R u71 Z1988 71),Z2875⟩,⟨⟨Z758,Z4011,Z758,Z758⟩,Z1497,Z2264,Z3298⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3519,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1004,(R Z4144 u60 60),Z1004,Z1004⟩,Z1636,(R Z2485 u110 110)⟩,⟨⟨Z443,Z3716,Z443,Z443⟩,Z1174,Z1850,(R u50 Z2764 50)⟩,⟨⟨Z625,Z3902,Z625,Z625⟩,Z1386,Z2028,Z2906⟩,⟨⟨Z792,Z4034,Z792,Z792⟩,Z1519,(R Z2301 u61 61),Z3315⟩⟩,⟨⟨⟨Z188,Z3575,Z188,Z188⟩,⟨(R Z1051 u69 69),(R (R Z4166 u60 60) u63 63),(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u50 Z1701 50),Z2613⟩,⟨⟨(R u27 Z486 27),Z3761,(R u27 Z486 27),(R u27 Z486 27)⟩,Z1212,Z1892,(R Z2802 u114 114)⟩,⟨⟨(R u70 Z670 70),Z3936,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1424 u91 91),(R u57 (R u43 Z2067 43) 57),(R u123 Z3085 123)⟩,⟨⟨(R u50 Z858 50),Z4055,(R u50 Z858 50),(R u50 Z858 50)⟩,(R u27 Z1539 27),Z2339,Z3341⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3617,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u70 Z1091 70),Z1749,Z2692⟩,⟨⟨Z557,Z3803,Z557,Z557⟩,Z1280,(R u70 Z1941 70),Z2841⟩,⟨⟨(R u71 Z717 71),Z3970,(R u71 Z717 71),(R u71 Z717 71)⟩,(R (R Z1479 u89 89) u125 125),(R (R (R Z2164 u105 105) u110 110) u122 122),(R (R Z3208 u110 110) u125 125)⟩,⟨⟨Z905,Z4088,Z905,Z905⟩,(R Z1586 u91 91),(R u43 Z2395 43),Z3403⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3479,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z984,Z4117,Z984,Z984⟩,Z1620,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u65 Z405 65),Z3670,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1142 71),Z1833,(R Z2750 u125 125)⟩,⟨⟨Z599,Z3866,Z599,Z599⟩,(R (R u27 Z1344 27) u59 59),(R u71 Z1999 71),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z771,Z4016,Z771,Z771⟩,Z1505,Z2268,Z3302⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3545,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1025 u5 5),Z4154,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u1 Z1644 1),(R u57 (R u50 Z2493 50) 57)⟩,⟨⟨Z457,Z3722,Z457,Z457⟩,Z1184,Z1866,Z2768⟩,⟨⟨(R u6 Z635 6),Z3912,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1412,Z2038,Z2910⟩,⟨⟨(R u1 Z811 1),Z4040,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1525,(R (R (R Z2325 u105 105) u110 110) u125 125),Z3319⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3589,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u6 Z1060 6),(R u50 Z1710 50),(R u123 Z2625 123)⟩,⟨⟨Z501,Z3776,Z501,Z501⟩,(R u57 Z1223 57),Z1905,Z2807⟩,⟨⟨Z686,Z3942,Z686,Z686⟩,Z1434,(R u57 (R u43 Z2076 43) 57),Z3095⟩,⟨⟨Z872,(R Z4060 u60 60),Z872,Z872⟩,(R Z1558 u63 63),Z2343,Z3372⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3629,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u70 Z1099 70),(R u43 Z1760 43),(R Z2696 u114 114)⟩,⟨⟨Z566,Z3809,Z566,Z566⟩,(R Z1292 u58 58),(R Z1952 u110 110),Z2846⟩,⟨⟨(R u71 Z726 71),Z3975,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1483,(R (R (R Z2168 u105 105) u110 110) u122 122),(R u123 Z3244 123)⟩,⟨⟨(R u27 Z916 27),Z4096,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1595,Z2412,Z3415⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3495,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z990,(R Z4122 u63 63),Z990,Z990⟩,Z1626,Z2468⟩,⟨⟨Z425,Z3691,Z425,Z425⟩,(R u71 Z1150 71),Z1839,(R u50 Z2754 50)⟩,⟨⟨Z609,Z3875,Z609,Z609⟩,(R (R u27 Z1348 27) u59 59),(R u71 Z2004 71),Z2895⟩,⟨⟨Z778,Z4021,Z778,Z778⟩,Z1510,(R Z2273 u107 107),Z3306⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3563,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1034,Z4158,Z1034,Z1034⟩,Z1661,(R u57 Z2502 57)⟩,⟨⟨Z466,Z3737,Z466,Z466⟩,Z1194,(R Z1876 u5 5),Z2782⟩,⟨⟨(R u6 Z648 6),Z3924,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1416,Z2048,(R u57 Z2928 57)⟩,⟨⟨(R u65 Z830 65),(R Z4045 u60 60),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1530,Z2330,Z3325⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3596,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u6 Z1071 6),Z1724,Z2678⟩,⟨⟨Z527,Z3783,Z527,Z527⟩,(R u57 (R u27 Z1231 27) 57),(R u6 Z1918 6),Z2818⟩,⟨⟨(R u7 Z697 7),Z3952,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1453 u61 61),(R u57 Z2083 57),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z894 u114 114),Z4078,(R Z894 u114 114),(R Z894 u114 114)⟩,Z1569,Z2351,Z3378⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3641,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1105,Z1778,Z2707⟩,⟨⟨Z575,Z3828,Z575,Z575⟩,Z1307,(R u7 Z1967 7),Z2854⟩,⟨⟨(R u71 Z732 71),Z3980,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1487,(R (R (R u43 Z2193 43) u44 44) u59 59),(R u123 Z3256 123)⟩,⟨⟨Z937,Z4100,Z937,Z937⟩,Z1608,Z2424,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3510,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1000,Z4138,Z1000,Z1000⟩,Z1630,Z2481⟩,⟨⟨Z434,Z3710,Z434,Z434⟩,(R u71 Z1156 71),Z1846,(R u50 Z2758 50)⟩,⟨⟨Z616,Z3879,Z616,Z616⟩,(R u27 Z1378 27),Z2016,Z2902⟩,⟨⟨Z787,Z4028,Z787,Z787⟩,Z1514,Z2281,Z3310⟩⟩,⟨⟨⟨Z162,Z3569,Z162,Z162⟩,⟨Z1041,(R Z4162 u60 60),Z1041,Z1041⟩,(R (R Z1687 u105 105) u113 113),(R (R (R u50 Z2563 50) u52 52) u58 58)⟩,⟨⟨Z474,Z3756,Z474,Z474⟩,Z1202,Z1884,Z2793⟩,⟨⟨Z656,Z3932,Z656,Z656⟩,Z1420,Z2059,(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨(R u50 Z849 50),Z4050,(R u50 Z849 50),(R u50 Z849 50)⟩,Z1534,Z2334,Z3333⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3613,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u6 Z1077 6),(R Z1744 u114 114),Z2682⟩,⟨⟨(R Z550 u44 44),Z3789,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1269,(R u6 Z1925 6),Z2836⟩,⟨⟨(R u7 Z704 7),Z3961,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1475 u89 89),(R (R Z2140 u44 44) u58 58),Z3199⟩,⟨⟨Z898,Z4084,Z898,Z898⟩,(R Z1581 u91 91),Z2386,Z3385⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3656,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u7 Z1118 7),Z1799,Z2723⟩,⟨⟨Z579,Z3833,Z579,Z579⟩,(R (R Z1319 u89 89) u122 122),(R u7 Z1974 7),Z2859⟩,⟨⟨Z745,Z4000,Z745,Z745⟩,Z1492,Z2260,Z3292⟩,⟨⟨Z951,Z4105,Z951,Z951⟩,(R Z1612 u64 64),Z2437,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3465,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z978,(R Z4112 u63 63),Z978,Z978⟩,Z1617,(R Z2457 u44 44)⟩,⟨⟨Z391,Z3665,Z391,Z391⟩,(R u7 Z1129 7),Z1827,Z2742⟩,⟨⟨Z590,Z3841,Z590,Z590⟩,(R u27 Z1330 27),(R u71 Z1993 71),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z760,(R Z4013 u63 63),Z760,Z760⟩,Z1499,Z2265,Z3299⟩⟩,⟨⟨⟨Z88,Z3521,Z88,Z88⟩,⟨Z1013,Z4145,Z1013,Z1013⟩,Z1637,Z2486⟩,⟨⟨Z450,Z3718,Z450,Z450⟩,Z1176,Z1851,(R u50 Z2765 50)⟩,⟨⟨(R Z627 u69 69),Z3904,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1387,Z2033,Z2907⟩,⟨⟨(R u1 Z795 1),Z4036,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1520,(R Z2302 u61 61),Z3316⟩⟩,⟨⟨⟨Z189,Z3577,Z189,Z189⟩,⟨(R Z1053 u69 69),(R Z4167 u63 63),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1704,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u43 Z487 43),Z3762,(R u43 Z487 43),(R u43 Z487 43)⟩,Z1213,Z1895,(R Z2804 u114 114)⟩,⟨⟨(R u70 Z673 70),(R Z3937 u63 63),(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1425 u91 91),(R u57 Z2070 57),(R u123 Z3086 123)⟩,⟨⟨(R u50 Z860 50),Z4057,(R u50 Z860 50),(R u50 Z860 50)⟩,(R u27 Z1540 27),Z2340,Z3351⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3619,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u70 Z1093 70),(R u43 Z1751 43),Z2693⟩,⟨⟨Z560,Z3805,Z560,Z560⟩,Z1281,(R u70 Z1944 70),Z2843⟩,⟨⟨(R u71 Z720 71),Z3972,(R u71 Z720 71),(R u71 Z720 71)⟩,(R (R Z1480 u89 89) u125 125),(R (R Z2165 u105 105) u110 110),(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨⟨(R u27 Z907 27),(R Z4089 u63 63),(R u27 Z907 27),(R u27 Z907 27)⟩,Z1587,(R Z2406 u63 63),Z3410⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3483,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z985,Z4119,Z985,Z985⟩,Z1621,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3677,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u71 Z1144 71),Z1836,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R Z601 u5 5),Z3868,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R u27 Z1345 27) u59 59),(R u71 Z2000 71),Z2886⟩,⟨⟨Z772,Z4018,Z772,Z772⟩,Z1506,Z2269,Z3303⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3546,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1027 u5 5),(R Z4155 u60 60),(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u1 Z1647 1),(R u57 (R u50 Z2496 50) 57)⟩,⟨⟨Z459,Z3724,Z459,Z459⟩,Z1186,Z1869,(R u50 Z2770 50)⟩,⟨⟨(R u6 Z638 6),Z3914,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1413,Z2042,Z2911⟩,⟨⟨Z814,Z4042,Z814,Z814⟩,Z1526,(R (R Z2326 u110 110) u125 125),Z3320⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3591,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1063 6),Z1715,(R u123 Z2638 123)⟩,⟨⟨(R (R Z524 u91 91) u107 107),Z3778,(R (R Z524 u91 91) u107 107),(R (R Z524 u91 91) u107 107)⟩,(R u57 Z1225 57),(R u6 Z1909 6),Z2810⟩,⟨⟨(R u7 Z691 7),Z3944,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1449,(R u57 (R u43 Z2078 43) 57),(R Z3104 u122 122)⟩,⟨⟨Z873,Z4061,Z873,Z873⟩,Z1562,Z2345,Z3373⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3632,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u70 Z1100 70),(R u43 Z1763 43),(R Z2697 u114 114)⟩,⟨⟨Z569,Z3823,Z569,Z569⟩,(R Z1293 u58 58),Z1958,Z2847⟩,⟨⟨(R u71 Z727 71),Z3976,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1484,(R u43 Z2181 43),Z3245⟩,⟨⟨Z925,Z4097,Z925,Z925⟩,Z1598,Z2416,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3496,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z994,Z4132,Z994,Z994⟩,Z1627,Z2470⟩,⟨⟨Z428,Z3696,Z428,Z428⟩,(R u71 Z1152 71),Z1840,Z2755⟩,⟨⟨Z610,Z3876,Z610,Z610⟩,Z1375,Z2005,Z2896⟩,⟨⟨Z781,Z4023,Z781,Z781⟩,Z1511,(R Z2274 u107 107),Z3307⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3564,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1035,(R Z4159 u60 60),Z1035,Z1035⟩,(R u65 Z1670 65),(R u50 Z2547 50)⟩,⟨⟨Z468,Z3739,Z468,Z468⟩,Z1196,Z1880,Z2783⟩,⟨⟨(R u6 Z650 6),Z3927,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1417,Z2049,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4046,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1531,Z2331,Z3327⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3598,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u6 Z1073 6),Z1730,Z2679⟩,⟨⟨Z528,Z3784,Z528,Z528⟩,(R u57 (R u27 Z1232 27) 57),(R u6 Z1920 6),Z2819⟩,⟨⟨(R u7 Z700 7),Z3954,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1457,Z2117,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z895 u114 114),Z4079,(R Z895 u114 114),(R Z895 u114 114)⟩,Z1570,Z2382,Z3380⟩⟩,⟨⟨⟨Z368,Z3652,Z368,Z368⟩,Z1110,(R Z1796 u107 107),Z2710⟩,⟨⟨Z576,Z3829,Z576,Z576⟩,Z1312,(R u7 Z1968 7),Z2855⟩,⟨⟨Z735,Z3984,Z735,Z735⟩,Z1488,(R (R (R u43 Z2194 43) u44 44) u59 59),Z3257⟩,⟨⟨(R Z948 u91 91),(R Z4101 u63 63),(R Z948 u91 91),(R Z948 u91 91)⟩,(R Z1609 u64 64),(R Z2430 u107 107),Z3437⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3512,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1001,(R Z4139 u63 63),Z1001,Z1001⟩,Z1633,(R Z2482 u110 110)⟩,⟨⟨Z437,Z3712,Z437,Z437⟩,Z1158,Z1847,(R u50 Z2759 50)⟩,⟨⟨Z618,Z3881,Z618,Z618⟩,(R u27 Z1380 27),Z2019,Z2903⟩,⟨⟨Z789,(R Z4029 u60 60),Z789,Z789⟩,Z1516,(R Z2297 u61 61),Z3311⟩⟩,⟨⟨⟨Z163,Z3570,Z163,Z163⟩,⟨Z1043,Z4163,Z1043,Z1043⟩,Z1693,(R (R (R u50 Z2565 50) u52 52) u58 58)⟩,⟨⟨(R u43 Z478 43),Z3758,(R u43 Z478 43),(R u43 Z478 43)⟩,Z1204,Z1886,Z2794⟩,⟨⟨(R u70 Z661 70),(R Z3933 u60 60),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1421,Z2060,(R u123 (R (R Z3050 u91 91) u107 107) 123)⟩,⟨⟨(R u50 Z852 50),Z4051,(R u50 Z852 50),(R u50 Z852 50)⟩,(R u27 Z1535 27),Z2335,Z3335⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3614,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1079,(R Z1745 u114 114),Z2683⟩,⟨⟨(R Z551 u44 44),Z3791,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1274,Z1926,Z2837⟩,⟨⟨(R u7 Z706 7),Z3964,(R u7 Z706 7),(R u7 Z706 7)⟩,(R (R Z1476 u89 89) u125 125),(R (R Z2141 u44 44) u58 58),(R (R (R Z3205 u110 110) u122 122) u125 125)⟩,⟨⟨(R u27 Z900 27),Z4085,(R u27 Z900 27),(R u27 Z900 27)⟩,(R Z1582 u91 91),(R u43 Z2387 43),Z3386⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3658,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1120 7),(R (R Z1820 u44 44) u52 52),(R Z2724 u61 61)⟩,⟨⟨Z580,Z3835,Z580,Z580⟩,(R (R Z1320 u89 89) u122 122),(R u7 Z1976 7),Z2862⟩,⟨⟨Z749,Z4003,Z749,Z749⟩,Z1493,Z2261,Z3293⟩,⟨⟨(R Z973 u52 52),Z4107,(R Z973 u52 52),(R Z973 u52 52)⟩,(R Z1613 u64 64),Z2439,Z3445⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
