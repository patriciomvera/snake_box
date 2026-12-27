import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s2473764 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 16912449553) (lf 286725) (lf 286725)) (lf 8560118009301034123400) (lf 5704884293) (lf 61030211084331)) (node (node (lf 663569) (lf 138551887888456) (lf 663569) (lf 663569)) (lf 132503030849709) (lf 6241755205) (lf 62129655382064)) (node (lf 10404224882845128286226) (lf 101716973658265) (lf 1745092) (lf 3350935)) (node (lf 2885984291) (lf 9298023808194401632412) (lf 794719) (lf 13422362629))) (node (node (node (lf 172037) (lf 102265856147496) (lf 172037) (lf 172037)) (lf 129205167055019) (lf 113812943986883) (lf 68727060930667)) (node (node (lf 1220629) (lf 131956428636256) (lf 1220629) (lf 1220629)) (lf 3557187603) (lf 14027448519) (lf 9445818464106941382832)) (node (lf 4093911069) (lf 279256166205571098) (lf 991329) (lf 3195163)) (node (lf 3557138469) (lf 106115691405471) (lf 140752589668512) (lf 16912523388))) (node (node (node (lf 6198790635083801870468) (lf 123157382692916) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 15906250925) (lf 936859236700815496) (lf 139104396091565)) (node (lf 117110136316053) (lf 101167217803412) (lf 101553310987325458780586000) (lf 8389492828)) (node (lf 3468267126628559306774) (lf 33539064504365) (lf 51133398278219) (lf 3244337)) (node (lf 6912532515) (lf 106115691323553) (lf 6577225764) (lf 15033171975))) (node (node (node (lf 385055) (lf 109964048269376) (lf 385055) (lf 385055)) (lf 11745452199) (lf 129207314784459) (lf 7449927727)) (node (lf 3825410069) (lf 3825541145) (lf 5704933395) (lf 141303956250817)) (node (lf 53330676293657) (lf 139101174472891) (lf 68725987057755) (lf 3277149)) (node (lf 252227970163589128) (lf 4765294659) (lf 132506789404873) (lf 12080783412)))) (node (node (node (node (lf 9518817198302440767492) (lf 102264782405656) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 58827831894059) (lf 117111747289283) (lf 495455339820105770)) (node (node (lf 1712273) (lf 128657088397396) (lf 1712273) (lf 1712273)) (lf 106114751766697) (lf 13758980293) (lf 141303419347177)) (node (lf 102814874558611) (lf 136902151184553) (lf 14295793812) (lf 3244301)) (node (lf 6644129827) (lf 4362592315) (lf 123710025195727) (lf 14630469637))) (node (node (node (lf 1220741) (lf 119858042454056) (lf 1220741) (lf 1220741)) (lf 3288703019) (lf 1035937878814244998) (lf 8389533805)) (node (node (lf 29139004497941) (lf 131956831289446) (lf 29139004497941) (lf 29139004497941)) (lf 3959840803) (lf 14966972619) (lf 679987)) (node (lf 10805813403) (lf 105016045559963) (lf 991257) (lf 3211553)) (node (lf 99517413499043) (lf 105015844126878) (lf 843875) (lf 10201653272))) (node (node (node (lf 368657) (lf 136351522422836) (lf 368657) (lf 368657)) (lf 8707709976289488486564) (lf 1044949476249731208) (lf 1135037413930401964)) (node (lf 7822230220957683957892) (lf 34088618967062) (lf 132505178595529) (lf 17181941996)) (node (lf 14966595743) (lf 68723570860061) (lf 423388948615282762) (lf 3350935)) (node (lf 127004935774371) (lf 106115557105825) (lf 56631493189671) (lf 15704580202))) (node (node (node (lf 1302673) (lf 126456722931776) (lf 1302673) (lf 1302673)) (lf 16040452263) (lf 129207314768067) (lf 132507192058063)) (node (lf 6789122479188201341064) (lf 35737953542169) (lf 6107586627) (lf 1157563659344281792)) (node (lf 106113677910169) (lf 139100906021037) (lf 51133398294557) (lf 3187075)) (node (lf 128104447402149) (lf 5570650179) (lf 128108608430249) (lf 13422960712)))) (node (node (node (node (lf 1204359) (lf 119856968712216) (lf 1204359) (lf 1204359)) (lf 10994736881380318609451) (lf 954875284410613892) (lf 130307900137643)) (node (node (lf 5570207763) (lf 123159932829786) (lf 5570207763) (lf 5570207763)) (lf 7084346957107568115856) (lf 15906480325) (lf 141303419314385)) (node (lf 120409073901723) (lf 1116998273120764072) (lf 581655) (lf 3162383)) (node (lf 11476983971) (lf 532543) (lf 1843297) (lf 15435874309))) (node (node (node (lf 319495) (lf 131952670539816) (lf 319495) (lf 319495)) (lf 4094009381) (lf 5436416069) (lf 8389501005)) (node (node (lf 83418980732527781374738436) (lf 136355146301546) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 270246767524986916) (lf 16040845519) (lf 2039929)) (node (lf 12684894365) (lf 104466222637210) (lf 8120868937) (lf 3211559)) (node (lf 810740302977712260) (lf 292768064666468384) (lf 7181492323) (lf 12080701492))) (node (node (node (lf 1417373) (lf 116560715481146) (lf 1417373) (lf 1417373)) (lf 4228259887) (lf 58829979639883) (lf 7584211051)) (node (lf 188435) (lf 1515577) (lf 132506252353741) (lf 140754468831420)) (node (lf 12819095703) (lf 68723839311917) (lf 122610245001371) (lf 3342661)) (node (lf 1035920284480454790) (lf 141300197630113) (lf 60480052314150) (lf 16644104312))) (node (node (node (lf 1695879) (lf 138551351017536) (lf 1695879) (lf 1695879)) (lf 35737416622121) (lf 1679437) (lf 1080995317913796814)) (node (lf 828750302635278472) (lf 66524279119897) (lf 5704933397) (lf 3162371)) (node (lf 123705863938201) (lf 139101174472885) (lf 68725987057749) (lf 10201636888)) (node (lf 128104984289445) (lf 13624713411) (lf 136904835670185) (lf 15033171985)))) (node (node (node (node (lf 1597587) (lf 131951596797976) (lf 1597587) (lf 1597587)) (lf 129204227498147) (lf 6912811079) (lf 129758144315562)) (node (node (lf 10134659219) (lf 136354072559706) (lf 10134659219) (lf 10134659219)) (lf 8855301943827363070096) (lf 5436465223) (lf 9445818464107210014928)) (node (lf 1286173) (lf 33539064422427) (lf 696393) (lf 3178773)) (node (lf 3557072931) (lf 4228341791) (lf 141302345490593) (lf 16107217008))) (node (node (node (lf 1368199) (lf 105565196386356) (lf 1368199) (lf 1368199)) (lf 12684992683) (lf 128107132035269) (lf 132507057873069)) (node (node (lf 117108525670547) (lf 138555109113976) (lf 117108525670547) (lf 117108525670547)) (lf 103916265447573) (lf 62127843434569) (lf 16712016057)) (node (lf 2214846491) (lf 35738222026805) (lf 6510157849) (lf 3260715)) (node (lf 2751782947) (lf 141300197744829) (lf 7181459491) (lf 13422878792))) (node (node (node (lf 253969) (lf 128655343566906) (lf 253969) (lf 253969)) (lf 11879702699) (lf 120410416455883) (lf 7449960551)) (node (lf 83573018345606) (lf 8120639541) (lf 8855446076609906966672) (lf 141304224686305)) (node (lf 1318945) (lf 95507501207548606221221916) (lf 14698496154) (lf 3342667)) (node (lf 26940786663461) (lf 9445602264933595480224) (lf 131407143297191) (lf 10201735192))) (node (node (node (lf 927837191354318982) (lf 126457259802696) (lf 927837191354318982) (lf 927837191354318982)) (lf 62126769446953) (lf 7315497035) (lf 1974385)) (node (lf 50031738724379) (lf 66524279021593) (lf 6241820741) (lf 3227907)) (node (lf 8264866511433774596240) (lf 139100905971869) (lf 68725718556701) (lf 12080685108)) (node (lf 6789194545579406164104) (lf 4899512387) (lf 1117020816129196200) (lf 16107044881))))) (node (node (node (node (node (lf 155655) (lf 16912621692) (lf 155655) (lf 155655)) (lf 8560118009301034107016) (lf 97926090784102505085681668) (lf 59930565173291)) (node (node (lf 1187977) (lf 119860995244116) (lf 1187977) (lf 1187977)) (lf 106114751783081) (lf 7315628109) (lf 141303419363561)) (node (lf 10404368998033204142098) (lf 136901614280873) (lf 14295793812) (lf 3211529)) (node (lf 2886000675) (lf 9298010295745849426076) (lf 778331) (lf 13422862408))) (node (node (node (lf 303109) (lf 105564391079976) (lf 303109) (lf 303109)) (lf 129205167022243) (lf 127007083520195) (lf 8389501035)) (node (node (lf 29138736029715) (lf 136354475212896) (lf 29138736029715) (lf 29138736029715)) (lf 483379) (lf 14966989007) (lf 9445818463007429755056)) (node (lf 4093878293) (lf 270248416591036442) (lf 794649) (lf 3244315)) (node (lf 88253503491431971867082756) (lf 105565935583406) (lf 1153045214564843680) (lf 139271))) (node (node (node (lf 7379382255801213173892) (lf 126455917625396) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 12684992677) (lf 8560226109437932765320) (lf 1135039063399416012)) (node (lf 117110136348821) (lf 103366241058964) (lf 101553901283135817486237712) (lf 8389492796)) (node (lf 10805829787) (lf 33539064504349) (lf 51133398278171) (lf 3260721)) (node (lf 6912598055) (lf 141300197744801) (lf 59380205125668) (lf 15033491552))) (node (node (node (lf 647199) (lf 116561118134336) (lf 647199) (lf 647199)) (lf 12819226795) (lf 120410416439491) (lf 132507192090855)) (node (lf 101715631349909) (lf 8120639529) (lf 745555) (lf 141303956119745)) (node (lf 87045020344130017658339344) (lf 103916399665325) (lf 53332555816989) (lf 3318163)) (node (lf 252227970163572744) (lf 5033730115) (lf 132506789404841) (lf 12483436602)))) (node (node (node (node (lf 1204357) (lf 105563317338136) (lf 1204357) (lf 1204357)) (lf 58827831861283) (lf 117111747322053) (lf 495455339819909162)) (node (node (lf 1204243) (lf 131955623329876) (lf 1204243) (lf 1204243)) (lf 132503030833321) (lf 15906480331) (lf 132507057856721)) (node (lf 120409073885339) (lf 136902151184537) (lf 14295793812) (lf 3260685)) (node (lf 3615787041520735256611) (lf 4362592315) (lf 123710025195679) (lf 14630821978))) (node (node (node (lf 1351813) (lf 123156577386536) (lf 1351813) (lf 1351813)) (lf 3020251173) (lf 1035941177416278150) (lf 7584194637)) (node (node (lf 46732801155093) (lf 136354877866086) (lf 46732801155093) (lf 46732801155093)) (lf 1482805) (lf 16040714443) (lf 6577340466)) (node (lf 10537361557) (lf 103916399583387) (lf 6510256201) (lf 3227941)) (node (lf 99517413531813) (lf 1581121) (lf 876643) (lf 11274616839))) (node (node (node (lf 630801) (lf 138550545711156) (lf 630801) (lf 630801)) (lf 1433647) (lf 1663051) (lf 1135039063399170220)) (node (lf 1237015) (lf 30789681332246) (lf 132506252353743) (lf 140754468831420)) (node (lf 10671579287) (lf 35738221977645) (lf 423388948615282714) (lf 3178821)) (node (lf 127005338443943) (lf 141300197728433) (lf 60480052543558) (lf 16107044871))) (node (node (node (lf 1695889) (lf 128655746220096) (lf 1695889) (lf 1695889)) (lf 16040583343) (lf 981897982156300482) (lf 132507192058031)) (node (lf 720660063086346376) (lf 66524816023605) (lf 6107586579) (lf 1157563659344150720)) (node (lf 123705863954585) (lf 139100906021021) (lf 68725718605901) (lf 3219847)) (node (lf 128104984289447) (lf 6644392003) (lf 136905372803273) (lf 14227767313)))) (node (node (node (node (lf 1335431) (lf 123155503644696) (lf 1335431) (lf 1335431)) (lf 102816082665643) (lf 954875284611965060) (lf 131407411765419)) (node (node (lf 1812127763) (lf 126458467762266) (lf 1812127763) (lf 1812127763)) (lf 8855234388183685070992) (lf 1062963875027697860) (lf 141303419314353)) (node (lf 120409073868947) (lf 1116998273120665752) (lf 5570617367) (lf 3211535)) (node (lf 93469629776035) (lf 4362592303) (lf 436900847076114464) (lf 15436128358))) (node (node (node (lf 581639) (lf 136350717116456) (lf 581639) (lf 581639)) (lf 7315234853) (lf 128106595147973) (lf 8389500973)) (node (node (lf 86321931657363) (lf 138554169589866) (lf 86321931657363) (lf 86321931657363)) (lf 270246767524986900) (lf 8781650092566125297862) (lf 991288)) (node (lf 12684861589) (lf 103366643761306) (lf 5704851481) (lf 3309863)) (node (lf 810742502000967812) (lf 292768064398032928) (lf 6913024067) (lf 12483354682))) (node (node (node (lf 1679517) (lf 119859250413626) (lf 1679517) (lf 1679517)) (lf 3154468903) (lf 58829979607107) (lf 7584211047)) (node (lf 253975) (lf 4362543157) (lf 132506252353737) (lf 141304224751857)) (node (lf 14966579351) (lf 68723839311901) (lf 14899962058) (lf 3342663)) (node (lf 1035923583082487942) (lf 7121298999747529801888) (lf 495452590436827174) (lf 16912449543))) (node (node (node (lf 1433759) (lf 116561655005256) (lf 1433759) (lf 1433759)) (lf 62125695688745) (lf 5436448843) (lf 1080995317913796782)) (node (lf 828750302635262088) (lf 35737953443865) (lf 51132995625029) (lf 3187075)) (node (lf 123708011454621) (lf 139101174472877) (lf 68725987057741) (lf 11274616837)) (node (lf 101716705222793) (lf 13624729795) (lf 1117024664621465800) (lf 15033573472)))) (node (node (node (node (lf 1597603) (lf 136349643374616) (lf 1597603) (lf 1597603)) (lf 129205167038635) (lf 6912794691) (lf 130857655943338)) (node (node (lf 10403094675) (lf 138553095848026) (lf 10403094675) (lf 10403094675)) (lf 434227) (lf 7449747535) (lf 9445818464107210014896)) (node (lf 2214830107) (lf 32439015923739) (lf 991317) (lf 3227925)) (node (lf 29140078370853) (lf 516143) (lf 141302345375905) (lf 16643981317))) (node (node (node (lf 1630343) (lf 109963242962996) (lf 1630343) (lf 1630343)) (lf 15906218155) (lf 128106595131529) (lf 139104127639757)) (node (lf 117110136283283) (lf 103915996881045) (lf 62128917192783) (lf 141303956185273)) (node (lf 2214846487) (lf 35738222026797) (lf 8120967193) (lf 3309867)) (node (lf 3154452519) (lf 106115691389105) (lf 7315677221) (lf 14227767303))) (node (node (node (lf 385041) (lf 131953878499386) (lf 385041) (lf 385041)) (lf 11879702695) (lf 129206509478091) (lf 7449960527)) (node (lf 86871553228934) (lf 4362543145) (lf 696403) (lf 141304224686273)) (node (lf 35736342749209) (lf 106115557187765) (lf 122060489179290) (lf 3178833)) (node (lf 31338833174565) (lf 9445602264933327044768) (lf 15503777959) (lf 11274616849))) (node (node (node (lf 139273) (lf 128656283091016) (lf 139273) (lf 139273)) (lf 91880723694654925561987088) (lf 5436448837) (lf 62129789829200)) (node (lf 32437673615379) (lf 106115288703145) (lf 6241820693) (lf 3260675)) (node (lf 8265006124671624773776) (lf 7084401006900703232156) (lf 105180088500219139439820828) (lf 12483338298)) (node (lf 8560118009301034123428) (lf 5704818755) (lf 1117024664621220008) (lf 16107315312))))) (node (node (node (node (node (lf 286727) (lf 92369177608216) (lf 286727) (lf 286727)) (lf 1400875) (lf 112713432342723) (lf 59930564976683)) (node (node (lf 1319057) (lf 123159530176596) (lf 1319057) (lf 1319057)) (lf 132503030849705) (lf 3984911095072614334532) (lf 132507192074449)) (node (lf 102815008792731) (lf 136901614280857) (lf 1745044) (lf 3178765)) (node (lf 3422871587) (lf 9298023808193998979228) (lf 6376087631) (lf 14227767301))) (node (node (node (lf 565253) (lf 109962437656616) (lf 565253) (lf 565253)) (lf 837765199746654370) (lf 127007486189767) (lf 7315742797)) (node (node (lf 29139004465171) (lf 138553498501216) (lf 29139004465171) (lf 29139004465171)) (lf 417827) (lf 16040730831) (lf 811091)) (node (lf 6241361941) (lf 279255615845777434) (lf 991305) (lf 3277083)) (node (lf 95119098552483) (lf 105565935583390) (lf 1153045214564843680) (lf 1187975))) (node (node (node (lf 7379454313395251101828) (lf 128654940913716) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 15906218149) (lf 1044945627757707400) (lf 1135039063399415980)) (node (lf 6641530511650192507012) (lf 846777897163456660) (lf 114912858317001) (lf 8389361724)) (node (lf 10805829783) (lf 68723570860085) (lf 51133398212635) (lf 3309873)) (node (lf 88859811084653856798556166) (lf 106115557171361) (lf 7248314404) (lf 15435874311))) (node (node (node (lf 647215) (lf 119859653066816) (lf 647215) (lf 647215)) (lf 16040452267) (lf 129206509461699) (lf 132507192090831)) (node (lf 101715094446217) (lf 8120639513) (lf 680003) (lf 141303419248833)) (node (lf 87046200935750735069642768) (lf 103916399665309) (lf 51133398294605) (lf 3285391)) (node (lf 97318121824421) (lf 5033746499) (lf 136904835915977) (lf 12885426193)))) (node (node (node (node (lf 1335429) (lf 109961363914776) (lf 1335429) (lf 1335429)) (lf 10994520702001000833058) (lf 918844288368394372) (lf 495454789460115498)) (node (node (lf 1543675923) (lf 136353669906516) (lf 1543675923) (lf 1543675923)) (lf 132504104607917) (lf 14027432133) (lf 141303419347153)) (node (lf 102815008776339) (lf 136901614182553) (lf 680007) (lf 3293453)) (node (lf 11208532131) (lf 4362592303) (lf 123160269275294) (lf 15033171973))) (node (node (node (lf 1613957) (lf 126455112319016) (lf 1613957) (lf 1613957)) (lf 7315234859) (lf 1035941177349128326) (lf 7584194605)) (node (node (lf 46732801187861) (lf 138553901154406) (lf 46732801187861) (lf 46732801187861)) (lf 33538661834789) (lf 14966972615) (lf 2040039)) (node (lf 12684861595) (lf 105015911211163) (lf 8120967253) (lf 3309861)) (node (lf 6641602578041397330052) (lf 292768064666533936) (lf 811075) (lf 11275395112))) (node (node (node (lf 9887797121271134814212) (lf 105565599039546) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 3288719403) (lf 43435877294147) (lf 1957999)) (node (lf 2080579607) (lf 34088618868758) (lf 123709085556937) (lf 17181941948)) (node (lf 12819095707) (lf 35738221977629) (lf 423388948615217178) (lf 3227973)) (node (lf 127005338427555) (lf 141300197728417) (lf 60480052543526) (lf 16107233392))) (node (node (node (lf 1302663) (lf 131954281152576) (lf 1302663) (lf 1302663)) (lf 8781505959783715651750) (lf 1053955576194228418) (lf 131407411994831)) (node (lf 828750302635278484) (lf 31339638497305) (lf 1744981) (lf 1157563658807279808)) (node (lf 123708011454623) (lf 106115557138605) (lf 68725718605853) (lf 139269)) (node (lf 128105521160359) (lf 3615931174303144902723) (lf 136905372803241) (lf 14228267092)))) (node (node (node (node (lf 1597575) (lf 126454038577176) (lf 1597575) (lf 1597575)) (lf 129204361732267) (lf 1630279) (lf 130857723322570)) (node (node (lf 3422773267) (lf 128657491050586) (lf 3422773267) (lf 3422773267)) (lf 8855301943827497320592) (lf 1695823) (lf 132506789224625)) (node (lf 837756402579759250) (lf 1531963) (lf 51682550005782) (lf 3293455)) (node (lf 1351717) (lf 4362592287) (lf 141302345490641) (lf 15704563818))) (node (node (node (lf 1122439) (lf 138549740404776) (lf 1122439) (lf 1122439)) (lf 11879686315) (lf 110514274869385) (lf 139104396091627)) (node (node (lf 99516071190675) (lf 136355548954736) (lf 99516071190675) (lf 99516071190675)) (lf 252230719546621972) (lf 1712209) (lf 17249018089)) (node (lf 846764701413228692) (lf 104466155389082) (lf 8120868889) (lf 3162411)) (node (lf 810742502202318980) (lf 292766964886405152) (lf 6913024035) (lf 12885426183))) (node (node (node (lf 1679533) (lf 123157785346106) (lf 1679533) (lf 1679533)) (lf 4228243499) (lf 12175256455500821782594) (lf 7584211023)) (node (lf 87421443301523) (lf 3825639465) (lf 8265082710607389065360) (lf 141304224751841)) (node (lf 14966841503) (lf 68723570810925) (lf 122060489179290) (lf 3162443)) (node (lf 1035923583015338118) (lf 9445602264933595545776) (lf 16040927463) (lf 16912539772))) (node (node (node (lf 1695903) (lf 119860189937736) (lf 1695903) (lf 1695903)) (lf 62126769446959) (lf 5167996997) (lf 1080995317645164718)) (node (lf 1269787) (lf 66524816023593) (lf 51132995624981) (lf 3195139)) (node (lf 123708011454617) (lf 139101174472861) (lf 68725987057693) (lf 11275378728)) (node (lf 128105521225897) (lf 111063963566275) (lf 1117024664621465768) (lf 15435874321)))) (node (node (node (node (lf 873787397950718084) (lf 138548666662936) (lf 873787397950718084) (lf 873787397950718084)) (lf 102816082649251) (lf 6912860231) (lf 1941613)) (node (node (lf 10403111059) (lf 126458870415456) (lf 10403111059) (lf 10403111059)) (lf 3959857203) (lf 5302214727) (lf 8892402629997261095088)) (node (lf 1946378261) (lf 279256166205636650) (lf 696345) (lf 3277077)) (node (lf 3020234789) (lf 516127) (lf 140752589668560) (lf 16644087928))) (node (node (node (lf 79791760533807327459983364) (lf 116560312827956) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 11879686309) (lf 128107132035209) (lf 139104127639725)) (node (lf 99516339658901) (lf 103366442524836) (lf 62128917192781) (lf 140754200363192)) (node (lf 2080595991) (lf 35738222026781) (lf 8120770585) (lf 3178801)) (node (lf 56628003282983) (lf 106115691389089) (lf 7248560196) (lf 14228185172))) (node (node (node (lf 647185) (lf 136351925076026) (lf 647185) (lf 647185)) (lf 12819243183) (lf 120410282221763) (lf 7449960495)) (node (lf 1253401) (lf 4362543129) (lf 6107603027) (lf 141304224555201)) (node (lf 53330676293663) (lf 106115557187757) (lf 53332555817045) (lf 3211601)) (node (lf 31339370061863) (lf 9445602263833815416992) (lf 1071984270166769830) (lf 11275477032))) (node (node (node (lf 270353) (lf 131954818023496) (lf 270353) (lf 270353)) (lf 91882494582086001678942224) (lf 6241787981) (lf 62129789829168)) (node (lf 50031738740763) (lf 106115288703129) (lf 51132995510293) (lf 3293443)) (node (lf 1335331) (lf 9298023808194401697964) (lf 6510338139) (lf 12885426181)) (node (lf 8560081976655523119240) (lf 5167980613) (lf 1925227) (lf 16643981329))))) (node (node (node (node (node (lf 286739) (lf 98966247473176) (lf 286739) (lf 286739)) (lf 58827831877675) (lf 117111478853827) (lf 495455339820105802)) (node (node (lf 1450129) (lf 126458065109076) (lf 1450129) (lf 1450129)) (lf 132504104607919) (lf 14027432139) (lf 132507192074417)) (node (lf 120407194837147) (lf 106115288604825) (lf 14295793812) (lf 3195149)) (node (lf 6644097059) (lf 1564735) (lf 6376087583) (lf 14228168788))) (node (node (node (lf 1122437) (lf 116559507521576) (lf 1122437) (lf 1122437)) (lf 1053937981860438178) (lf 927851487757353094) (lf 7315742765)) (node (node (lf 46732801122323) (lf 128658296356966) (lf 46732801122323) (lf 46732801122323)) (lf 417811) (lf 13893198023) (lf 811059)) (node (lf 6241624093) (lf 105016045559979) (lf 598041) (lf 3178785)) (node (lf 99517145063587) (lf 105565935485086) (lf 140752589553824) (lf 10200743943))) (node (node (node (lf 237585) (lf 131953475846196) (lf 237585) (lf 237585)) (lf 15906349229) (lf 1044949476249747592) (lf 1080994218401956012)) (node (lf 7822122132367603810436) (lf 34088618967078) (lf 123709085573321) (lf 68726725247036)) (node (lf 12819112095) (lf 68723570860077) (lf 50033349713947) (lf 3277117)) (node (lf 96218610196643) (lf 141300197728441) (lf 1892455) (lf 15436144742))) (node (node (node (lf 9961593105864873607174) (lf 123158187999296) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12819226791) (lf 129207314800843) (lf 132507192090799)) (node (lf 101715631349897) (lf 35737953542185) (lf 679955) (lf 1157563659344281824)) (node (lf 123705863954589) (lf 139100906021045) (lf 68725718605909) (lf 3252619)) (node (lf 101716168335525) (lf 5570617411) (lf 136904835915945) (lf 13422362641)))) (node (node (node (node (lf 1597573) (lf 116558433779736) (lf 1597573) (lf 1597573)) (lf 10994736874783114616866) (lf 954873085387358340) (lf 131407546245323)) (node (node (lf 1812111379) (lf 138552693194836) (lf 1812111379) (lf 1812111379)) (lf 132504104607913) (lf 15906513101) (lf 141303419347121)) (node (lf 120407194820755) (lf 864792845361676440) (lf 679959) (lf 3326221)) (node (lf 11476967587) (lf 4362592287) (lf 122610177917086) (lf 15033475168))) (node (node (node (lf 73735) (lf 128654135607336) (lf 73735) (lf 73735)) (lf 3288703013) (lf 1646665) (lf 68727060930637)) (node (node (lf 83417800140907063963435012) (lf 131957099724906) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 33538930286629) (lf 16040714439) (lf 2031846)) (node (lf 10805813397) (lf 104466222637226) (lf 6510256153) (lf 3162407)) (node (lf 774711505958748292) (lf 292768064666533920) (lf 811043) (lf 12080021511))) (node (node (node (lf 1286289) (lf 109963645616186) (lf 1286289) (lf 1286289)) (lf 3288719399) (lf 58829979623499) (lf 62129856929895)) (node (lf 204823) (lf 34088216215574) (lf 132505178579145) (lf 16980476092)) (node (lf 14966579355) (lf 68723839311925) (lf 423388398255423514) (lf 3293509)) (node (lf 783718705347707014) (lf 106115288670369) (lf 56631426072614) (lf 16643981319))) (node (node (node (lf 1433735) (lf 136352327729216) (lf 1433735) (lf 1433735)) (lf 1450033) (lf 1053962173398212802) (lf 131407411994799)) (node (lf 828746454143238280) (lf 66524279119913) (lf 5704933445) (lf 1157561459784024256)) (node (lf 106113677893785) (lf 106115557138589) (lf 53332555767885) (lf 10200743941)) (node (lf 128104447402121) (lf 13356277955) (lf 132506789159081) (lf 14630920282)))) (node (node (node (node (lf 1335443) (lf 128653061865496) (lf 1335443) (lf 1335443)) (lf 102815948431523) (lf 43435608825923) (lf 130857723322538)) (node (node (lf 5570256915) (lf 131956025983066) (lf 5570256915) (lf 5570256915)) (lf 8855301943827497287824) (lf 5436465227) (lf 141303419117745)) (node (lf 981871590655615122) (lf 33539064487979) (lf 794709) (lf 3326223)) (node (lf 29139809902627) (lf 516155) (lf 123710025113761) (lf 16107044869))) (node (node (node (lf 1237127) (lf 102266661453876) (lf 1237127) (lf 1237127)) (lf 11611234469) (lf 114912455614601) (lf 132507057873101)) (node (node (lf 117108257235091) (lf 138554572243056) (lf 117108257235091) (lf 117108257235091)) (lf 270245118056103956) (lf 53331750412361) (lf 17249018041)) (node (lf 1302559) (lf 1548349) (lf 8120967241) (lf 3244331)) (node (lf 1368103) (lf 106115691421857) (lf 7181459523) (lf 12886007872))) (node (node (node (lf 918828892453732484) (lf 126456320278586) (lf 918828892453732484) (lf 918828892453732484)) (lf 4228243495) (lf 12175328513094859710530) (lf 7584210991)) (node (lf 711652314142883974) (lf 3825639449) (lf 8855378520966094717072) (lf 141304224751809)) (node (lf 8191210140627843104918) (lf 68723570810909) (lf 14899962010) (lf 3244363)) (node (lf 1384489) (lf 9445602264933595545760) (lf 15638257831) (lf 10200743953))) (node (node (node (lf 1695919) (lf 123158724870216) (lf 1695919) (lf 1695919)) (lf 62126769446957) (lf 6241755211) (lf 1076488969238724782)) (node (lf 50029859676187) (lf 66524816023577) (lf 46734814781461) (lf 3219847)) (node (lf 7084274890716363292816) (lf 139100905971885) (lf 68725718556749) (lf 12080021509)) (node (lf 128104984289417) (lf 1613893) (lf 1080992019110232232) (lf 15436226662)))) (node (node (node (node (lf 73733) (lf 98967321215016) (lf 73733) (lf 73733)) (lf 129204361715875) (lf 98531217785703672605851654) (lf 7584194667)) (node (node (lf 84672462880915) (lf 128657893703776) (lf 84672462880915) (lf 84672462880915)) (lf 3557187619) (lf 14027448523) (lf 9445818464107209818288)) (node (lf 6241361947) (lf 279256166205636634) (lf 794697) (lf 3162395)) (node (lf 3557105701) (lf 106115691405487) (lf 123709957996704) (lf 16912449541))) (node (node (node (lf 110512261243017) (lf 119858847760436) (lf 110512261243017) (lf 110512261243017)) (lf 12685025453) (lf 1044949476249747652) (lf 139104396091597)) (node (lf 117108525703317) (lf 103366442524820) (lf 62128917192777) (lf 2072701)) (node (lf 4228112411) (lf 68723839311931) (lf 1794139) (lf 3211569)) (node (lf 6912548903) (lf 141300197744825) (lf 7248560164) (lf 14630469639))) (node (node (node (lf 253959) (lf 138550948364346) (lf 253959) (lf 253959)) (lf 16040468655) (lf 129206375243971) (lf 7449927759)) (node (lf 18143619768341) (lf 8120705081) (lf 5704933443) (lf 141303956250849)) (node (lf 53330676293661) (lf 106115557187741) (lf 53332555817037) (lf 3342673)) (node (lf 252227970163589156) (lf 1597507) (lf 136905372803303) (lf 12080021521))) (node (node (node (lf 401425) (lf 136352864600136) (lf 401425) (lf 401425)) (lf 106114751783085) (lf 7315529805) (lf 62129789599792)) (node (lf 50031738707987) (lf 136902151184565) (lf 414377900465750036) (lf 3326211)) (node (lf 2617548835) (lf 9298023808194401697948) (lf 53332690034719) (lf 12885991488)) (node (lf 8560118005452542083208) (lf 5704851525) (lf 61030211084363) (lf 16644186232))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x22ee44685171145 0x22ec28d85211109 0xb6416f88389177 0x14842928876917b) (w 0x23060608506917f 0x19a461c3f10c29 0x1dac38948c58e26 0x231e00480670dea)) (q (w 0xfd2464c1c10386 0xd3c36148cb88c6 0x15a467c629119b 0x1c12468c63d0c76) (w 0x234e02686f10ed2 0x11a430c48d58012 0x1bc6378800891af 0x173246cc6f3014e))) (q (q (w 0x1bdc38348db8c9e 0x1c4c46ec04d0e0f 0x237e23080568e27 0x15a470c2670325) (w 0x185c30d82470916 0x23961b588d091c7 0x234e00481a111a5 0xb22473c1bf058d)) (q (w 0xe8419848e9819e 0x23b6089855691d7 0x23be19881550aad 0x1562478c48b0d91) (w 0x8ec02b48f38916 0x188c30348f58916 0x187c30448f78b56 0x88c30d48f98b56)))) (q (q (q (w 0x1d543b4874a91f7 0x23fe126820c91fb 0xacc1d780df0591 0x16b400440df8536) (w 0x16fa37bc6f70dea 0xb5415a49018b52 0xd1415849038536 0x1d9439c4905853a)) (q (w 0x8c01082b48e73 0x24262d485c0920f 0x15a485c5610d89 0x134c2d2490d86e6) (w 0x24462048500921f 0xf6a489c33f0d89 0x18a44804915851e 0x1c863b58720922f))) (q (q (w 0x1c7a48cc155074d 0x102c280471f8ed2 0x247632080569237 0x1e248fc4ff0f09) (w 0x194c2e6492184ce 0x16a42e749238b52 0x249e2d485ca924b 0x24ae20c89298ca6)) (q (w 0x242248ec63f1239 0x1b32496c0250046 0x44c19a492f86e2 0x24ce31486c09263) (w 0xc7a49ac92d0f21 0x1c0438b4937868a 0xa3c1e9470180ce 0xd6c15e471785f6))))) (q (q (q (q (w 0x24ee31486c29273 0x10642e5493d867e 0x24d24a0c5b1127f 0x30428249438bbe) (w 0x1e6c3568934928b 0x1a8c12f8698926b 0xc1c0ba80f0928f 0x15c1ba86cc9293)) (q (w 0x252e36486410c7e 0x24324a6c1730b41 0x198c458490d86ea 0x253e2d485ab1156) (w 0xdf24a5c6db1295 0x10421bec37f00a2 0x1d521bfc3f10912 0x113c46a47558ed2))) (q (q (w 0x152407c80ff08a6 0x81e103820b0a96 0xaca4a8c3ff0b79 0xd3c36249538156) (w 0x255e31186c092ab 0x132378c6f30de1 0xce41d746f38e0a 0x256614d82c88e0b)) (q (w 0x19a4adc0cf0595 0x1dac37a47138e26 0x1dae30f85bc8deb 0x188c361495d8b56) (w 0x189420085bc92bf 0x6fc2e749618b56 0x259630e86ce92c7 0x1b024b3c3f70a11)))) (q (q (q (w 0xe2416449698ae2 0x1bc24b6c0cf12d7 0x19642e6496f89ca 0xf641b087e292e3) (w 0x1a023f1c387072e 0x12fc33d4973897e 0x25de0ec867c92eb 0x10644bcc6590b95)) (q (w 0x25f6236855a92f7 0x1b3a4bfc5ab0b7d 0x187c2df4981866e 0x9e433e49838b56) (w 0x261e35687f6930b 0xc7a4c4c19f0569 0x67c158498b8672 0x263e1c882c6931b))) (q (q (w 0x16a44c8c1bf0b99 0x26562f887dd1327 0x24024cbc61d0b79 0x3041894999833e) (w 0x2844b343118622 0x266e14d82b092cf 0x1b124cec6750c29 0xa8c164499f868a)) (q (w 0x106449349a1872e 0x26962d486aa9347 0x2143f149a789c6 0x101c21647e3810e) (w 0x1e9403584470892 0xcc23d2c0890106 0x18a44a849a9813a 0x18a433d49518b52)))))) (q (q (q (q (q (w 0x240e0cf89029357 0x36a4d6c5eb0f49 0x26be07880f30132 0x14124d8c29d0561) (w 0xb428449b38266 0x4cc48e49b58052 0xfc423649b78052 0x1c463b487109373)) (q (w 0x26ee2d485ab114d 0x31a490c0391241 0x26f616082bd0266 0x26fe029805506f5) (w 0x215413c838b0759 0x172a4e0c82b1142 0x1cc1d149c38d4e 0x23c402b43a3874a))) (q (q (w 0x155c2a98247025a 0x191a4e2c6cd074b 0xc7a4e3c05300a2 0x100a4e4c2a3072e) (w 0x272e2df85c50b5a 0x190e32180550c89 0xb6441e835b07a5 0x4b4471464585a2)) (q (w 0x17324e6c335065e 0x18dc30a49cf8b52 0x1b9426986a093a3 0x2756271888293a7) (w 0x3224ebc6291115 0x19f24ecc35b06be 0x1b9445d49db8c52 0x203a4efc88b13bb)))) (q (q (q (w 0x149443949e18a52 0x279601f894893c7 0x223445d8529101e 0x11ec1f0840293cf) (w 0x16a42de89290cf6 0xd6c1eb49e98ca6 0x27b6111832e93d7 0x167a4f7c1950405)) (q (w 0x8c413d49f1899a 0x1b0c33e87410386 0x1d343b389011246 0x1b5c447862913d2) (w 0x194c1d587eb0f0a 0x5d432286b293d3 0x27a444688bb13c2 0x2772322c42f03ae))) (q (q (w 0x1916322888b0dc2 0xf4c4d4814501b5 0x2644ec49dd86c2 0x5d407983d313b3) (w 0x19e437389e1007e 0x22343de89dd0f0e 0x191444386ad13be 0x36c0a583308c8b)) (q (w 0x1ef432283cb1352 0x26a6067880e8c8b 0x3c24eec5610d81 0x64419749df807e) (w 0x27d620a844693e7 0x27a444549f7896a 0x75c35688870dc2 0x19144f349e9885e))))) (q (q (q (q (w 0x63c0d9464593d2 0x26c09580c893d3 0x27ee2f888ba93f3 0x5d407989d907ad) (w 0x27f6294888c93b3 0x22ea4ffc5f10d79 0x27644f34a0182ea 0x27fc01f87871176)) (q (w 0x19144ff49d98c8a 0x19164ec880f13fa 0xcba4ecc337065d 0x93c16349e78442) (w 0x1d9c3a6425184a2 0x134383873e8e9b 0x1d8c3a7470784f6 0x9ec23d87450806))) (q (q (w 0x2223dc67d0cf6 0xf8423d46f58dea 0xc1c4f0888c87c3 0x1b3223dc6450612) (w 0x147c439464586c2 0x1b8c442847b0e9f 0x221c495888a93fb 0x11ec43985e70bda)) (q (w 0x179e18489fd0d7a 0x27f634d848f0d41 0x1b0a501c5611105 0x1d8c3864a058c42) (w 0x494159470d809a 0x223423d89e2940f 0xd5c159447b8bce 0xd5c36240a98152)))) (q (q (q (w 0x8ec11345e78aea 0x1c4638880669413 0x15a505c21b065d 0x168a506c6370c72) (w 0x53c1984a0f89a2 0x284e109826c9423 0x156250ac12907ad 0xfc0794a178c22)) (q (w 0x8c425f83e09433 0x70c33d85bd0d86 0x16a431489011252 0x23a21f0c6531246) (w 0x19b430a4a1b85ae 0x5bc1ee4a1d88ce 0x28862338614943f 0x223a511c1750b4d))) (q (q (w 0x1fac3c286d707c2 0x1ab444383ab03ae 0x147c4ff887287c3 0xf8644583e10612) (w 0xc244ff892b10e5 0x1b8c35688871116 0x1af21f0c3e1110a 0xf84512c6e10bda)) (q (w 0x119c2a943e18612 0x203c01f89ae944f 0x1ef4292852910e6 0xf84290888c935f) (w 0x26bc0ba880e9453 0xe8451488850a52 0x11ee1f0888d08f6 0x223423d830713c1))))))) (q (q (q (q (q (q (w 0xba41d743e187c2 0x8d414a447b82c2 0xdfe016837e935f 0x27e24dcc4891371) (w 0xac0d649f98052 0x6c601581b0835b 0x6ca0d7c02b035d 0xb420941b38056)) (q (w 0x1036016840c8827 0x752208c02d0821 0xe40e841d58072 0x5ee042817a83a3) (w 0xa520dac02b0369 0xdc06d4295810e 0x73e01c81ce81b7 0x3620e9c03903a5))) (q (q (w 0xdc06b40d9806e 0x5e6042817881af 0x10a47fc22911fd 0xd40204043806a) (w 0x5de04281768083 0xa5a14cc0870531 0x21c1484297810e 0xa4e04382928523)) (q (w 0x31a064c0290191 0xa406240c78052 0x135e04484d6818b 0x135226cc08909b1) (w 0xd402244d58112 0x103e016840e808b 0x10a2215c03b0855 0xec21344298076)))) (q (q (q (w 0x10b601d842c884f 0x24e2043c087135d 0x8dc4f449af85fe 0x2be01080ae93d3) (w 0xf2261c0810985 0x204260401f803e 0x100e0128402807b 0x71220fc033083d)) (q (w 0x8c0d141c58062 0x9ee03f827a8347 0x592058c0210161 0x1f40b1416580fa) (w 0x9f603f827c82c7 0x27fa260c30d13bd 0x193c4a04a29861a 0x232601888c89283))) (q (q (w 0x2206fc2d701bd 0x1bec00446f98df2 0x1bf637e80088df7 0x132004c6ff0011) (w 0x1c2402646ff8e16 0x136387804c8e13 0x1cba033c71500cd 0x1da439a470b8ed2)) (q (w 0x1c563b3871a8e1f 0x1be238dc7670e55 0x1d943a146f98ece 0x1bee3b286fa8e57) (w 0x1bf237fc7650dfd 0x1d8c03346fd8ec6 0x263a4800880cf 0x72026c7490099))))) (q (q (q (q (w 0x1c400e4037806e 0xd601a801c80e3 0x7201cc0390039 0x1b400e403b8076) (w 0x1be037801c80db 0x72397c7b30039 0x1f1c00e47358f5a 0x1d263d4801c8e87)) (q (w 0x723b1c7b10039 0x1f2400e47658f72 0x1da63e8801c8ecf 0x723d4c7c30039) (w 0x1edc00e47ad8faa 0x1ece3de801c8f63 0x1e200ec7cd0039 0x4c03c40118022))) (q (q (w 0x5600a80788027 0x7e03d802f003d 0x102017c0270085 0x9c0224041804e) (w 0x11612c80868087 0xd203cc02b13d1 0x1dec3974035804e 0x21e3ba873480f7)) (q (w 0x1d22397c7930e85 0x1de43b147358ee2 0x1d263c187648e87 0x1da23b1c7950ecd) (w 0x1e3c3d447658f3a 0x1da63d087ac8ecf 0x1eca3bdc77f0f61 0x1e6400e47838f0e)))) (q (q (q (w 0x1e560ce8900803b 0xa8c1c482db11cd 0x6b611b81ac8f43 0x1ea630a823b0c35) (w 0x26323d6c46907e9 0x14023d8c29d05ce 0x1ece2348461081a 0xb0415f8243035d)) (q (w 0x24123dcc0bb0f6f 0x63c0d647bd833e 0x18543d4864a835b 0x1f1e02981148f87) (w 0x1f2642085211091 0x1f3645185231035 0x1f0a3dcc0170f71 0x1d9a3e8c3f10812))) (q (q (w 0x8d430b47d58a42 0x204a4f4c2930482 0x2012515c5210a52 0x10a516c2db05ba) (w 0x54c06d40438106 0x1f3651587cc945f 0x228c40d853910fd 0x21dc29d880c9457)) (q (w 0x14dc29e88129463 0x163229eca2b1462 0xb02515c07100da 0x1632518c02b0052) (w 0x28ce258867500e6 0x28d63148623115d 0x1d8c51bc5ab0b79 0x28ee31185bc9473)))))) (q (q (q (q (q (w 0x1a42c64a3d9376 0x53c08a406b80d6 0x29063278606947f 0xfd24b8c5b112e1) (w 0x892521c4ad0952 0x1dc254861b0f52 0x291e5068614948b 0x29261118a0d0c2d)) (q (w 0x292e13282690325 0x1562526c14902f1 0xb8c4024a4f87e2 0xdbc15f4a5185ca) (w 0x12ec3894a538186 0x88c4e64a55897a 0x128c256844694af 0x228c2b0889894b3))) (q (q (w 0x297615182c694b7 0x297e2c085831121 0x207a3d8c3390f61 0x1acc530c2e305b2) (w 0x208c177883894c7 0xbd4175881e94cb 0x1c844624a6594ca 0x29a628b889094cf)) (q (w 0x127420f80090ea5 0x1244364441f8066 0x22723a9c8f107ea 0xa7428b86ad134a) (w 0x2342534ca6909ba 0x29ae36486cd06ea 0x138c35689a5110d 0x29a614e8a691106)))) (q (q (q (w 0x20f4536c5171081 0x2142534ca6914df 0x29a4538c8550a2e 0x223c28b88a494d3) (w 0x29a653488ba94e7 0x26ea53ac29d0d55 0x1c543844a7794d6 0x26d43fb8a7694f3)) (q (w 0x20b253bc5a90d5a 0x235253dc5a90d5a 0x1ab44344a7d81fe 0x1ec435585a914ee) (w 0x29ec3554a77853a 0x138c14e8a7714f7 0x29fe15186aa94ef 0x1ab44218a818b52))) (q (q (w 0x22b253bc4e314ee 0xa743568a83934a 0x29de2718a771096 0x2a1605886fb0e39) (w 0xad40dc80cf0686 0xb5416382c91362 0x1aac27284e7072e 0x219453588950b56)) (q (w 0x226c3d8819f053a 0x1e2c41487ef107e 0x13b453b87890f7e 0x1efe2d586aa8f17) (w 0x228c3f7c2ef0d65 0x29ac4584a779056 0x1484543c79d0ffe 0x14844374a898b56))))) (q (q (q (q (w 0x1aca544c7b11512 0x20bc5358a8b94ca 0x2a243ee87751066 0x1aaa544ca770b56) (w 0x2a3e14e8a8d89c6 0x2a3c41487ef1131 0x22e2544c7c91512 0x1e2c54488a50a42)) (q (w 0x1aaa3c5c31514d2 0x1c543914a698b62 0x23c09c81030162 0xc7c23d83af0236) (w 0xc2c35e411b8566 0x9e417383ac9513 0xb540df8a5c951f 0x145c3a74a91872e))) (q (q (w 0x221428c88768e9f 0x1bca3a7c74f1527 0x6fc4b84a958eaa 0xd040cd82b0952f) (w 0xd0613c83ac8337 0x2a664198a8f1169 0x1aaa54dc3390565 0xad254ec5b709d2)) (q (w 0x67c2e0896792ce 0x1fd43e28712953f 0x2a8e05085049543 0x1be217ac2f50d65) (w 0x13843784aa589d6 0x125c22b4aa789be 0x1d640b1859308e6 0x16bc37a80090e52)))) (q (q (q (w 0x3f41f587b10b56 0x152c2a480f901fe 0x17020b1c6ab0a5e 0x66a239c6a509ee) (w 0x26c51f419b853a 0x15c478855909ef 0x26d44e285050266 0x1bd636686c9048e)) (q (w 0x155c3f180f5063d 0xc54027806b06f6 0x1b343648247066e 0x1ae25489b8809f) (w 0xa7418a804f0de9 0x260c5358888809f 0x1ec4431894b1116 0x1f8e3c387ed033e))) (q (q (w 0xe9636683a50d91 0x13c3f1c7e3104d 0x1ab454888ac809f 0x46a554c835138b) (w 0x46e14e838b0672 0x13e3c5804f1551 0x1422554caa30565 0x23c4248855909ee)) (q (w 0x299427bc375121a 0x1f7441983a51552 0x1b244da829d062a 0x26c2555c6cd066e) (w 0x1b3419b8aad833e 0x2ac60cf85c4955f 0x260a559caaf1555 0x252c45a8983833e)))))))) (q (q (q (q (q (q (q (w 0xb9c3ff886f150e 0x26d45558ab305de 0x18ac25e867a9557 0x1f8e55587e29567) (w 0x22e2555c2ef155d 0x2ade41a8ab58fde 0xe600a80110071 0x1e2c02787e3156d)) (q (w 0x40c1268a66809f 0xc7415983ad011e 0xa741c58339063e 0x299e05682b28fc7) (w 0x1aaa55bc29d0686 0x12f42424ab989b6 0x9f42b7844d0c56 0x1be439586ff07f6))) (q (q (w 0x60408187230e4a 0x26c41598065011e 0x1f8c1d6831f063a 0x2adc14e838b0672) (w 0xce40ae83ae889b 0x12140d0844c890b 0x1dcc3ed853f1362 0xb4c19c838b0f56)) (q (w 0x86430b444d9046 0x16de2db86aa8adf 0x194c43444df89be 0x26c419b86cc8e57) (w 0x2aee1ff85c48fc7 0x1be439c84df041d 0x22c226fc7230e4a 0xce423d47398b56)))) (q (q (q (w 0x13e28b804e88f7 0x227a55ec1910449 0x1b24535861d12fe 0x2afe3f9878f033e) (w 0x219a560c659113d 0x22944158abf0f62 0x16bc37b404f809e 0x2afe29688408def)) (q (w 0x2b0e4228651108d 0x2b1642386531085 0x20e2563c5ab1089 0x13dc1d24ac985b6) (w 0x20f227bc6c90d9a 0x1f844258a6d0dea 0x13e18a878b009e 0x2adc15980a70205))) (q (q (w 0x15c44cf478b853a 0x2ab61778aac94db 0x15dc3c5871f0de5 0x2adc0cd899f063e) (w 0x1c3439d820e9597 0x15e43018189045a 0x267c361831d0aee 0x2b2a566c4db0d56)) (q (w 0x1fc43c6829d068a 0x2b2e415853f05aa 0x1fc456580611599 0xd141cb8a6d0f1a) (w 0x40a565c29d009e 0xacc37f808f0e4a 0x83a566c29d0336 0x196445546038c06))))) (q (q (q (q (w 0x2b4655182b6959f 0x29e40584ad3833e 0x4f42b98acc94f3 0xd14164899f063e) (w 0x1fac3c2853f053a 0x2b5616a8acd8bce 0x2b5414e83451551 0x2b5e009876495ab)) (q (w 0x16340c9807303a5 0x2b5256cc4a9032a 0x1841074ad585aa 0x1cec392810312be) (w 0x23c2b9870d0dfe 0xc7c18e822b0302 0x179c4d882b3133e 0x1dcc3ed829d068a))) (q (q (w 0x2b76009808695b7 0x15640438ad9056d 0x293c05080b70aae 0x293e28285010d5a) (w 0x293c56cc2d71009 0x3d410285211066 0x209c56d831f063a 0x13c1a2839715aa)) (q (w 0x293e565853f053a 0x15ee2bd86ff0ec1 0x1d862bd811f063d 0x267c36184830336) (w 0x1fc43c6829d068a 0x293c415839705aa 0x293e565853f009e 0x24e09e80930205)))) (q (q (q (w 0x1d6402687a30011 0x15844cf400988ae 0x2b2e3de804e827b 0x2b56415813d1051) (w 0x2b2e527804f1596 0x2b2a501c5711405 0x293c0278ad505aa 0x540098742809f)) (q (w 0xeba527c7e10022 0x1352565c33f02c2 0x18cc36144d5890e 0x1f2256dc34715ab) (w 0xe2c5654adf809e 0x1e5631987949597 0x6fc167850f1349 0x1ab415183971086))) (q (q (w 0x1b0c116831c95c3 0x2b8456f4347868e 0x2622027c04f103e 0xd0c5034adf8142) (w 0x2b7c2824343853a 0x4ac04d80c4940f 0x2b860a7855895bf 0x2b8e2a584770a9d)) (q (w 0x2592572c0f90a95 0x23a24b2cab1066e 0xb545034ae7872e 0x281e14e85211066) (w 0x2b92574c38b08f5 0x281c45d4ae58ac6 0xa745694a0794ee 0x2b4e570855294ef)))))) (q (q (q (q (q (w 0xada570c51f1101 0x2841fb819f12ca 0x259614e85050a02 0xb1c0df86ad1159) (w 0xa741cb896505aa 0x128426c4965940e 0x1bc454e820e95d7 0x2a7605887190e1e)) (q (w 0x2a3e1c58339151d 0x23c0cb84df0f15 0xc7c18e819b04e2 0x12141d682b31362) (w 0x21b41c5833905ce 0xa7444587cb0f2e 0x9c628b8862832f 0x65e29f8197151e))) (q (q (w 0x58a242c7b110d9 0x1ed42be84dd0aba 0xa7443188650efa 0x1b4c0cb8485151e) (w 0x13c4b289c50dae 0xb4c08d4163940e 0x65e276853f0237 0x94c0c1822b1539)) (q (w 0xb4c4c789b10566 0xc7c07f80f9063a 0x20a414e83390716 0x1eac3b98ae9032e) (w 0x281c41a86d71046 0x65e2768163009e 0x113441484dd14f5 0x65c41386d7053a)))) (q (q (q (w 0x281c0278163106a 0x65e28f887c82c7 0x2952226c3451275 0xd1453b44858102) (w 0x15c44eb44df82c6 0x1dce1a2899f0d86 0x218c44182e71599 0x1dcc3708a6d027a)) (q (w 0x281c02784df072e 0x12242ac44df82c6 0x208c276811a8ee7 0x4f422688310dc2) (w 0x137c0b18a07009e 0x46c53688268237 0x270208dc16309be 0x1b4c433833905ce))) (q (q (w 0x4f641583150dae 0x180a0b1c2d50f79 0x58c41541898312 0x13c503813d114a) (w 0x4f63e4811b8236 0xfc426fc4890819 0xeca3bec5010c07 0x1a020b0c2f302c2)) (q (w 0x231424288dd0c56 0x1ebc3bb86570caa 0x6ec0f044858fbe 0x295446e8703003e) (w 0x1ddc242867f097a 0xcf40b087df0f5e 0xecc0ae83ad0676 0x5861c5881f04f2))))) (q (q (q (q (w 0x1954462862b11b9 0x12fc4b9867f0cae 0xcf419d815d02c2 0x1ebc3bb83ad0766) (w 0xe2c40f82790fbe 0x207c41c88411592 0x4f436b86d3108e 0x58608d804f1096)) (q (w 0x210a0f0c5171079 0x240219dc6530d5a 0xcf6491862912ee 0x211c19d86ad1086) (w 0x46c40f8161027a 0x12161a486c48677 0x76c1d6478b8aea 0x16a448485cd03b2))) (q (q (w 0xbcc56541db9086 0x185410c88de85e7 0x211446187430c2e 0x193435688430cb2) (w 0x2dc28087e10ef2 0x1f864038505017e 0xfdc3f086ad03b5 0x20f441f82f30a02)) (q (w 0x1b0c2b885610c3a 0xcfc420881f1226 0xcec37088390716 0x13c08d8161027a) (w 0x21bc19c8a98809f 0xe5c55a86dd0fde 0x58628d8862827b 0x76e17782e710dd)))) (q (q (q (w 0x22e209ec13d009d 0x225a179c8810a4a 0x136c271888b09ee 0x22d219dc7990ff6) (w 0x138c3df47e18fde 0x2a1c27b88990f7f 0x257246fc7ff0f3a 0x18ac558490987ee)) (q (w 0x2364379493b8802 0x66c55b82b511b3 0x16bc49d82d5053a 0x1f3c3cd819f0b5a) (w 0x1343af419b8ffa 0x66c3554965807a 0xa7446f888d09b6 0x1f8455a8aab062a))) (q (q (w 0x76c557419b827a 0x4f609e819b156a 0x22604280890b4d 0x19fa0cdc3ff12b9) (w 0x20ba040c08100fe 0x13dc53588290f7e 0x76e36e87750fba 0x76c27bc51b104d)) (q (w 0x20cc027829d062a 0x20cc545813d106a 0x1ab4454413d827a 0xa7418a833b14d2) (w 0x1e643fd8a6b115e 0x1e4a0edc8b70dc6 0x2a44453433b9522 0x29ac4dd85bf0c3e))))))) (q (q (q (q (q (q (w 0x1ab4044819f0676 0x13c0ed89c50dc6 0x128c26b41db827a 0x1f8a19dc5a10b4e) (w 0x1e4e36a819f05aa 0x109e1f984a7084d 0x1e4c45b8a8f10e1 0x76e09e804f03b6)) (q (w 0xdea3c9c5191101 0x136c4134799848e 0x209c37a88288f7f 0x20b453484db09c6) (w 0x1f74535882f0d5a 0xa7418a86d50eea 0x1c2c0e2898e8eeb 0x1aac0b285a90e4e))) (q (q (w 0x141441384db0156 0x4740c0813904ea 0x26c41d783ad0142 0xc7c18e85910566) (w 0x208c19c838b053a 0x208c16988310eea 0xba44a941398eea 0x1dd60ba85a08e4f)) (q (w 0x4f40ed81391069 0x12d44d54139809e 0x76e0b18138827b 0x8ae0c0822b041d) (w 0x4e40ed844d1061 0x1f7636c86cc8273 0x152a3f0c28d0d3d 0x13442d347e389ba)))) (q (q (q (w 0x254e1fb850091bf 0xda4bbc17501e5 0x236a4e0c013002a 0xfc22248db8b62) (w 0x28c15082b2938b 0x281e17e893893af 0x1cb413d88cd0345 0x49c46e870d0e7e)) (q (w 0x8c40bf8481049e 0x1b0436180810cfa 0x16f44968923067a 0x194c2d486291202) (w 0x16bc14f86aa867b 0x29561aa8ad4925b 0x1d9a469c19911a5 0x29de3f980130022))) (q (q (w 0x5da53dc4750805 0x169c1e28a8f8292 0x26cc02b848f0b3a 0x2a4636486cd048e) (w 0x141456f87b30ab1 0x16fc35382b08f67 0xd4423e89649533 0x11f636186c106a6)) (q (w 0x18a423e849b1309 0x11f631482790d02 0xcc419982631411 0x94c0c1820c8937) (w 0x2a760a1859e92cb 0x2aae19882390669 0xcc419a82390709 0x2ad626985a6955f))))) (q (q (q (q (w 0x111a55bc3ef0859 0x124402b4ac989a6 0x2b2e364836906d6 0x15a37ac6f50d9a) (w 0x231a1bbc37706f2 0x1122566c41b083a 0x1443244ad58bd6 0x30415f4aed80a6)) (q (w 0x25fa578c30515df 0x12a42ac497f8342 0x10041fd88d495e7 0x1114575844895eb) (w 0x16b42d786f095d7 0x2be64da878295ef 0x185a57dc7d50ec9 0x141c3c14afd8442))) (q (q (w 0x2c060ba87d495ff 0xeb2581c6dd0d99 0xcba090c3b30242 0xd841974b0586b6) (w 0x2c2617186b2960f 0x34005851b15fd 0x2c2e0168029001e 0xd6637f874706b1)) (q (w 0x1cd23a3c3e308a9 0x9c4bb4b0d8a76 0x15dc3604b0f8052 0x2c3e1858b0e9623) (w 0x18c455884810d81 0x1b842f586bc9627 0x1e3c5878770962b 0x2c2c3ce85170a3a)))) (q (q (q (w 0x34005800f15f2 0xa428e8afe8f1f 0x2c006800f005a 0x2be60a280da805b) (w 0x9c00580ef01e6 0xe2438240278052 0xd34533470585a6 0xe3c06982c894cf)) (q (w 0x1d921c7c29b05a6 0x340058aff8a36 0x1e1e4da8787001e 0x1cba4dac34f0759) (w 0xa6c16986ad11ce 0x1e1c013830d010e 0x34005802d0ee2 0x1e3c3bf8391001e))) (q (q (w 0xb1c0ec89b4804f 0xe4414d82d30562 0x9ac1d3402d869e 0xac411783ac8ee3) (w 0x159c36247878696 0x1de41688a30936b 0xd9c1614a31804e 0x2c5e0888556961f)) (q (w 0x2c660df80cf0599 0x1ab404387350e5e 0x2c2c3ce8303060a 0x2c006800f1462) (w 0xb043c7877f0722 0x9c3bc80290056 0x360db82cc8017 0x1aaa007c08d11a9)))))) (q (q (q (q (q (w 0xeb2013c2a709c2 0x5fc1584029849e 0x95c014402b830a 0x23625886148053) (w 0x1a4c373424f8aa6 0x7212bc3d707a6 0xd4436144e1867a 0x19bc57e47798c66)) (q (w 0x66414f82b48eff 0x1e7636e8a6a8f1f 0x234e20083fb11a5 0x2bea3cec00b0f39) (w 0x235649786d70dba 0x452518c6d90d91 0x12242354afb825a 0x2c2e292874895fb))) (q (q (w 0x239258dc4910819 0x2c46848e58016 0x238e00588e291a3 0x23d202bc00b00ad) (w 0x2c4a548f58016 0x2436005890c9297 0x26f248ec00b1239 0x2c50649bd8016)) (q (w 0x273600589cc941b 0x1c201dc00b0075 0x2c01b40718016 0x1b6005806c806f) (w 0x28aa523c00b148d 0x2c0374a2b8016 0x295e0058a5680df 0x29aa524c00b1491)))) (q (q (q (w 0x2c01c4a6b8016 0xe9600583a48073 0x2702548c00b1521 0x2c1bb49c18016) (w 0x2b2e0058aca86ef 0x1c4a005c00b0de9 0x33c40a427784ee 0x1bd616382c9037e)) (q (w 0x1c4e14d82d3058d 0x4c00a80110e69 0x2bcc2ab4b1d8fb2 0x2ec061811695e7) (w 0x9c15286f8963f 0x9401185c49643 0x134c37285a69647 0x2c9e269859c964b))) (q (q (w 0x2ca646883790d99 0x1b34364836b1239 0x2a962748aa49657 0x102596c5bb0d55) (w 0x1862597c303060a 0x2732598c3330aa2 0x2386307824511c2 0x15a599c24700ad)) (q (w 0xaf459ac36306ca 0xaf40998b32966f 0x88c30c4b338582 0x2cee54b88589673) (w 0x181a26fc8c309bd 0xd9c1974b3d8c3e 0x2d061ba88d0967f 0x11225a1c28f0d35))))) (q (q (q (q (w 0x36a5a2c447156e 0x1f6407980f1016e 0xb4428d85290fda 0x21404180690d66) (w 0x3c404c80da80d3 0x44c2ac408381e6 0x1f662b386c0810b 0x16fa5a3c6310d81)) (q (w 0x44c1994b498c46 0x2d3623485529697 0x1ffa5a7c39111d1 0x22436a8b5180d2) (w 0x2d5606382c296a7 0x2d3a5abc33f0d85 0x9da5acc2dd0536 0x15e4362427784ea))) (q (q (w 0xaca5aec35316b7 0xcf44c34b5f8536 0x1a43ff86df0ff6 0x1a65a988030112) (w 0x1b22044c2df0d65 0x6340d947ff8c6a 0x2612401c2030402 0x18b437949878ca2)) (q (w 0xcdc0ca82bc96a7 0x188c2d5895f0b7e 0x2d8e1f7841096c3 0x2d9603485170fe5) (w 0x194c3fb89950f49 0x1ab43fb89ad0ff6 0x286a3d2cb650fda 0x147c3f947ed8536)))) (q (q (q (w 0x2d443d287e900d2 0x16bc0bf85be80d3 0x1e9614d82ca82ff 0x26623f4c4070a01) (w 0x30450c47f38c52 0x30416147f78602 0x265611186168ff7 0x6ba4d6c3670d9d)) (q (w 0x1b845444b51831e 0x2d9e1c8871296cb 0xaca5b4c3450d85 0xb4c4cd4b6b868a) (w 0x2db628b888e9337 0x248201cc0130071 0x543bd492180d2 0x2dbe03480130022))) (q (q (w 0x4c00880150e5d 0x12842244b7180d2 0x98455e44a1888a 0x6261168188957b) (w 0x25e2116c3e314f5 0x12c452249798b62 0xf961f2841e948b 0x2a8220fc5ab1679)) (q (w 0xaac09c4a7b8f22 0x2a860198acc8273 0x2c82469c02311a5 0x1dc3394acd8d4e) (w 0x4ac02b46718ce2 0x189c4bf467380d2 0x28f62fe8a3c92ff 0x46a590c2dd169d))))))))) (q (q (q (q (q (q (q (q (w 0x75c0ed411b8556 0xe6034803883b7 0xfc1004b3d84d2 0x2dce01f8202969f) (w 0x28d25bac25d0401 0x10425bbc61d0c2a 0x2de62228447091a 0x443b44b7b885a)) (q (w 0x2df60348013002a 0x10fa5bfc51d1039 0x4cc1c24b818be2 0x2e160ac84c09707) (w 0x13625c3c37f0aa5 0x7ea243c49f090e 0x2e260ca81b704de 0x10d621a84370925))) (q (q (w 0x280c44285671121 0x280e2d485bc886f 0x270603480111381 0x20f442189511075) (w 0x27408a4951908e 0x2e36314885a9717 0x215a5c7c19f1041 0x1fce42d88210fe6)) (q (w 0x20da4b5c2d312d5 0x16ac51d4b918546 0x15c470806e9477 0x11a4230810b0226) (w 0x10644bc4b9380d2 0x2e5e121832e972b 0x7fa5ccc4ad1241 0xcf44214b9b8392)))) (q (q (q (w 0x5cc506869e973b 0xa425cfc0690b2e 0xcf44234ba1846a 0x2e9602788369747) (w 0xb3a5d3c0d500d9 0x13525d4c3970546 0x146441e44d5893e 0x1a40f980409757)) (q (w 0x2ebe2f786a2975b 0x1aca5d8c1750b49 0x7040d14bb3917a 0x1b945a14bb5837e) (w 0x2ee619e884a976f 0x21125ddc5ef169d 0x42c1994bbd8cb2 0x5540a68556977f))) (q (q (w 0x1684346859e9783 0x2e2e0a58b8a8d1b 0x119600d8465044d 0x11ae25383f308d5) (w 0x211a512c3091449 0x2ee25e1ca251256 0x20ec2f886bd0dae 0x211c35688431786)) (q (w 0x29aa5dcc309144a 0x1b225e1c0690dae 0x1ea594c0691652 0x1a40098011002a) (w 0x18541328224978b 0x67c2e04bc78c32 0x5545084bc98b52 0x1a400a8adc9423))))) (q (q (q (q (w 0x1a4468861695bb 0x2f417e82be9797 0x2cd60348b34979b 0x2b5a5e7c39110d9) (w 0x6ca56bc069002a 0x16ac5a44bd18486 0x239603488e49693 0x238a468c06911a1)) (q (w 0x1a402b48e380d2 0xbe034802e80af 0x23d2020c0690081 0x1a44a548f580d2) (w 0x2436034890c9297 0x26da48ec0691239 0x1a450649b780d2 0x273603489cc941b))) (q (q (w 0x4200ac0690029 0x1a4009401180d2 0x291e0348a468027 0x292252bc06914ad) (w 0x1a45354a4980d2 0xe9603483a494d7 0xdda548c0691521 0x1a4565437780d2)) (q (w 0x2e034800a9597 0x2caa3cec0690f39 0x1a459b4b2b80d2 0x2cce0348b32966f) (w 0x2382597c069165d 0x1a45a048e180d2 0x1994333801080d3 0xb441608a609683)))) (q (q (q (w 0x2f5636c8b2a97a7 0xc4615e83110585 0xdac5ebc36900ad 0xd7c1ae805697b3) (w 0xccc0a6811697b7 0x2f7e34885a097bb 0x110210fc21f0025 0xc5c3044be18082)) (q (w 0x18fc1bb43178d56 0xaf25f1c6cd0d92 0x120c0074be5834e 0x1e1c159802b024a) (w 0xb1c1648955119a 0x3e1a782d30536 0xae2d38a8f0b39 0x2a3e17282df1015))) (q (q (w 0x3a5f3c3691415 0x15a007c3910b66 0x155c2a9810b08c2 0x2fae248805697d3) (w 0x2fb61b7836d00ad 0x1a2634986890491 0x3b25f7c0bd057d 0xa1434e4bf182ea)) (q (w 0x2fd611e829297e7 0x2fde440895f10f5 0x8040ff823d0529 0x2fe60988176852b) (w 0xa4238dc71b0e11 0x2fee35086990482 0x169a5fec25d0d3d 0xa0c0fc44d789ae)))))) (q (q (q (q (q (w 0x3006310898497ff 0xb1253ec0f914f9 0x69c5cd4c038356 0x291c50684de9737) (w 0x2bcc4dc855889bf 0xa3c2f18200980b 0x302624685a6980f 0x2ec246fc6e511bd)) (q (w 0x1541c14bb18dca 0x159c4494c0b80a6 0x27406d4c0d915a 0x99c1d34c0f8296) (w 0x2efe59a8bbe9823 0x304e30b8637141a 0x305602b8461148d 0xcca464c8c9058d))) (q (q (w 0x1ba260bc10b0266 0x155c19486cf0d6a 0x306e5d988489833 0x69412481eb0325) (w 0x30765ec86ce83d7 0x307e28b851d1025 0x307c40785231109 0x22244ae888a983f)) (q (w 0x22dc4ae88b29843 0x309628b88a09847 0xaf41618301018d 0x30a62c488ba984f) (w 0x28d42e24c2b8aa6 0x1b241b086ee985b 0xdfc6154c2f8d9e 0x30b445f88b89857)))) (q (q (q (w 0x17ec0e48193032a 0x175c0c94c318be6 0x28bc0784c338352 0x92414b83bb0782) (w 0x6542e24c35802e 0x17a43e68c35186f 0x7ac2fa4c35946a 0x308c6188c3503d7)) (q (w 0x30c421d840b00ae 0xfdc59c85530b12 0x1b3c085832d00ee 0x30c66158af30652) (w 0xa5c1dd83c10105 0x30d603b80750492 0x30d22c0c5811145 0x30d651a87cd186e))) (q (q (w 0x22e442587ef1069 0x7ac2f48c33186a 0x10ec23386cf07ee 0x1164206810b00ae) (w 0xcb41948c310036 0xf0c60c41eb95e6 0x127c0f5859d0b3e 0x7ae5798c310aa2)) (q (w 0x15642eb832d0325 0x30c6612888a9833 0x30d645989711159 0x1dc61bc1d30325) (w 0x30ee0df89229873 0x30f645b88ad106a 0x6540da89ad185a 0x2ce42ac832d1872))))) (q (q (q (q (w 0x22dc3b588b2987f 0x17942f88c3e8ed7 0x10441bf840f00aa 0x30fe0f5801b07ee) (w 0x31064548971115d 0x310e45989411159 0xf044d780830189 0x1d412482970776)) (q (w 0x2a5c41840c580ee 0xf064548297915e 0x22b441a8bc91095 0x6540d48c2d188b) (w 0x17c428280c5818a 0x119c20680570876 0x5c1fb855308b2 0x1b3c085832d0036))) (q (q (w 0x30fc3568af30652 0xc0c15e4c2d83d6 0x312651a85bc988f 0x310c45b4c4b9376) (w 0xc0c5f24c439102 0x310e6258c42989b 0x102c28280c500ad 0x2ce4621843b0be2)) (q (w 0x5c1fb8c2d0952 0xca4367810b065a 0x7ac61f86ad15e6 0xa44375869e818b) (w 0x30ac2f5840e83d7 0x22c2615c0c50036 0x28f445c4acf959e 0x17843574c2d9162)))) (q (q (q (w 0x154c22c8c3f881a 0x22e2625c0c50036 0x2bba627c8b11692 0x15461f4c5185fa) (w 0x1b3c03b801b03d6 0xefc1dd869e83d7 0x306660c86ae8777 0x30fe4588a3b1171)) (q (w 0x313c3e68aef14c5 0x7ac1dd8c19032a 0x3142c484a30962 0x1b3c62584a91672) (w 0x7ae6158af30652 0x17bc2f188bf1859 0x12a42c48b3903d6 0x1b3c06283f71896))) (q (q (w 0x20ba0f5caf30652 0x170451e8845033e 0x22b2615c9bb1833 0x30ac44088b312f6) (w 0xa4434f86bb057a 0x26ec2f685eb00ee 0x30ac6224c4b8bbe 0x312c629c9af189f)) (q (w 0x17b457983290d9e 0x154c2ef84b11672 0x31564dd85c09897 0x2ce46258c57832a) (w 0x103402a8489091a 0xfdc0f585eb0bbe 0x1562062c0c50036 0xdfc02981eb822a))))))) (q (q (q (q (q (q (w 0x1d400d80170822 0x24343674c4b818a 0x316e26d888a98b3 0x21a4421847b1029) (w 0x32223dc89d10ae 0x317607780f1025e 0x210c42289411075 0x2da4558882098bf)) (q (w 0xa7449b4c61946a 0x31266248c22926f 0x318e08a812b0a09 0x31403a801715e6) (w 0x147c45140c59896 0x217a579c8bf10fe 0x4ac08a4c4b809e 0x319e19e885a98cb))) (q (q (w 0x312c0278c6990ae 0x46c3f788209897 0x7ae00b81ea98d7 0x31b60aa814d0aa9) (w 0x1b9434f41eb83d6 0xdfc02981ea98df 0x21220f5c01b0822 0x98c30b4c7183b6)) (q (w 0x298c42e4c7384d6 0x19444c94c75809e 0x222c443882718ef 0x25744534c799112) (w 0x25744584c7b9152 0x308428d8c7d916a 0x32062f085e518ff 0x2ce462a81950325)))) (q (q (q (w 0x32160ca85c09907 0x206a643ca8f0d65 0x24846414c898a3a 0x320e0aa8013043a) (w 0x28d4459861f116d 0x32364dd8c489917 0x2ce42a98c811905 0x6c1fb837f081e)) (q (w 0x64a0f5c1eb018a 0x320e1338c81843a 0x7ac00b8c631809 0x20a631cc7300e6) (w 0x149c40d4c8f82ea 0x318c0094c9190fe 0x22c2631c0c51782 0x32566438c939692))) (q (q (w 0x6d428280c105e6 0x1712179c1950bc6 0xbcc0ca8c2316ee 0x6c1fb840d00aa) (w 0x1b3c4dc839f04d6 0x4c6418c050652 0x318c06281eb1782 0x308c5318c9285e7)) (q (w 0x17842f480571866 0x320c0ca82f30816 0x1b3c085826307ee 0x2f040098c050652) (w 0xbce63180c503d6 0xfdc5bbcbb31859 0xbcc6168c87128a 0x2f04009839f07ee))))) (q (q (q (q (w 0x301419486cf018a 0x1032179cc6303d6 0x30ce2f5869f091a 0x15c649c1a90491) (w 0x30cc62685f70816 0x325e356801b0d6a 0x26ec62785ed1891 0xbcc3568c971893)) (q (w 0x974131826b07ee 0x301419486cf0216 0x3140f58bc10026 0x2f040098c7318c6) (w 0xfbc20740c5818a 0x1541c041eb8866 0x123434f42f380a6 0xeec64282bc87df))) (q (q (w 0x26ec1fb85f90872 0x10e424684128777 0x104c00c87c68867 0x2a2c61647c7881e) (w 0x21ec298888898c7 0x325e19e88b4990b 0x1b0a64cc52f1011 0xef42d34c9b946a)) (q (w 0x35c63280f2993b 0x26c4de409d813a 0xb4404e80f10f6e 0x31542cc81950d66) (w 0x2766168c630dd6 0xeec0278c6b106d 0x30b404e8c6f0772 0x1a7c2f085ef0bd6)))) (q (q (q (w 0x974135843307ee 0x27603987c70876 0x35e15184db14d1 0x32721ddc09b18c9) (w 0x318442449bd877e 0x308c1dd87b714c6 0x1cc3e385e907ee 0x31540ca81f898c3)) (q (w 0x16344de8c610bea 0x99c03b843307ee 0x1cc3e3843b04ba 0x31862f28c8c937b) (w 0xfdc04e83a3137a 0x3142ac87c70aa6 0x1b3a04ec07306fe 0xedc2d343b98772))) (q (q (w 0xe8c1dc86c8876f 0x13c428409d813a 0xdfc63683a88747 0x26f636b86c88773) (w 0x30fa04ec09d0771 0x321c43743b98d66 0xb440218083145a 0x146c16f886298cb)) (q (w 0xee463285e3185a 0x1a7c35a86eb0b32 0x312462b8c4698cb 0x319463f86ad0bee) (w 0x31ae2f08c549893 0x6546358c6118fd 0x312420280570492 0x21ba624c43307ee)))))) (q (q (q (q (q (w 0x3122630c8bd05a6 0xca4085806f0d9e 0x9742ac85530226 0x314135839f04c6) (w 0x312604e837f18da 0x7257fcaff0f05 0x44635c76312ba 0x31fe2a98c29002a)) (q (w 0xee42f782e315b9 0x540088ad7081e 0x31fc1fb8b871852 0x31fe1bf8c6d07ee) (w 0x1ad434f8c530521 0x1542a984b1035e 0x177c2078413002a 0x10cc1fb85eb0bda))) (q (q (w 0x312463f837f18da 0x72629c0c5013a 0x1ab46464c9d8022 0x3141fb8c7f18a6) (w 0xca42ac4c499892 0xdfc04e8c490d9e 0x31261dd8504813b 0x314e04e8c05029a)) (q (w 0x154a63fc301057d 0x28ec3b14c9f8c06 0x2e544554a3b96fa 0x210a650c8b110fe) (w 0x2e3c41b4bbd977a 0x26e41f88070971f 0x28ac2038af29947 0x162400a8a3a994b)))) (q (q (q (w 0x321c64a88b89477 0x178c0ca81b1128a 0x306c63083b8992b 0x315464a85fb0356) (w 0x1ab462b4c1b832a 0x102402b82491836 0xe9c12e806f080e 0x42c1968bc107ee)) (q (w 0x301408983290d9e 0x306e04e8c53018a 0x28ee1fb8a3b1949 0x1ab435a87e11885) (w 0x128c203840900ae 0xfdc2c68a2b0962 0x1d8c3568a3c8fc3 0x1f842c4801516fa))) (q (q (w 0x154c60d839f1476 0xca408586cf1946 0x2f046298c050226 0x27606283f7013a) (w 0x21b23f0c29d1315 0x250643088691282 0x21cc4c5c527101d 0x212414e831e9477)) (q (w 0x76c4254c1b90ba 0x20ca0edc85f106a 0x1e0a629c85d18e2 0x540088c578a36) (w 0x2082638c8bb0b12 0x210a59dc8571676 0x20dc422883d01ae 0x22b454b883481af))))) (q (q (q (q (w 0x12a40424c959166 0x328c2a94ca58022 0x325c4554ca391da 0xa741594c979172) (w 0xeda653c85d1092 0x31cc04e43b78dc6 0x32ae62485569953 0x32b66548bc10751)) (q (w 0x230e13588c300dd 0x32be2f585e50ce9 0x54207807115fe 0x154c46186150962) (w 0x3141bf8c6d010a 0x1ba2461ccad013a 0x167c2ce83c30d06 0x1c46578ad70faa))) (q (q (w 0x1b3c21c861700de 0x154c10d83290c06 0x2d344768be90aae 0x2f04656809d018a) (w 0x21b401688468787 0xcb430c4c6d9062 0x2dba658c6030ab2 0x3c4527817505d6)) (q (w 0x14a41688735128a 0xdc0388ad70d66 0x7419e8b709967 0x163465985eb0bca) (w 0x10ec20380710ed2 0x329404e80c51962 0x2f0465683c31952 0x1dcc02b409d9186)))) (q (q (q (w 0x1b3c1b4836b0652 0x222204eccad013a 0x156a062c6230a36 0xf0e03a814d1372) (w 0xea23b9c5211149 0x2fb415f43a980ee 0x2ff61358bfc9187 0x20e2654c6b31171)) (q (w 0x2232656c345067e 0x64c0374cb19912 0xef41df85a4996b 0x317e62f8846877b) (w 0x20f21d4c0750751 0x19d265bc8510272 0x86c30b861908ce 0x1fb440e4cb998e6))) (q (q (w 0x5541e14cbb9096 0x17bc20643c3874e 0x98c12e8248997b 0x33062f5840c997f) (w 0xafa259c5890965 0x19644574cc385fe 0x19444534cc59152 0x26e2662ccc50ca6)) (q (w 0x331e2a98cab00ea 0x22e441a82e31951 0x33266638b869953 0x1a7a665c0110229) (w 0x25143e64ccd850e 0x334621c859c999f 0x3cc3dc8af901dd 0x2be61cb885e8f73)))))))) (q (q (q (q (q (q (q (w 0x30b4669ca510d65 0x28f4171882e99ab 0x26c16880ee99af 0x30b451f8b8b0d66) (w 0x10441bf80530ab2 0x31d266cc3f719aa 0x17bc66a8cd9128a 0xfdc579843b0bc2)) (q (w 0x31242ac4cd59992 0x31262c489b90b16 0x103a66cc5251019 0x31266648cd51892) (w 0xee416882c514c9 0x33560ba8b2494cb 0x30b41dc8cd71951 0xfdc62485e10bde))) (q (q (w 0x32a60a783ba9893 0x22ec66bcc050a0a 0x31245188cdb9992 0x2e4614d8b909893) (w 0x26c66ec56f00d9 0x337e2ab8cab0ce6 0x2b5c5278cad1559 0x33860088add178a)) (q (w 0x28fc671c017178d 0x1542a98ce58ab2 0x339e208837f00a6 0x180c2fc86630c29) (w 0x154c654855899d3 0x21c17a876499d7 0x2ec02b856f0ef6 0x2e4037477b8186)))) (q (q (q (w 0x2df2112c057044a 0x87c112821519c2 0x2dba670c6170ef6 0x2d0456e8ad705ea) (w 0x119c2058ce10cce 0x33a4673850519d6 0x2a2c42e4ce19892 0x162c3bd8a8b809e)) (q (w 0x333c545477b99be 0x2a2a676ccd11517 0x1dec3418ced0b16 0x339c205850519c2) (w 0x18523bdcc4919d2 0x337402b4a8b86fe 0x43e083810f19bb 0x1542448ce5193d))) (q (q (w 0x1dec65e85ef00a6 0x86430c477b9892 0x33b610f861699c3 0x1d94027894519a5) (w 0x8d40088bc518de 0x119c6768225042a 0x102c30b850519d6 0x33a421c877b1516)) (q (w 0x2c243b24cef9892 0x2d043328013010e 0x2d066248cef0cce 0x1412677c3450645) (w 0x12242078cf199d6 0x2d04679ccbd0bde 0x30c05d8cdc9683 0x155c282858b18ea))))) (q (q (q (q (w 0x118465e837f021e 0x43e6248b4115a6 0x2fb402b8c9300d9 0x2c92649c0c30176) (w 0x324c2824b2582da 0x1a1c3098b2518ea 0xdfc3018cbd021e 0x31245a08ad308c2)) (q (w 0xe44426410f8ef6 0x1dee05b87cc8d0f 0x4cc1bd82391795 0x2a2c205850506ee) (w 0x1ffc4a586cf0d06 0x33cc6248ce9021e 0x162c2c48012821f 0x30fc5e983b89517))) (q (q (w 0x33ac51f8017035e 0x14c02a85530ab2 0x2d061fb841106fe 0x2d045e9ccd7198d) (w 0x222c19e88869683 0x31262f486ae987f 0xcf44364c75881e 0x32f643488711927)) (q (w 0x31d2663c1ab0579 0x2f1a5a0cb4117a6 0x15430c8ad3043e 0x31d650e841106fe) (w 0x102c28285d519bd 0x43c2fd85f518ea 0x2e342e24cdd9682 0x76e0ed804f171e)))) (q (q (q (w 0x1754515856f00ad 0x76c28280bb0186 0x31d420583f719ba 0x2d0408785fb0bea) (w 0x19bc0a78cca83b7 0x327c30a855900a6 0x17a450e8603081a 0x7b407887cc971b)) (q (w 0x184c03681a50326 0x19cc04d81430296 0x10ec2828cab19be 0x43c2f98b870816) (w 0x155c2a981db171a 0x1cc33a41ed9682 0x14146558cdf0c27 0x64a5c3c55308ce))) (q (q (w 0x2fc3e64b8f834a 0x337616c82b29997 0xdfc029805519c9 0x4c2704cdf8822) (w 0x13860088b7d16e2 0x7b45198a210b19 0x43c5a081db171a 0x15c66585049443)) (q (w 0x14125bec40b0ade 0x19d45be8a2b0ef6 0x337c510807500e6 0x76c5c685f303da) (w 0xdfa0edcb41021e 0x14120f6c5531956 0x33b430b8215044a 0x4c65942258cde)))))) (q (q (q (q (q (w 0x10ec20582250022 0x43c63a8b8d0bf6 0x2d040ed81ed0b12 0x1854132861883db) (w 0x288661f888e8ef7 0x2a720f6c1ed0d5d 0x162c64f85570872 0x22720edc1db03da)) (q (w 0xc4c3db41ed8ae2 0x1b742cc837b01d6 0x2e2c00b86c90d9e 0x15421d85e9022a) (w 0x1abc208840f00a6 0x26e42ac8ceb19ae 0x76c6648cdb0b12 0x31d42c68caa8f6f))) (q (q (w 0x218a5a0c7b7143a 0x26401b4b7d8712 0x1b2462c86ee806f 0x2d042f98ce70816) (w 0x2663db81db021e 0x1542ac8ce30229 0x1edc208837f00a6 0x2b5c5568adc822b)) (q (w 0x8940088bc5149e 0xddc2c48337171a 0x32ac2828ceb08c2 0x45436787b70132) (w 0x1acc653422583b6 0x2f2c59e81f905a2 0x90c11c82250bea 0x15c1bb843b047e)))) (q (q (q (w 0x33ac09984610c06 0xcdc2c485050142 0x26408a86cf1956 0x2660ed810f0f6e) (w 0x155a08ac0d11541 0x1b24377858b153a 0x180c367890d0872 0x1d456989b908c2)) (q (w 0x2660ed810f0132 0x3aa087c71b0345 0x236c44e41a382de 0x10644b141db913e) (w 0x4b60968a14844b 0x213238dc9070eed 0x95410747b7869e 0x278212ac323063e))) (q (q (w 0x19d246dccb10a36 0x241e30b8b3d196a 0x278623385890aa5 0xe0a50aca330aa5) (w 0x1cac4364383847e 0x236233808c8e57 0x922483c21f120d 0x119c1274a9d84fe)) (q (w 0x2ab605f8504849f 0x2d0612b81f507b1 0x215c5c5c38b10d1 0x21542b88850971b) (w 0x4e44224c3f90be 0xbac0b04c7590b2 0xbec15e4ca78d66 0x14a466c4cb197da))))) (q (q (q (q (w 0x32d634a83da9967 0x32b665687b7106d 0xb0c15e8305018d 0x221c0f688ac9993) (w 0x21a43d8884283db 0x1fcc41b4ccb905a 0x2294291881c8fe7 0x336e67582c299af)) (q (w 0x26763bd824f1339 0x210c40f87a11071 0x194c6004cdf8272 0x215c42d884d10b2) (w 0x1d41dd4c019042 0x33ac60289b919c7 0x300666f8c0099cb 0xb02673c991103d))) (q (q (w 0xe5c1634ce98d72 0x207c40381bf05c2 0xb1a679c1391086 0x212c57c81bf05aa) (w 0x2be65c888ad106a 0x6bc0c7861918a9 0x1541798cdb032a 0x322c3618c9485e7)) (q (w 0xafa62ac337133a 0xbcc17f8c5519d6 0x17ac20883f706fe 0x26420785e50be2) (w 0x26746008c9485e7 0x17942f885eb06fe 0x30061798099081e 0x2e4457c8cf30fe5)))) (q (q (q (w 0x1b8c2d3817518ab 0x17ac2198c0119b7 0x26420785e50be2 0x17941798c4b05e6) (w 0x26420785eb0be2 0x300635a802a85e7 0x141406189450872 0xaf2679c09905e6)) (q (w 0x2fb437183d5047a 0x30c02b8cf305fe 0x102c04c8505013a 0x337c3f94cf385e6) (w 0x2642f88cf315f2 0x10e42f88cf319b6 0x180c67547f38132 0xbcc28287f315f3))) (q (q (w 0x1fcc2f58af88fe7 0x1ab404c82f30a0a 0x28cc2b747f38132 0x2ec3f98b871456) (w 0x102c28280c300ae 0xbcc2828ce505e6 0x33a412182be95f3 0x2be46254b878d72)) (q (w 0x1fce04c85f10fe6 0x1bc038806d09c1 0x336e3018cf095f3 0x336a3f9c2f30fe6) (w 0x26417987f30bd6 0x1b22179c0990d5a 0x26417987f38d6a 0x18543bd86748133))))))) (q (q (q (q (q (q (w 0xd6c5038b5485e7 0x3206640801296ab 0x336e64081c709c1 0x337e088858b0aa9) (w 0x69c33884b319b5 0x2142fa8af91672 0x337c4d681eb0866 0x2bfa2fac09906fe)) (q (w 0x2a5c4444aff9672 0x146c66dc887104e 0x103c2f78aff185a 0xdfc4d680850bea) (w 0x17d645d83f70132 0x3204525825b0d3d 0x21457f4ce98026 0x9b257fc09906fe))) (q (q (w 0x73410e8cf38baa 0x16246358cf58026 0xfdc14c86e919a2 0x2d5267bc5e90bc2) (w 0xd6c1978085031e 0x33e4037822699f3 0x2bfc67b835b065e 0x2741bf808519be)) (q (w 0x1540298099135a 0x22ec20785f50822 0x9b40db85cc8beb 0xd6c14c8cc518f6) (w 0x12cc270821d065e 0x2be459c89bb0ce2 0xa6604289ad19be 0x17363c185170ecd)))) (q (q (q (w 0xa642e68b391919 0x17d42f585f10bca 0x103c21981eb00aa 0x2144d683f70822) (w 0x7ae04c809d06fe 0x15c197821715f1 0x17cc2058299966a 0x1aca2fac0bb0186)) (q (w 0x1d9439a808705f2 0x2cd402b832f042e 0x30c4a2840b0bde 0x2bfe28285f50176) (w 0xa1419782b903f1 0x69c009821d038e 0x2c2e58587648573 0x327c56985890572))) (q (q (w 0x2bfc30185f9005e 0x141405d89450bea 0x1d9429487348573 0x2cd402b832f042e) (w 0x2ec06189450816 0x72464045f58a0a 0x2b4c2c48b0b034e 0x17d430185fb193e)) (q (w 0x26b415c85050176 0x17d604e809903d6 0x4c34982870055 0x1d9239ac58919ea) (w 0x2b4c24687351966 0x1784301840d193e 0x26b404e82b90bea 0x2ec06189450132))))) (q (q (q (q (w 0x1d9a15cc1eb0a0a 0xcbc10b8765161a 0x14f22facb3500ae 0x2ec15c85f50816) (w 0x2744a285050186 0x21aa15cc09903d6 0xd6c62845f58c46 0x102c2f582988e6b)) (q (w 0xcbc1ad8c008533 0xaa3b3c013043a 0x17b436f81af135e 0x12342c4876715f2) (w 0x103464f8ad300aa 0x2644d682990c06 0x2ec061809d128a 0x1ab40f582b90a0a))) (q (q (w 0x30c14c47678572 0x27ac14842998176 0x17b435a86b91866 0x2b4c2c680770962) (w 0x30c526840d00aa 0x327c3018b391886 0x251404e85050532 0x2640f589ad0ece)) (q (w 0x327c51582b907ee 0xae44d6809d0532 0x141405d87670132 0x7ae15c86ad03d6) (w 0x21a214cc2230669 0x1b942ce42b98722 0x7a60f4826c8ecf 0x4a4f5c2170325)))) (q (q (q (w 0x30a40e6cc81039a 0x2b4c2a981b518d6 0xdfc02a85e9010a 0x7ac1fb8411081e) (w 0xfdc635440f8132 0x90c2eb89ea949b 0x102c02b8217065e 0x2bfe602810b0bf6)) (q (w 0x73410e81f119e5 0x7c60e485890026 0x2bca585c6510cf9 0x2bfc2f48c9f03e2) (w 0x30140888113149a 0x7c604c809d081e 0x1d943a187ef010d 0x1d9616a895a881f))) (q (q (w 0x734526c58915e5 0x103c2068055036a 0x2b4c0f585e3010a 0x7c42f08c9f0c06) (w 0x21420741f18132 0x103e476840e95ff 0x15c28281330661 0x12241bf85510436)) (q (w 0x103c2ea8aff0c2e 0x7c404c81eb013a 0x180c2ea8614881f 0x103e0f8840f0bd2) (w 0xcd21b4c3690d9d 0x103c11180130222 0x2740f88a1d0efe 0x42c02b41f18132)))))) (q (q (q (q (q (w 0x103e2a985570912 0x32ca0f8c1f10d5d 0x1acc16883db02ea 0x71c1364a1d8dca) (w 0x1564195861895ff 0x30062a88330961b 0xfdc0f58bc90e85 0x17b404385df0e5e)) (q (w 0x2642f58603010a 0x27404c89ed03e2 0x2143568af88e87 0x2644f681f11802) (w 0x180a3a1c743013a 0x282c5f44c01995e 0x26404e86cf0e86 0x14140998aae8e87))) (q (q (w 0x12242a8837f17b6 0x2c3404e809903d6 0x7c43f987430132 0x1bc60086168aa3) (w 0x7344834b0d88ce 0x33042338099161a 0x44419582430912 0x23b42a9855717d2)) (q (w 0x7c404c87430aa2 0x1cbc54b80868aa3 0x177c2f680850ec6 0x17b42ef8c4e8e87) (w 0x188451c490787ee 0xfdc3b18769003a 0x1daa51cc06b010a 0x310c4dd85f11832)))) (q (q (q (w 0x1b3c1fb89070d5a 0x241e2a881f103d6 0x1d0e03587431471 0x6d461c86e119d1) (w 0x330402a848d070a 0x42c56985ed0bbe 0x1d0c03585590656 0x2640f581f1120e)) (q (w 0x147440b41eb8aa2 0x26ec64d876a8e87 0xcdc35683f703d6 0x1fcc0f889070aa2) (w 0x17c461b41eb83e2 0x1ab41218077193e 0x328c20789b90656 0x241c0f585530aae))) (q (q (w 0x2660f880990aa2 0x2b4c127877b0029 0x9941f7805683d7 0x28745bb41f18426) (w 0xfdc2fc8285185a 0x2641f881eb013a 0xfbe5ed8c62849f 0x6c410982810492)) (q (w 0x93c20285ef00ae 0x6c1fb8589002a 0x156456981eb0216 0x1a7a127c09907e2) (w 0xcba207c4a30962 0x154600a84a38426 0xcba127c24f15e5 0x9223b5c40f046a))))) (q (q (q (q (w 0x1dac00a82130502 0x15c1f7801b0362 0xfdc12784050bde 0x2b4c0f5810b013a) (w 0x93e04c83f10ab2 0x32142988a3d111d 0x2cd4616840917ee 0xa140f8832f066e)) (q (w 0xfdc2fc8a4d002a 0x103c00a43ef813a 0x2cd41978213046a 0x93c1f7840500ae) (w 0x2b4c0f5810b013a 0x93e04c83f10ab2 0x9221f7c76b0029 0x241e1f7828103e2))) (q (q (w 0x287600d8227065d 0x19ac34f8259065d 0x241c02b848d143a 0x9b2483c01b0362) (w 0x15c11f85d78bae 0x293400a866b0656 0x17842f1809d120e 0x2b4c2ac810b03d6)) (q (w 0x2876127809907e2 0x1542468ccd0709 0x293400a866b143a 0x7ac085809d120e) (w 0x2641f8855915a6 0x241e12785e30bc2 0xfbe00d83ef044d 0xcbc1f7825903e1)))) (q (q (q (w 0xb7c171882283e3 0xee250ec6b307df 0x2874419886f05b6 0x178c48381f106b6) (w 0x2b4c04e83f7049e 0xfc40f585590216 0x30a400a41f18132 0x101c02b86890426)) (q (w 0x6c2fc81b1080a 0x84c0f482488363 0x212c51e884483d3 0x1a26372858c849f) (w 0x1a246508ca7049d 0x7a402b8409049f 0x6c42f78a4d002a 0x1a4c341809d07ee))) (q (q (w 0x7a665885f88363 0x1bac0f4840718e1 0x84c11b80150b12 0x221a0f4c01b00ae) (w 0x321428d8873172a 0xcbc0f484050812 0x2740d883f7185a 0x1024526824e8363)) (q (w 0xfdc5bb8bdb080a 0x6dc51e8c3483d3 0x293400a8c8504da 0x7a459a84050812) (w 0xfdc0d8832b185a 0x1a4c341810b013a 0x7a60cf8b488363 0x212445c88b11066)))))))))) (q (q (q (w 0x293400a424f94c6 0x21ba2fcc0570426 0x2d5463246898722 0x17e402a8409035e) (w 0x2741fb824f065e 0x1a44085801b0032 0x178c2f086930d06 0x175c00a424f8362)) (q (w 0x2b4c5ed86eb0b12 0x175e1f885590656 0x1541c286e515e5 0x1a4c341810b0bae) (w 0x175e1f885590bc2 0x2cd41ad840918c9 0x6c42f0824f0bae 0x7c434886830d26))) (q (q (w 0x2b4c2ac809d07ee 0x6c604c83f103d6 0x7c61ae82131539 0x22c2127ca4d0aa1) (w 0x2741274551946e 0x42c2048057080e 0x175e19b86c2849f 0xfdc6118c8b049e)) (w 0x49f 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,17613853160288775911932482322849480708),(5,1153060607526346949),(6,91813382127638),(7,309516143313948235134431969284),(8,113261375897747),(9,113261375938718),(10,113262785314974),(14,1080970574069645424),(15,145140366901257),(19,6577365011),(20,292766964886396967),(21,9445746390017544257688),(22,68723839246377),(23,13423018121),(26,106663500726409),(27,106663500767381),(28,113261375971486),(29,109414427410578),(30,12396644407632502292552),(32,11275534473),(33,13423149193),(34,131954281685163),(38,15089778950057228369924),(39,123157383282747),(43,13691617436),(51,14942214005766452543494),(52,1139541013624791229),(53,128657827389637),(54,106663500832914),(55,106664373272722),(56,113812473921682),(60,12080996517),(61,873800593164091450),(64,7584202769),(65,828750302970847368),(66,120410080764051),(67,873790697559441448),(68,991297),(70,1062978719642771663),(73,1270064574820999191),(76,1062977619862528194),(78,1062977619862528191),(84,4611938249146934468633),(87,10182836931263069331474),(88,10182981046451145187346),(98,1053958869426839661),(99,954848893111279762),(100,954862087519248530),(107,8634112170971081637940),(108,10201784466),(109,10604437650),(111,292768064666509337),(135,1541591888941272553707278082113540),(138,255037108223340089959898021892),(141,123156577083445),(144,292768064398032925),(150,9445602264933326889115),(156,131952670105653),(158,114907354636398),(176,116561118437440),(177,68723436593193),(178,10625756950164884652056),(187,864779649745649816),(188,1008894837821505688),(189,1008911880453079196),(191,7248076835),(196,1342132618984276011),(203,131954818023521),(205,62129588314185),(209,7121150361716091158664),(214,98967523492005),(215,94569275629730),(216,5111781311226195039896579396378811),(217,98967590576290),(218,98967590600869),(226,10847144907794660253730),(230,8523323606392395554974),(231,95668787273890),(232,126455112851618),(233,126455515512999),(234,126455515504802),(237,8634112177563251769382),(240,116560312934452),(244,68726657818665),(245,1062978719374196931),(246,9298194964223439454301),(248,8707732500335073534116),(259,17780331217934466373546237974989029380),(271,1058459173606678686),(274,56631426097193),(277,1342130966160039973),(278,1459212463790161989),(295,188591443206771736376237762198982611811042194158239899),(296,30789681422383),(298,737844302162181460226912567322),(299,5111781308807900498647422900568224),(312,116561118240832),(315,18776927656597554358921924727409786884),(317,11215908654132681343016),(318,11216124826914795126824),(328,864788446912544936),(329,1080961229026328744),(330,594281343638898662748470952072),(331,1080992564704575591),(332,1058450378587398298),(348,126456722931775),(377,8855500134100697202890),(378,8120705065),(392,74961259993876903796998308),(395,33249445018061265269399611),(413,9445813953358609318048),(414,8389533799),(416,4169256928723025199145),(417,418867204697006109),(419,562984042241605677),(428,1541621604640814286542195166150660),(436,139104060137645),(443,139101912670389),(446,1135012671898730676),(447,14228742341),(449,9298010295745849467036),(455,4362510367),(465,8265096210409544024148),(466,140754468716763),(468,13893099706),(475,9187491972985677930685),(476,1135043461243240504),(477,102265185853589),(478,8302034746648737341625),(480,1080992568865783920),(481,8634062623129246097582),(496,954869236425367636),(498,30830375736082308503060484),(503,105564391546937),(513,11953868503918762827842),(518,112163609419970),(519,9445818463006825767088),(520,116561924366530),(521,116561924391109),(527,62129789821002),(531,13624737991),(532,126457260597442),(533,126457663258823),(534,126457663250626),(537,128107333427397),(538,8707786551778684231817),(539,1008926177526521949),(550,68727060521013),(562,7637866384454172639403),(565,119860459299015),(569,46734814511125),(573,569520125001560838488787304510),(574,309519165517848339061250588676),(578,68725651234845),(579,131956429430987),(589,8744810636617775857818),(592,1044948926493917320),(593,855787295844196525),(601,71939388288306286689861830),(608,9187383865151929393302),(609,12396716465226540220488),(618,123159329726664),(619,77380107905914827313840288),(620,1080987069898670284),(623,8892402629445357707420),(624,76171182108818195604684958),(635,116559507824680),(670,136354475868312),(680,1117021358502281284),(695,1071986469458256035),(701,1947341606001797778061369811271684),(704,136354475212895),(731,58829375561778),(742,1008922877783982226),(747,12684599404),(755,68725986730013),(762,1053947874310463552),(769,13624737989),(777,1080995317645164703),(801,138554573168874),(802,140754468479163),(824,131957436268774),(825,112161730027669),(835,105565599031354),(836,136352327729215),(838,1085497817425494176),(888,14351864145614343290884),(889,14315015698961427202052),(890,8486186855138373025833),(891,1769969080590188548),(892,14647012050793696116740),(893,14794586003383372529668),(894,14942159955973048942596),(895,14794631044877875544068),(896,15089787958356128956422),(898,35738087759904),(899,1541621601013594069809542570573828),(900,14610163604140780027908),(901,3186983),(902,14942204997467551956996),(903,3186987),(904,14351918195407746891782),(905,35738289086502),(906,3252501),(907,72844901930781155104465056),(909,98959805005829),(911,3186971),(912,3219739),(915,3136239259495308869657),(917,1080990367291924544),(919,1035934577795940454),(922,959372836052836505),(924,136355146301539),(929,128653061865557),(931,12175256455500821782597),(932,900826588974825544),(934,3252549),(935,15034122440),(937,1153060606586699971),(938,3187019),(944,1070562369525483363074759698381384218103119876),(945,1053948976305422442),(946,238718270793105433),(947,1085491220154286273),(948,1135013769598091388),(949,5192893616968614719292582563111085),(952,131404525985950),(953,138553498501241),(954,1153045214564720793),(956,8389140525),(957,129758144315567),(958,14295851208),(959,1062978720179380399),(961,954869784503271508),(963,2398355983549021437997),(965,68725986779165),(967,30789882634260),(969,138551887888469),(970,68726389317673),(972,8744621485983115149468),(974,139103993340097),(976,56629211389993),(978,30789882658838),(980,130857655943341),(982,1058466322244468931),(984,35738087759913),(985,8670956120073295003800),(987,7084387462558729584693),(988,64382089111542030467760264),(990,562982392772861993),(991,116559507513384),(993,9298240007917838893258),(995,7822320315492702863515),(996,136354475704372),(998,16644833432),(1000,76171182144862936817508547),(1002,1008912980031717497),(1004,68726725238869),(1006,139104395993276),(1008,292768064599400474),(1009,423388948615307290),(1012,14295834819),(1014,4161183769),(1015,8120606761),(1017,139104932954345),(1019,7859218298442515480729),(1021,959370086870974617),(1023,140754468872427),(1025,70124486750212318741995656),(1117,16644833492),(1118,105565196853305),(1119,15034024057),(1120,117111143178393),(1121,918840439205175444),(1122,14462598659850004201478),(1123,1582191371073917402547305542893572),(1124,17115392637106702296064339556322902020),(1125,986402131136774339),(1126,68726725025845),(1127,68727060570165),(1128,139104127639708),(1129,210470662604424519479910858758),(1130,9334926305739763105938),(1131,1062978719374139562),(1132,115708633757849303062952971453800430747652),(1133,16644735128),(1134,14499483139698522718212),(1135,1085491219013312672),(1136,586854610503392973041473765539),(1137,1071985916615409820),(1138,1139541013624758459),(1139,463904850238128169),(1140,34088618967065),(1141,869298094726176922),(1142,122060489056403),(1143,986391685037809818),(1144,140754468577483),(1145,130306826412186),(1146,130305752391836),(1147,68726859587658),(1148,62129789820970),(1149,1071985917487964323),(1150,2711877),(1151,1342104578082299938),(1152,7248601124),(1153,3557105684),(1154,562982392772861988),(1156,13221372011),(1157,68725987041340),(1158,139101912703165),(1159,9445818456959444656288),(1160,14295867587),(1161,68725651284027),(1162,77380144655278989221634208),(1163,68727060881444),(1164,122608432963758),(1165,14295867593),(1166,139104396091548),(1167,7821833863503108276229),(1168,113262516822174),(1169,7584145446),(1170,6912786470),(1171,7382818886),(1172,7584145478),(1173,7584145481),(1174,5503361059),(1175,140754468479157),(1176,986392784549527699),(1177,8389533788),(1178,983045),(1179,562984042241630234),(1180,869297544769216676),(1181,508953492304863273),(1182,68727060570171),(1183,60480052543561),(1184,8855473093258928545856),(1185,136905372803077),(1186,14295670937),(1187,9445818463007429755055),(1188,8301904120816382165128),(1189,16980517057),(1190,1153045214564720797),(1191,1117025214779031651),(1192,72544035634024741122056244),(1193,1744965),(1194,68725651284021),(1195,8389484636),(1196,34088618991638),(1197,30789681332249),(1198,7584178244),(1199,8389484604),(1200,7181344845),(1201,56631426072617),(1202,1342104577746755623),(1203,7858623754564440309796),(1204,68726725288021),(1205,292766414929281046),(1206,292766415130607641),(1207,14351940706808008589316),(1208,7181492262),(1209,508966138030923824),(1210,508967238280945737),(1211,8301904129062719357064),(1212,7181492294),(1213,58830785101897),(1214,70730351788226115544826010),(1215,7181082669),(1216,16980475965),(1217,62129588052009),(1218,508967238280683561),(1219,508966138701946921),(1220,252230719546662932),(1221,116558433779785),(1222,270246767524986921),(1223,35737886408742),(1224,60480052543529),(1225,7382818857),(1226,1071986469458370723),(1227,15905603652),(1228,59380540547113),(1229,35738154868772),(1230,8855500134100697309386),(1231,68725651234869),(1232,3959881750),(1233,7382818889),(1234,6912884786),(1235,6912958514),(1236,116558433779735),(1237,68727060938832),(1238,139104060137653),(1239,1121502422638174372),(1240,270248416993779748),(1241,14295736477),(1242,68725584339004),(1243,1139543212782231701),(1244,128656686538949),(1245,15705358435),(1246,139104932954305),(1247,923343489412317364),(1248,113261375897751),(1249,60480052314163),(1250,8560194582591139291289),(1251,131957302050973),(1252,4027015194),(1253,97926976263849039387459588),(1254,1071985916682657962),(1255,7382818854),(1256,1085498367852257482),(1257,72846562326919315621159088),(1258,119860995194963),(1259,270246767524782099),(1260,104466155388989),(1261,68727060938800),(1262,68726725288027),(1263,7416419872882147139734),(1264,129207717552335),(1265,116561655308372),(1266,8301940162808614428822),(1267,1058450378654703791),(1268,8855509141296394911912),(1269,842268249215500451),(1270,1058450378654703779),(1271,8560118009301033877541),(1272,1013431975708008608),(1273,855787295844130979),(1274,1044949476249239623),(1275,1044945623596015687),(1276,116560313409685),(1277,1049461872708362409),(1278,9445818464106941358256),(1279,1153058407294894249),(1280,1117009268773757081),(1281,7248601156),(1282,68727060914236),(1283,869297544567750809),(1284,1067481766225600674),(1285,1058450378654703789),(1286,132507057873052),(1287,9445818456959444689056),(1288,122608164495519),(1289,71938096872088344611627174),(1290,8855513642150397698250),(1291,1067482319001313434),(1292,7416419872882147139732),(1293,34088417640473),(1295,77378373745326615895974041),(1296,1135039062929473620),(1297,1153045213625196697),(1298,136905372475561),(1299,129207516225743),(1300,1153058407294771353),(1301,1008928925097934994),(1302,92369177813049),(1303,14966513810),(1304,139104396083425),(1305,1080995317645312223),(1306,131957099831405),(1307,7248633924),(1309,116561655562324),(1310,126452226678852),(1311,1004404981955256466),(1312,4169450608248899780682),(1313,122609439637699),(1314,1058468521871622306),(1315,1085498367852232860),(1316,8892402629444485013660),(1317,131403384914083),(1319,927840490963058740),(1320,92369178271801),(1321,959372835851509917),(1322,8389042221),(1323,1071985916682657955),(1324,1044957722989633672),(1325,9150593986731625611357),(1326,34088820342822),(1327,15034171487),(1328,98967321780281),(1330,41875712484220529372366998792402051140),(1331,3136239257296285614109),(1332,58830784970802),(1333,140754468823233),(1334,563003285439995957),(1335,123159530864692),(1336,123159530913850),(1337,138553499222140),(1338,53881573171253),(1339,8265069193209423577184),(1340,1703910586891928834940339568640004),(1341,569483248557709473859642834972),(1342,15121510078609214046209153087049875460),(1343,6577340475),(1344,6912884795),(1345,1135033558256730162),(1346,1703885825068828578298268649308164),(1347,9445872512797410001002),(1348,1153058409375342745),(1349,1013432526403125411),(1350,6577414194),(1351,105563317805113),(1352,9445872500154368991384),(1353,123159531028576),(1354,12212086874558538317828),(1355,7181492265),(1356,486421748863377444),(1357,2398342472750139326484),(1359,7858754358953634054185),(1360,255037108223340089959562477572),(1361,1744917),(1362,14647124667723489001476),(1363,14351949740946371952644),(1364,959299709737279538),(1365,104466155413658),(1366,14295474329),(1367,76169411041232688092774554),(1368,59378191736873),(1369,62129789739085),(1370,1153054010859135136),(1371,126457663250629),(1372,6577365042),(1373,59379332751396),(1374,102266125508775),(1375,1008905280698359860),(1376,1053965465556934752),(1377,1080992565509873716),(1378,1080990366486618164),(1379,128654940856372),(1380,8892375602350102462600),(1381,1153060606049755323),(1382,14647097636781016793092),(1383,1117021365884354671),(1384,959299709535928356),(1385,14698496159),(1386,9187564030580252770440),(1387,9150512897751291936888),(1388,756688304107593768),(1389,8389091373),(1390,7600842277073078861864),(1391,98966449619093),(1392,138551887888481),(1393,423388398255448090),(1394,3579091738697908314141),(1395,32439351525401),(1396,436884901942698009),(1397,72544109475046431921832072),(1398,138554371817629),(1399,959370087072440473),(1400,1121513417821560985),(1401,16644833480),(1402,1724175665335251888982071854546948),(1403,1751954682080706564),(1404,9298240003517040574610),(1405,851282594758877330),(1406,981897982089142466),(1407,71938096822548198619160739),(1408,58640023424193627449081977),(1409,139103321989308),(1410,869299194237984938),(1411,1139516821349032106),(1412,991273),(1413,62129655603248),(1415,1139513522209980564),(1416,68726725189709),(1417,68724644552745),(1418,1121528811856863416),(1419,122060489056415),(1420,463904850238054425),(1421,130305551278274),(1422,927837191354384408),(1423,8043739782374401204373),(1424,4362485785),(1425,884741),(1426,1085491218744877215),(1427,1153054010859307209),(1428,140754468823221),(1429,140754468872379),(1430,59928887050277),(1431,136901614280841),(1432,71335294331400890841784490),(1433,1067465274222354596),(1434,112162871140533),(1435,918837140670292132),(1436,1062978718233223331),(1437,1053968769125515322),(1438,131405465313438),(1439,1139515171880214698),(1440,42540407646426115833420473351871471776),(1441,77380144857966264442167465),(1442,8560325192478562525320),(1443,8389361741),(1444,8389484580),(1445,986391685037899923),(1446,129207516225731),(1447,70125113957525223174881433),(1448,94569476980901),(1449,117269973957713831009583108),(1451,68726725025851),(1452,4362510361),(1453,68725181480989),(1454,68725181521949),(1455,32989107363860),(1456,101167217483883),(1457,116561924382917),(1458,1121528813937238169),(1459,4362510374),(1460,68726724976693),(1461,4611951761595285520404),(1462,138552693194849),(1463,927847088032825408),(1464,1035941175671111782),(1465,70125113957525223174865049),(1466,70124745022643199228035208),(1468,8560244123836442230920),(1469,70126183994798782717378696),(1470,954868679756472379),(1471,138548666662997),(1472,9187415407944057520297),(1473,9298023808193998979221),(1474,9187383865151459606561),(1475,1121524412468011156),(1476,8560118005444689322021),(1477,1035933474257100859),(1478,1035933479894564927),(1479,779216205366214819),(1480,12483723315),(1481,586854611093760847591421329563),(1482,7181492297),(1483,855786745148817573),(1484,1004412131129745566),(1485,70126220762172394527023240),(1486,1035926878731247668),(1487,5192893617573520432040601749684385),(1488,864788446912536744),(1489,1080962875004870708),(1490,1008908583193346100),(1491,873787398823288983),(1492,3959734294),(1493,116560312737844),(1494,101716705083529),(1495,77380144848943669944123561),(1496,8892344075503913148569),(1497,12886376569),(1498,10773362438398252736549),(1499,72846562344937564031951017),(1500,1121502422168313908),(1501,72845197051658138817970329),(1502,1053968768722395188),(1503,8080592741425252483229),(1504,14698406047),(1505,139104932946113),(1506,927843789497942074),(1507,8707921659766498492578),(1508,56629412667433),(1509,1139541563380416668),(1510,869298094323507353),(1511,131954281152575),(1512,103915929772194),(1513,1053962723623739578),(1514,139104395993275),(1515,1139522868595875996),(1516,139101912670395),(1517,112163139592379),(1518,65893504672012992762839186),(1519,8892380105951139209376),(1520,7674750867053080805528),(1521,140754468872373),(1522,846777897163497635),(1523,1139539911093215405),(1524,1058467972921122988),(1525,130305349746844),(1526,112163139592373),(1527,846777897163399321),(1528,8301904129062719373460),(1529,72846562344937562890952873),(1530,1080961229026295973),(1532,864795043109781656),(1533,633898146676441610717519790248),(1534,9445818463005819003055),(1535,58337459986447837458366600),(1537,6936804533563641110676),(1538,128657558904986),(1539,72846303896839356083912840),(1540,1153045213423902880),(1541,1135019818724311220),(1542,9298194960917522522197),(1543,1269911),(1544,105565935427742),(1545,72846562340426815028764842),(1546,8892402629446632571036),(1547,986391134141128853),(1549,74960263815616336570581018),(1550,139104060276923),(1551,15034122392),(1552,1080992567657136196),(1554,131956428636245),(1555,64080005230591513344573586),(1556,1117015317832958159),(1557,8634112153377687183428),(1558,9298276034515498369092),(1559,9335169525961855860923),(1560,131956429455472),(1563,8486285993711320203427),(1565,7584145449),(1566,1135039062929113212),(1567,9298167936026860560442),(1568,1080992568865325094),(1570,9298194940031231033412),(1571,1121499673456353444),(1572,136355079856297),(1573,76171182108828090672513192),(1574,1121499673456353443),(1575,9298212981918336876612),(1576,959372836119945369),(1577,9150666026737168875640),(1578,76171182108807199548833944),(1579,954869784503271545),(1580,139104060276929),(1581,131955623329875),(1582,64079857652126527008161928),(1583,8855491124150649913396),(1584,1116998272784212021),(1587,1080966173539754042),(1588,1080990366889386042),(1590,8855301945476361724016),(1591,72846562344933714600403120),(1593,129758144225455),(1594,8855491099960051826794),(1595,62129588461609),(1596,8855491124151455121492),(1597,1080992568865243204),(1598,1117024664687673412),(1599,846776247090618516),(1600,7600900822769125843102),(1601,860290344910356643),(1603,12886147193),(1604,136349643374677),(1605,138554573144173),(1606,1135039063198056516),(1607,8301904129063054942344),(1608,136352864862328),(1609,1080969472074637376),(1610,1135035764394229884),(1611,1135043461647220856),(1612,837753100084879418),(1613,131957099831356),(1614,72543150109230114912059504),(1615,122060489162949),(1618,8228234248008869593235),(1620,122608030015637),(1621,999919528095203486),(1622,864793395117137981),(1625,13423018105),(1626,633898146491870578942523408544),(1627,8855392020768249675860),(1628,594282554151345458040014332077),(1629,1135006072345428030),(1630,1135039062929309760),(1631,8707723493685574607012),(1633,1121502422705283220),(1634,131957100691567),(1635,846777897163530409),(1636,75263454537274165730443410),(1637,8486367064002170503227),(1639,136354475974837),(1640,9445782428162425692357),(1641,11275534457),(1642,1085491218744877209),(1643,138553498730620),(1644,109961364316184),(1645,1053968770870345812),(1646,544968543817842708),(1647,1013430326239125663),(1648,1062978718233108643),(1649,113811936993429),(1650,1053962722549907605),(1651,6641584531752889368628),(1653,120410080755861),(1654,8781713157804248031390),(1655,4611951759945816686618),(1656,120410819084474)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2473764,get4 s2473764 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2473764 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3084645851b0aa1 0x2b4c0d883f7049e 0x2641f881eb0ab2 0x93e1a7898c8363) (w 0x42c0d8836900ad 0x154604c83f10ab2 0x10246148bd50b19 0xfc40d88ad30aa2)) (q (w 0x10245eb45f98132 0x67c41346838d9e 0x3cc66c4691907a 0x9b40fa81f70a6a) (w 0x72c36485990baa 0x5463e85f30bf6 0x640648ad30b12 0xfdc3418c21135a))) (q (q (w 0x10142fc86cf0656 0x7ac2a885590216 0x6c404e809907e2 0x42c0d886831176) (w 0x3ce04c83f10ab2 0x68e60781a319a5 0x520d8c2d10771 0x1b942c483d9050e)) (q (w 0x7d40d8825683eb 0x14c5e9841283eb 0x7ac2ac8019147e 0x95e04c80f307e2) (w 0x17bc0d78a651859 0xfdc0fa82570bc2 0x2b4c57d8ceb0036 0x6451f812900a2)))) (q (q (q (w 0x3cc1f881eb0ab2 0xf4a0fac09d0132 0x162400a82830362 0x6c43738b408363) (w 0x10ec0d18c7c8363 0x2bec1fb81b10bf6 0x68e00c8a3f0252 0x1ba4579858909ad)) (q (w 0x101c2d388ba8363 0x68c37481b10872 0x33ac569809d03ea 0x28fc094805303d6) (w 0xfc42ac80f30032 0x256c40741a38132 0x2b4c57d86ce8363 0x6407981a30ab2))) (q (q (w 0x167a079c09907e2 0x3cc2a941a397be 0x284a079c09907e2 0x15c0e886950d0a) (w 0x17b400d84090b4e 0x169a0fac6df0bbe 0x5436f81f50866 0x1564085858b0b12)) (q (w 0x2f6c19741f587e2 0x5dc4a28c4e84af 0x102402b821304ae 0x28f4440425787ee) (w 0x95c66d851910f6 0x17b42f583f703ea 0x42c04e877b0bbe 0x5407983f10ab2))))) (q (q (q (q (w 0x7d604c858b0b12 0x146412bc51d1019 0x10ee1f88cf08773 0xfc421d87c70ab1) (w 0x3cc0fa858b0bd6 0x3cc36f86c90132 0x2cd435a876a83eb 0x177c2f6858d189e)) (q (w 0x7ac0fa809d07ee 0x102402b80f315a6 0x2641f885590216 0x7d407985eb0e9e) (w 0x7d636986c8813b 0x28fa04ec0f3013a 0x28fc2ac412d825a 0x2f4a204c41300a6))) (q (q (w 0x2641f881eb013a 0x3cc2f580190812 0x27604c83f1013a 0x1026197825907a9) (w 0x16f221dc33d179d 0xbfc20445519376 0x147440c45d586b6 0xfdc64645df9116)) (q (w 0x2740f580f30d5a 0x1d3a04ec09907e2 0x250443545f38be2 0x1fcc04e85528bf3) (w 0x26604c83f101e6 0x209443c87a110c1 0x2b84452409d909e 0x17ee26584b281e7)))) (q (q (q (w 0x3322349c1bf104d 0xd3c42446e9966a 0x4442ad476b90de 0x90c1c247c7802a) (w 0xccc13182268fe7 0x118c00a49078662 0x119c332861488c7 0x256e63989e69283)) (q (w 0x27aa4c6c01115ad 0x15a4f3c35d13e6 0x155c2a9810b08ba 0x185c13486749427) (w 0x2ce4111819308ce 0x28e659a8330943b 0xcd413681110025 0x293620c8880947f))) (q (q (w 0xa6c41d8225103d 0x299665288ec94c7 0xc72238c47100ad 0x20f254ec345053a) (w 0xb6441d4ad785b2 0x2c362d985ca95f7 0x21625a0c58b0aad 0x21aa5aac8570cb2)) (q (w 0x134402b4b778cb2 0xc5e18b8a0497af 0x1402502c4d31761 0x4a40bb4bb18132) (w 0x5d448741298286 0x127454a874682ef 0x23dc2408231024e 0x255c5a48a3d12be)))))) (q (q (q (q (q (w 0x100431885bc921f 0x2a5611b8b50947b 0x265e1fb89970131 0x2d6a5a3c573168d) (w 0x11842494b5186ae 0xcc01885ce96b7 0x2d6e31b8b5a97bf 0x15a5fbc21b00ad)) (q (w 0x120c2de494d929a 0x6f433089ce9803 0x18dc04c8b5a837b 0xcbc0858bf696b7) (w 0x306659a8bf78662 0x1ffa242c5790909 0xddc3674c218db2 0x2b760088adc9847))) (q (q (w 0x30a603e807f0765 0x30b6267840b0925 0x1412619cbdb17ed 0x30c2824c35825e) (w 0x130c0ae85929873 0x10742e54c43918a 0x1d7462145cb8cbe 0x278e28d89e28cbf)) (q (w 0x18625dfcbbf00ad 0x2ce2621cbbf08c2 0x4c42d14c4f88c2 0x319631c8be898c7) (w 0x31ae183817507b9 0x31c60d282190491 0x2504009866719d9 0x321652a86f298fb)))) (q (q (q (w 0x21fa646cc9f0a01 0x13445ad4ca18a32 0x3286650888c96b7 0x21ec32c890f12f1) (w 0x31a487c7810fce 0xe7c1ec4ca3802e 0x5453b4ca597b6 0x19041b986d094ef)) (q (w 0x2f860ba8be08c83 0x2e7e1438667173d 0x1552653c23911c5 0x98c1984caf8896) (w 0x1a2c631891c9963 0x330610d833298c7 0x33360d7818f1885 0x223a66cc637189d))) (q (q (w 0x1672674c88b067a 0x33442804ced899a 0x33d6111819299e7 0x14025ffc1c717fd) (w 0x228221cc59f0872 0x25144454cf7867a 0x33ee0d5805699f3 0x1b3c63f80bd11a1)) (q (w 0x2f40b88a1899fb 0x11742164cff8602 0x285c5df445988b2 0x23443674a178216) (w 0x1cec115899a9a03 0x25c0c182530dfa 0x24a41f38c1b063a 0xe2c14e86ab1246))))) (q (q (q (q (w 0x21243e7879b10ba 0x6440ea43e78b52 0x86c5a5419184c2 0x1364252861484c3) (w 0x2b7c60244a5890e 0x29d260dc5050a02 0x23943664a7589b6 0x340e675850891cb)) (q (w 0x215209dc13b02c9 0x7aa0b2c8671226 0x13f42e041eb88d2 0x34160cf87da89fb) (w 0x2502550c0d31541 0x12442804941941a 0x221c34981b09a0f 0x21443498a5c8363))) (q (q (w 0x342e0a183ba9a13 0xf4a686c51d111d 0x50c21c4d0f8512 0x29fa21cc5571956) (w 0x7b44994d1198b6 0xbec4614d139152 0xbec0d382c49187 0x51c0a880f0858b)) (q (w 0xe0268bc0831a2b 0x5821c0c8e30472 0x119c3e14d198112 0x34760b585a09a37) (w 0x210a520c5b11481 0x12046004d1f8b52 0x30062d488688903 0x348643687a11061)))) (q (q (q (w 0x3d46574d239152 0x2122520c7e11482 0x13445f64caf85aa 0x218c3d088269a4b) (w 0x34a60a385a49a4f 0x543a485190f05 0x1d3a695c0130022 0x1e844384d2d8bd6)) (q (w 0x2222697c85f106a 0x196443d4d318cb2 0x34d64dd893e9a67 0x221c69bc51910f1) (w 0x10644b1882e9a73 0x21ea699cd330cb2 0x24fc69dc825152e 0x214249fc9bb1a66))) (q (q (w 0x342c2824d33872e 0x34e2685c5570346 0x17ac685893f927e 0x266269ec6af0bda) (w 0x2224413883d0c46 0x30ae1ff8c2a9a7f 0x2144444862316ad 0x243a6a0c88f10c6)) (q (w 0x1abc2f589bb12f6 0x147c44f497b8a7e 0x34f429f890f12f6 0x17ac07986af0bd6) (w 0x21e2079cd3d0d5e 0x3cc44e890f8a3e 0x3ce35785eb1a7a 0x21444bdc519109d))))))) (q (q (q (q (q (q (w 0x350e69686ae9a7b 0x3c4041815107ad 0x14644c54d4582ea 0x33c0df8ba89317) (w 0x262c40688251a8f 0x10c17f8bed1a8a 0x5d40d14d498dbe 0x54465a498b9316)) (q (w 0x5d407885a50106 0x17ac2f680430616 0x1d944074cb58dbe 0x1d964138693107a) (w 0x67c4cf84fd056d 0x21cc41d829d068a 0x17b46a4898b104a 0x16a435785eb16b6))) (q (q (w 0x13f635785eb1a7a 0x13f404e85191a4d 0x17b40798d430bd6 0x1abc2f58d3d0d5e) (w 0x20f43d8886281e7 0x16a411244fd904e 0x350e29388049317 0x17b402789451316)) (q (w 0x352635780f31a16 0x342c6a4851f10a9 0x351c4064d4981e6 0x2094427804f128a) (w 0x3cc68585ed1a92 0x1ee2079c6af0bd6 0x20d23dcc0c1060a 0x220420c85a912c6)))) (q (q (q (w 0x1abc2f685eb01e6 0x3cc2f58d3881e7 0x332c42b4d478d5e 0x205417086f49997) (w 0x13c3dc83970546 0x215c4168d471a16 0x17ac2f6804301e6 0xcf461240f38d5e)) (q (w 0x146443e46f599d2 0x342e28b8854984b 0x9ac233816d0021 0x18641ea83dd15f2) (w 0x91411e88d70c2e 0x2fb415e81a9046e 0x1b8c17f8ced129a 0x344619e8d1091af))) (q (q (w 0x351e0798c670b52 0x31c1dd801912f9 0xf741d4817502da 0x2e1c15e823d07aa) (w 0x33b44a68bed00a2 0x30f21ddc6e305fe 0x146444085f101e6 0x25366a3888f0d5e)) (q (w 0x32724bec51f1109 0x1ae45994b878026 0x264205864b048a 0x3cc2fb86af0a02) (w 0x32326a3c94d193b 0x2534646c6af0be2 0x343440e4d479a8e 0x35263c9888e9a1b))))) (q (q (q (q (w 0x22da309c0750c25 0x99c0ea4d4b8ca6 0x32ac3018ad29a9b 0x2282655c94d0a02) (w 0x147c41d4d4f8a3e 0x17c421c8c4a9aa3 0x3cc6a3894d1956 0x4462e494d8d5e)) (q (w 0x145c44e4c4b9382 0x34da655c88718bb 0x344c4564d478be2 0x21a2689c94d01e6) (w 0x18a42fb88d716ae 0x344c6a388ad1152 0x221c35780f310ae 0x25a444e48d7929a))) (q (q (w 0x344e4568621110e 0x20b44c283bb10d1 0x331468986210bee 0x22a445688d7114e) (w 0xeee357894d01e6 0x229c1dd830316c1 0x1abc4a688ad11ae 0x1abc6a381388777)) (q (w 0x210c4a6885701e6 0xeee4a688870776 0x235e1dd8c8d193a 0x10e62808439193d) (w 0x210c09c85f1121d 0x1abc21c889d11ae 0x3cc4a683bb10ae 0xeee3698be281e7)))) (q (q (q (w 0x10e6411872b1325 0x10e43d087bf1501 0x1cae61d882a8873 0x10e43d0cc3b1041) (w 0x2f0c36a8c310873 0x1abc07983bb1652 0x235e30f89868f7f 0x24ba487c61f1309)) (q (w 0xa5c21c894d8dae 0x1abc07983bb0f7e 0xddc2458552852f 0x1efe36a86cd0d92) (w 0x3cc3df82971955 0x1abc3df85f30d5e 0x318c364429781e6 0x17dc369874f0fba))) (q (q (w 0x21b23dfc0f30d5e 0x26643d8861d137a 0x17ac42d88471062 0xa5c07986af0f7e) (w 0x31d44c188208fbb 0x261e33c8ba5009e 0x22a25d2c04f10ad 0x2f0c21c47dd8fba)) (q (w 0x17ac3ee8ba5130e 0xa5c07986af0f7e 0x154a21cc6af0be6 0x17ce366890d11e2) (w 0x17cc1bd81310b41 0x1b5436686c9048e 0x1abc07982970872 0x207c4c28838852f)))))) (q (q (q (q (q (w 0x17ce30f88448873 0x33923dfcd2310b5 0x1404095809911a2 0x3cc14b85050aae) (w 0x1f7617f86bc81e7 0x13c64c48f181e6 0x3cc35e43a38746 0x2e966938850930f)) (q (w 0x30c64158a97113d 0x318e447891310c5 0x4ac0634c7590a2 0x1b8447840c78136) (w 0x23c637089868257 0x215442087bd1055 0xc2418583a3114a 0x4ae09588f105a2))) (q (q (w 0x2df4151833f063d 0x31d21d1c57110c6 0xe8a3dec12b0a2e 0x1ef461f855701ea) (w 0x27223decb6d0256 0x219c19f855701ea 0x1ef442a88a50256 0x1ef65b686f50257)) (q (w 0x1ef63de8517110d 0x23c64528cf71139 0x2222095c12b0f7a 0xd1c3b047bd91ee) (w 0xa8c16e88e88ec3 0x2db6431880f16fa 0x2df616982d71015 0x261e09586df130d)))) (q (q (q (w 0x2144182830d09f9 0x1d9227ec85116da 0xbfc184830b1722 0x2c9a27ec88709fa) (w 0x31d61dc8c3f8dbe 0xc14646cb910d55 0x16a427e84db18ea 0x332a63ac12b130e)) (q (w 0x23a440a8305061a 0x31d443483890546 0x20221c4c98705a2 0x93c4104c758a3a) (w 0xc1418688371722 0xb441c4884d18ea 0xee2127c98709fa 0x13f41278b270616))) (q (q (w 0x93e09586df130e 0x10b21c4c4db1919 0xdfc21f83f3094e 0x16a41278d1089fb) (w 0xa8c16e896c930f 0x22a449e886892db 0x11224c3c24f130e 0x303c01f84c10b36)) (q (w 0x32662a9855706fe 0x261e127898718d1 0x24c0c481c31751 0xa8c4e486ab063a) (w 0xc241858c5498d3 0x93c07986bd05fe 0x4ae09589870dc6 0x217a127c6e31511))))) (q (q (q (q (w 0x136c45685a914fe 0x203a095c12b111e 0x2214431883d15d2 0x2a2605a82be930f) (w 0x2ba65be82dd100d 0x1af262ac30d0d79 0x17241674c9d860a 0x25be273896e8b93)) (q (w 0x214264fc51910c1 0x148c4034c7598ea 0x4ac36983a499ef 0xe961d2812a9a23) (w 0x218c41e82d31a11 0x129e25384469a13 0x191a618c5171861 0x32c5c24d138916))) (q (q (w 0x25f44b5870510e6 0x2e44431883d1a12 0x154c24384fc92d7 0x34441d286d50e9e) (w 0x1aaa079c0f30256 0xe96151812b9376 0xec2243c08f04a9 0x1fc1da43b184fa)) (q (w 0xc1c5b9407f80fa 0xfc61f88afc876b 0x119223ac4750e8d 0xaac630446580ee) (w 0x190636d864089fb 0x33ba3a3c3ab15d1 0xa745b54ae9853a 0x17561cf85d495fb)))) (q (q (q (w 0x23822ccc599173d 0x1b8459348e18446 0x2dce3088b9296d7 0x1022270c01509c1) (w 0x32d41274409873e 0x2e4e2cb8be0970b 0x272a531c6a714c5 0xc400749cb9646)) (q (w 0x285e50b8056801f 0xb2406980d11191 0x2e7e1b78bcc9193 0xc5a548c6d51521) (w 0xe5c63443178c42 0x18b40d089008c43 0x2f8607988ba979b 0x22d42e784d313e9))) (q (q (w 0xfc0ff81b70c52 0xb4417381951066 0x146415982b710fe 0x206c361891309f6) (w 0x223445582970e4e 0x21bc19c8be1053a 0x16a4079885d1172 0x21fa14bc0f31156)) (q (w 0x13ee36c8519164e 0x22ac30f838b1481 0xf9a2e7c8b510ba 0x22d442e83390556) (w 0x223445584fb0b9e 0x2f8414b80f310de 0x21fc0bb88da852f 0x5de44686e50a32)))))))) (q (q (q (q (q (q (q (w 0x18a42de84f90d8d 0x22e41a28177116a 0x1dd46444177911a 0x217444681770dba) (w 0x16a414b8be101e6 0x1a6a0bbc0f31156 0x123c26c42978bda 0xacc0cc8a8487cf)) (q (w 0x1e0a27dc2d31336 0x25ac4c345cf8026 0x1b1e15588630716 0x4400a80130e91) (w 0x54c0a484c092d7 0xfc2f88a590b1a 0x1b1a4c3c74f0983 0x70408a46c794ea))) (q (q (w 0x1b1c53841158386 0x4400a85ce8d8f 0x266e1858b148b9f 0x2e224facc1f0e9e) (w 0x248c58585f10612 0x222430e8cb70b7e 0x222c1558bc3137a 0x27d44be887319d2)) (q (w 0xaac4c3804e9483 0x319c42f4987983e 0x29044c38d0a950b 0x1b1e65581770d8e) (w 0x1b1c4c3c5a91955 0x2d5c24187608d8f 0x223c19c89130716 0xa7443187eb0f0a)))) (q (q (q (w 0xa5e14282968ec3 0x1b7c2f584d3128d 0x14fc53a8760928f 0x199c69f4a418b22) (w 0xa1c2f589d3144a 0x17b40218082964f 0x93c0ba830b1713 0x223c6748b271476)) (q (w 0x266c5c44b278b9e 0x2e2612781750616 0x28945f0c0411689 0x2e242f58c6189a6) (w 0x290455c8b2698d3 0x1b1c2c4858b0556 0x13ea520c29d02ee 0x23a427dc4e509ce))) (q (q (w 0x1eec1c586ab05a6 0x2ae414e88630f0a 0xdec08c8337053a 0x1b3415586c9048e) (w 0xc3c35e4b278daa 0x5d450d880e861f 0x4b250dc5a71a66 0x2e4c2ac842d0032)) (q (w 0xedc1e286bd0be2 0x286a096c5890b4e 0x2c9c486848f1572 0x290436a86c90d9a) (w 0x23321dbc6c7053a 0x213442f89470c3a 0xf164bd885f18ce 0x216c25a86530cf5))))) (q (q (q (q (w 0x187436a8ab50b4e 0x91c1bd813112f6 0xf1436a86c90d9a 0x319a1e2c8510556) (w 0x21444bd885f18d2 0x123c096884e9437 0x24344d18d130922 0x252c5818b55048e)) (q (w 0x1b8c50d8bc3137a 0x162c1db8bc5078a 0x4b60bb86c70b12 0x215a1dbc5ed18a9) (w 0x4b6096888714ea 0x622007c00f131d 0xd1c54e870d0e76 0x244c5ab85770af2))) (q (q (w 0x21a4456824b171a 0x16a43c887f516e2 0x162c2c8853f0ec2 0x26ea1a3c6a70b12) (w 0x28a426b43c58ffe 0x21a409c8727102a 0x4c41e285a9110e 0xcdc12389bf06f6)) (q (w 0xd1c36a86cd0d92 0xd1e35385890556 0x4e41e2c30913fd 0x221c69b86e318d2) (w 0x16242c583470b52 0xd1c2d48856868f 0x4b60bb86c7025a 0x5de20f896108a9)))) (q (q (q (w 0x2ea21a3c12d0d5d 0x24c18e896f0306 0x22141d182a30c42 0xcfc1c587bb0f0a) (w 0x1bcc39d871f10c6 0x318c3c584830e1a 0x1fac29f87790d86 0x223c19f8785110a)) (q (w 0x1304349433f90c6 0x248c4be8873183e 0x20f419f83bb1116 0x2ae219fc0f3068e) (w 0x29c419f83a38546 0xcfe65585a91956 0x1f72310c99b183d 0x1bd2363cd2d0dc2))) (q (q (w 0x253453986c7129a 0x29fc42b46c794de 0xd1c3638caa8deb 0x75219fc8bb067e) (w 0x96e10181ff04b6 0xd1e68f83891079 0x199c30e82971749 0x35046748b570dbe)) (q (w 0x16242e78863111e 0x2db21c4c0f30b16 0x106441388731452 0x18743298929130a) (w 0xeec36a86c91116 0x16a41d188630712 0x2bdc37a4389868e 0x31f40f5806f0116)))))) (q (q (q (q (q (w 0x18cc37988a9114e 0x15e430e86290c46 0x1f144898b570aee 0x16245b887f50f22) (w 0x221c07984db0b16 0x1b5459483a48117 0x21a426d808b115a 0x22e1a38389110e)) (q (w 0x134c35e8b2f1689 0xe262f583478dbe 0x215c42f8c6712f6 0x213c20a8b808d8f) (w 0x124424789291042 0x194c1bb89851346 0x1b2442d86cd0c3a 0x162436383bb0daa))) (q (q (w 0x2134079885110ae 0xee2045c08b106e 0x1b1e41e8b8918d2 0xcf44258bc301ad) (w 0x16242c586c7108e 0x35e07988430116 0x10644928a250d25 0xe8a363c38910e6)) (q (w 0x2d6c4fe43a38b52 0x199c2cc83dd17da 0xe8c3634599850e 0x1bd2363c0f30b12) (w 0x2dc426d85991376 0xbfc37186c7110e 0x1666079858b0b12 0xe8e4a683a319d1)))) (q (q (q (w 0x5d41ee825d07ad 0x14743618815066e 0x221c45688a90c52 0x1b8c2cc84e10746) (w 0x162c2c4894d05fe 0x255444743a381e6 0x34d4439459990c6 0x1aaa363c8871a62)) (q (w 0x1d862d486f58536 0x1f7662e878b89b6 0x1bd406f857509f5 0x1e142cc829b0722) (w 0x218c1a788850f76 0x29cc3ee88870b52 0x1b4c59540df94de 0x37e358833f01be))) (q (q (w 0x13ee47885171441 0x23222ccc4690f8d 0x1f1e14d839105a6 0x1e1449485cb0836) (w 0x222c2d488630fd6 0x1bd206fc0df110e 0x1e2c06f47dd89b6 0x37e53780df18ba)) (q (w 0xb9c349829b131d 0x3c37a4693904e 0xcd2007c29b05a6 0x106c586478b8216) (w 0xe3413a83b28feb 0x15c0858906871b 0x18ec50b48c9966a 0x2f9a31dc1ab135a))))) (q (q (q (q (w 0x18ec0d782451972 0x258635b82bc8c77 0x18ee1b38b290c76 0x16324bec4691339) (w 0x2d3456989bd9486 0x11a44be864b0922 0x26fe479864a92fb 0xbcc50884611669)) (q (w 0x26fc5f4808d0b1a 0x6ac4be8af90226 0xcba4ffc6b1067e 0x2a5412282431972) (w 0x1ac419f89ff035e 0x156c04682f2835f 0x25f457c8113137e 0x23659a836308c2))) (q (q (w 0xcc41108bc1074d 0xb0c18280c70666 0x18ec0d7808d057a 0x236358833f01be) (w 0x23446648cb91999 0x2cfc62683330216 0x6be111801706ce 0x27b419b86c31879)) (q (w 0x28cc2aa81110ee2 0x2efc30e848b11f6 0x88c0d381a9199a 0xcfc06f808d035e) (w 0x28cc5f441af8d62 0x311c1b1836511c6 0x27321b1c6b1067e 0xd8c0e9826704d2)))) (q (q (q (w 0x23411181af0326 0x236358833f01be 0x6be18185f10529 0xe9c4a080531831) (w 0x1ac419f8ad3002a 0xd8e23480df011a 0x155633382211825 0x2342aa83630b99)) (q (w 0xd8e358833f01be 0x307c05a80d5013d 0x15541b1811314ca 0x1ac419f80df011a) (w 0xccc66c8b3486c7 0x304c33280130222 0xd8c2adc2230aaa 0x1ac419f80df011a))) (q (q (w 0x154c4de8a2a811b 0x26b4248848b0222 0x311c0d588c9120e 0xd8e358833f06ce) (w 0x145c44e872b1141 0x37c046836318f2 0x8dc4b086ca86c7 0x44c5a589070936)) (q (w 0x37c1b3808d06c6 0xd8e27d86b1067e 0x271c66481950b7d 0x5c4dd89ad0c3a) (w 0x1ac419f8367011a 0xd8e27d836301be 0x1d5a31dc2a70df1 0xf7c2e646cb959a))))))) (q (q (q (q (q (q (w 0x112c0428c4d0df2 0x181c2bb83370e12 0x1b043618b5d0ef2 0x188c53482a7054a) (w 0x219c44f88a50cb2 0x145c3c687c10fe2 0x136c4dd86b1067e 0x37c1b183bb011a)) (q (w 0x7b60f689568aef 0x2342bb88a7115a 0x15de06f83630776 0x1d340ca822d0b85) (w 0x1ef419b8709188e 0x15d44d186c30ef2 0x223c31189570ae6 0x22144318d311112))) (q (q (w 0x15dc44387850fd6 0xd8c1dd808d1376 0x7b4453457381be 0xeec0468c951862) (w 0x336c2b980df06c6 0x1912046c08d0ae6 0x1ac419f80df8dae 0x2320f6c4fb011a)) (q (w 0x1b22046c1ed13ea 0x91c1c241ed91ca 0xd8e12f8200867f 0x21a44118a9710d5) (w 0xeee1698958870b 0x207a2b9c5f3108d 0x20ba2bbc2d305b6 0x234a2e6c8a71326)))) (q (q (q (w 0x28dc14d8a670f56 0x187c21c89850b7e 0x9c1c88c290782 0x17ce66289bb0b9a) (w 0x1966454890f1059 0xe161c285770be5 0x249c4348659114d 0xe414a45f3998a)) (q (w 0x13c627882b28e57 0x1d3616489a10d0d 0x13623d5c9931041 0x13662238445091a) (w 0x31123dec6231089 0x2216447888107fe 0xa42469cd3b10f1 0x2396351869904be))) (q (q (w 0x42c483ccb10665 0x25060ea8200921f 0x1e40c68bd1065d 0x256601f83b50402) (w 0x258602980510c95 0x25f64218ba31095 0x1b245ec848f0b39 0x16624dec6d50d9a)) (q (w 0x1b22ccc07300ea 0x166408888ed0532 0x27d60888b408b33 0x1d8c3a48b950e5d) (w 0x1d264668c5e8e5f 0x2be24ffcc9310d1 0x10ec15c4a11969a 0x22045ca88b28877))))) (q (q (q (q (w 0x1d242fc4a17915a 0x256c1218a1c8bf3 0x2fa4508801311c2 0x1d26476855313c2) (w 0x181c453833d115d 0x26ec66285530896 0x28843c987491916 0x1d2604689bd162e)) (q (w 0x286e40a833d1031 0xc2c5f84a1d8a3a 0x290637187749457 0x21ea521c6c31a91) (w 0x7b2532c8890a32 0x233c4544a678daa 0xa6c35585a910d2 0x254651084db12a2))) (q (q (w 0x18743b889d91485 0x1542308c430c36 0x2cdc1228b3093b3 0xc144ec8b35177e) (w 0x1e4c4a8851d1436 0x299c2708a210442 0x2343a4858b0b12 0x177c0cd825692a3)) (q (w 0x3ba0cdca3b0e86 0xc3457f86bd03ee 0x19c43978013070a 0x7bc51f803484af) (w 0xc3435e80ef03ee 0x7bc12b8c7883df 0x1d4c2ac83290656 0x21451780c90336)))) (q (q (q (w 0xdac1b38bd90916 0x162c36a86cd0d92 0x19c404685890856 0x2d820cdc74912a2) (w 0x14745328a1b060a 0x28846458a170bf2 0x35120cdc9510336 0x323a0f7c6e30616)) (q (w 0x7dc1ed42578616 0xc2c0ba80830bee 0x1e4c50e86e3049e 0x19142708a21073e) (w 0x16242c5819b0dc6 0x32920cdc08d0e92 0x2a1442b41f784fe 0x35c1d1894d04ff))) (q (q (w 0x1ac40cd812d0116 0x2d64527419b811a 0x1ba245cb6f163a 0x87410985f99426) (w 0x4a42ab421391da 0x974350421d8b46 0x55c0b38aae8e5f 0x55e47680d981b2)) (q (w 0xcba0b3c9f50119 0x132c10e4743867e 0x17b462a81670916 0x59e046819b0dbe) (w 0x59c10ec3030d79 0x2340cd86df0bda 0x7f408587f282cf 0x99459e8335065e)))))) (q (q (q (q (q (w 0x128a3a4c07300ee 0x1d4e0858057067e 0x1d2414b89fd0aae 0xbc5ea82850bda) (w 0x23436f85ed18aa 0x19223c9c19b02ce 0x27f40fe824517d2 0x1e4c3b88c11052e)) (q (w 0x17b462a802f17aa 0xa14039808d0dbe 0x17e23c9c19b02ce 0x80c0e381ab11da) (w 0xa143c983030402 0x17b462a802f02ce 0x59e046819b0dbe 0x2bb22e7c3b90b9d))) (q (q (w 0x1d4c55783350442 0x17b43a4829713fa 0xa165ea86df050a 0x218c44788cd1079) (w 0x1dc414b861d0772 0x162c2e7802f050a 0x17b462a81670b12 0x66c0468bd50dbe)) (q (w 0x23436f85ed043a 0x2a5c3b1402f8336 0x4c5b88a0d02cf 0x4440858add002a) (w 0x2fec34d84cb0aae 0x1d42cc8676850b 0x2b744c98b70852f 0x173c265859c8b9f)))) (q (q (q (w 0x23b4142864d052e 0x8d411f832e850b 0xa1614282918522 0x1b7c1428b17074d) (w 0xa16017819b011a 0x17e62c4858b1a55 0x364046816b0345 0x17e447682850222)) (q (w 0x3660cd808d17aa 0x6c00984290bf5 0x2dc20d1ca0911ea 0x59e56e801502ce) (w 0x2bb419f81a3065d 0x17e436f869f18ca 0x132c69541a3811a 0x364148808d0346))) (q (q (w 0x2340cd8bd5005e 0x173c332893e81b3 0x17e406c864d052e 0x366046819b005e) (w 0x23406c89f5074d 0x68e12286e881b3 0x1d8a142c6df0b39 0x25ac5b88c19172a)) (q (w 0xe9c00880150026 0xa1426884cb13ea 0x2340cd80d90bf2 0x295c3d6806e81b3) (w 0xcfc4f981d0852f 0x15c140869b04da 0x1b7c10985570216 0x23414284d117aa))))) (q (q (q (q (w 0x1bc0da8c808503 0x1cc03b87ad0c72 0x234c61586c6836b 0x1a6c214cc65067f) (w 0x1b7c442828104ba 0xbc0cd808d17aa 0x11b42a9428181b2 0x84c13681d10036)) (q (w 0x1344219829700ee 0x23447682850d2a 0x1dc215802f0336 0x2ff20e8c28101b2) (w 0x185c19f42138852 0x98c44282130d16 0x2f5436f828103a2 0x364017819b011a))) (q (q (w 0x84e3c58a0c83a3 0x185a136caed0e85 0x2212109c2210426 0x2345ea8213067e) (w 0x84e06c802f0336 0x241a140c2211399 0x3ac4fc80c90266 0x175c5a54285945e)) (q (w 0x165c30e830f050a 0x10c36f86a10d36 0xa160468bd5110a 0xcfc5ad84130369) (w 0x187436183371696 0x20f20dac0770856 0xa5e44388630d26 0xa5c30b8c2b11a5)))) (q (q (q (w 0x98c4428285036a 0x744109825d04ce 0xbc0cd808d17aa 0x199c49f41b581b2) (w 0x364017819b036a 0x44c54a8cc8836b 0x746198832f0216 0x6d406c8555127d)) (q (w 0x95a017c19b005e 0x221a06ccb850b16 0xee441e829b0eca 0x234512804301b2) (w 0x10a06cc02f0336 0x6d612781ef0bda 0x31c1998a251529 0xd6c17f82bf036a))) (q (q (w 0x66c01780d9135e 0xe8c69e402f811a 0xbc096808b01ae 0x1fca017c08d0d62) (w 0x166206cc1ad0f16 0x1334015419b8b16 0x1b54366836b17b2 0x4c0088166835b)) (q (w 0x7b451485890b16 0x7520dac6d5137a 0xc3414a8c991516 0x2342f8803f18aa) (w 0x84e2c48a1083df 0x27b411180d90325 0x13842c488ed0426 0xa6c21c40d98336))))))))) (q (q (q (q (q (q (q (q (w 0x322c6628c6d0d56 0x30f426d80d91376 0x6d451081ef03a6 0x55a06cc02f011a) (w 0x55e0d6858b0222 0x131c21084630965 0x21c41c88cba836b 0x84e5fc859e83df)) (q (w 0x84c19881290b3d 0x55c2708589098e 0x23401780d9035a 0x28a41c28c7881b3) (w 0x23401786d503da 0x2d142cd808282af 0x17c401f8c55061a 0x21a41a788428427))) (q (q (w 0x31b4314833d0d86 0x55c1098267987a 0x1cc03b802f011a 0x2e7442340d981b2) (w 0x7bc50d843b0fda 0xbc06c8157835a 0x266441a40d9811a 0x211a0d6c8ad1096)) (q (w 0x1b0c4ff834f0872 0x6b66458cc5035a 0x34541d380770425 0x2320f7c03f061a) (w 0x211a0abc02f02ae 0x299c13342858dea 0xbc06c815703de 0xca44794267811a)))) (q (q (q (w 0x1b5436686c917b2 0x55c0f78267035a 0x366017808d01b2 0x66c4f0821316fd) (w 0x17c418186bd0daa 0x1aac365817682af 0x22cc4bc841b083a 0x136c6a585a902ae)) (q (w 0x22b43cf87d3116e 0xc0c35e86d50a7e 0x175c15f41578be2 0x1564109861d018e) (w 0x66c23089e105e6 0x1b5451081571832 0x2342f883030d7a 0x133422e849282ef))) (q (q (w 0x44c57c88c9080a 0x311c1988c4d0356 0x1b543218c9b066e 0x5dc2f883030d7a) (w 0x1af436a8a2102ae 0x23401785f10606 0x162c5f4415781b2 0x5de6398cb9074e)) (q (w 0x7bc0d6ca1d16fd 0x1af436a8a2102ae 0x23401785f10606 0x31dc459415781b2) (w 0x7be45688b7106a 0x21462781eb15f1 0x1874361408588c2 0x30f464d8c3d010a))))) (q (q (q (q (w 0x74419b8367166a 0x186a042c15701b2 0x337c3b883a704c6 0x9840d141d188c2) (w 0x74459a864b00a2 0x5de0468a6702ee 0x1b540d1c3670d99 0xcf44c9883083a3)) (q (w 0x33144ff85cd0cb2 0x2140bb81d103de 0x21604680d902ae 0x7cc24586670d41) (w 0x2ad206cc5eb1452 0x3640abc30f01ce 0x66c61f8589168a 0x17ac36f86bd09a6))) (q (q (w 0x366046802f010a 0x5de3b8872f074d 0x134c06c8c3f0b16 0xbc04285eb0dbe) (w 0x99413640d9811a 0x7cc24586a10d46 0x2d140ab85eb1452 0x134c61f85890b16)) (q (w 0x17ac36f86bd17aa 0x364046802f010a 0x5dc2c58d2881b3 0xd1c2c48c3e82af) (w 0x17ac269815701b2 0x23401780850dbe 0x1b8c6768c32810b 0x366046802f010a)))) (q (q (q (w 0x6b20abca1b1039 0x36c19a89f91456 0x162427082211262 0x37c510819b01b2) (w 0x138206cc085011a 0x279c0f88af9036a 0x444085807900ae 0x33b45ed8557065e)) (q (w 0x364321867111da 0x234371802f01be 0x243c02b4177810a 0x13342cb8bdb03ee) (w 0xf141278be08337 0x11645c941b58dc6 0x10245ed84930b4e 0x66c0da80990d72))) (q (q (w 0x5dc2c4858b09c2 0xf1406f80d90c86 0x23404286e3005e 0x1624263859c81b3) (w 0xe841cf84e102ef 0x1b8c322802f01b2 0xcca06cc08d010a 0xafc54a8175018e)) (q (w 0xbfc2ea8bf507ba 0xf1406c89af06b6 0x23404286e3005e 0x31842c48b6a81b3) (w 0x21406c899b0bd6 0x9fa042c08d005e 0x16244a683890746 0x4b4079808b01ae)))))) (q (q (q (q (q (w 0x234358802f010a 0x21636f83b6805f 0x22e2f8830d169d 0x185a046c651083d) (w 0xba06bc21b0c72 0x19bc30d40d98d5a 0x2e005850081e7 0x4b6405852310cd)) (q (w 0xd8a0cdc5231011 0x21da0e8c72b167a 0x149c43c41ef8a4e 0x7ce291880c83e3) (w 0x2282109cc3502f5 0x1362130c8190a46 0x84c0414263956e 0x9960af83ae8427))) (q (q (w 0x22e2133cc050a01 0x922136c8b10c46 0x79e14483d303ce 0x1e62124cacb0d99) (w 0xe0c1ed4297938e 0x6ac10142f387ae 0x18f41b4430f8516 0xcfe4b786aa8653)) (q (w 0x2f621a3c9a3109d 0x20a1b1c6cf1236 0xfd21b4c3c7079a 0x23f423a43838846) (w 0xd1442d4385845a 0x277a1c4c8b7108e 0xb9440343a3860e 0x22f442443b785b2)))) (q (q (q (w 0x249c45643d389fa 0xf6407183d48813 0x1a3c12c86168827 0x1b3414b86c88853) (w 0xffe1ff887e852f 0x211a215c237044d 0x6340ea443385b2 0xc8a21cc3b5031b)) (q (w 0x11ea21dc1030302 0x18bc58844599716 0x44009876288bb 0x40c12a4463802a) (w 0x124e00a8b868917 0x2232259c2dd1035 0x91402b43ff87fe 0x155615f8b370186))) (q (q (w 0x15ea2cbc6d50d91 0xd5c3558709154a 0x255c4af8481055a 0x2d240cc897f0b56) (w 0x10b400c80da8903 0x1dc13489fd09b2 0x1314223442d83aa 0x10b40e585db0072)) (q (w 0x5a41e680ef007e 0xafc461803f02ea 0xc1c16081e5034e 0x2862216c3071432) (w 0xafc21682010792 0x15a216c307007e 0x5bc2468bed1806 0xfc50c8447088a))))) (q (q (q (q (w 0xa0c1004599860e 0x343c02b459b8396 0x111424685cd97da 0x286421180bd088e) (w 0x3540a8816900da 0x17a4183803f1736 0x173e05a80da81ab 0x3544e084250b32)) (q (w 0xc1c01f85e90b36 0x10b62e7842c81ab 0x133424786cf09f5 0x6ac15d80570e2e) (w 0x1d45a2815104b6 0x2f43fb80d5007e 0xc1c21681691432 0x166400d8b7a8b33))) (q (q (w 0x10b403a81690fee 0x309a06ac0d5007e 0x22ea216c1a706e2 0x17340a985f113e2) (w 0x5a450c80bd02a2 0x20a2ccc0d5060e 0xc1c01f85991402 0x3564a280d50be2)) (q (w 0x2f42ccc16f1431 0xf9c36745cd860e 0x111422085ef098a 0x27ec1da43e7880a) (w 0xf9c02b81ab0512 0x10b446a83711292 0x3bc05a80c10b9a 0xf9e01f830701aa)))) (q (q (q (w 0x252420986d71175 0x108400a828306e2 0x173421688d502d2 0xc1c07780b50182) (w 0x104e06a83a3007e 0x104c490808b1175 0x108400a82831292 0x10b446a83a302d2)) (q (w 0x3bc05a80c10b9a 0xf9c06a803f060e 0x69c5ff80128117 0xf9e19e88968507) (w 0x3bc06089491175 0x104e06a803f060e 0xda41e88c4d1281 0xfc20985f11452))) (q (q (w 0x3541d18169060e 0xa241da436980ee 0x111c26280570356 0x173401f85e9084a) (w 0x133c27d436986d2 0x2d1412d81ab00ae 0x5a4141803b0846 0x1734060808b06d2)) (q (w 0xc1c07780b51292 0x27ec06a83a3007e 0xc1c07780c11292 0x15a045c0d5007e) (w 0x111426c848d061e 0x2de2141c9fb168a 0x3042f4859b002a 0x5a401f830701de))))))) (q (q (q (q (q (q (w 0x22c1b480d50746 0x3041b4808b0506 0xfc07789490b9a 0x802045c0d5060e) (w 0x356183803f0872 0x301c1da81c90365 0xfc045828f060e 0x90c68a81e68507)) (q (w 0x5a41418245046e 0xa3c60383b50072 0x5a601f83070b36 0x8040ff82890365) (w 0x79e0a9858c8367 0xddc141c40b0a15 0xaca1b4caf10182 0x16e435543d1869e))) (q (q (w 0x22942ae888e8827 0x43a216c4371136 0x19f40bf822f03b2 0x18ac5a941d99202) (w 0x10e61748a9a886f 0x2062262ccc700ad 0x21b2267c8151252 0x2e4422c84391252)) (q (w 0x24a442b4439899e 0x24a442344cf90b6 0x10e626784590872 0xcc222cc3910775) (w 0xaca285caab1706 0x27522aecafd0f6e 0xe4443245b989b6 0x226c31188948b9b)))) (q (q (q (w 0x17e61cb86868b9f 0x1dc22fdc387065e 0x18be199832f029a 0x215232cc5231021) (w 0x19c6433881312da 0x3c2343c523102d 0x1244486468f82a6 0x1b1e37183c48d27)) (q (w 0x1672365c4af088d 0x2362374cb4514b2 0xd3449d82b50b5a 0xeb40dc86ab0696) (w 0x67c1c8829b131e 0x7e20dcc2e704f2 0x80a03cc079008a 0x2d1434b8bbb031a))) (q (q (w 0xc34109807500e6 0x16da0c6c03f1452 0x86c5e5434b89ca 0x2c0407843ad80a2) (w 0xd44e082f9163a 0xb4400980150022 0x14a44a48b1c85f3 0x4401a89c10faa)) (q (w 0xbe404380150026 0xbe600980150022 0x2c7407780c118ad 0x2dbc17582f7149e) (w 0xd44e082d105f2 0x1acc00980150022 0x17ac56442f7931a 0x14645bc896a85f3))))) (q (q (q (q (w 0x443c180350076 0x77a2dbc013002a 0x17945b8819f037e 0x293c56e82790b6e) (w 0xc2c182830d16de 0x7428e8b1d05a2 0x29dc28c896b05f2 0xec17b87830a2e)) (q (w 0x4c0088015006a 0xb6c1c883b28b6f 0x6bc5b78add04f2 0x3c4625815902ea) (w 0x2c7417c801d0b6e 0x146428e8a7712d6 0x270401c87830a2e 0x54008803b006a))) (q (q (w 0x1caa00ec2f70026 0x4c00880350be2 0x1b5427045b7802a 0xec01a86bd09b2) (w 0x1ab400980150022 0x30ec56e45e585ee 0x2dc433c83ab0b6e 0x118a2dbc2f70d5a)) (q (w 0x23545358a4f1306 0x2dbc56e84e10dae 0x1ab42f285b70be2 0xbdc00a80130022) (w 0x38c2d045b78cf2 0x2c2828a910b1e 0x1ae435b84d909c2 0x4401d80350d5a)))) (q (q (q (w 0x7417b8013002a 0xbda270c6790b6e 0x302426b45b78d6e 0x141428080e309af) (w 0x147c2938a77163a 0x25ac33c801d0b6e 0x1e44e640e389c2 0x118c382808700f6)) (q (w 0x293c2e88979037e 0x3040ac8b6f074e 0x2c7407880ef04ae 0x194c28f852714ee) (w 0x1ab45b886750832 0x4401a89c10072 0xbdc00e80150026 0x38c270896b0cf2))) (q (q (w 0xb4c14d83d08073 0x3040508a4f00f3 0x4401a89c101de 0x7600e80150026) (w 0x148c4b582f914ed 0xbdc01d80350a4e 0x124c0088013002a 0x1ffc0b3403b8072)) (q (w 0x1da40bd86d9010a 0x3c4077801d025e 0x4401a89c10d5a 0x124c17b80150026) (w 0x2dbc01d8b1d0072 0x1ab44738b70803b 0x2b741688b6f0722 0xc14527829b061a)))))) (q (q (q (q (q (w 0xbdc00e803b163a 0x25ac28f8a76803b 0xbdc01a899b04ae 0x124c0088013002a) (w 0x7401d8b1d0072 0x17ac356818c8023 0xb1c35389908027 0x17bc2234015837e)) (q (w 0x18a44ee401d89a6 0xd9c5ee8b3e806b 0x1bc03680108073 0xe9c198403b80e2) (w 0x19d2036c117120e 0x1b4c22f86150d5a 0x234401d805700ea 0x1b5c0368073044e))) (q (q (w 0xe415e818f046e 0x2f457780d9016a 0x1b341b38305057e 0x1adc2aa403986ce) (w 0x26b40d1836700aa 0x1414248867280db 0x30e4468406f8a02 0x1c4683864680e3)) (q (w 0x1b40d189ad0da6 0x68c36a8039183e 0x1ee03b83a680db 0x21e02b8d070d9d) (w 0x33143d5867b1a41 0x18f42f989f70b8e 0x1b3436786bb0c3a 0x6a415e82ff0b8e)))) (q (q (q (w 0x1fa401d8c4d0082 0x21c05d8af100da 0x20a2043c5050186 0x20c2071c8650f62) (w 0x3be43e88191452 0x56617f86e30d79 0x29e20b3c3071229 0x1c3c782b10246)) (q (w 0xfc00e41238332 0x5ee11a8292803b 0x215c434896d1029 0x89e2c1889a8347) (w 0x8d633586690021 0xa4e5ed83a107b1 0x1422083c1070ab1 0x2fb426242f78922))) (q (q (w 0x341c231c2fb14a6 0x131632888b48927 0x42270c2e51031 0x19bc00845b78742) (w 0xe8419745d18cda 0x5160a2859e8bcb 0x7422f9ccb31921 0x2fb20e8c29500e6)) (q (w 0xa0e62880c10506 0xcc2335c2230665 0x102c56f867997b6 0xea34bc5010a0a) (w 0x24b437c40b98172 0xcbc0a683a68d6f 0xcf443c414d8666 0x43a35cc87d1102))))) (q (q (q (q (w 0x762087c1850536 0x17020eccbcd0c5a 0x15a40ec8af5021e 0x43e0c285a90aca) (w 0x2574501862b08ad 0x23e410388fe83b3 0x1d5c22b861f1616 0x25424e86f90e6e)) (q (w 0x6143f185490102 0x194c49486ab17be 0x100401284dd1246 0xdda04ac5a907f6) (w 0x21e04381859236 0x4222bc6031339 0x12ac30c449d82aa 0x1d403d46bb8c2e))) (q (q (w 0x1994333801080f7 0x1cae1828bee8e2f 0x1b42255c4ab07e1 0x194433d46d18dba) (w 0x1cbe19e882c8ca3 0xf723a1c623105d 0x224a3a4c1750dca 0xa6c42147538b06)) (q (w 0x27c01d47638d5a 0xbc2dc86aa813f 0x2e4435689bb0a0a 0x26dc5f18b2b0c6a) (w 0x7d60fa86d30d9a 0x18d641484dd104d 0x2092369c51f1121 0x13c41047659a86)))) (q (q (q (w 0x1dc629388068ed3 0x1d1e3a38b7d1071 0x211441c88d7108d 0x2b141c880148f07) (w 0x1e2e2e38839103e 0x31ea3c7c00b01b1 0xfdc356861f1406 0x154a3c9c1f50a02)) (q (w 0x181c418844b0982 0x2f64367861d1332 0x33144d1887d1236 0x1e3c36a86ad1152) (w 0x7d42d5806d108e 0x13060368c1b0f26 0x16f443d861d06c5 0x1ab44dd88a71256))) (q (q (w 0x14041fb81f5115e 0xdea1b1cbd30982 0xaee09982430576 0xd8e06c83630a01) (w 0x129a260c2d71025 0x180c4dc849f007e 0x181e2918156894f 0x1e3e28083f70aa1)) (q (w 0x80a3c9c3631916 0x1ab43c94799834a 0xc0c60d479381b2 0x1b7c35e80d9061a) (w 0x22723d6c7930bda 0x102c33947b19582 0x1ede2808505180a 0x23fc2bf84eb15c9)))))))) (q (q (q (q (q (q (q (w 0x1c3c38886f1009a 0x16fa2bfc74b0ea2 0x2fc68047d5833e 0x25ba3f9c3630a0a) (w 0xde415f47f78246 0x28419b82b286f3 0x2a3444b85050fe6 0xa6c35688a90b52)) (q (w 0x1efa3ffc86d05a6 0x28a453488af03da 0x145c45086d50536 0x22a43ff888b18b6) (w 0x28a43df47ff8d5a 0x222a01cc6ad0072 0x1b54450851706d2 0x1ffc42380398072))) (q (q (w 0x25140174369916e 0xb3455089248f7f 0x16a454682a5054e 0x1ffc3df88968fff) (w 0x264c33081bf05b6 0xb442386ad1152 0x21b41b48831179e 0xa12417c7970ff2)) (q (w 0x159c44584e3128a 0xda435688a90b52 0x211c0508078850b 0x221601789450a0a) (w 0x21b43568285112e 0x1ab4442428586d2 0x21b2442c36910da 0x22be142836912aa)))) (q (q (q (w 0x256c62681d5035d 0x319c30e8a35066e 0x2a3415186c10d8a 0x16a414288af108e) (w 0xfc1b486ad1152 0x6be4428897105e 0x30453f84dd1115 0xa1650382c110b6)) (q (w 0xd6c19985e5022d 0x29fc26e8cf88583 0x2a5454482c086d3 0xd6c5cf853f050a) (w 0x2f0c45b836918ce 0x20c40df85a91882 0x1ab445488470116 0xf72142c1af0616))) (q (q (w 0xd6c49c85d517ea 0xda614d8a8c8583 0x1ab445485a9050a 0x20be14d89a6850b) (w 0xa6c2d482d5153d 0xa242388708910b 0x6540cc83b50df2 0xe240f2895888e3)) (q (w 0xadc0d9825b1a9a 0x1c5437c80b102fa 0x211c06e87cb0f2e 0x2d1c38441b3807e) (w 0x139c52a84710366 0x228445b85e709ca 0x3bc36385f10dae 0xa6c35588851062))))) (q (q (q (q (w 0x3743fc87cb0f2e 0x22a42d484ed085e 0x2ab41858945108e 0xa1444b86ad005e) (w 0x2c6c30a40ef835e 0x3bc0cb41af8fa2 0x14044f084d6832f 0x2a3444b41b38f26)) (q (w 0x65c45081750366 0x3bc423829b0d6a 0x251435688a90b52 0x6be30181ae832f) (w 0x3bc43e824f1a9d 0x10c3dc4197832e 0x79655680568367 0x5d412b868f1481))) (q (q (w 0x269c454425b8616 0x251435688470536 0x22dc36a800a850b 0xe2628280a100f2) (w 0x1ab41b188d108ad 0x225c556850101de 0xc344184457850a 0x1bb438986bd037e)) (q (w 0x225c1c48bcf08ae 0x211c0cb886d050a 0xe2635688a9128a 0x225c1c485a9132d) (w 0x1ab44548501050a 0x222c0778c24850b 0x9745fa40ef850a 0x1b0427985bc84bb)))) (q (q (q (w 0x19ac1e142858d4a 0x157465d4389920e 0xf0e14d85f90e8e 0xe8a139c2730cf9) (w 0x34bc45640cb8196 0x11c607785de88af 0x9761ee825d07ad 0x28b440582e11045)) (q (w 0x13ce25483f089af 0x157643284dd10c5 0x206219dc1730675 0x3bc13045df81de) (w 0x20a42b3882684c3 0x20444da881c8d1f 0x5c06d46b5901e 0x36e00c8116802f))) (q (q (w 0xea00cc0190191 0x44c01d409b8136 0x2d605a803a8193 0xea05bc0b70075) (w 0x43401d40b38166 0x426084803a821b 0xd8a01dc0bb0075 0x97c21440bb9786)) (q (w 0x45e1518ae68227 0x632009c0850025 0x1ccc0e2418d9336 0xa8405382b484bf) (w 0x10a609988d08543 0xb9c14d839111cd 0x80c01f860285cf 0xaec1bd8099047e)))))) (q (q (q (q (q (w 0x14042828cf111a2 0x2ab418683630fe6 0x1ee655180788577 0xd1a3f9c08518cd) (w 0x1fcc42f86d51452 0x215c042885b0ca6 0x98c03b82948fe7 0xd1c01f85f1088a)) (q (w 0x6dc3f9830d10ae 0x194c2678923082a 0xd1e42b81f510b6 0x24bc646427f84fe) (w 0x266c633885f0dae 0x13744bd84cf8b52 0x1b7c35e47f390a6 0x145c2f5885510fb))) (q (q (w 0x1e8401c48af98ce 0x22bc42f81f5068e 0x16a437a8837060a 0x146442787f309ba) (w 0x215c428802f10a6 0x1a4c364403998ea 0x1b541a3c5010d9a 0x4cc1238bea8d27)) (q (w 0x141428086cd0d92 0x66a3d0c0390daa 0x216c32987ab04fe 0x217c3d0885510ae) (w 0x213a13fc85718ce 0x187c59d8975078a 0x9fc36b8a6b10b2 0x216c32987a110aa)))) (q (q (q (w 0x9fe42b8c6710be 0x21342fc82db0599 0x66a3d0c857037e 0x66e2f58591031a) (w 0x144440484cf0f41 0x6fc49285230a1a 0x147c427819b1042 0xe613f88570072)) (q (w 0x1aac58a82ff1721 0x106428687a1109e 0x6fc2d489250a22 0x66e410827f10ae) (w 0x20241818b59106d 0x289404286bd109a 0x215436f819b0bda 0x96a01cc27f0072))) (q (q (w 0x66e512899b0086 0x59a01cc6ad0071 0x1b0a13fc1750dca 0x16a43558917055a) (w 0x14364b38ab0899f 0x2d0c34e86e509a9 0x20da288c5e3051e 0x217c42688cd128a)) (q (w 0x178426486988f43 0x1fce31188168f57 0x2072404c74305c2 0x2026404883505c2) (w 0x1d0c31182db10d5 0x20d416d8870902f 0x14941364817902e 0x266c0d98d489043))))) (q (q (q (q (w 0x202464582e304da 0x212a427c835102e 0x213e41a884f05aa 0x2222428c62310f5) (w 0xb543de48538c46 0x1d3a42ac84f0e86 0x266c02181b304b6 0x215440b88091916)) (q (w 0x3164a280c4902f 0x202242bc623113d 0x213c40b826d018a 0x149442840c590aa) (w 0x205e11a869c9013 0x229a209c2a50825 0x1324223484f8c46 0x2166291885690ab))) (q (q (w 0x169242dc52110ad 0x1784404485f82a6 0x314359486b946a 0x134c40448718d7e) (w 0x1b94438828f0d46 0x216c51a886b0c3a 0x216e4a287f29013 0x17d213ec27d0765)) (q (w 0x9b2044c8090112 0x22635f80890d5a 0x134c5d743b3909e 0x1aba404c6e5051e) (w 0x2142427c0890d62 0x296433b486b8a32 0x134c4a38b6b0d32 0x10429988510bd6)))) (q (q (q (w 0x28d4370861d0fe6 0x213c13688530112 0x266c43545338d7e 0x213c1368853146a) (w 0x289429946778d7e 0x213c1368a350cee 0xc2c3f945338d7e 0x28d4370852f0d7a)) (q (w 0x1afc427826d10a6 0x17ac29588508a5f 0x28d429988570a5e 0x214c35f884f04da) (w 0x2d942f681b28a57 0x14be29387f28367 0x9b4295842f0366 0x14ae51a86bf109e))) (q (q (w 0xbfc2958b1510a1 0x1afc427826d146a 0x14ce0df87a48a57 0x28943a180c5019e) (w 0x28d41d9899b0fe6 0x1ef435f884f04da 0x26ec11240c58a56 0x31442883b30112)) (q (w 0x9b451a8a250e86 0x14ba062c6bf109e 0x147c42b8a35010a 0x8944b18742844b) (w 0xecc20c80891376 0x1ba2112c6bf1042 0x134c35186bd175a 0x187442c83b38bd6))))))) (q (q (q (q (w 0x89442880dd0112 0x1afc427826d146a 0x14ac36f88588a57 0x1afc427826d146a) (w 0x1b7c28b88568a57 0x1bd43de83050d7a 0x214c01785cf09ba 0x214451a85eb1376)) (q (w 0x9b429587f3044a 0x22635f8089109e 0x14be044852b10b5 0x1ef401680130e85) (w 0x3142fa8a350a5e 0x14ac3f9822510a2 0x1afc427826d0112 0xb5417088068113))) (q (q (w 0x896293883a818b 0x1402295c7711075 0x123602b859d091a 0x20e442185770f15) (w 0x6fc0de87fe8a5f 0xc1408b880a8b9f 0x268c43045f585a2 0x17ec58c46778816)) (q (w 0x85c405882309ae 0x2cd402b8af1189a 0x19dc59c8b768bf7 0xcc233bc4910912) (w 0x2cd42fd810b0712 0x2640fd43898cee 0x2ccc26b81b7047e 0x17d408b8ba9057a)))) (q (w 0xec1c481a9109a 0x102c20380570a0a 0x202c067852710c2 0x21a401789451872) (w 0x4cc02f0a02 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(4,17613853160288775911932482322849480708),(5,140754468692181),(6,91813382127638),(7,37782732261567253006385156),(8,13825851550),(9,75264524561031428564131993),(10,495452588020793385),(11,10940039319),(12,954870335467126933),(14,8892344063958369771673),(15,145140366901257),(19,6577365011),(20,292766964886396967),(21,9445746390017544257688),(22,68723839246377),(23,136904634491092),(26,68727060832347),(27,106663500767381),(28,16711630906),(29,959373385405841557),(30,12396644407632502292552),(32,11275534473),(33,13423149193),(34,131954281685163),(38,15089778950057228369924),(39,123157383282747),(43,13691617436),(51,14942214005766452543494),(52,1139541013624791229),(53,128657827389637),(54,139104932552885),(55,130306423488667),(56,1139541013624955061),(60,68723839246356),(61,13893107903),(63,35738154893329),(64,7584202769),(65,828750302970847368),(66,1121528813467279513),(67,76473745650155024704512103),(68,15704498285),(69,905329640121639065),(70,7584178250),(73,1270064574820999191),(74,34155954856781406968389701),(76,9187514497031061545024),(77,106663500800149),(78,8486403099397467734088),(79,873787398487720084),(84,4611938249146934468633),(87,10182836931263069331474),(88,10182981046451145187346),(89,873787398689071253),(90,873797844385079445),(91,959373384130699413),(92,959373384130732181),(93,139104932815041),(98,98966247514153),(99,116558635663509),(100,986394983572717723),(101,7416460405278793474071),(106,574473698879504697858763071641),(107,1085498367852109997),(108,16711901396),(109,981891931754954907),(111,139104932602043),(113,8043645199630836654133),(119,136905305038960),(121,1058472919582498986),(131,120410080534685),(132,873801142919995547),(134,873801142920011931),(135,10323081994847210336873694343757227993800720302084),(137,1157557611157397679),(138,31132459468392047690514436),(139,3959881753),(141,123156577083445),(144,292768064398032925),(145,13958435557536798704387263746931818500),(148,105563922063512),(149,128658296160306),(150,123158188458048),(156,131952670105653),(157,10625756950164750401559),(158,114907354636398),(162,1013431975908991127),(166,864794495098929322),(171,1135039062928982040),(172,1121523865665151157),(176,116561118437440),(177,68723436593193),(178,8265006138413305036892),(179,77380144655278988214927513),(180,596757225156414555084433989785),(187,1153045214363508937),(188,1008894837821505688),(189,1080961229026320552),(191,7248076835),(194,1139527817203523765),(196,1342132618984276011),(198,5050916748534385537701193484411033),(200,15436439719),(203,9187559529728867246192),(205,1121528813467476121),(209,1035933479894974566),(214,1135039062928982101),(215,76171182144862936817533125),(216,69521056804016736315047986),(217,75264524561030878875525273),(218,616564265748172723577484288193),(220,2292122759804694890095573882421252),(222,6912598057),(226,10847144907794660253730),(230,8523323606392395554974),(231,95668787273890),(232,4868370110340477774517897425895560),(233,126455515512999),(234,126455515504802),(236,99740549546281212878291010),(237,8634112177563251769382),(240,116560312934452),(242,117111679975577),(243,123160269275287),(244,68726657818665),(245,129758144454851),(246,140754468823227),(247,123158724870169),(248,126457259802649),(249,109961364119624),(250,16980582641),(251,77378779596215884843425952),(259,17780331217934466373546237974989029380),(265,67707705076186928181878920),(270,1153058409375244457),(271,1058459173606678686),(274,109963242799129),(275,138553095848031),(277,1342130966160039973),(278,1459212463790161989),(282,132507192058014),(292,140754468511931),(295,1121523865665151129),(296,30789681422383),(298,737844302162181460226912567322),(299,9187491964736991600776),(301,1121520015226642568),(302,633897842784581568847011946656),(303,14905428604010761609250),(304,136905305620592),(305,594281345041031373929825476744),(306,3578961118364319547421),(307,128657559036058),(310,1135043461243666541),(312,116561118240832),(313,508967238280536105),(315,18776927656597554358921924727409786884),(317,11215908654132681343016),(318,6166129837726239951291276721455136),(319,8892344059559786389657),(320,1071985916682657967),(321,959377234502000793),(322,68726725189715),(328,7084405511049885106344),(329,77378779596215884910428319),(330,594281343638898662748470952072),(331,77380587588830130530107572),(332,1058450378587398298),(336,382836758209134611),(348,126456722931775),(349,5132066190059984538305297040875673),(352,5192913425217062210271895998496928),(354,7121289988698977624212),(371,56629211340841),(377,5192920838652308857113610638590108),(378,8120705065),(379,130306423758996),(380,9187564039926101622920),(391,72846340749793457857699976),(392,74961259993876903796998308),(395,37783101322572609528414267),(404,139103993028781),(413,77380107905913727533719709),(414,8389533799),(415,14352008269599585910788),(416,4169256928723025199145),(417,418867204697006109),(419,140754468643009),(421,7181197362),(428,1541621604640814286542195166150660),(433,139104932937947),(436,6577414197),(443,139101912670389),(444,1139511872942481556),(446,1135012671898730676),(447,14228742341),(448,76171108344352201986490524),(449,1040442578087477443),(450,3320792278522405650501),(454,508942495779250208),(455,4362510367),(465,7416460405278793474198),(466,128658296160315),(468,13893099706),(470,1139541563380555949),(472,6166129837726239969305675230937120),(473,633900564638779330913478713496),(474,70125113998057619821199513),(475,98966248038457),(476,13423018069),(477,35738289086486),(478,8302034746648737341625),(480,1080992568865783920),(481,76169411023214439412703252),(482,1153058407294967977),(488,4611978783193049743380),(489,136352328220729),(496,954869236425367636),(498,30830375736082308503060484),(499,1080983765725798490),(503,105564391546937),(504,119860593516741),(511,1117009269243183173),(513,11953868503918762827842),(516,1135033558256959558),(518,112163609419970),(519,9445818463006825767088),(520,116561924366530),(521,7181320227),(527,62129789821002),(531,13624737991),(532,1139541013624758421),(533,1053937981793280162),(534,1135030266031145053),(537,1080962874736508985),(538,8707786551778684231817),(539,14315182367881767813124),(540,4868347825001402462585829095686164),(541,46857112416853251385123362696354562066),(550,68727060521013),(555,9298194946629509120124),(556,4362510358),(558,68727060734029),(561,959378883769442473),(562,932356736383549611),(565,119860459299015),(568,136905305522288),(569,46734814511125),(570,1486237360290619461),(573,569520125001560838488787304510),(574,309519165517848339061250588676),(576,309517352129172953714269405188),(578,68725181472797),(579,6044420523312590522178867751460883),(581,3323194890705046176260710890452920916756365330),(582,9445746397715535069340),(585,1067470222628659369),(589,8744810636617775857818),(590,122609372487854),(592,1044948926493917320),(593,855787295844196525),(594,8855500134100294574284),(595,8634121173223272161433),(597,131406270914757),(601,1116976278525190201),(608,1008889885857620021),(609,12396716465226540220488),(610,1117024657037189227),(615,4612194984565821554741),(618,123159329726664),(619,105564391800889),(620,72544109475047531433476232),(623,8892402629445357707420),(624,1080947481573720121),(632,3136320324288802889778),(633,122610177892549),(635,116559507824680),(637,1135039062929572052),(638,136352327213109),(645,76169411041232688092758165),(646,64379284643429644362915876),(648,596759038729724008855957414057),(661,109963243618356),(663,8855473088860077228084),(665,463901551501844502),(670,136354475868312),(680,128658296373316),(682,71636714043979869497786549),(685,8892389109849510027427),(686,981901279884894272),(695,1071986469458256035),(697,1080992565509857332),(699,98967321321529),(701,1947341606001797778061369811271684),(703,243202733820328651448662172066333514453707729506713604),(704,136354475212895),(715,139104932954337),(716,60755643707602818621972628),(717,70126220802706440843501704),(731,927847638929727662),(732,14631469139),(740,3800475174584101257238),(741,6913015887),(742,119859653066815),(743,31133197441752082361221124),(744,131407411994782),(746,9445854468161928601775),(747,12684599404),(751,136905304703000),(754,869298094726267039),(755,68725986730013),(761,16644636824),(764,12886425663),(769,13624737989),(771,1135039062928982113),(777,131957436235935),(784,9187564039377084031169),(791,1076465876675813546),(794,981901278274281512),(797,14647012060140618694660),(800,139104395731117),(801,138554573168874),(802,140754468479163),(808,62129655603280),(812,119856968769626),(815,4371098521531178939372024675463569899434147846),(821,1058449279075770522),(824,1008911882130751584),(825,112161730027669),(828,918840439607877786),(833,76473265913203121821540508),(835,128653061865569),(836,136352327729215),(838,1085497817425494176),(839,8043735271625733152808),(840,954862088324022309),(841,1139547610023633089),(843,64382716354895829030830232),(858,9298140914426814365720),(859,119988913160046747628650500),(860,1135039062929375304),(861,129758144356522),(867,1121520015763841193),(869,8818588616709818097800),(872,1139540463197888700),(873,123159932780617),(884,77379812780538091726774408),(888,14351864145614343290884),(889,14315015698961427202052),(890,6577340469),(891,1769969080590188548),(892,14647012050793696116740),(893,14794586003383372529668),(894,14942159955973048942596),(895,14794631044877875544068),(896,15089787958356128956422),(898,35738087759904),(899,1541621601013594069809542570573828),(900,14610163604140780027908),(901,3186983),(902,14942204997467551956996),(903,3186987),(904,14351918195407746891782),(905,35738289086502),(906,3252501),(907,132507192090782),(909,98959805005829),(911,3186971),(912,3219739),(915,3136239259495308869657),(917,1121499673456255129),(919,1035920281661481000),(922,959372836052836505),(924,136355146301539),(931,105565197107257),(932,72846082535912671599263897),(934,864793386795024406),(935,15034122440),(937,126458467762271),(938,3187019),(944,6912884789),(945,136901278089267),(946,109962438311976),(947,1085491220154286273),(948,1008908583193346088),(949,9150449850652828827709),(953,138553498501241),(954,1153045214564720793),(956,8389140525),(957,129758144315567),(958,14295851208),(959,1062978720179380399),(961,8855491103258585759785),(963,2398355983549021437997),(967,128658297233516),(969,136905305702619),(970,68726389317673),(972,70124486732196270763696264),(974,139103993340097),(976,76170185813490431580536890),(978,30789882658838),(980,130857655943341),(981,77380144857966264375173321),(982,1121524965176991913),(984,1053968771675185248),(985,8670956120073295003800),(987,1053962723623772332),(988,117106377498677),(991,1121522765750771865),(993,9298240007917838893258),(995,31132717844425513029992452),(996,136354475704372),(998,16644833432),(1000,76171182144862936817508547),(1002,59380205002793),(1004,68726725238869),(1006,6577365045),(1008,292768064599400474),(1009,423388948615307290),(1012,14295834819),(1014,4161183769),(1015,8120606761),(1018,7382818883),(1019,4337609289781773694416105118172485203578109956),(1021,959370086870974617),(1023,255043153442833061453379010564),(1025,70124486750212318741995656),(1028,8892393616748611903657),(1035,72846488539946319787458718),(1047,6912958517),(1066,8892375592454497812616),(1071,9445746390015396798615),(1086,1121528813937500344),(1090,117104901005353),(1117,16644833492),(1119,15034024057),(1120,117111143178393),(1122,14462598659850004201478),(1123,1582191371073917402547305542893572),(1125,986402131136774339),(1126,68726725025845),(1127,68727060570165),(1128,139104127639708),(1131,62129588150313),(1133,16644735128),(1134,14499483139698522718212),(1135,1085491219013312672),(1136,71637525696214962529476771),(1137,1071985916615409820),(1138,633898146602654634422681567400),(1140,34088618967065),(1141,869298094726176922),(1143,986391685037809818),(1144,1135039062929571936),(1147,68726859587658),(1148,62129789820970),(1149,1071985917487964323),(1152,7248601124),(1153,3557105684),(1154,562982392772861988),(1155,103366643802266),(1156,13221372011),(1157,68725987041340),(1158,139101912703165),(1160,14295867587),(1161,68725651284027),(1164,122608432963758),(1165,14295867593),(1166,139104396091548),(1167,7821833863503108276229),(1168,113262516822174),(1169,7584145446),(1170,6912786470),(1172,7584145478),(1173,7584145481),(1174,5503361059),(1175,140754468479157),(1177,8389533788),(1178,983045),(1179,562984042241630234),(1180,869297544769216676),(1182,68727060570171),(1185,136905372803077),(1186,14295670937),(1189,16980517057),(1190,139104932602037),(1191,1117025214779031651),(1193,1744965),(1194,68725651284021),(1195,8389484636),(1197,1062978717293699247),(1198,7584178244),(1199,8389484604),(1200,138554573168797),(1202,1342104577746755623),(1204,68726725288021),(1206,4362559513),(1207,1751945887061426180),(1208,7181492262),(1209,508966138030923824),(1210,508967238280945737),(1211,8301904129062719357064),(1214,1135039062929211444),(1215,7181082669),(1216,16980475965),(1218,508967238280683561),(1219,126458871316579),(1220,252230719546662932),(1221,6912811049),(1224,60480052543529),(1226,1071986469458370723),(1229,1121528811856863385),(1230,8855500134100697309386),(1231,68725651234869),(1232,3959881750),(1233,7382818889),(1234,6912884786),(1235,6912958514),(1236,116558433779735),(1237,68727060938832),(1238,139104060137653),(1239,1121502422638174372),(1240,270248416993779748),(1241,14295736477),(1242,68725584339004),(1244,128656686538949),(1245,15705358435),(1247,9298240007367009075354),(1249,60480052314163),(1250,8560194582591139291289),(1251,131957302050973),(1252,4027015194),(1253,11953976594708134690852),(1254,1071985916682657962),(1255,7382818854),(1256,1085498367852257482),(1257,72846562326919315621159088),(1259,270246767524782099),(1261,68727060938800),(1262,68726725288027),(1264,129207717552335),(1265,14228717689),(1266,8301940162808614428822),(1267,7121298999197035692195),(1268,8855509141296394911912),(1269,842268249215500451),(1270,1058450378654703779),(1271,8560118009301033877541),(1272,1013431975708008608),(1274,123709756498079),(1276,116560313409685),(1278,9445818464106941358256),(1281,7248601156),(1282,8892344075503443386521),(1285,1058450378654703789),(1286,132507057873052),(1287,9445818456959444689056),(1290,8855513642150397698250),(1292,7416419872882147139732),(1293,1080990364607684632),(1295,77378373745326615895974041),(1296,1135039062929473620),(1297,1153045213625196697),(1298,136905372475561),(1299,129207516225743),(1300,1153058407294771353),(1304,139104396083425),(1305,1080995317645312223),(1307,7248633924),(1308,918838790139060378),(1309,116561655562324),(1310,68726054101069),(1314,1058468521871622306),(1315,1085498367852232860),(1316,8892402629444485013660),(1317,131403384914083),(1318,1135017065582485575),(1320,92369178271801),(1322,8389042221),(1324,1044957722989633672),(1325,9150593986731625611357),(1326,34088820342822),(1327,15034171487),(1328,98967321780281),(1329,900818892795732019),(1332,58830784970802),(1333,140754468823233),(1334,563003285439995957),(1337,138553499222140),(1341,569483248557709473859642834972),(1342,15121510078609214046209153087049875460),(1343,6577340475),(1344,6912884795),(1345,1135033558256730162),(1347,9445872512797410001002),(1350,6577414194),(1351,105563317805113),(1353,123159531028576),(1354,11476992165),(1356,486421748863377444),(1357,2398342472750139326484),(1358,562984042241630250),(1361,1744917),(1362,14647124667723489001476),(1363,14351949740946371952644),(1364,959299709737279538),(1365,104466155413658),(1366,14295474329),(1368,59378191736873),(1369,62129789739085),(1370,1153054010859135136),(1371,126457663250629),(1373,59379332751396),(1374,102266125508775),(1375,1008905280698359860),(1377,1080992565509873716),(1378,1080990366486618164),(1379,128654940856372),(1382,14647097636781016793092),(1383,1117021365884354671),(1384,959299709535928356),(1385,14698496159),(1386,9187564030580252770440),(1387,954862085169905721),(1388,756688304107593768),(1389,8389091373),(1391,98966449619093),(1392,138551887888481),(1393,423388398255448090),(1396,562982392571445274),(1397,72544109475046431921832072),(1401,16644833480),(1403,1751954682080706564),(1405,900818889641361465),(1409,139103321989308),(1410,869299194237984938),(1411,1139516821349032106),(1412,991273),(1413,62129655603248),(1415,1139513522209980564),(1417,68724644552745),(1418,1121528811856863416),(1421,130305551278274),(1423,8043739782374401204373),(1424,4362485785),(1425,884741),(1426,1085491218744877215),(1428,140754468823221),(1430,59928887050277),(1433,1067465274222354596),(1434,112162871140533),(1435,918837140670292132),(1441,77380144857966264442167465),(1442,8560325192478562525320),(1443,8389402701),(1444,8389484580),(1448,68725181423645),(1451,68726725025851),(1452,4362510361),(1455,32989107363860),(1456,101167217483883),(1457,116561924382917),(1458,1121528813937238169),(1459,4362510374),(1460,68726724976693),(1465,71637525768281353465749659),(1466,70124745022643199228035208),(1479,779216205366214819),(1480,12483723315),(1483,855786745148817573),(1484,1004412131129745566),(1485,70126220762172394527023240),(1488,864788446912536744),(1491,873787398823288983),(1492,3959734294),(1493,116560312737844),(1496,129758010237141),(1497,12886376569),(1498,10773362438398252736549),(1499,72846562344937564031951017),(1500,1121502422168313908),(1501,72845197051658138817970329),(1502,1053968768722395188),(1504,14698406047),(1505,139104932946113),(1507,8707921659766498492578),(1508,56629412667433),(1509,1139541563380416668),(1512,103915929772194),(1514,139104395993275),(1515,1085491219281576092),(1516,139101912670395),(1517,112163139592379),(1522,846777897163497635),(1524,1058467972921122988),(1526,112163139592373),(1529,72846562344937562890952873),(1531,8670956115124821655739),(1533,633898146676441610717519790248),(1534,9445818463005819003055),(1536,126456722907200),(1538,128657558904986),(1540,1153045213423902880),(1541,1135019818724311220),(1542,9298194960917522522197),(1543,1269911),(1546,8892402629446632571036),(1547,986391134141128853),(1550,139104060276923),(1551,15034122392),(1552,139104396075233),(1553,139104060276917),(1556,35738289111057),(1558,8892393610151810646217),(1559,9335169525961855860923),(1561,8670956115125022998715),(1563,8486285993711320203427),(1564,14295670941),(1565,7584145449),(1566,1135039062929113212),(1571,1121499673456353444),(1572,136355079856297),(1574,1121499673456353443),(1576,959372836119945369),(1577,9150666026737168875640),(1580,139104060276929),(1581,131955623329875),(1589,77379554359467530467483801),(1591,72846562344933714600403120),(1592,71335294173751263377039523),(1593,129758144225455),(1598,8892393622247377756318),(1599,846776247090618516),(1601,860290344910356643),(1602,117270416530940167951876100),(1603,12886147193),(1605,138554573144173),(1608,136352864862328),(1610,1135035764394229884),(1611,1135043461647220856),(1613,131957099831356),(1614,1153058409375244441),(1615,109964048375872),(1616,136353670561912),(1617,954852741670437013),(1619,1071985916615434396),(1620,122608030015637),(1622,864793395117137981),(1623,1116991671687913513),(1625,13423018105),(1629,1135006072345428030),(1630,1135039062929309760),(1631,8707723493685574607012),(1632,1058449279075852442),(1633,1121502422705283220),(1634,131957100691567),(1637,8486367067301511233638),(1639,136354475974837),(1640,9445782428162425692357),(1641,11275534457),(1642,1085491218744877209),(1643,138553498730620),(1646,544968543817842708),(1648,1062978718233108643),(1649,113811936993429),(1650,1053962722549907605),(1651,6641584531752889368628),(1652,1135039061720621140),(1653,120410080755861),(1656,120410819084474),(1657,9445782428162425790665),(1658,1058448727910678691),(1659,98966247841844),(1661,918833841128644764),(1662,9335110950575706284185),(1663,8301940156211544694937),(1664,139103993036956),(1665,986405429940093114),(1666,92362533806097),(1667,15906545869),(1670,138552693424252),(1671,58337681405931763935813792),(1673,1080994218401947820),(1674,860288694569083016),(1675,860288694636191880),(1676,14228652153),(1677,76171182144862937220243660),(1678,1153045214564442265),(1679,126455917600820),(1682,8892344068356080902325),(1692,126458065911910),(1701,1135039055815106663),(1704,109963243167796)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2473764 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe260588007090d 0x9761b8825d0579 0x42243c11111dd 0x241c2ab85590952) (w 0xfec2e04487890e 0x12a6331861687f7 0x140a2fac02d10d1 0x352c45645fb817e)) (q (w 0x1a8e3568cc48cef 0xdda3a1c06d0071 0x140436685970922 0x92414b45978daa) (w 0x92636a86930a02 0x17ac02086ad0dd1 0x2fea14bc4d30dbe 0x1ba655b8077095e))) (q (q (w 0x1ba417c80e50a09 0x1ab414b86bd09a6 0x2b52374c6df0bd6 0x134c374850701ca) (w 0xa5c2f586df0d7a 0x2b5407385a681cb 0x134c2f586bd052e 0x2d8c17c45078dbe)) (q (w 0x1b7c35e8ab501ce 0x141c07282970bd6 0x15424888e481cb 0x1b7c269850701ca) (w 0x1ab45a240e58bd6 0x115c5ab8cbc81cf 0x2dcc06d42978072 0x320c3d480730136)))) (q (q (q (w 0xcbc317814d0666 0x8ec12382c3052e 0x190c3258051048a 0x2c01740db8c3a) (w 0xa5e52586748017 0x169c4bb843d0085 0x302c11f80570266 0xc2c0ba83db07ae)) (q (w 0x5dc0084457849e 0x17940ba80c7163e 0xb0454a8cc30666 0xbfc4d785d506b6) (w 0xa4e0b682928583 0x140405f88d10d05 0x25b443645078a0a 0x1ab427d45d59032))) (q (q (w 0x177a341c94d09f7 0x303436046e98a3a 0x2a0c3b8c33d0c52 0x288401c82a30dd2) (w 0xbc49785b90582 0xb0634186e30d5a 0x1d4c2c1833d1135 0xd4c3624683805e)) (q (w 0x28f40de87110de6 0x16a42c385850ace 0x225c45b88a90f2a 0x1f2c3cb87f91062) (w 0xb0465e802f0d06 0x1dc433b45859442 0x3dc3f145879442 0x1d7438888dd0ad2))))) (q (q (q (q (w 0x18b424c803d0eb6 0x26140de867f0c56 0x226c456840904f2 0x1e7c3e98801106a) (w 0x161423885870ee2 0x10bc0178cbd1442 0x13ec35685910582 0x185c10a8c148583)) (q (w 0x4cc02b42158cce 0x11a404f42438486 0x154a083c133020e 0x30ca24ccad30b1a) (w 0x15a61cf877b08c2 0x1ada2c2c11111d5 0x1aac3d1876d0b5a 0x6245744587853a))) (q (q (w 0x161c39187370206 0x2da402d8059008e 0xada2c3c29d0d56 0x1aac2c380a70b76) (w 0xa741a2856716d2 0x1faa2c3c99f09b6 0x161e2c3862b8a0a 0x1aaa341c5e31685)) (q (w 0x28466e46b78a86 0x161e1a2829d0b0e 0x1cde0cd82d70fad 0x46e39b8a250235) (w 0x341239bc44d0ff1 0x1cdc08d8905144a 0x1c1208dc5870ffa 0x1f608d87e500fa)))) (q (q (q (w 0xacc17488cf0bbd 0x18a43e5833e8237 0x2a8c08d433f8b76 0x177a08dc29d068a) (w 0x46c467888b0e4e 0x22208dc29d068a 0x21435a45878bfa 0xd1435f80e31122)) (q (w 0x38c254802e81c7 0x13b45368727136a 0x38e1d58345053a 0x141405082d30565) (w 0x220a254c345053a 0x221c01785a90d6e 0x22407186ad0952 0x2a7449b82050236))) (q (q (w 0x23341c589550c3a 0xbb440740e3853a 0x1a4434784571362 0x150c18f8a25070e) (w 0xa741558315085a 0x1b8426e83450d7e 0x46e26e888b133e 0xbb60cf8473056d)) (q (w 0x225c1768a250c69 0x1aac2ae811b1106 0xd1414e833d0b52 0x26d4449411b81c6) (w 0x1ab41a2811b110e 0x18408140d981b2 0x275c176c22b0237 0xe5c16b8a9d120a)))))) (q (q (q (q (q (w 0x1bfc39d87251392 0x1e5c48585750e1a 0x29544af88a10bbe 0x2da43628483089a) (w 0x2682239c07d068a 0x25c17644a985ae 0x9541cb8a7f153a 0x1c3437f873b0e4a)) (q (w 0xa7401181990b76 0x120c2f3890b00fa 0xd143628a550bfa 0x36414e8ad116d2) (w 0xbb65b48089068a 0x13760cf8a251055 0x20ac2f68b650981 0x219c26e89b105aa))) (q (q (w 0x38c1a2847305da 0xaac0628ad885db 0x28940cd8aa9018b 0xbb406c8345053a) (w 0x2143a38aa888e7 0x58c41144c18556 0x11cc1a2829d0982 0x58e17680d901c6)) (q (w 0x58c071844d10d9 0x14045d884aa81c7 0x326c30e86190c2e 0xe5c54e820516d2) (w 0x58c1a282d10d7a 0xbb407186e301b2 0x3641a2829d1552 0x2a940c08ae881b3)))) (q (q (q (w 0x1e6c46340e38a86 0x161c5b441638f9e 0x8ae1158a9c85db 0x2da414e80e31659) (w 0x622071c3450d8a 0x4fc54e89370236 0x13d405386ab0206 0xd143628b69053a)) (q (w 0xe2412a856716a2 0x1c34392871d0e76 0xa7452a892d0dfe 0x2da4241802100fa) (w 0xadc1a286c5024a 0x2da404485fd068a 0x2bdc64240a7853a 0x29c17880a30f9e))) (q (q (w 0x26c406c807d0d56 0x4945b484830042 0xa741a282b70d8a 0x1c7452a86fe814f) (w 0x1b145b4848300fa 0x384058411b868a 0x29c27a80910236 0x1b1409280211362)) (q (w 0x8614e8345056e 0x1f42b680e30e11 0xd1436284830046 0x2460108b690466) (w 0x150c00282ed04a9 0xacc27a857b0122 0x8cc386873b0b22 0x2da424185bb0d56))))) (q (q (q (q (w 0x8401183450d8a 0xd0c053c29d00fa 0x3861a286c505b2 0xacc0558aa31119) (w 0xa7406c80e11036 0x38440d82d7068a 0x24c25440ab81b2 0x1f437f87251392)) (q (w 0xd1436284830466 0x179c010802316d2 0x206c52d88a30a7e 0x36405583450d8a) (w 0x2a429d857a8127 0x8c03e829d05e2 0x1b1424180210466 0xe24054cb69068a))) (q (q (w 0x1bfc386871d0e76 0x13b416c82b30686 0x8cc011807d053a 0xd1436284830042) (w 0x2242fe853f0126 0x2a440740e196d2 0x15c429a88128237 0x2ac36280e10236)) (q (w 0x38629f8093068a 0x10b427680a91021 0x2a61a286bf0d8a 0x2a448587c10121) (w 0xd14055809301c2 0x1bcc0cc833e8127 0x8c03e829d0bce 0x1b1424180210466)))) (q (q (q (w 0x1bf2054cb69068a 0x1aac39d84e709ca 0x8c4af85bb04aa 0x2ba40c080ab8466) (w 0x1f414e857b023e 0x120c01082330046 0x1f2c5b483450d8a 0x316c35540e1889a)) (q (w 0x2a407084ed0b76 0x113414e87cb0122 0x2a9a054cb690042 0x150c2bd810300be) (w 0x2a7449b8181012e 0x1aac5308167070e 0x1b940ba85bb014e 0x24c14e82ab0b22))) (q (q (w 0x1bfc39286f30152 0x1b14241823300fa 0x840118b69068a 0x242c4af848a814f) (w 0xc02f80050f82 0x18409f822a8007 0x257c12a80970206 0x1cec37f8725053a)) (q (w 0x120c03e80230e1a 0x2da411983450d8a 0xe6408140058042 0x1c0c0831d0646) (w 0x1aac0018091000a 0x1c9439d80a70b76 0x1f414e86ff0e1a 0x120c01082330046))))))) (q (q (q (q (q (q (w 0xe5b483450d8a 0x1b1400182d90685 0xe1c1794003868a 0xc7c16886e502ea) (w 0x15d408f83431146 0xa7415583150232 0x113445a83450d7e 0x14355405f81b2)) (q (w 0x1f3c14e85bb01c6 0x8c03e870901b2 0x1b1424180210466 0x2a740c08b69068a) (w 0xd14362805f072e 0xe00180930042 0x1aac02fc5430009 0x24dc0c0811f0b76))) (q (q (w 0xa74437838b153a 0x2da41a286c50042 0x17a030c0d90006 0x8454e89370302) (w 0x10ea02fc3450d8a 0x1ed40488005000e 0x1aac02f83990716 0xa7437f85bb0e4a)) (q (w 0x84119802300fa 0x2da41a286c50906 0x1ed405540058006 0xd0c57482eb0302) (w 0x8414e8005023e 0xd1400186c516d2 0x127c1f8400380c2 0x2dc3cc8056800b)))) (q (q (q (w 0x17c41868aad007e 0x65419b8c468043 0x15a011c5bf0d86 0x42c243405f9236) (w 0xd4c318870c80c3 0x1c3203ec6c50d82 0x1f603e856d0ad6 0x26fa048c2fb1271)) (q (w 0xbf43a440939982 0x29e01d8504812f 0x14a43f580c10fad 0x147c3f840a98a36) (w 0x38628b87ea8157 0x1ff2071c6ad0ff9 0x46e35681039612 0x47e16d83911851))) (q (q (w 0x1f5a092c2ff1629 0x10c055825b0a4e 0x1f940eb81250fce 0x66c3f840ab823e) (w 0x1f9c293851f0fae 0x1f5c06787a4827f 0xb540df813f1336 0x11c025811b14f6)) (q (w 0x16402d804900ba 0x47c3f280ab0fbe 0x46c19e8a7a8157 0x12402e80470096) (w 0x2ac3fc805900b6 0x20632980808157 0x2ac40081f50ff2 0x11c025811b14f6))))) (q (q (q (q (w 0x16402d804900ba 0xb643ef40ab8206 0x14943eb87e70116 0x40e05587db0a52) (w 0x1f7c28d80a90c55 0x2a608187e505d6 0x1aca081c10900ad 0xc1c5dd40a98152)) (q (w 0x20c0a987748213 0xfc183817513ca 0x42614781088237 0x1fe2071c0a901c5) (w 0x148c3f8411f867a 0x38c0408a7a827f 0x12402e80470096 0x1fe4040c05900b6))) (q (q (w 0x2a43fe81f502cf 0xd3c169807e8313 0x1fe3ef81891002 0x1fe451287e5128a) (w 0x1ff405587db0102 0x3863eb80e10152 0x3843f88085023d 0x1ff405587db0fae)) (q (w 0x12c0718a7b0152 0x16c024805d008e 0x11e0c4880100b2 0x2ac3ed85ed02cd) (w 0x1fa024c0a90ffa 0x289443e87e50606 0x2ac3ed80810ff2 0x4fc05487fd0092)))) (q (q (q (w 0x17640e84047808e 0x12e64f88628093 0x80410181c917a1 0x17bc5a140598796) (w 0x17636d8a6a80b7 0x434082845f00ad 0x18ea03fc2230436 0x25143d34081854a)) (q (w 0xcc01889248153 0x4bc0da802a8063 0x14142698ab502ee 0x2a015c6df005e) (w 0x1ab43e2400b8daa 0x146c3e740318062 0x1f3a019c7bb0062 0x28da055c0310a52))) (q (q (w 0x1acc3e740e192a6 0x2ac05440e38062 0xb643d740338066 0x38c01887cf0066) (w 0x22c14184f68063 0x159c499403385c6 0xce01986b28153 0x22aa055c25902f5)) (q (w 0x2172071c85d1502 0x149c2ef411f8546 0x4fe1ad85e4825f 0x3274078868510bd) (w 0x59e0b586df060a 0x142c04e89a31995 0x5540a9814f01d6 0x1abc021825b02d6)))))) (q (q (q (q (q (w 0x20e44818822813b 0x20b42fa88ac82ef 0x2742d0417b9086 0x7d4326816b02ce) (w 0x163a04ec0430dbe 0x266c07241678962 0x320c1974189810a 0x27438b41d1829a)) (q (w 0x6241d9409d8d5a 0x8ce00d8b1a8457 0x18212ac32900ad 0x18f4037406186d6) (w 0x1404301899d0ab2 0x1ab401781f506c6 0x346c2338a1480df 0x30cc1cf83a10022))) (q (q (w 0x232c04d42598d5a 0x12b424888fb0a12 0x2fa44ce84991466 0x96402a84610ab2) (w 0x1ae212cc6ad005e 0x1bc35688f10a3e 0xb8e56f84868507 0x224356878f005d)) (q (w 0x268a037c06f15c2 0x1bc44e88770f62 0x26cc243406f8d5a 0xbc06b8c150216) (w 0x1df401742ed8d5a 0x8cc52242f38d5a 0x12642a986151a06 0x1ab401782ed05e6)))) (q (q (q (w 0x1262119c06f0506 0x1bc119866505e6 0x26e424c406f8506 0xa0e3df8cd68467) (w 0x221441a818d19ad 0xbc45682831096 0x1e4c2f583630d5a 0xb8c282428380de)) (q (w 0x2243618337195a 0xb8e356802f0506 0x4426486cb0d41 0x2f6c2c2817903ee) (w 0x2894020804f0072 0x154171828d0dc2 0x1ab401787b700a2 0x7de03787930bd6))) (q (q (w 0x32434e824513d5 0xb8e2648421095e 0x32410b8b9713d5 0x2aac171843f080e) (w 0x132403d81d30522 0x17ac356802f00ee 0x1ec119850080f7 0x6344cd804f0f42)) (q (w 0x17ac3db836303ee 0x1bc14180890f26 0x74203dc6ad005e 0x26c59a82170352) (w 0x1414602840719ca 0xbc3db80550a02 0x494037807b0d5a 0x1ee037879300f6))))) (q (q (q (q (w 0xbfc58a80bb04b1 0x20b419e8830824b 0x30f4356811705c2 0x55c03d81250072) (w 0x1bc17f8b150f7e 0x246c23180bb0d5a 0x45e356802f00de 0x98c06c803f1975)) (q (w 0x33ac01c8467072e 0x17c4280850504b2 0x1ec51281171772 0x2ec356802f00de) (w 0x121c4cd8ade824b 0xe45ed850504b2 0x2ec08b8125009e 0xbc037891b00f6))) (q (q (w 0x2f0428540bb8d5a 0xe417687170222 0x2ec03d81f5009e 0x13e356802f0a0a) (w 0x25f461e80791979 0x1860308254822f 0x1ab466588850ed1 0x13c08b80610a5e)) (q (w 0x246c03d85050142 0x2ec356802f00de 0x25f40c68cf6809f 0x1bca08bc5f11082) (w 0x18cc00785e70fee 0x1b0c3b788150c62 0xc41a7829b0a46 0x49627686ad008e)))) (q (q (q (w 0x4b40928b591025 0x17c40c68cd70e8e 0x1bc05d804f022e 0x181a08bc6ad005e) (w 0x45c47886ed1452 0x13c05d86ad00de 0x4dc38d8114822f 0xb24163847b0872)) (q (w 0x1d1c56f85570b1a 0x17e467582bb08ce 0x141403080a11722 0x1ec027811703ea) (w 0x1ab4017806f1236 0x308a027c0470176 0x144c53f406180e2 0xb7440a85a90ba6))) (q (q (w 0xa8c16382cf0132 0xe42fc864d036e 0x8642ad856f171e 0x30c01d8057141a) (w 0x1efc2808505080e 0x1ec48d80610dda 0x13c18186bd0176 0x1ab4017806f0be2)) (q (w 0x26630388f080e3 0x8640d48215186d 0x30c01d8057141a 0x2642808505080e) (w 0x13c3df806100e2 0xbc037807b1236 0x1c5c523404f8d5a 0x1ecc3018c3915a6)))))))) (q (q (q (q (q (q (q (w 0x278455b804105f2 0x186356802f0a02 0x2ab40c4809d09bd 0x1ab4017850100c2) (w 0xac18187b280c3 0x18404285ed10fa 0x26a015c6ad005e 0x11842858243052e)) (q (w 0x31cc4ad85690c2e 0x141400581eb133a 0x27d400882210056 0x18635689e1005e) (w 0x2fdc5b9826b0f85 0x124402b82470126 0x441108c1700c2 0x25f409c803913ea))) (q (q (w 0xbc28085050016 0x13c01586ad13c2 0xaf417f80da80df 0x124402b8247048a) (w 0xa5c2b740718d5a 0xec23080570352 0x30e403881eb133a 0x1404282800b00de)) (q (w 0xac35689e1005e 0xa5c1c0406f809e 0x11840d38c4d166e 0x7ac4ce81590076) (w 0x2784282800b1762 0x1ab40178c390056 0x33ec59940718606 0x30e418180710922)))) (q (q (q (w 0x1c6356802f0a02 0x8456f84870785 0x2840d787d10d8e 0x1bc038897d0a0a) (w 0x12443258241048e 0x1ab4005802f0a02 0x33c2010c04f0056 0x19d4307826b17ee)) (q (w 0x124432582470042 0x278401785010016 0x86027802b0d5a 0x1b1c65e82d31535) (w 0x267403086030072 0x1c44be829b0042 0x1404005802b00de 0xbc02785050142))) (q (q (w 0x2242a840218d5a 0xfdc00587ad192a 0xbc02785010042 0x11c103400b8d5a) (w 0x11c37940218062 0xbe02388dc8057 0x132027c0470e11 0x11c386404d808e)) (q (w 0x1be02386fe80c3 0x19e018804700cd 0x1c601880470e01 0x1ee02380310e21) (w 0x24e01880471189 0x1be204cc0310de1 0xc437d409b8062 0x2ee01886fc813b))))) (q (q (q (q (w 0x1bda06dc0470af5 0x11c23e41158062 0x4960188acc822f 0x2bda096c0311549) (w 0x11c53e41398062 0x11c32f418d8062 0x11c1ac41d18062 0xc4023827683a7)) (q (w 0x3e023800e83d7 0x1c1a0fbc0470f8d 0xc44b74207808e 0x11c01881b8842b) (w 0x11c01884808373 0x48e0238122842f 0x43a119c047086d 0x1ffa087c031008e))) (q (q (w 0x11c2bf4243808e 0x11c2e742558062 0x58e023816284b3 0x202023c04700f9) (w 0x293420440318062 0x1ae203ec8ad0cee 0x1b8c1e286931346 0x194c09740818d5a)) (q (w 0xf1434986b90102 0x1402040c6ad0dc6 0x4f42ce412f835e 0x4bc326861302ce) (w 0xf1403e80811152 0x1b8c00586930d5a 0x20c43978834825f 0x1a4c356812f027b)))) (q (q (q (w 0x14042798cd0825f 0x184c0b38cf284d7 0x1a4c371826b0f86 0x17dc48d86ad0016) (w 0x75c37186bd0d5a 0x85c4be412f825e 0x1f404088a70046 0x26ec27685910bee)) (q (w 0x1b8c35e86ad1646 0x8e09786931916 0x229c5b081e912f9 0x32541e0872f1322) (w 0x26ec35180230d8e 0x8e3568693025e 0xad402780a30135 0xd5c1aa819f1626))) (q (q (w 0x1f5454c85af0b5a 0x22a44568629033e 0x33c14d85330f22 0x25f4168830b02ae) (w 0x8c34982ff0d5a 0xc2434986ad027a 0x10a412440238046 0x1b542cb86c90d9a)) (q (w 0x341c02b407d8a0a 0x22b44d3889a8103 0xec0d489ea8137 0x6dc35c805f080e) (w 0xb7416680390a4e 0x25140ab80cf12da 0x32f41c88c390a0a 0x1404011807d0d5a)))))) (q (q (q (q (q (w 0x2841e8809a8147 0x25f414d82d30a0a 0x8c03e8cbd0146 0x212a011c00b0d5a) (w 0x1f6456889b105e 0x2a34042818914c5 0x20fc4218d1f100e 0x33c0fa807d00f2)) (q (w 0x28e1dd884a8137 0xb32097cbb50b81 0x20ec09781890e8e 0x145402384190e5a) (w 0x1ddc68f84e30ef2 0x28c22c883f1086 0xe441d581f50136 0x160c03c883e808f))) (q (q (w 0x11e0fa8047044e 0xcdc1c383310071 0xa6c15982c91342 0x33c4c488048137) (w 0x28e062829b0136 0x89204dc0cf0135 0xb345c883870d2e 0x33c17081bf0596)) (q (w 0x28c4218807103e 0x1ab401180a1144a 0x202a051c50515be 0x28c41c87470136) (w 0x1414050804715be 0x2c011850107ee 0x66c0bb409b8d5a 0x284023809b010a)))) (q (q (q (w 0x8c28083f70a0a 0x39a023c6ad0016 0x134c17c89d3095e 0x6fc412409b8bd6) (w 0xa6c06782cb0a4e 0x20344c588048147 0x90a051c0c50146 0x21d43c08391037a)) (q (w 0x135c005898b10c2 0x8c0728047128a 0x25140728765037e 0x21f2062c023008e) (w 0x1d92073c5ed0606 0x3140ac85eb128a 0x4be011804701ce 0x5b41e4840f0b1d))) (q (q (w 0xdb446f848d0102 0x8c36f800b17da 0x262c097413d9872 0x2c7c199803882af) (w 0xf741c3814714ba 0xb840ef826f07aa 0x65454a8157101a 0x6fc09e8cc3057a)) (q (w 0x56417f85eb025e 0x1b7c4a2800b018a 0x316011804701ce 0x20540ac85eb03e1) (w 0x8c02380c5128a 0x3940f8412f8d5a 0x39c0628815025e 0x8c3568047128a))))) (q (q (q (q (w 0xa6c2dc89a48047 0x1bd441d40479756 0x7d40bd85a9008e 0x2c01185b90d5a) (w 0x209428c8826808f 0x2192073c2e7018b 0x16a414d80e7151a 0x21a40dc882c81cf)) (q (w 0x4be2dc8791110e 0x11c077852f01ce 0x11e011800b0d5a 0x31432982db0029) (w 0x3bc69c804b0722 0x39e4a18258802b 0x220a09ec07b0055 0xb6c07388750a32))) (q (q (w 0x316025800b018a 0x34e406283910095 0xc1400a86df0d7a 0x5601186ad008e) (w 0x11e01186ad1a71 0x1bd453f87431075 0x1ab428c86b90b52 0x11c00580230b72)) (q (w 0x269a025c015010a 0x220c43984191386 0x194c00580230096 0x5404280ef008e) (w 0x8c1dc8a3a802b 0x1dc44564015802a 0x221c28e881501de 0x229a023c6ad0016)))) (q (q (q (w 0x4bc46b88431652 0x11c36a8a29105a 0x147440a818901de 0x8c356888710d2) (w 0xe2023c0150016 0x1ab40368b29074a 0x2c025c0230b72 0x43c04a40c58daa)) (q (w 0x1e0c4918a030b06 0x9c14d87770ae6 0x194c2dc89bb0d56 0x7b45c889a4804f) (w 0x8c2dc86ad004e 0x1b540fa80470016 0x9e0fa86e9018a 0x8aa04ac0990055))) (q (q (w 0x18741a7897d0dbe 0x1ab42b386c10d8a 0x1ab403e8027002a 0x762073c0270016) (w 0x43c2a483f70eae 0x10741538445024a 0x17c401f84150836 0x248c4948a8d1a1a)) (q (w 0x22dc33b82c11876 0x16a43cf82270b72 0x17ac10e80e481df 0xcf423840e58dbe) (w 0x9c07380e501de 0x54011800b0d5a 0x62465e4027808e 0x54356851d1016))))))) (q (q (q (q (q (q (w 0x1d8441c40e7804e 0x16e401380e7018a 0x9e023800b0046 0x3c41f80e507cd) (w 0x5401185b91136 0x2c4328789008e 0x39c36a804a81cf 0x2c84408404b8016)) (q (w 0xa6c17388291452 0x39c36a804b107e 0x54005802710ca 0x28a44d44027808e) (w 0x20f41738459104e 0x11c00a86d5018a 0x12e011802710c6 0x3c41e80e519d1))) (q (q (w 0x1e14431804b111e 0x16e400a8047004e 0xb0200ac00b0046 0x9e17f86c7162a) (w 0x54021825b1475 0x289451040478046 0x5401386ad008e 0x146435c404b8046)) (q (w 0x5401386ad144a 0x52062c04b0046 0x10c1dc80e584b6 0x8c013804b018a) (w 0x2a42384027802a 0x22b428c8879162a 0x221c28e88150616 0x5401186ad1126)))) (q (q (q (w 0x21435c404b8016 0x1464412851d101a 0x1cbc23840858d5a 0x20d428e88051336) (w 0x8c35680850d8e 0x36401c4085802a 0x223c41e882707c2 0x9c00a8023010a)) (q (w 0x6c44cd8ce8810b 0x20f4023829b05aa 0x9c00a80230d5a 0x11e04281d70096) (w 0x6d425683cf0b49 0x134c58a82f90136 0x1040d686e30bd6 0x2140eb80150d5a))) (q (q (w 0x2ac19a4047808e 0x34544fc845707b6 0x1b8c011825712ee 0xc2c04281d7004e) (w 0x54023899b02ea 0x26c21e8a228137 0x543718047049e 0x10c07280a2808f)) (q (w 0x12c042804703ae 0x11c02180e50a56 0x9e013808503ae 0x37c4978b910255) (w 0x1b8c00580230b72 0x1ab400a80270f3a 0x1ab453589ba802b 0x20fa011c6ab0dae))))) (q (q (q (q (w 0x172c1c2402789c6 0x24ac30f8a37083e 0x1a942718893112a 0x2f0c13086a309b6) (w 0x2c00a86ad0046 0xd34132402383ea 0x173428783ba808f 0x9e01384e310ca)) (q (w 0x4041f5809d0e49 0x224c2af8ae30a92 0x2c415983390b52 0x1c643c380470056) (w 0x61c06980d11802 0x1fb427682c70592 0x12c1698c008097 0x2163568d1e8097))) (q (q (w 0x34404dc5c90a29 0x2762da85b30132 0x21a41dd80d10271 0x297c356804b013a) (w 0x24d435580150016 0x12e35586b1010a 0x1aac02585a91139 0x2c00a86ad004e)) (q (w 0x12c2d482b88097 0x2c35680270d56 0x21a025c023004f 0x268c0f9408583ea) (w 0x25142ea80850ca6 0x19c40fa806d0072 0x12c03689450346 0x8e01180150d5a)))) (q (q (q (w 0x1aac00a86ad130d 0x8e00580230b72 0x1cc49181b70529 0x201c01f830d0426) (w 0x20ec29785f10a46 0x1ab40fa88470a3e 0xa6c00a87631082 0x8c151803900da)) (q (w 0xa6c00a884103c2 0x8c151803900da 0x12c5dc8ce68097 0xe40368763158a) (w 0x8c353829b0546 0x25f2011c6ad03ea 0x33da025c0230d5a 0x21040258d511336))) (q (q (w 0x6cc3a7406d802a 0x5428f8523101a 0x2a4c0d9881280e7 0x5403988770a4e) (w 0x286a039c2ff162a 0x23c2042c6ad128a 0x1ab427d80850a46 0x216011801500e6)) (q (w 0x207404589450581 0x229428f85231102 0x540118073010a 0x145c441406d80da) (w 0x225c4cd865880e7 0x22443568893067a 0x8c005889b002a 0x21d400a86d2810b)))))) (q (q (q (q (q (w 0x13ea042c00b010a 0x5431080150046 0x65a043c0150e9e 0x147c43c899b1266) (w 0x2142b08087102a 0x148c00a86ad113a 0x21e00a86ad113a 0x1b4043882f0109)) (q (w 0xcc41c3809a810b 0x1b142a5833701ea 0x138c005801514be 0x2c356807c810f) (w 0x8c042806d0556 0x106c1a9800880db 0x14543628549083a 0x18cc54682a5054e))) (q (q (w 0x1b042d486230c62 0x148c3c6889d10ce 0x2242004c0cf09c6 0x344f540858a46) (w 0x15c53f81a90072 0x16a41c882dd0076 0x219c06184070816 0x15842828501113a)) (q (w 0x33c52f86ad0012 0x54036808509c6 0x148c0f740098016 0x402004c0150012) (w 0xac38b871f026e 0x18c415383530c2a 0x244c36286870c3a 0x1de44ab89dd151a)))) (q (q (q (w 0x152450d844b0b52 0x1dbc27185610a96 0x204440588151026 0x335c0058a5f0d5a) (w 0x3600a806d0046 0x148c4208b5910cd 0x8c66b800d0012 0x5460f801500da)) (q (w 0x145c04388868013 0x1ab415380d10d56 0x2c011842d0b72 0x9448f400d802a) (w 0x1c9438a806f015e 0x4dc00681010e46 0x11e41988907074e 0x297c2a5854901ea))) (q (q (w 0xe42dc800901ba 0x2c21686c5066e 0x1cc00a802300da 0x1b144aa835106a6) (w 0x2c21689130d82 0x22006c0150046 0x1ee441f4025928a 0x962039c0250016)) (q (w 0x20ec009881f0aee 0x12c3bb88430a3e 0x94039856112aa 0x1b43568391001a) (w 0xa6c013400d8012 0x1b400680251072 0x36036800d04e2 0x15c202843507e9))))) (q (q (q (q (w 0x8dc0c780b51a2a 0xccc15f82bd074e 0xc143958331120e 0x210419b80f50896) (w 0x1b142a585490c3a 0x2a4c360800f02ca 0x22743c68009085a 0x219c44884e30d5a)) (q (w 0x297c011806d001a 0x2102004c00b002a 0x138c0048025001e 0x1e34448889d10ce) (w 0x5400586ad001a 0x9403e400980da 0x8c00486ad0016 0x54011800914e6))) (q (q (w 0x298465788328013 0x4b42b1804e8017 0x15a006c54f0a9a 0x2aac2308299020e) (w 0x22e2007c1110662 0x1314458401392be 0x8e0888266802b 0x5540a9800f15a5)) (q (w 0x3e08885570046 0x8e45882d91089 0x241a012c12701b5 0x69c0484027966a) (w 0x5635180148097 0x30b2036c0bf0269 0x32fc25140738c7e 0x2161b88b0280fb)))) (q (q (q (w 0x186a043caad11a1 0x5545cc409b8cda 0x28e48686d0813b 0x2ae0b58ba701d5) (w 0x42057c6550125 0x31bc26584d10526 0x36632b8272818b 0x79c2c6814901e1)) (q (w 0x8f410040db94b2 0x52c07840df83fe 0x109442a40e58286 0x1ac466788ba81cf) (w 0x17a40db81da81d7 0x1b3c12283b503f2 0xa241b988a11a02 0x22fc01f83070c82))) (q (q (w 0x148435880510f9a 0x1f2417586b281df 0x3bc43386b101d6 0x129c2a940ef8a42) (w 0x3c601f84a114b2 0x11b44dc83f31389 0x219a078c0f10932 0x7240fe828900f2)) (q (w 0x141405080b7034a 0x1ac46248521007e 0xed4007837c80f3 0x2dc0d28c7118fa) (w 0x23c414586390a0a 0x148424c846900f2 0x3bc3b980eb0f92 0x1f3402a8c4901e2))))))))) (q (q (q (q (q (q (q (q (w 0x3e45f86b11176 0x3c40078a59144d 0x1f3445f803f1892 0x23c2007c0550d62) (w 0x864670809b141a 0x2dc282407980a2 0xfc250840700f2 0x1ac428288ba80f3)) (q (w 0x98c2ec81fc8137 0x28341208aeb09b2 0x1540d28ce10f52 0x2dc04d40f180a2) (w 0x1484077807901e2 0x1ac43e6803f1176 0x1ac445d87e9117e 0x142234079917e))) (q (q (w 0xfc03c846b138a 0x15435887cd117e 0x18a42674005801e 0x17bc2f488a1113a) (w 0x1ac407587c9000a 0x138c0778773117e 0x16290800f1122 0x1444f878d042d)) (q (w 0x1ac407587c90a36 0x148441580ef0ee6 0x6443338616800b 0x102c0f2400f83aa) (w 0x1f3445d8005117e 0x1ac445d85010d62 0x1e61838598800b 0x3ac3e487ef0009)))) (q (q (q (w 0x2fc03c409b8d62 0x3ae1df80ec80f3 0x3be3ce8bc315e5 0x1d7a05dc0bb04bd) (w 0xb1a078c03d009a 0x43419841078376 0x23c08e8100821b 0x185c5d0869e811f)) (q (w 0x4761838a1e821f 0x15a092c0091155 0x1404282840b0172 0x4ae0a98144824f) (w 0x4be004851b1131 0x1d2209bc17f0389 0xabc3614143851e 0x226416c883e828b))) (q (q (w 0x251440841478012 0x237c5f68c508293 0x2444053414b82ea 0x2264172814882af) (w 0x51c09788830012 0x14042448618825f 0x1aca040c0550102 0x4be0048899025e)) (q (w 0x40a0a3c39f0b6d 0x1fc008845b08ca 0x1fe30a82210436 0x40e3728a0f0145) (w 0x52634d85950d39 0x29a05bc507016d 0x1fa409340a78fd2 0x140c283840c824f))))) (q (q (q (q (w 0x31fa0acc053017e 0x11d430541658182 0x59e3878755041a 0x25205bc0b70a09) (w 0x217204ac453089e 0xe541d740398072 0x2cd42aa416b82ba 0x5de38f802a82db)) (q (w 0x15320bdc18f0855 0xde2006c00d0abe 0x634006417f817a 0x3fc07c80948313) (w 0x243cd885d1162 0x1fe03f861681ff 0x32820c7c4cd0885 0x242f941978012))) (q (q (w 0x2a3c259886e8337 0x5dc08041a38012 0x5de00488ba8203 0x206a0d2c0090d5d) (w 0x2442441ad8012 0x6ce004888c8363 0x22e20dac00910fd 0x2437541bb8012)) (q (w 0x6fe00486e6837b 0x22c20eac0091169 0x2437741d98012 0x77e004886e83b7) (w 0x20ca0f0c0091145 0x2418941e98012 0x7be004894e83db 0x1f320f8c009150d)))) (q (q (q (w 0x2429e41f38012 0x7e60048c2e83eb 0x314a0fec00915e5 0x2418841ff8012) (w 0x86600488da8427 0x325a10dc0091921 0x2427e421d8012 0x89e004876a844b)) (q (w 0x9b2115c0090d11 0x241ff42378012 0x9060048738847b 0x58a071c00901c5) (w 0x2408f41638012 0x4e0048012823f 0x2a121c0090b01 0x241e9400b8012))) (q (q (w 0x8e00480228493 0x762004c009159d 0x93e66281d511f2 0x6ca12bca6103d1) (w 0x2bec0da425995ae 0x5860b081de84b7 0x39a12fc6690f55 0x17a40b440e78bc2)) (q (w 0x986029833a82d3 0x41a02cc3c700b1 0x409141078736 0x48e11482548003) (w 0x4ba12ac461025d 0x119c097426388d2 0x99e2c4812e84cb 0x4ba135c58b025d)))))) (q (q (q (q (q (w 0x42c09741118222 0x326064812e8217 0x4ba136c557025d 0x156409742718aa6) (w 0x9ce29f846e825f 0x203fc99500fd 0x9340914001853e 0x19f423f867e8247)) (q (w 0xf7409980ec84ef 0xb6c0f440ed860e 0x9fc005413385be 0x187c0ea4283876e) (w 0xaa407f429183b2 0x13b40bb40ff8072 0x82c274818c8527 0xa7418e87e10042))) (q (q (w 0x1adc3f040218716 0x24d40d8829d0042 0xe2c31386250b56 0xfb2010c1df0072) (w 0x4b404983f9082e 0x82410580fd031a 0x16ac18e831f0c0a 0x1894313804f005e)) (q (w 0x3f407c813c831b 0x196c32e85ff0a9a 0x82c274818881f3 0xc9209ec60d0a92) (w 0x1aaa14ac6a90a8e 0xc9207fc54b01fe 0x24c07e854f0d52 0x17fc07c8563005e)))) (q (q (q (w 0x15f432d865d0c02 0x6d4139807281f3 0x840c6849506ee 0x3f418d83190126) (w 0x34367802f07be 0x82410585630312 0x16ac30e860d027a 0x3e418a82370522)) (q (w 0x24d40ec86250c4e 0x77c1c581e10afa 0x1b3c19b8320801b 0x181414a80ff0a8a) (w 0x189c2d5861d001a 0x7842be823703b2 0x360ef838b062a 0xbc049898102d5))) (q (q (w 0x8940d84021808e 0x24d40d8802100e7 0x78430e89ad03be 0xe431386250456) (w 0x196c11b81b3001a 0xeba010c1d90cba 0x24c1ca815d00e6 0x1b3c4d6802f066e)) (q (w 0x3e60ef89350ac6 0x6c4039819f04f9 0xd9c3fd407383be 0x17040ca807301fb) (w 0x164c29c8431035a 0x24c1ca815d03a2 0x24d4030802f0e8a 0x187407c857d03be))))) (q (q (q (q (w 0x3dc271854a80e7 0xec207bc1e10afa 0x3f40d8834d033e 0x10c40fa85c1032a) (w 0x1d143af84c3085e 0x164c07b806700e2 0x77c0f0815f0afa 0x187407c80730456)) (q (w 0x189c312861f0b56 0x3401c81e103b2 0xcca038c1b3046e 0x3d4102891b17b2) (w 0x12dc0da854d0c1a 0x764228857d0b26 0x13ac0af810080e7 0x24d42a4854d00e6))) (q (q (w 0x15f422880630072 0xba4058406383b2 0xa7c0c082b1056e 0x1c7439d820d000e) (w 0x1bc03083370362 0x18c2b186cf135a 0x187403884510c1a 0x189c31285ab126a)) (q (w 0xe40f081df03b2 0x8411b81b3001a 0x8606e81f2800f 0x4023812d009d) (w 0x24d40d882490dea 0x7642d589ad03be 0x840ef83930072 0x78430e800d000e)))) (q (q (q (w 0x6cc0ec86270c4a 0x9245af4001846e 0x141405080078362 0x1b3c19b89ad001b) (w 0x26e4671826c8043 0x32a4097404780d6 0x11c280404f84e2 0x84023c505009e)) (q (w 0x8dc0d9861d0002 0x8608f86aa8003 0xa4411b894b0001 0x241c0bd40018526) (w 0x28c414840638666 0x6000861d046e 0x6d2035c2d70359 0x444198406f8a32))) (q (q (w 0x132c13385a280e3 0x2c6511819a80e7 0x95a06ec0c904d9 0x4ba07bc2ab05de) (w 0x27408440f98216 0x9241418a05003a 0x169a07ec3b70016 0x146c12c40ff8dba)) (q (w 0x132440b80d48203 0x1de2f7828f00ee 0x9a406a866902d1 0x4b608485ef051e) (w 0x96a09ec53704b5 0x10c44d5415d8a4a 0x5ee298825882bf 0xea45fe849d0205))))))) (q (q (q (q (q (q (w 0xdd41b0891d09a2 0x9c2081c6e5121a 0x18520c4c26504ce 0xdd408e418d84ca) (w 0x7462c881fc823b 0x7d6144824718d5 0x1c403687d904b1 0x5d40018039020a)) (q (w 0x6c416b81ad0492 0x984247805680db 0x1b740fa86dd01fe 0x98c097410582ea) (w 0x42c33581350166 0x9643ce8abe8167 0xb6412488d100f2 0x48a09ac15d0016))) (q (q (w 0x19f41c2822d0416 0x257429683e911f2 0x23425d84bd0d56 0x1ddc5c888370ca2) (w 0x1d2c09181668413 0x8b412681810976 0x19ec55983e3045e 0x14b404688f90cfa)) (q (w 0x82418a895d0b7e 0x10bc16c87770c3a 0x191c24780fe8247 0x5d407fc6dd03ea) (w 0x2b0c56381231082 0x10cc12481350046 0x48e0ae82d90016 0x1642668d0f0c95)))) (q (q (q (w 0x54c2f485a10b3e 0x5d44f280831a2a 0x25f404d8135807e 0xb4416c815d0246) (w 0x272a091c2490016 0x179c02682af0ea2 0x29543618969168e 0x10bc0d889350c3a)) (q (w 0x100c2e141678376 0x139402682af0ea2 0x29543618b470bce 0x782104c9690d56) (w 0x1e40bb416782ce 0x2c091816711a2 0x3840d941678492 0x90437a861d09b6))) (q (q (w 0x48c0d881670046 0x5d407f864282cf 0x1e7409a821c81ff 0x924168816701fe) (w 0x6ea09ac00b0246 0x10c434041678d82 0x17140af8657040e 0x15b452a86c3055e)) (q (w 0x75449a81670ad6 0x195c13d415f8376 0xbc4ba89730e7e 0x171455d83fd004a) (w 0x1b0436182af06ae 0x294015402594aa 0x29649a807b02c6 0x18740dd815f0049))))) (q (q (q (q (w 0x960da81d5126a 0x2c25f810503c1 0x48c09a81b503aa 0x195433d41058492) (w 0x41433d42078972 0x75c0d880250c3a 0x48c0ea81350756 0x7f2105c2490016)) (q (w 0x1a0413783dd0dba 0x2344034816f020a 0x1874168820b002a 0x6c409a802503aa) (w 0x48c1d5800b03ae 0x3440b140258492 0x87c079406981a6 0x5142e240f38022))) (q (q (w 0xedc03581b0820b 0x200c122820280d7 0x7f4091c03f0bde 0xb440058249051e) (w 0x47209ac06b004a 0x476147891d0db6 0x7d446f85fb00ad 0x8f409a86e502ea)) (q (w 0x924147812307ee 0xb44005806b004a 0x5d446f81e4826b 0x7ec00b8bd0828b) (w 0x132c34580ed1242 0x1a342d3805702aa 0x7d413f817511be 0xb4414787490dca)))) (q (q (q (w 0x924005806b004a 0x187451b8022802f 0x27740594023826a 0x1b0c19b83450072) (w 0x18740118a0d02de 0x5c0f081bb0362 0x2c0358025023a 0x48c09e40178492)) (q (w 0x1ac01282d1051e 0x8e00b800b0492 0x1b940fa814502f5 0x96c16c80231082) (w 0x941478123002e 0x1ac005824905a2 0x1436e811a802f 0x2c03581d70492))) (q (q (w 0x140460480a28047 0x21040ba86dd004b 0x924011825b0a6e 0x8e16c801700d6) (w 0x1202dc12d00b5 0x572051c00b03ae 0x4aa051c0a301fa 0x18a433d8083096a)) (q (w 0x149412d803f13ca 0x1ac12482d102ea 0x8c00582d91096 0x1405184330202) (w 0x572002c00b03ae 0xb640058ac50bd2 0x329c02b4023800a 0x5d43a488df155a)))))) (q (q (q (q (q (w 0x924147864d05a2 0xb6401185e3177a 0x40403580050016 0x17bc12d85371082) (w 0x8e16c800b0046 0x15c08d80591a1d 0x20c0a9815113e2 0xfc03c80a393ca)) (q (w 0x5d45db8ac502ba 0x5c035824905a2 0x1934080800b05b2 0x1604d8023000a) (w 0x35c011c25500ad 0x1d403b40d78c2a 0xfc68b407582d2 0x8e011861480ef))) (q (q (w 0x2ba076c66d0319 0x2f6c08640af8cae 0x98c12a81470022 0x1dfc4ca861504ca) (w 0x6d4218810481fb 0x18a433d81bb0c52 0x140dd81d50362 0x3f45b480388203)) (q (w 0x6d40eb83ab02be 0x4940dd81d50c52 0x40432680150ca6 0x6c400b800b0492) (w 0x51a080c00503aa 0x53c079410584ca 0x9545e3812f04e2 0x1b7436440f381da)))) (q (q (q (w 0x7440f08249002e 0x2432080c0050202 0x1b743688a23099a 0x47600b86c88237) (w 0x4ae26d891b0365 0x46c09581f901c5 0x9240358101002e 0x90435540e3800a)) (q (w 0x140d881358536 0xfc02c8d01027b 0x9242f4811d00a6 0x40400580e30256) (w 0x92462c806b000a 0x39400840e3802e 0x1b042b080ed04da 0x18a42f4859b01b6))) (q (q (w 0x92416881e1043a 0x2c080803f002e 0x38c0dd81d500d6 0x1b402b40db800a) (w 0x18a42f480591a1e 0x34742cf84cd043a 0x2794041815102a6 0x92416880db02ea)) (q (w 0x1ac0058101007e 0x1407181bb03aa 0x16426d813c80b3 0xfc0ba80a280db) (w 0x782041c0790bd2 0x1b40d980830412 0x164000821d0482 0x1ac005824905a2))))) (q (q (q (q (w 0x10bc0d8829b126a 0x1407181bb0202 0x1b60e0818a80b3 0x20e33081c3139d) (w 0x6c2051c2630c29 0x6c206dc0050006 0x902072c00506d2 0x9fc19381470d76)) (q (w 0x2c12482d10286 0x164002801700d6 0x16c400781d88203 0x42406a8125038e) (w 0x4040fe80750bde 0x1ac06d803901ca 0x1641478005002e 0x9fa06dc00b0492))) (q (q (w 0x7f40ba81430206 0x36c0dd86db00b6 0x1400b806b05a2 0x36e005824900b2) (w 0x1b946058073028d 0x406001803881cb 0x6ec0d880e517b6 0x5d406d827f0206)) (q (w 0xb44005806b0286 0x36e002824900b2 0x7bc09285110c29 0x2c12482410b52) (w 0x39602c8005002e 0x644534861703b1 0x1d40968109024a 0x2c12480e50d4a)))) (q (q (q (w 0x6c414d801700d6 0x822072c00500b2 0x1b6c0dd800f0002 0x42406a805b038e) (w 0x147c0fe80750bde 0xa3c06d81e101ca 0x24d40d8829b00b2 0x2c0358017000a)) (q (w 0x292406440058492 0x42005c10b0146 0x3b43bf814700e2 0x2f9401d400f86b6) (w 0xee1328270802f 0x140202cc4070705 0x16e4a581d51212 0x742035c37118a1))) (q (q (w 0xe407189a10196 0x34041e6836103fe 0x14c02d81d903e2 0x77a029c06b1296) (w 0x68a02dc13307de 0x55c02b406b928a 0x1d648e81da80e3 0x28e00080e103b1)) (q (w 0x13a065c5230359 0x69c0f640d584aa 0x340406182c3057e 0x28c10d80a7030a) (w 0x1ac35940db928a 0x1d436740db81b6 0x35428240758d9a 0x1440934047808e)))))))) (q (q (q (q (q (q (w 0x6b2028cd010cd6 0x77c0d8829b1642 0x20206ac0db190e 0x34045ec80b70446) (w 0x14359408182b2 0x1862070c0db016f 0x23441bd82390c06 0x141428080bf1a02)) (q (w 0x36c07080a30102 0x21c60e408181aa 0x24a405d40879236 0x1aac12981830a26) (w 0x24d412088d711f2 0xeec06881d90696 0x77c0028015058e 0x6c414d81d50456))) (q (q (w 0x1a051c0db01c2 0x21c05080390672 0x77c04080d50a0a 0x28c07080db0362) (w 0x5c448e8a30810f 0x21c36c84d30b4e 0x4ba043c0d50102 0x1c5a050c5090c06)) (q (w 0x4bc005c00b0222 0x2fc03a40a384aa 0x7cc48d850517b2 0x16203ac0870102) (w 0xce4006405984c6 0x36c0d881df0072 0x2ea006c0e100ea 0x31c24d40758b5a)))) (q (q (q (w 0x88c08640819946 0x374085866a810f 0x9541318bd900ae 0x234401140d584e2) (w 0x36e00689e28047 0x8cc01e81eb0d01 0x44088826c807b 0x38e337866d01c3)) (q (w 0x35607183ad01a9 0x42072c0f10cfd 0x19b407180ed84d6 0x42c48340e38cde) (w 0xeb4011801106d6 0x354071826b04ce 0x36c00681968047 0x108c202818e81ab))) (q (q (w 0x18c12280b50ce6 0x31fc01f82bd1736 0x321c071c5e90602 0x1d6c01e40f186ce) (w 0x146c17a8826807b 0x58406a800d01e2 0x38c10c40f1801a 0x7641b388d703d2)) (q (w 0x3407881df03aa 0x3462071c9ad01aa 0xc0404040f1801a 0x2061b38b0f057a) (w 0x271c04081951201 0x49446b81e9135a 0x77c00081d903aa 0x20600680e301e2))))) (q (q (q (q (w 0x9040d887dd0365 0x206040800d1766 0x904071c4db0041 0x20400680f10366) (w 0x4541fd81628103 0x40e49a892d0542 0x1594571808f09fd 0x1ec390803d0802)) (q (w 0xf632b8655015e 0x65416486a70b7d 0x6b405e8b0f01a6 0xc5401e83950a3a) (w 0x4642c184db126a 0xb440bf81ac80f7 0x340430e807b0a3a 0x10bc2c88367135a))) (q (q (w 0x8c00681b303be 0x3c40ea8653024a 0x1a03dc0d50102 0x10bc01e834d015a) (w 0x6cc26d81df126a 0xe3c0d8858303aa 0x8c03d81b103be 0x3542c88653024a)) (q (w 0x3c40ea83150102 0x33f410c4007801a 0x26b430e898503d2 0xd9c0ea81df001a) (w 0x8e00380f10102 0x2d9a01ec27701c9 0x40c399819f038a 0x171c0ef809300ce)))) (q (q (q (w 0x18b401e4067925a 0xe4c13a81210cfa 0x6cc26d8066807b 0x24d40ef81d5007a) (w 0xf60ef838f085e 0x6e437a80d100e9 0x24d411583bb0e26 0xf403284db03be)) (q (w 0x24b411285c703aa 0x3542c881b309b6 0x1c01181b1001a 0x172c0fb403d81e2) (w 0xf409285a90fea 0x77c00380230362 0x1a2003c0f1126a 0x33fc09940238b5a))) (q (q (w 0x16bc011403d8346 0x136c08f86ab0e9a 0x2ea2011c00d0366 0x1140348201036e) (w 0x17a45e585af0b5a 0x4cc01e86ab007e 0xe40ef811f0346 0xb4400681b309b6)) (q (w 0x49401182250362 0x193432986550cae 0x754003808101aa 0x48409d402381e2) (w 0x78a032c275071a 0x2ec13c89850b76 0x1c0c394801f00ca 0x16a42d680d1022a)))))) (q (q (q (w 0x1aac3a68b21030e 0xe2c49a811f058e 0x10bc2c881df0072 0x340d984db01aa) (w 0x3c40ea80070046 0x80c0d58abc803f 0x122011c0450402 0x18641bf84450d76)) (q (w 0x4942f480230c2e 0xf401f85a911a2 0x140d181330d56 0xb440ef800d023e) (w 0x3c40d984db003e 0x20406a800d000e 0x444135826c800f 0x8e5ea8006803f))) (q (w 0x1b2448e81310b4d 0xf626986d90d9a 0x1a022c12904d9 0x43a01ec0db007a) (w 0x8c07140498bc6 0xf4120800d0366 0x3c0071842 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15704457325),(1,8389091381),(2,1474617),(3,16980385984),(4,128658296471663),(5,8892393622245230207066),(6,16980287680),(7,71335294367415394142429274),(8,13825851550),(9,138546519040060),(10,131957099790447),(11,64382458077957500022628501),(12,954870335467126933),(14,8892344063958369771673),(15,123707608784986),(16,102262635249746),(18,77380587570810785627644064),(19,918837140468916378),(20,292766964886396967),(21,1747438439814627332),(22,68723839246377),(23,1769956437951479812),(24,218257487716356),(25,905329640121507961),(26,68727060832347),(27,106663500767381),(28,12483231802),(29,129207516127322),(32,11275534473),(33,13423149193),(34,999904681198288986),(35,117111747199066),(36,42540184515162581979711451554041561262),(37,869297544567791779),(38,1842014031989407748),(39,111063157874778),(40,76473229019717172955930778),(41,76472417326944732320825441),(43,13691617436),(44,8671010163268890681434),(45,12886278201),(46,139104396075201),(47,117111478648988),(48,1823999633479925764),(49,1053945679448416410),(53,117110874742841),(54,3800470659438259503139),(55,13422755925),(56,959366237976281244),(57,9445818456958437687386),(59,7416451406326479978649),(60,7859218305039585222809),(62,8707709982336936681636),(63,1071986469458370715),(65,843823),(66,139103321989301),(67,71031550094847359164178591),(68,15704498285),(69,905329640121639065),(70,7584178250),(72,869297544567791780),(73,215509513912350),(74,264946674236677399775751061508),(75,72846082535912671397937305),(76,1751936541212688388),(77,1835129),(78,122608902725799),(79,873787398487720084),(80,959376682128670810),(81,8892393622246438428762),(82,19940002152909658126813678543464284181),(83,117111478722722),(84,68727060783189),(85,68009235419694051460546696),(87,215511863255070),(88,1153045213625254081),(89,71031328720392280591245402),(90,873797844385079445),(91,1474681),(92,959373384130732181),(98,5192893617573557325512256091717806),(99,116558635663509),(100,873801142919979098),(101,10201530465),(107,72846562344939210748952666),(108,62129655111721),(110,999905782454829146),(111,8560118007651766681736),(112,999912379524694106),(115,1085494517682479240),(117,77680605213727876388667540),(118,1013432525530710106),(119,139103993135297),(121,71335294367421991145013338),(123,92367097372725),(124,111063225049178),(126,71939794188746145781997658),(127,72544293987534709626052761),(128,102262970974261),(130,8670884051483536875610),(131,30789681405993),(132,8892235973167320187033),(133,102814874558554),(136,102815008776282),(137,1157557611157397679),(139,37783101259502971076812804),(141,9335115474517641142425),(143,12483231795),(145,596758735206785338210514182297),(146,15436021862),(147,117111478648994),(151,13557252186),(154,128650914185269),(155,10847171960179152715815),(156,213861655527428),(159,869297544567799967),(161,72846082535912671599206553),(163,113262651236539),(164,72846562344937564032196784),(165,8892344070555104092313),(166,864794495098929322),(171,117111747158178),(176,14228652096),(178,959370086871015577),(179,138546519048284),(180,72846303955395498699202713),(181,436884902009831455),(182,8744716069821694279861),(187,1835220),(188,1008894837821505688),(196,129207717453914),(203,14228717688),(205,1638552),(209,12886147129),(210,230),(214,10201530392),(215,76171182144862936817533125),(216,12080578612),(217,14228062292),(218,13422755912),(221,16912449656),(222,141304157438144),(223,141304157569248),(230,8523323606392395554974),(231,95668787273890),(233,188186231035255650212670308356),(234,16107110512),(236,15704457322),(239,12885884992),(240,15033368672),(243,123160269275287),(244,11275272232),(246,105565532782744),(249,1835160),(254,1835208),(255,1080966177231274104),(259,62129655373897),(265,7859177769894965215396),(266,213860581916676),(267,4612167956369712259076),(268,1736856),(270,138554573111416),(275,864790092891226173),(277,12885884991),(282,132507192058014),(286,116561655300165),(288,15704457315),(289,15033368671),(292,12886376505),(295,1080992568865390634),(296,30789681422383),(298,129206375243866),(302,633901773527511777319536885920),(303,9445818463007362638025),(305,129206240960602),(306,129206509461594),(307,123710025097306),(309,123710024704090),(310,14899429466),(312,14899822682),(317,11215908654132681343016),(319,8892344059559786389657),(320,1071985916682657967),(322,68726725189715),(354,7121289988698977624212),(379,130306423758996),(391,72846340749793457857699976),(395,37783101322572609528414267),(414,8389533799),(416,4169256928723025199145),(419,140754468643009),(436,6577414197),(447,14228742341),(465,7416460405278793474198),(478,8302034746648737341625),(498,30830375736082308503060484),(520,116561924366530),(521,7181320227),(531,13624737991),(550,68727060521013),(558,68727060734029),(561,959378883769442473),(578,68725181472797),(585,1067470222628659369),(594,8855500134100294574284),(618,123159329726664),(624,1080947481573720121),(632,3136320324288802889778),(646,64379284643429644362915876),(741,6913015887),(744,131407411994782),(747,12684599404),(755,68725986730013),(791,1076465876675813546),(801,138554573168874),(802,140754468479163),(821,1058449279075770522),(828,918840439607877786),(833,77380144857966264375058601),(901,3186983),(903,3186987),(907,132507192090782),(922,959372836052836505),(947,1085491220154286273),(956,8389140525),(959,1062978720179380399),(974,139103993340097),(988,117106377498677),(1002,59380205002793),(1004,68726725238869),(1015,8120606761),(1018,7382818883),(1028,8892393616748611903657),(1035,72846488539946319787458718),(1120,117111143178393),(1126,68726725025845),(1127,68727060570165),(1128,139104127639708),(1136,71637525696214962529476771),(1137,1071985916615409820),(1140,34088618967065),(1147,68726859587658),(1148,62129789820970),(1155,103366643802266),(1158,139101912703165),(1164,122608432963758),(1165,14295867593),(1178,983045),(1182,68727060570171),(1186,14295670937),(1189,16980517057),(1194,68725651284021),(1195,8389484636),(1200,138554573168797),(1202,1342104577746755623),(1204,68726725288021),(1208,7181492262),(1215,7181082669),(1218,508967238280683561),(1226,1071986469458370723),(1232,3959881750),(1235,6912958514),(1253,11953976594708134690852),(1254,1071985916682657962),(1255,7382818854),(1256,1085498367852257482),(1257,72846562326919315621159088),(1261,68727060938800),(1262,68726725288027),(1265,14228717689),(1267,7121298999197035692195),(1268,8855509141296394911912),(1270,1058450378654703779),(1271,8560118009301033877541),(1278,9445818464106941358256),(1282,8892344075503443386521),(1285,1058450378654703789),(1286,132507057873052),(1292,7416419872882147139732),(1308,918838790139060378),(1310,68726054101069),(1320,92369178271801),(1322,8389042221),(1332,58830784970802),(1333,140754468823233),(1356,486421748863377444),(1368,59378191736873),(1389,8389091373),(1397,72544109475046431921832072),(1410,869299194237984938),(1411,1139516821349032106),(1413,62129655603248),(1424,4362485785),(1426,1085491218744877215),(1433,1067465274222354596),(1443,8389402701),(1444,8389484580),(1451,68726725025851),(1466,70124745022643199228035208),(1485,70126220762172394527023240),(1488,864788446912536744),(1492,3959734294),(1499,72846562344937564031951017),(1508,56629412667433),(1515,1085491219281576092),(1526,112163139592373),(1529,72846562344937562890952873),(1543,1269911),(1564,14295670941),(1576,959372836119945369),(1613,131957099831356),(1625,13423018105),(1641,11275534457),(1642,1085491218744877209),(1658,1058448727910678691),(1663,8301940156211544694937),(1664,139103993036956),(1673,1080994218401947820),(1676,14228652153),(1682,8892344068356080902325)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2473764 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x5da011c4f10d55 0xbda003c007001a 0x91c689890d009e 0x19143ce86c90d9a) (w 0x1a006c0070dba 0x1e74003403d810a 0x19607f811a809f 0x19e00386dd068d)) (q (w 0x1c4f180650431 0xbf40ba825c80cb 0x196033806480d3 0x1c36e806919a5) (w 0x1c3ce80b700ca 0x5d407f802480cb 0x3fa012c0070dba 0x19e003811b0f3a))) (q (q (w 0x2c1a032c0650135 0x3e41328611028e 0x1c1b086cf1a02 0xee01d80e080d3) (w 0x1d640782f11079 0xf6203dc90d1a01 0x252c0034081828e 0x138c3228020810b)) (q (w 0x13c1208219001a 0x3603280070dba 0x94010c23d0b79 0x19402780010482) (w 0x360068067001a 0x340bb402583fa 0x37c2ed8446809f 0x1e44688057094a)))) (q (q (q (w 0x7cc183803f00a6 0x340f08007009e 0x13e01285e900ca 0xfdc14489ef0b85) (w 0x14c03c8aeb00ae 0x1c0f98307007e 0x9040bb85e903c2 0x34012804f0002)) (q (w 0x145c0f0400d80ca 0x13e0778006804b 0x9402780670431 0x7ca012c0650366) (w 0x1ea029c0070f3a 0xa6c4d38069008e 0x14c04580790362 0x13c0928007004a))) (q (q (w 0x29a2012c065001a 0x1cf43a082150062 0x704114827b0fea 0x25c40418b0b049e) (w 0x24d40eb80070756 0x940ec864f0002 0x1940ea800d024a 0x9042df400d810a)) (q (w 0x340f4819f0002 0x1b3a012c09b0362 0x3aa018c00706c2 0x2fc0b789ed181e) (w 0x7cc0fe812700a2 0xd8401888d10c7a 0x9402e8a6b03fe 0x26c0bb800d000e))))) (q (q (q (q (w 0xdc462880ca804b 0x7840bb8007004a 0x1f540f440258136 0x9040328001001a) (w 0x1e7404280650362 0x9401e8007004a 0x361af8080800f 0x96138826301b9)) (q (w 0x39c0b488cd02c1 0x2243f78827007e 0xc600389e3111e 0xf641e87ef104d) (w 0x108c1bf89d10821 0x11e01f801d0892 0x134c0188663007a 0x20f410c89e30bc2))) (q (q (w 0xb40b040318a36 0x6d40dd81e919aa 0x11c00381b30a32 0x178426981350cc6) (w 0x86426d8519036a 0xb601881b30362 0x74084809d04fd 0xc612480f7140a)) (q (w 0x2e0858a0d0015 0x1acc41e803100e9 0x2a62018c9e30a36 0x48a01ec3550342) (w 0x6c2023c28f060e 0x335410c404f8536 0x13e018804e80a3 0x8a023c0471011)))) (q (q (q (w 0x2f240f48047044e 0x6cc0d881bb0432 0xb401881250b52 0x1aaa011c007009e) (w 0x16a40d9802309de 0x13c018802d024a 0x1401881b300de 0xb633180fc8047)) (q (w 0x19f2011c02302ed 0x6401b4031815e 0x286405983a313da 0x5d418381b500ee) (w 0x7a40d982190a32 0x13e43558ab10482 0xe40ef83370536 0x233c36086c30fb2))) (q (q (w 0x6cc0d88003050a 0x6ec01181d50c52 0x660bb8007016e 0x8e26985e10d31) (w 0x39c4e982870021 0x33545928041046a 0x5cc00640378bc2 0x198c5db400d8996)) (q (w 0x11e2f1861d0112 0x1aaa027c4d50c29 0x222029c2ad042a 0x186a016c61d005a) (w 0x44c5d0405784c6 0x178426980230d3a 0x167a011c6630c2e 0x79c04f4045808a)))))) (q (q (q (q (q (w 0x1fc4ca826d0172 0x164331825f01ae 0x13e027869880bb 0x2c33c86370145) (w 0x14e0cc805280cb 0x2c0328105025d 0x6c408081ba80cb 0x25943044067800e)) (q (w 0x179c030873b12e2 0x1a64bf85a9168e 0x192a03ac0070c85 0x1c3244077800e) (w 0x1ee003881c80f3 0x6f203fc0070375 0x1c0df4081800e 0x23e003821c810b))) (q (q (w 0x4a04ec007035d 0x1c4b04013800e 0x1e0038166813f 0x1aac10a819900d9) (w 0x1c3c14d80830422 0x16a449a85e70056 0x18c43198623062a 0x2774032406d80fe)) (q (w 0x76400480688107 0x19c18a806d0106 0x6c403f8935024a 0x6c4001807e8013) (w 0x1854225854880cf 0xb4331856109c6 0x603f861d0002 0x179c01580531691)))) (q (q (q (w 0x90449a8013168e 0x404181d912fe 0x19c01c81b100fe 0x1acc12181e10012) (w 0x4dc1ce82c68003 0x9ea004c657015e 0x1cfc004867d04a2 0x67c28f89ca8013)) (q (w 0x1c2c3a8829b0012 0x179c015802f009a 0x24d42768a55168e 0x75419e86290756) (w 0x6400081e100fe 0xba000c6b30362 0xb652a8b470bce 0x185402784d50091))) (q (q (w 0x273a024c6630efe 0x5ac04986610052 0xa62d485cb005a 0x18742b0805d0091) (w 0x1b0c4aa803903b2 0xa409280030026 0x7840d889350032 0x1acc03f822703be)) (q (w 0x752009c0010102 0x77c03f81b1119e 0x635980010026 0x1fc0d880650201) (w 0x16a40d883690d66 0x2c2009c6b3024a 0x109c0e785dd0d2a 0x1dfc4ca8615018a))))) (q (q (q (q (w 0x11c01b80030072 0x198c372807f0c3a 0x1a840068a0c8007 0x1b9414785e30d06) (w 0x67c286400d8cc6 0xe400681e90536 0x64009800300ce 0xe35980010362)) (q (w 0xc0ea844d0071 0x36359807f0362 0x174400881470501 0x22009c01f0312) (w 0x15ac2b6802f0e62 0x24d40eb829b000e 0x18a401e833d0756 0x292004c07f03aa))) (q (q (w 0xad41648207073a 0x4e43a880d11396 0x16b42b5802b009a 0x41c3ea80070b5e) (w 0x67c54c83570536 0x34009800903d2 0x7540478629007a 0x24d400c84ed0006)) (q (w 0x1acc00081b100fe 0xc10b81d88007 0x1fc49a801909da 0x1acc00085910362) (w 0x643dc807e8003 0x435981df0362 0x6240084001800a 0xd745054003803e)))) (q (q (q (w 0x1e1558000800b 0x1c2004c9450001 0x3600081ab034e 0x187404487170d3d) (w 0xa605380008033 0xdc016c4931011 0x8ec0a440378002 0x72411a81930516)) (q (w 0xa4135800d00be 0x17844a280451872 0x42006c00109a6 0x205a01ec23517e6) (w 0x84c599826b047e 0x6a40f680450816 0xa44a2850100be 0x426985e11872))) (q (q (w 0xf405a80aa808b 0x745cd80e70846 0x134c2f08301007e 0x124403c401d8002) (w 0xc0401f830f0892 0x3ca01ec00109a6 0x66a023c46300aa 0x2f45eb40498012)) (q (w 0x54413580e90ece 0xa3403983d70022 0xbf404b8175050e 0x112027c0010dca) (w 0x52c4f1400d801a 0x404d808b008b 0x116019804480a7 0x32ca016c02d0001))))))) (q (q (q (q (q (q (w 0xb410c405580a6 0xb604d805300aa 0x1d9a029c26701d9 0xa1c029804f1a4a) (w 0x114528404f8002 0x4359809b005a 0x1c5c506869e805b 0x34640358000808b)) (q (w 0xb6359802d00ab 0x202ec2e500f5 0x5543b3406588c6 0x2fb426889fd046a) (w 0xa3c2f1827f0286 0xf2033c0010dca 0x178c67f801d141a 0x124c023401d8002))) (q (q (w 0x6c00b403d8002 0x1b0c19b8029058a 0x18a416880178002 0x2402e802d09c2) (w 0x6e0048cb30d66 0x400d808b13c5 0x294200dc01b0432 0x6e00d86b30012)) (q (w 0x400d803313c5 0x1acc02a801b0432 0xc12a80268037 0x2e000800b025e) (w 0x8e30e80230111 0x2013c2fd0001 0xbec000402d8602 0x11e0d380008067)))) (q (q (q (w 0x202ac35b0001 0xafc000405d86ca 0x1ae161800080d3 0x2036c2bd0001) (w 0x30c00040718182 0x1e61b7800080e7 0x203dc8c10001 0x1cd4000408197da)) (q (w 0x1e00381d28107 0x2044c16d0001 0x22c000408f9472 0x26e24980008117) (w 0x2051c13f0001 0x25c00040918122 0x2965828000812f 0x2025c04b0001))) (q (q (w 0x59400040a782ae 0x600780008157 0x3e1cf82210149 0x21a034c0c700d1) (w 0x21e02a80a30742 0x23a01bc0370335 0xec097891904aa 0x26c000403b8222)) (q (w 0x12c0538064811f 0x11c0e48cf48097 0x1960078002808f 0x241c198891904d9) (w 0x1fe00d807e8137 0x6b2051c01b1269 0x2b6c01540a58012 0xae03f80a3090a))))) (q (q (q (q (w 0x6cc28c80510369 0x29e00481f280a3 0x104c15387790129 0x2562b685410d56) (w 0x2654056c0290335 0x19ac01440af8c3a 0x5040cd833701ea 0xe540ad80cd0d86)) (q (w 0x1fc0d685830126 0x15ac057802f0036 0x24e03f80a30ada 0x29c00480370349) (w 0x2be2eb807e806f 0x26e05780c90135 0x240d2800d0335 0x2b2006c037014e))) (q (q (w 0x23dc0ec40a78012 0xf942ee864d0cc6 0x145415381b7082a 0x149c2f08b21059a) (w 0x160c27180cf0336 0x68c11580a702fa 0x171c01b81df001a 0x6c00481ad034a)) (q (w 0x5dc006c0a300fe 0x1141208020806f 0x13443b3826b0032 0x13c04b80790102) (w 0x9c0338cd50086 0xdc372800d034a 0x3410c807f0036 0x2c5ab80388033)))) (q (q (q (w 0x2e00d807f03be 0x8600d82410b79 0x6cc01084f90d81 0x8c005801b00fe) (w 0xdc00c81a5003a 0x6cc037807f001a 0x3410c801b001a 0xdc00680508017)) (q (w 0x1a9c2de40198036 0x6d400e80228043 0x2c0d985190fb2 0x69410c80370032) (w 0x2e00d807f001a 0x36005801b03a9 0x66006862900fd 0x694045803d0431))) (q (q (w 0x78428b81b2803b 0x6c00e80650096 0x77c49e8038803b 0x3403f801b003a) (w 0x69402c809a8047 0xa040e58b74804f 0x644b481e10006 0x694016803f0bd2)) (q (w 0x9c0d9807f0036 0x69400d8019008e 0x9ac28e85d1035a 0x1b042b8802503c2) (w 0x8c02380270366 0x69400d8019003a 0xf40d2401d80fe 0x8c5ab81de8047)))))) (q (q (q (q (q (w 0x1fc00d80390032 0x8c00d81968047 0xcac4714023803a 0x1c405580a100ba) (w 0xc1108056805b 0x6b429181e10136 0x23c0238019005a 0x69400d801d0046)) (q (w 0x1744337803a805b 0x694011808f005a 0x8c28c81b28047 0x7600d801d036a) (w 0x1fc0198019002d 0x8e5ab807e802f 0x8c0ef80170091 0x5e00d80390032))) (q (q (w 0x5c011c7d90365 0x6c03f801d0032 0x6940238028802f 0x7401180170092) (w 0x5e00d807f0032 0x7a406782e11341 0xe4052801b002e 0x774018401d8036)) (q (w 0xc945d482c901f6 0x264017820f01a2 0xac2428adb0e1e 0x1aac2d685af08ba) (w 0x136c06c811f072e 0x18a400b81e90bfa 0x3400e81b30072 0x7600d807f0146)))) (q (q (q (w 0xf6430d832d025d 0x440bc89e904ca 0x21c042809f0ba2 0x4c02a800f0002) (w 0x694005801d002e 0x185c48d80888003 0xd0411183370c5e 0x77c013822b03da)) (q (w 0x240d682e10002 0x18a400b81e900b2 0x3403f801b003a 0x1940bb4001834a) (w 0x40bb4009803a 0x27341108002801f 0xc32689da8007 0x1fc00b81e904f2))) (q (q (w 0x1da001c01b001a 0x186c064825511c2 0x1dfc110890700ae 0x69433781a50016) (w 0x53411180248023 0xd0419b801100a6 0xc1c3801180b6 0x400481df001e)) (q (w 0x3400e801703d2 0xd403f40018036 0x27b40934009801a 0x23a2002c055000a) (w 0x131c22083f70042 0x141c38147084a 0x20c0d6804105c2 0x784314801703d2))))) (q (q (q (q (w 0x694000801d0012 0x1603f800d0036 0x7a4002811703bd 0x4004842f002e) (w 0x28c006807f0036 0x6cc0548000800b 0x3403f801b000a 0x7a2002c1fd0003)) (q (w 0xc1c380170022 0x6c006806503be 0x66a001c01d000a 0x1600e80010106) (w 0xd4404e807b0125 0x1b04361864d0cae 0x81c00281df130a 0x74314801703d2))) (q (q (w 0x2c0018001036a 0x600d800d00fe 0xc00080a90365 0x600d807f001a) (w 0xe000801b03b1 0x1d6422a84970cf5 0x326c56d8349009a 0x1b0404683e908ee)) (q (w 0x2c1208015062e 0x64006801b0006 0x16000807f0146 0x279c02984c70779) (w 0x17c014807d039a 0x154035807300da 0x7cc0cd81a5003e 0x1d404185bf032a)))) (q (q (q (w 0x400280390482 0x26005801b0032 0x22c048806900c5 0x1bc000803300aa) (w 0x1401c80090366 0x15e4003400f8036 0x1fc05189571936 0x67400180010016)) (q (w 0x3c0f48a3d0b7e 0x9041d580090366 0x6c03f8019000a 0x6042df40098002) (w 0x53439d824b041a 0xcdc1a9820500c2 0x11dc3bc8c9b11f2 0x240ef86c1011a))) (q (q (w 0x5412080050072 0x28c0018019001a 0x6c000800b00fe 0x1b042a0808c800b) (w 0x9040028015062e 0x6403f8003001a 0x26005801b0002 0x15ac00382310b7d)) (q (w 0x9044ab8c9b0ada 0xc00480050756 0x1fc051801b0032 0x232003c0010016) (w 0x1c0ef86c1012a 0x28c00180050482 0x6c00c800d00fe 0x2)))))))) (w 0x0 0x0 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h43 h44 h50 h52 h58 h59 h61 h63 h64 h107 h110 h114 h123 h191
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u191 := posOk (f:=f) (i:=191) ((endpointIff z 62 (by decide)).mpr h191)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u91 := (R u27 Z1322 27)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u127 := (R u63 Z3211 63)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u214 := (R u191 Z3885 191)
  have u5 := Z3893
  have u69 := Z3894
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u213 := (R u214 Z3337 214)
  have u143 := (R Z3465 u213 213)
  have u145 := (R Z3479 u207 207)
  have u148 := (R Z3508 u206 206)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u161 := (R Z3623 u207 207)
  have u166 := (R Z3671 u206 206)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u178 := (R Z3775 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2473764 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4011,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1002,(R u50 Z1710 50),Z2704⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4111,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1193,(R u6 Z1923 6),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨(R Z601 u5 5),Z1415,(R (R (R (R Z2164 u105 105) u108 108) u110 110) u122 122),Z3328⟩,⟨(R u1 Z798 1),Z1531,(R u63 (R u43 Z2388 43) 63),Z3915⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4034,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1045,Z1773,Z2755⟩,⟨⟨Z421,Z4143,Z421,Z421⟩,(R u57 Z1226 57),(R u71 Z1991 71),Z2910⟩,⟨(R u6 Z647 6),(R (R Z1452 u61 61) u157 157),(R u44 (R u43 Z2229 43) 44),Z3443⟩,⟨(R u50 Z863 50),Z1563,(R (R Z2484 u108 108) u110 110),Z3936⟩⟩,⟨⟨⟨Z188,Z4055,Z188,Z188⟩,(R u70 Z1099 70),(R Z1847 u108 108),Z2794⟩,⟨Z463,(R (R Z1319 u89 89) u122 122),Z2033,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R Z709 u143 143),Z1486,Z2281,Z3547⟩,⟨(R u27 Z913 27),Z1621,(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178),Z3963⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4090,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u71 Z1148 71),Z1886,(R u63 Z2824 63)⟩,⟨(R u44 Z543 44),(R u27 Z1383 27),(R u57 Z2074 57),Z3308⟩,⟨Z758,Z1511,Z2332,Z3746⟩,⟨(R (R Z976 u52 52) u148 148),(R u1 Z1644 1),Z2679,Z3984⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4018,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1019,Z1724,(R (R Z2722 u61 61) u181 181)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4118,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1200,(R u70 Z1938 70),Z2896⟩,⟨Z612,Z1419,(R (R (R Z2168 u105 105) u110 110) u122 122),Z3375⟩,⟨(R u1 Z811 1),(R u27 Z1535 27),Z2410,Z3921⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4039,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u6 Z1060 6),(R Z1796 u107 107),(R u50 Z2764 50)⟩,⟨⟨Z433,Z4154,Z433,Z433⟩,(R u57 Z1234 57),(R u71 Z1999 71),(R u57 Z2928 57)⟩,⟨(R u70 Z661 70),Z1457,(R u44 (R u43 Z2233 43) 44),Z3470⟩,⟨Z876,(R (R Z1586 u91 91) u127 127),(R u57 (R u50 Z2490 50) 57),Z3944⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4060,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1105,(R Z1851 u108 108),(R Z2804 u114 114)⟩,⟨Z472,(R (R (R u27 Z1345 27) u59 59) u155 155),Z2043,(R (R (R Z3205 u110 110) u122 122) u125 125)⟩,⟨(R u71 Z721 71),Z1491,(R (R Z2297 u61 61) u173 173),Z3613⟩,⟨Z928,Z1627,Z2610,Z3970⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4096,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u71 Z1155 71),Z1895,Z2838⟩,⟨Z574,Z1387,(R u57 Z2081 57),(R Z3312 u127 127)⟩,⟨Z771,Z1516,Z2336,Z3866⟩,⟨Z981,(R u1 Z1658 1),Z2683,Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4023,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1028 u5 5),(R Z1744 u114 114),Z2736⟩,⟨⟨(R u1 Z377 1),Z4132,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1210,(R u70 Z1950 70),Z2902⟩,⟨Z622,(R Z1423 u91 91),(R u44 (R u43 Z2179 43) 44),Z3382⟩,⟨(R u65 Z830 65),(R u63 (R u27 Z1541 27) 63),Z2435,Z3927⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4044,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u6 Z1074 6),(R u44 Z1810 44),(R u50 Z2770 50)⟩,⟨⟨Z443,Z4159,Z443,Z443⟩,(R (R Z1291 u58 58) u154 154),(R u71 Z2004 71),Z3052⟩,⟨(R u70 Z673 70),(R (R Z1477 u89 89) u125 125),(R u44 Z2237 44),Z3500⟩,⟨(R Z895 u114 114),(R (R Z1611 u64 64) u160 160),(R u57 Z2499 57),Z3948⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4079,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1118 7),Z1866,(R u63 Z2808 63)⟩,⟨(R u43 (R u27 Z490 27) 43),Z1375,Z2051,(R (R Z3210 u110 110) u122 122)⟩,⟨(R u71 Z729 71),Z1496,Z2317,Z3641⟩,⟨(R Z948 u91 91),Z1633,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3974⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4100,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1168,Z1905,(R Z2853 u127 127)⟩,⟨(R Z578 u108 108),Z1391,(R u44 Z2121 44),Z3317⟩,⟨Z778,Z1520,Z2341,Z3904⟩,⟨Z990,(R u65 Z1673 65),Z2693,Z3999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4028,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1037,(R u43 Z1754 43),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u65 Z396 65),Z4137,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1215,(R u7 Z1965 7),Z2906⟩,⟨Z633,Z1436,(R u44 (R u43 Z2225 43) 44),Z3412⟩,⟨(R u50 Z854 50),(R u63 Z1550 63),Z2471,Z3932⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4050,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u70 Z1091 70),Z1837,Z2783⟩,⟨⟨Z454,Z4165,Z454,Z454⟩,Z1307,Z2017,(R u123 Z3087 123)⟩,⟨(R u7 Z688 7),Z1482,(R u44 Z2241 44),Z3522⟩,⟨(R u27 Z900 27),Z1617,(R u57 Z2506 57),Z3956⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4085,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u71 Z1139 71),Z1880,(R u63 Z2817 63)⟩,⟨(R (R Z524 u91 91) u107 107),(R u27 Z1379 27),Z2061,Z3304⟩,⟨Z739,Z1502,(R (R (R Z2327 u105 105) u110 110) u125 125),Z3670⟩,⟨Z952,Z1637,Z2639,Z3980⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4107,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1181,(R u6 Z1915 6),Z2859⟩,⟨Z590,Z1395,(R u44 Z2128 44),Z3321⟩,⟨Z787,Z1526,Z2348,Z3908⟩,⟨Z998,(R u50 Z1696 50),(R Z2697 u114 114),Z4007⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4012,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1003,Z1715,Z2707⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4114,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1194,(R u6 Z1925 6),Z2890⟩,⟨(R Z602 u5 5),Z1416,(R (R (R Z2165 u105 105) u108 108) u110 110),Z3352⟩,⟨(R u1 Z804 1),Z1532,(R u63 (R u43 Z2394 43) 63),Z3916⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4035,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1048,Z1775,(R u50 Z2758 50)⟩,⟨⟨Z424,Z4144,Z424,Z424⟩,(R u57 (R u27 Z1229 27) 57),(R u71 Z1993 71),Z2911⟩,⟨(R u6 Z650 6),(R (R Z1453 u61 61) u157 157),(R u44 (R u43 Z2230 43) 44),Z3445⟩,⟨Z866,(R (R Z1582 u91 91) u127 127),(R Z2485 u110 110),Z3939⟩⟩,⟨⟨⟨Z189,Z4057,Z189,Z189⟩,(R u70 Z1100 70),Z1848,(R Z2800 u114 114)⟩,⟨Z466,(R (R Z1320 u89 89) u122 122),Z2034,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u71 Z714 71),Z1487,Z2283,Z3548⟩,⟨(R u27 Z916 27),Z1623,(R (R (R u50 Z2566 50) u58 58) u178 178),Z3964⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4091,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u71 Z1150 71),Z1889,Z2833⟩,⟨Z565,(R u27 Z1384 27),(R u57 (R u43 Z2076 43) 57),Z3309⟩,⟨Z760,Z1512,Z2333,Z3756⟩,⟨(R (R Z977 u52 52) u148 148),(R u1 Z1647 1),Z2680,Z3988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4019,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1022,Z1730,(R (R Z2724 u61 61) u181 181)⟩,⟨⟨Z368,Z4119,Z368,Z368⟩,Z1202,(R u70 Z1941 70),Z2897⟩,⟨Z616,Z1420,(R (R (R Z2169 u108 108) u110 110) u122 122),Z3376⟩,⟨(R Z814 u145 145),(R u63 Z1538 63),Z2412,Z3922⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4040,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u6 Z1063 6),(R Z1797 u107 107),(R u50 Z2765 50)⟩,⟨⟨Z437,Z4155,Z437,Z437⟩,Z1269,(R u71 Z2000 71),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨(R u70 Z664 70),Z1462,(R u44 Z2234 44),Z3491⟩,⟨Z882,Z1587,(R u57 (R u50 Z2493 50) 57),Z3945⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4061,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1110,Z1852,(R Z2805 u114 114)⟩,⟨Z474,(R (R (R u27 Z1346 27) u59 59) u155 155),Z2045,(R (R Z3206 u122 122) u125 125)⟩,⟨(R u71 Z723 71),Z1492,(R (R Z2299 u61 61) u173 173),Z3632⟩,⟨Z931,Z1628,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3971⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4097,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u71 Z1156 71),(R Z1900 u69 69),Z2839⟩,⟨(R Z575 u108 108),Z1388,(R u57 Z2083 57),(R Z3313 u127 127)⟩,⟨Z772,Z1517,Z2337,Z3868⟩,⟨Z984,(R u1 Z1659 1),Z2690,Z3993⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4024,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1032,(R Z1745 u114 114),Z2742⟩,⟨⟨(R u1 Z379 1),Z4134,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1212,(R Z1952 u110 110),Z2903⟩,⟨Z625,(R Z1426 u91 91),(R u43 Z2185 43),Z3384⟩,⟨(R (R Z840 u89 89) u113 113),(R u63 Z1543 63),(R (R Z2459 u64 64) u176 176),Z3928⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4045,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u6 Z1076 6),Z1828,(R u50 Z2771 50)⟩,⟨⟨Z448,Z4160,Z448,Z448⟩,(R (R Z1292 u58 58) u154 154),Z2005,(R (R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64) u188 188)⟩,⟨(R u70 Z676 70),(R (R Z1479 u89 89) u125 125),(R u44 Z2238 44),Z3505⟩,⟨(R Z896 u114 114),(R (R Z1612 u64 64) u160 160),(R u57 Z2502 57),Z3952⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4081,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1122 7),Z1869,(R u63 Z2811 63)⟩,⟨(R u43 (R u27 Z493 27) 43),(R u27 Z1376 27),Z2054,Z3301⟩,⟨(R u71 Z730 71),Z1497,(R (R (R Z2323 u105 105) u110 110) u125 125),Z3651⟩,⟨(R Z949 u91 91),Z1634,(R (R Z2620 u59 59) u179 179),Z3975⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4102,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1170,(R u6 Z1909 6),(R Z2854 u127 127)⟩,⟨(R Z579 u108 108),Z1392,Z2122,Z3318⟩,⟨Z781,Z1522,Z2343,Z3905⟩,⟨Z994,(R u65 Z1679 65),(R Z2694 u114 114),Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4029,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1039,(R u43 Z1760 43),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u65 Z399 65),Z4138,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u57 (R u27 Z1220 27) 57),(R u7 Z1968 7),Z2907⟩,⟨(R u6 Z635 6),Z1445,(R u44 (R u43 Z2226 43) 44),Z3415⟩,⟨Z856,(R u63 (R u27 Z1552 27) 63),Z2481,Z3933⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4051,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u70 Z1093 70),Z1841,Z2787⟩,⟨Z457,Z1312,Z2019,Z3096⟩,⟨(R u7 Z691 7),Z1483,(R u44 Z2242 44),Z3524⟩,⟨(R u27 Z903 27),Z1618,(R u50 Z2548 50),Z3957⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4086,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u71 Z1142 71),Z1881,(R u63 Z2820 63)⟩,⟨(R (R Z526 u91 91) u107 107),(R u27 Z1380 27),(R u57 (R u43 Z2067 43) 57),Z3305⟩,⟨Z745,Z1508,(R (R Z2328 u105 105) u125 125),Z3689⟩,⟨Z953,Z1638,(R u123 Z2640 123),Z3981⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4108,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1184,(R u6 Z1918 6),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨Z592,Z1412,(R u44 Z2130 44),Z3323⟩,⟨Z789,Z1528,Z2351,Z3912⟩,⟨Z999,(R u50 Z1701 50),(R Z2699 u114 114),Z4008⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4015,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1004,Z1720,Z2710⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4115,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1196,(R Z1926 u166 166),Z2891⟩,⟨Z609,Z1417,(R (R (R (R Z2166 u105 105) u108 108) u110 110) u122 122),Z3372⟩,⟨(R u1 Z806 1),Z1533,(R u63 Z2396 63),Z3917⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4036,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R Z1051 u69 69),Z1778,(R u50 Z2759 50)⟩,⟨⟨Z427,Z4145,Z427,Z427⟩,(R u57 (R u27 Z1231 27) 57),(R u71 Z1994 71),(R u57 Z2926 57)⟩,⟨(R u6 Z651 6),(R (R Z1454 u61 61) u157 157),(R u44 (R u43 Z2231 43) 44),Z3446⟩,⟨Z872,(R (R Z1583 u91 91) u127 127),(R Z2486 u108 108),Z3942⟩⟩,⟨⟨⟨Z190,Z4058,Z190,Z190⟩,(R u70 Z1102 70),(R Z1849 u108 108),(R Z2801 u114 114)⟩,⟨Z468,(R Z1321 u122 122),Z2038,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u71 Z717 71),Z1488,Z2285,Z3550⟩,⟨Z921,Z1625,(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z3967⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4093,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u71 Z1152 71),Z1890,Z2835⟩,⟨Z567,(R u27 Z1385 27),(R u57 (R u43 Z2078 43) 57),Z3310⟩,⟨Z761,Z1513,Z2334,Z3823⟩,⟨Z978,(R u1 Z1653 1),Z2681,Z3989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4020,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1025 u5 5),(R Z1742 u114 114),(R (R Z2726 u61 61) u181 181)⟩,⟨⟨(R u1 Z370 1),Z4120,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1204,(R u70 Z1944 70),Z2899⟩,⟨Z618,Z1421,(R u44 (R u43 Z2172 43) 44),Z3378⟩,⟨(R u65 Z821 65),(R u27 Z1539 27),(R (R Z2433 u107 107) u127 127),Z3923⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4042,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u6 Z1067 6),(R Z1798 u107 107),(R u50 Z2766 50)⟩,⟨⟨Z440,Z4156,Z440,Z440⟩,Z1274,(R u71 Z2002 71),(R u123 (R u121 Z3027 121) 123)⟩,⟨(R u70 Z667 70),Z1468,(R u44 Z2235 44),Z3495⟩,⟨Z892,(R (R Z1609 u64 64) u160 160),(R u57 (R u50 Z2496 50) 57),Z3946⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4077,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u7 Z1113 7),Z1853,Z2806⟩,⟨(R u43 Z481 43),(R (R (R u27 Z1347 27) u59 59) u155 155),Z2048,(R (R (R Z3207 u110 110) u122 122) u125 125)⟩,⟨(R u71 Z726 71),Z1493,(R (R Z2300 u61 61) u173 173),Z3635⟩,⟨Z937,Z1629,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3972⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4098,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1158,(R Z1901 u69 69),Z2844⟩,⟨(R Z576 u108 108),Z1389,Z2117,(R Z3314 u127 127)⟩,⟨Z775,Z1518,Z2339,Z3899⟩,⟨Z986,(R Z1661 u161 161),Z2691,Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4026,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1034,Z1746,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u1 Z385 1),Z4135,(R u1 Z385 1),(R u1 Z385 1)⟩,Z1213,Z1958,Z2904⟩,⟨(R Z627 u69 69),Z1428,(R (R (R u43 Z2196 43) u59 59) u171 171),Z3388⟩,⟨Z845,(R u63 Z1544 63),Z2469,Z3930⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4046,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u70 Z1086 70),Z1829,Z2781⟩,⟨⟨Z450,Z4162,Z450,Z450⟩,(R (R Z1293 u58 58) u154 154),Z2011,(R u123 Z3083 123)⟩,⟨(R Z682 u110 110),(R (R Z1480 u89 89) u125 125),(R u44 Z2239 44),Z3517⟩,⟨(R Z897 u114 114),(R (R Z1613 u64 64) u160 160),(R u57 Z2503 57),Z3953⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4082,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1124 7),(R Z1874 u5 5),(R u63 Z2814 63)⟩,⟨Z501,(R u27 Z1377 27),Z2059,Z3302⟩,⟨(R u71 Z732 71),Z1499,(R (R Z2324 u105 105) u110 110),Z3661⟩,⟨(R Z950 u91 91),Z1635,(R u123 Z2625 123),Z3976⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4104,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1172,(R u6 Z1912 6),(R Z2857 u127 127)⟩,⟨Z580,Z1393,Z2124,Z3319⟩,⟨Z784,Z1523,Z2345,Z3906⟩,⟨Z995,(R (R Z1687 u105 105) u113 113),(R Z2695 u114 114),Z4003⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4030,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1041,(R u43 Z1763 43),Z2753⟩,⟨⟨(R u65 Z405 65),Z4141,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u57 Z1223 57),(R u7 Z1971 7),Z2908⟩,⟨(R u6 Z638 6),(R (R Z1450 u61 61) u157 157),(R u44 (R u43 Z2227 43) 44),Z3417⟩,⟨(R u50 Z858 50),(R u63 (R u27 Z1553 27) 63),(R (R Z2482 u108 108) u110 110),Z3934⟩⟩,⟨⟨⟨Z163,Z4052,Z163,Z163⟩,(R u70 Z1095 70),Z1844,Z2788⟩,⟨Z459,(R (R Z1317 u89 89) u122 122),Z2025,(R (R Z3104 u108 108) u122 122)⟩,⟨(R u7 Z697 7),Z1484,(R u44 Z2243 44),Z3545⟩,⟨Z905,Z1619,(R (R (R (R u50 Z2562 50) u52 52) u58 58) u178 178),Z3958⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4087,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u71 Z1144 71),Z1883,(R u63 Z2821 63)⟩,⟨Z527,(R u27 Z1381 27),(R u57 Z2070 57),Z3306⟩,⟨Z749,Z1509,Z2330,Z3690⟩,⟨Z956,Z1639,(R Z2643 u113 113),Z3982⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4109,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1186,(R u6 Z1920 6),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨Z596,Z1413,Z2135,Z3325⟩,⟨Z792,Z1529,(R u63 Z2385 63),Z3913⟩,⟨Z1000,(R u50 Z1705 50),Z2700,Z4009⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4016,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1013,Z1721,(R (R Z2721 u61 61) u181 181)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4117,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1198,(R u70 Z1935 70),Z2892⟩,⟨Z610,Z1418,(R (R (R Z2167 u105 105) u108 108) u122 122),Z3373⟩,⟨(R u1 Z808 1),Z1534,(R u63 Z2398 63),Z3918⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4037,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R Z1053 u69 69),(R Z1794 u107 107),(R u50 Z2760 50)⟩,⟨⟨Z431,Z4153,Z431,Z431⟩,(R u57 (R u27 Z1232 27) 57),(R u71 Z1997 71),(R u57 Z2927 57)⟩,⟨(R u6 Z653 6),Z1456,(R u44 (R u43 Z2232 43) 44),Z3469⟩,⟨Z873,(R (R Z1585 u91 91) u127 127),(R (R Z2487 u108 108) u110 110),Z3943⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4059,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u70 Z1103 70),(R Z1850 u108 108),(R Z2802 u114 114)⟩,⟨Z469,(R (R (R u27 Z1344 27) u59 59) u155 155),Z2042,(R (R (R Z3183 u58 58) u61 61) u190 190)⟩,⟨(R u71 Z720 71),Z1490,Z2294,Z3602⟩,⟨Z925,Z1626,Z2594,Z3968⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4094,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u71 Z1153 71),Z1892,Z2836⟩,⟨Z570,Z1386,(R u57 (R u43 Z2080 43) 57),(R Z3311 u127 127)⟩,⟨Z769,Z1514,Z2335,Z3854⟩,⟨Z979,(R u1 Z1655 1),Z2682,Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4021,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1027 u5 5),(R Z1743 u114 114),Z2729⟩,⟨⟨(R u1 Z373 1),Z4121,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1207,(R u70 Z1947 70),Z2900⟩,⟨Z619,(R Z1422 u91 91),(R u44 (R u43 Z2174 43) 44),Z3380⟩,⟨(R u65 Z824 65),(R u27 Z1540 27),(R (R Z2434 u107 107) u127 127),Z3924⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4043,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u6 Z1069 6),Z1799,Z2767⟩,⟨⟨Z442,Z4158,Z442,Z442⟩,Z1280,(R u71 Z2003 71),(R (R u123 (R (R Z3050 u91 91) u107 107) 123) u127 127)⟩,⟨(R u70 Z670 70),(R (R Z1476 u89 89) u125 125),(R u44 Z2236 44),Z3498⟩,⟨(R Z894 u114 114),(R (R Z1610 u64 64) u160 160),(R u57 (R u50 Z2497 50) 57),Z3947⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4078,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u7 Z1116 7),Z1860,Z2807⟩,⟨(R u43 (R u27 Z484 27) 43),(R (R (R u27 Z1348 27) u59 59) u155 155),Z2049,(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨(R u71 Z727 71),Z1494,(R (R Z2302 u61 61) u173 173),Z3639⟩,⟨(R Z945 u91 91),Z1630,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3973⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4099,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1163,(R Z1904 u69 69),Z2845⟩,⟨(R Z577 u108 108),Z1390,(R u44 Z2119 44),(R Z3315 u127 127)⟩,⟨Z777,Z1519,Z2340,Z3903⟩,⟨Z987,(R u65 Z1670 65),Z2692,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4027,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1035,Z1747,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u1 Z386 1),Z4136,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1214,(R u7 Z1962 7),Z2905⟩,⟨(R Z628 u69 69),Z1433,(R u44 (R u43 Z2224 43) 44),Z3390⟩,⟨Z847,(R u63 (R u27 Z1547 27) 63),Z2470,Z3931⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4049,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u70 Z1089 70),Z1832,Z2782⟩,⟨⟨Z451,Z4163,Z451,Z451⟩,(R (R Z1294 u58 58) u154 154),Z2016,(R u123 Z3085 123)⟩,⟨Z686,Z1481,(R u44 Z2240 44),Z3521⟩,⟨Z898,Z1616,(R u57 Z2505 57),Z3954⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4084,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u7 Z1127 7),(R Z1875 u5 5),(R u63 Z2815 63)⟩,⟨(R Z522 u107 107),(R u27 Z1378 27),Z2060,Z3303⟩,⟨Z735,Z1500,(R (R (R Z2325 u105 105) u110 110) u125 125),Z3665⟩,⟨Z951,Z1636,(R u123 Z2629 123),Z3979⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4105,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1178,(R u6 Z1914 6),(R Z2858 u127 127)⟩,⟨Z584,Z1394,Z2126,Z3320⟩,⟨Z786,Z1525,Z2346,Z3907⟩,⟨Z996,Z1693,(R Z2696 u114 114),Z4004⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4032,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1043,Z1769,(R u50 Z2754 50)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z4142,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u57 Z1225 57),(R u71 Z1988 71),Z2909⟩,⟨(R u6 Z642 6),(R (R Z1451 u61 61) u157 157),(R u44 (R u43 Z2228 43) 44),Z3441⟩,⟨(R u50 Z860 50),Z1562,(R (R Z2483 u108 108) u110 110),Z3935⟩⟩,⟨⟨⟨Z187,Z4054,Z187,Z187⟩,(R u70 Z1097 70),(R Z1846 u108 108),Z2793⟩,⟨Z460,(R (R Z1318 u89 89) u122 122),Z2028,Z3158⟩,⟨(R u7 Z700 7),Z1485,Z2276,Z3546⟩,⟨(R u27 Z907 27),Z1620,(R (R (R (R u50 Z2563 50) u52 52) u58 58) u178 178),Z3961⟩⟩,⟨⟨⟨(R u7 Z292 7),Z4088,(R u7 Z292 7),(R u7 Z292 7)⟩,(R u71 Z1146 71),Z1884,(R u63 Z2823 63)⟩,⟨Z528,(R u27 Z1382 27),(R u57 Z2072 57),Z3307⟩,⟨Z755,Z1510,Z2331,Z3696⟩,⟨(R (R Z973 u52 52) u148 148),Z1640,Z2678,Z3983⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z4110,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1191,(R u6 Z1921 6),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨Z599,Z1414,(R (R Z2142 u58 58) u170 170),Z3327⟩,⟨(R u1 Z795 1),Z1530,Z2386,Z3914⟩,⟨Z1001,(R u50 Z1707 50),Z2703,Z4010⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
