import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s2438909 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3482023) (lf 286739) (lf 286739)) (lf 7315234853) (lf 5704818755) (lf 8389533805)) (node (node (lf 100615985504407) (lf 131953475846196) (lf 100615985504407) (lf 100615985504407)) (lf 3959840787) (lf 6241787981) (lf 141303419314353)) (node (node (lf 6375596059) (lf 1917034) (lf 6375596059) (lf 6375596059)) (lf 136902151184553) (lf 122060220711062) (lf 141303956250817)) (node (lf 127004935774371) (lf 69823216705591) (lf 876643) (lf 3522869))) (node (node (node (lf 630813) (lf 3375485) (lf 630813) (lf 630813)) (lf 4228259887) (lf 56630687948871) (lf 1135039063399415980)) (node (node (lf 101715631349911) (lf 105565599039546) (lf 101715631349911) (lf 101715631349911)) (lf 1499191) (lf 5436465223) (lf 2072757)) (node (node (lf 1297054836638056472) (lf 139654083887216) (lf 1297054836638056472) (lf 1297054836638056472)) (lf 105015911211163) (lf 12765570287955625001034) (lf 3482023)) (node (lf 31339370061861) (lf 105015911309487) (lf 1612349146651181094) (lf 3440961))) (node (node (node (lf 5570224147) (lf 105563317338136) (lf 5570224147) (lf 5570224147)) (lf 16040452263) (lf 44535120437257) (lf 69826438291535)) (node (node (lf 102815008776339) (lf 126456722931776) (lf 102815008776339) (lf 102815008776339)) (lf 66524279136309) (lf 5704933443) (lf 1711436585126035516)) (node (lf 11476983971) (lf 68723839311925) (lf 68725718605901) (lf 3326223)) (node (lf 8560118009301034123428) (lf 11806208975238779568160) (lf 136904835915945) (lf 3375445))) (node (node (node (lf 117108525670547) (lf 1376296) (lf 117108525670547) (lf 117108525670547)) (lf 132503030849705) (lf 1663051) (lf 1080995317913796782)) (node (node (lf 10805813403) (lf 128657088397396) (lf 10805813403) (lf 10805813403)) (lf 101717107974313) (lf 121510330671253) (lf 141304358756543)) (node (lf 94569275629730) (lf 106115557138589) (lf 52232909938767) (lf 3408169)) (node (lf 129204361715875) (lf 9445602264933595480224) (lf 13355929156955920744490) (lf 3408231)))) (node (node (node (node (lf 1335443) (lf 3473779) (lf 1335443) (lf 1335443)) (lf 12684992683) (lf 11953868503918762827842) (lf 68727060930605)) (node (node (lf 118209782145171) (lf 102266795671606) (lf 118209782145171) (lf 118209782145171)) (lf 31339638579237) (lf 14027432139) (lf 8892402629997261095088)) (node (node (lf 10805829787) (lf 2080894) (lf 10805829787) (lf 10805829787)) (lf 9150449853405433594008) (lf 8120885321) (lf 1157564758855909568)) (node (lf 100617059360931) (lf 69823216672799) (lf 6913024067) (lf 3522871))) (node (node (node (lf 1679517) (lf 3473789) (lf 1679517) (lf 1679517)) (lf 7449468971) (lf 127007083520195) (lf 62129856929895)) (node (node (lf 828746454143238280) (lf 1523770) (lf 828746454143238280) (lf 828746454143238280)) (lf 11437260579666835849238) (lf 7449731147) (lf 25233924152)) (node (lf 88521290514584) (lf 103366643761306) (lf 12765570287405265141786) (lf 3211529)) (node (lf 97318121824421) (lf 140200551866527) (lf 131407277777063) (lf 3195205))) (node (node (node (lf 10403111059) (lf 128653061865496) (lf 10403111059) (lf 10403111059)) (lf 62126769446959) (lf 128107132035271) (lf 110621361574202983892762670)) (node (node (lf 837756402579759250) (lf 138551351017536) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524279136297) (lf 5839151123) (lf 141304224653533)) (node (lf 2751766563) (lf 68723570810909) (lf 12839352759550854397980) (lf 3162395)) (node (lf 8560118009301034107016) (lf 141300197744829) (lf 132506789159081) (lf 3440987))) (node (node (node (lf 117110136316053) (lf 136350717116456) (lf 117110136316053) (lf 117110136316053)) (lf 132504104607917) (lf 12175328513094859710530) (lf 1657386792662171728)) (node (node (lf 10805813397) (lf 139652204838996) (lf 10805813397) (lf 10805813397)) (lf 106115288719513) (lf 1761367) (lf 140754602934462)) (node (lf 1368103) (lf 9298023808194401697964) (lf 69825364451359) (lf 3195179)) (node (lf 1053937981860438178) (lf 4765294659) (lf 131407411765419) (lf 3391851)))) (node (node (node (node (lf 1122313) (lf 3408249) (lf 1122313) (lf 1122313)) (lf 15906250925) (lf 117111747322053) (lf 139104396091627)) (node (node (lf 963870386419859607) (lf 119858981978166) (lf 963870386419859607) (lf 963870386419859607)) (lf 11363464596172608782356) (lf 14027432133) (lf 811091)) (node (node (lf 10671579287) (lf 138553901154406) (lf 10671579287) (lf 10671579287)) (lf 34638710399027) (lf 8120868889) (lf 3195139)) (node (lf 819750800968704162) (lf 106115691405487) (lf 7315431461) (lf 3522875))) (node (node (node (lf 148439304618014) (lf 3408255) (lf 148439304618014) (lf 148439304618014)) (lf 11879702699) (lf 126457260597442) (lf 62129856897071)) (node (node (lf 50029859676187) (lf 136351925076026) (lf 50029859676187) (lf 50029859676187)) (lf 104465954168982) (lf 1712209) (lf 141303956185273)) (node (lf 2617548835) (lf 68723839311931) (lf 122610245001371) (lf 3260685)) (node (lf 128104984289447) (lf 9371810785588751548590) (lf 130857454854310) (lf 3342663))) (node (node (node (lf 46732801122323) (lf 139648178307096) (lf 46732801122323) (lf 46732801122323)) (lf 11215908654132681343016) (lf 114912455598217) (lf 140203907735783)) (node (node (lf 2214830107) (lf 131954818023496) (lf 2214830107) (lf 2214830107)) (lf 66524816023605) (lf 5704933445) (lf 2089087)) (node (lf 3557105701) (lf 106115557187741) (lf 121510733455517) (lf 3178785)) (node (lf 10994736881380318609451) (lf 141300197728441) (lf 1080992019110232232) (lf 3342687))) (node (node (node (lf 1237015) (lf 102266661453876) (lf 1237015) (lf 1237015)) (lf 1080969475564880044) (lf 129207314768067) (lf 132507192074417)) (node (node (lf 14832345237) (lf 131955757547606) (lf 14832345237) (lf 14832345237)) (lf 136901614297241) (lf 52232641470535) (lf 141304359002353)) (node (lf 56628540153895) (lf 1564735) (lf 140202699612375) (lf 3178801)) (node (lf 1417261) (lf 5570617411) (lf 129758144315562) (lf 3309933)))) (node (node (node (node (lf 11275534473) (lf 3506553) (lf 11275534473) (lf 11275534473)) (lf 8707709976289488486564) (lf 116561924391109) (lf 139104127639725)) (node (node (lf 88520954929301) (lf 131953610063926) (lf 88520954929301) (lf 88520954929301)) (lf 12685090997) (lf 15906480325) (lf 2072825)) (node (node (lf 14966579351) (lf 138554169589866) (lf 14966579351) (lf 14966579351)) (lf 11584825526706189451290) (lf 52233044189211) (lf 3293443)) (node (lf 1035927981531652258) (lf 106115691372703) (lf 1603340847549022244) (lf 3309887))) (node (node (node (lf 1812111379) (lf 92369177608216) (lf 1812111379) (lf 1812111379)) (lf 11745452199) (lf 4899528773) (lf 61030076833871)) (node (node (lf 102815008792731) (lf 116561118134336) (lf 102815008792731) (lf 102815008792731)) (lf 1515577) (lf 16107839692) (lf 208915598770268)) (node (lf 6644129827) (lf 68723570860077) (lf 120960977551514) (lf 3211535)) (node (lf 101716168319113) (lf 9371806279240076607646) (lf 136905372803303) (lf 3178833))) (node (node (node (lf 10182981046451145187346) (lf 105564391079976) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 97318524526761) (lf 8560226109437932765320) (lf 131407411994799)) (node (node (lf 6241394717) (lf 117661971955796) (lf 6241394717) (lf 6241394717)) (lf 66524816023593) (lf 5704818709) (lf 210015244501054)) (node (lf 99517145063587) (lf 139100906021045) (lf 139103053717661) (lf 3178789)) (node (lf 102815948431523) (lf 141300197630113) (lf 59930565173291) (lf 3424613))) (node (node (node (lf 10256777031044749778962) (lf 117659824472116) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 3557187603) (lf 128657491845314) (lf 132507057856689)) (node (node (lf 2214846491) (lf 1785946) (lf 2214846491) (lf 2214846491)) (lf 101716973658265) (lf 14899929286) (lf 141304358904001)) (node (lf 10846928735012546469922) (lf 35738356211743) (lf 122610177982622) (lf 3375413)) (node (lf 3288703013) (lf 13624729795) (lf 68727060930667) (lf 3375473))))) (node (node (node (node (node (lf 548883) (lf 3359091) (lf 548883) (lf 548883)) (lf 7315365933) (lf 5167980613) (lf 7584194637)) (node (node (lf 118208171548823) (lf 136351522422836) (lf 118208171548823) (lf 118208171548823)) (lf 92484965266054652776169490) (lf 6241755205) (lf 141303419117745)) (node (node (lf 4228112407) (lf 1966192) (lf 4228112407) (lf 4228112407)) (lf 136902151184537) (lf 5839167561) (lf 1157564759124410608)) (node (lf 100617059377319) (lf 69823216705583) (lf 811075) (lf 3359031))) (node (node (node (lf 630829) (lf 3391869) (lf 630829) (lf 630829)) (lf 7449485359) (lf 12027664488512367419458) (lf 1135037413930401964)) (node (node (lf 88520954912905) (lf 109963645616186) (lf 88520954912905) (lf 88520954912905)) (lf 11437260579666835947558) (lf 6376005711) (lf 1745077)) (node (node (lf 88521357631641) (lf 138555109113976) (lf 88521357631641) (lf 88521357631641)) (lf 104466222637226) (lf 12765570287955625000986) (lf 3547567)) (node (lf 10920724719606218145828) (lf 105015911309471) (lf 1612345298024710182) (lf 3522881))) (node (node (node (lf 5570256915) (lf 116558433779736) (lf 5570256915) (lf 5570256915)) (lf 16040583343) (lf 114912455614661) (lf 69826438291503)) (node (node (lf 120407194820755) (lf 128655746220096) (lf 120407194820755) (lf 120407194820755)) (lf 35737953558569) (lf 5704933395) (lf 17249050861)) (node (lf 93469629776035) (lf 68723839311917) (lf 68725718605853) (lf 3227925)) (node (lf 8560081976655523119240) (lf 11806208975238511067168) (lf 128108608430249) (lf 3424597))) (node (node (node (lf 117110136283283) (lf 126455112319016) (lf 117110136283283) (lf 117110136283283)) (lf 132504104607919) (lf 58829979639883) (lf 1144046262788374702)) (node (node (lf 10537361557) (lf 131955623329876) (lf 10537361557) (lf 10537361557)) (lf 101717107974297) (lf 14832803989) (lf 140203773386943)) (node (lf 98967322140834) (lf 139101174472877) (lf 69825364451415) (lf 3457321)) (node (lf 129205167055019) (lf 9445602264933327044768) (lf 13355938164155175485482) (lf 3424615)))) (node (node (node (node (lf 1597587) (lf 3539315) (lf 1597587) (lf 1597587)) (lf 15906218155) (lf 112713432342723) (lf 8389501005)) (node (node (lf 118209782210711) (lf 105565330604086) (lf 118209782210711) (lf 118209782210711)) (lf 33538661834789) (lf 13758980293) (lf 9445818464107209818288)) (node (node (lf 10805829783) (lf 128658296356966) (lf 10805829783) (lf 10805829783)) (lf 9150449853405433495704) (lf 8120885273) (lf 1157563659344281792)) (node (lf 127005338427555) (lf 96111964126363120197550110) (lf 6913024035) (lf 3359035))) (node (node (node (lf 1679533) (lf 3539325) (lf 1679533) (lf 1679533)) (lf 4228243495) (lf 127008023060679) (lf 69826572574827)) (node (node (lf 828750302635278472) (lf 126456320278586) (lf 828750302635278472) (lf 828750302635278472)) (lf 105015777091735) (lf 6375989319) (lf 17249018089)) (node (lf 105563922088092) (lf 104466155389082) (lf 122610379350219) (lf 3178765)) (node (lf 101716168335525) (lf 140200551833775) (lf 128108608413863) (lf 3227973))) (node (node (node (lf 84672462880915) (lf 131951596797976) (lf 84672462880915) (lf 84672462880915)) (lf 35737416605737) (lf 114912455614601) (lf 132507192090855)) (node (node (lf 981871590655615122) (lf 139650862661696) (lf 981871590655615122) (lf 981871590655615122)) (lf 66524279136281) (lf 6107586627) (lf 141304224522429)) (node (lf 3557072931) (lf 95509714830349899919622172) (lf 12839492372788570325020) (lf 3195163)) (node (lf 1400875) (lf 106115691389105) (lf 136904835670185) (lf 3277149))) (node (node (node (lf 810733705035423890) (lf 138549740404776) (lf 810733705035423890) (lf 810733705035423890)) (lf 132504104607913) (lf 120410282221763) (lf 1657386792662171696)) (node (node (lf 12684894365) (lf 119861129461846) (lf 12684894365) (lf 12684894365)) (lf 136902151184567) (lf 6376054855) (lf 1153061708313116862)) (node (lf 30239321546787) (lf 9298023808194401697948) (lf 69825364418639) (lf 3244331)) (node (lf 1053944579064430763) (lf 5033730115) (lf 130857723322570) (lf 3441003)))) (node (node (node (node (lf 40134926082057) (lf 3424633) (lf 40134926082057) (lf 40134926082057)) (lf 12684992677) (lf 112163609419970) (lf 132507057873101)) (node (node (lf 963870386419851410) (lf 1490998) (lf 963870386419851410) (lf 963870386419851410)) (lf 11363446580124630417428) (lf 14832771277) (lf 811059)) (node (node (lf 12819095707) (lf 139653412798566) (lf 12819095707) (lf 12819095707)) (lf 34638576115755) (lf 8120770585) (lf 3219847)) (node (lf 1035923583082487970) (lf 106115691405471) (lf 195720318304324) (lf 3178813))) (node (node (node (lf 1433759) (lf 3441023) (lf 1433759) (lf 1433759)) (lf 11879702695) (lf 126458200121538) (lf 69826572574799)) (node (node (lf 50031738707987) (lf 138550948364346) (lf 50031738707987) (lf 50031738707987)) (lf 101167352037526) (lf 1513254010252525640) (lf 140754200363192)) (node (lf 2885984291) (lf 33539064504365) (lf 122060556427466) (lf 3293453)) (node (lf 128105521160359) (lf 9371810785588751548574) (lf 127558852591782) (lf 3162443))) (node (node (node (lf 29139004497941) (lf 98967321215016) (lf 29139004497941) (lf 29139004497941)) (lf 11216124826914795126824) (lf 128106595131529) (lf 132507192058031)) (node (node (lf 1946378261) (lf 136352864600136) (lf 1946378261) (lf 1946378261)) (lf 31339638497305) (lf 51132995624981) (lf 69826438225983)) (node (lf 3557138469) (lf 139101174472891) (lf 139103053766861) (lf 3211553)) (node (lf 96218878664867) (lf 141300197728433) (lf 1117020816129196200) (lf 3514795))) (node (node (node (lf 47832447000599) (lf 105565196386356) (lf 47832447000599) (lf 47832447000599)) (lf 3691421747) (lf 119860459299010) (lf 141303419363537)) (node (node (lf 14832607389) (lf 136353804124246) (lf 14832607389) (lf 14832607389)) (lf 106115288703145) (lf 47834326425623) (lf 141304359002305)) (node (lf 56628003266595) (lf 35738356244535) (lf 122610245099679) (lf 3211569)) (node (lf 3020251173) (lf 97322144410151951708749891) (lf 130857655943338) (lf 3342701)))) (node (node (node (node (lf 13423018121) (lf 3539321) (lf 13423018121) (lf 13423018121)) (lf 1433647) (lf 1630279) (lf 139104396091597)) (node (node (lf 84122774184073) (lf 136351656640566) (lf 84122774184073) (lf 84122774184073)) (lf 12685058213) (lf 15906611405) (lf 2040021)) (node (node (lf 14966841503) (lf 139653681234026) (lf 14966841503) (lf 14966841503)) (lf 11584834533905444192282) (lf 51133398278171) (lf 3350935)) (node (lf 1384489) (lf 140200686117047) (lf 195720318058532) (lf 3350935))) (node (node (node (lf 3422724115) (lf 98966247473176) (lf 3422724115) (lf 3422724115)) (lf 12819226795) (lf 5436416071) (lf 61030076833839)) (node (node (lf 120407194837147) (lf 117660629778496) (lf 120407194837147) (lf 120407194837147)) (lf 35737953558581) (lf 16107839688) (lf 208915598770236)) (node (lf 87650737709102135901454371) (lf 68723570860061) (lf 122060489179290) (lf 3244303)) (node (lf 128105521160357) (lf 1581121) (lf 132506789404873) (lf 3211601))) (node (node (node (lf 86321931657363) (lf 116559507521576) (lf 86321931657363) (lf 86321931657363)) (lf 106114751783085) (lf 1044945627757707400) (lf 140203773485231)) (node (node (lf 4093878293) (lf 119860995244116) (lf 4093878293) (lf 4093878293)) (lf 66524816023577) (lf 51132995510293) (lf 1720444884026638398)) (node (lf 99517413499043) (lf 139100906021037) (lf 1135028616763637916) (lf 3309861)) (node (lf 129204227498147) (lf 7121298999747529801888) (lf 61030076801067) (lf 3457381))) (node (node (node (lf 87421443301523) (lf 1474612) (lf 87421443301523) (lf 87421443301523)) (lf 3959873587) (lf 5167996997) (lf 141303419347153)) (node (node (lf 4228128799) (lf 126458467762266) (lf 4228128799) (lf 4228128799)) (lf 136901614280873) (lf 14899929238) (lf 141304224751857)) (node (lf 10847144912193109418018) (lf 69823350956087) (lf 139652943790238) (lf 3391797)) (node (lf 4094042157) (lf 111063963566275) (lf 8389501035) (lf 3408241))))) (node (node (node (node (node (lf 548899) (lf 3391859) (lf 548899) (lf 548899)) (lf 11879686315) (lf 5704851525) (lf 7584194605)) (node (node (lf 118209782161559) (lf 138550545711156) (lf 118209782161559) (lf 118209782161559)) (lf 1482805) (lf 7315497029) (lf 9445818464107210014928)) (node (node (lf 6375596055) (lf 2031736) (lf 6375596055) (lf 6375596055)) (lf 136901614182553) (lf 8120885333) (lf 1157564759124410560)) (node (lf 127005338443943) (lf 69823216705567) (lf 811043) (lf 3408183))) (node (node (node (lf 147339658756124) (lf 3416479) (lf 147339658756124) (lf 147339658756124)) (lf 3154468903) (lf 12027736550504854519879) (lf 1135039063399170220)) (node (node (lf 720660063086346376) (lf 116560715481146) (lf 720660063086346376) (lf 720660063086346376)) (lf 11437260579666835947542) (lf 7449747535) (lf 138555109834932)) (node (node (lf 106113677910169) (lf 139654620758136) (lf 106113677910169) (lf 106113677910169)) (lf 104466222637210) (lf 12765570287955624935450) (lf 3383707)) (node (lf 10920724715757726105608) (lf 140200551866551) (lf 1612349146650951718) (lf 3547567))) (node (node (node (lf 10134659219) (lf 119856968712216) (lf 10134659219) (lf 10134659219)) (lf 8781505959783715651750) (lf 128106595147973) (lf 110620845065368920025317422)) (node (node (lf 120409073901723) (lf 131954281152576) (lf 120409073901723) (lf 120409073901723)) (lf 35737953558553) (lf 6107619411) (lf 17249050845)) (node (lf 1351717) (lf 68723839311901) (lf 68725718556749) (lf 3277077)) (node (lf 8560118005452542083208) (lf 11806208974138999439392) (lf 136905372803273) (lf 3359067))) (node (node (node (lf 99516339658901) (lf 128654135607336) (lf 99516339658901) (lf 99516339658901)) (lf 106114751766697) (lf 58829979607107) (lf 1144046262788341934)) (node (node (lf 12684861595) (lf 136353669906516) (lf 12684861595) (lf 12684861595)) (lf 136901614297269) (lf 14295802005) (lf 140754603065566)) (node (lf 98967590576290) (lf 139101174472861) (lf 52232909938719) (lf 3522857)) (node (lf 129205167022243) (lf 9445602263833815416992) (lf 131407546245323) (lf 3457383)))) (node (node (node (node (lf 1597603) (lf 3252619) (lf 1597603) (lf 1597603)) (lf 11879686309) (lf 117111478853827) (lf 8389500973)) (node (node (lf 819742003801809042) (lf 116560447045686) (lf 819742003801809042) (lf 819742003801809042)) (lf 33538930286629) (lf 14832738507) (lf 9445818464106941382832)) (node (node (lf 12819112095) (lf 131956831289446) (lf 12819112095) (lf 12819112095)) (lf 9150449853405299277976) (lf 8120868937) (lf 3162371)) (node (lf 127005875298467) (lf 96114251527134608856825886) (lf 7181459523) (lf 3391803))) (node (node (node (lf 13691617436) (lf 3359103) (lf 13691617436) (lf 13691617436)) (lf 7449468967) (lf 127008023044291) (lf 69826572574823)) (node (node (lf 828750302635262088) (lf 128655343566906) (lf 828750302635262088) (lf 828750302635262088)) (lf 105015642742935) (lf 7449731143) (lf 17249018041)) (node (lf 105563922088088) (lf 1548349) (lf 122610379350171) (lf 3195149)) (node (lf 128104447402149) (lf 140200551833759) (lf 131407143297191) (lf 3211591))) (node (node (node (lf 1220629) (lf 136349643374616) (lf 1220629) (lf 1220629)) (lf 62126769446957) (lf 128106595147913) (lf 140203907735787)) (node (node (lf 981886983952629915) (lf 1638472) (lf 981886983952629915) (lf 981886983952629915)) (lf 35737953542185) (lf 6107586579) (lf 16980484285)) (node (lf 29140078370853) (lf 106115557187765) (lf 121510733455565) (lf 3244315)) (node (lf 10994520702001000833058) (lf 141300197744825) (lf 1117024664621465800) (lf 3277151))) (node (node (node (lf 954862087519248530) (lf 139649252048936) (lf 954862087519248530) (lf 954862087519248530)) (lf 864788446912544936) (lf 129206375243971) (lf 1657386792527724592)) (node (node (lf 14832378013) (lf 1753174) (lf 14832378013) (lf 14832378013)) (lf 101717107875993) (lf 6376054807) (lf 140203706269886)) (node (lf 56627600613411) (lf 9298010295745849426076) (lf 69825364418591) (lf 3260715)) (node (lf 1053944578930204834) (lf 5570601027) (lf 130857723322538) (lf 3457387)))) (node (node (node (node (lf 145140366901257) (lf 3449251) (lf 145140366901257) (lf 145140366901257)) (lf 15906218149) (lf 116561655931074) (lf 132507057873069)) (node (node (lf 1253401) (lf 126456051843126) (lf 1253401) (lf 1253401)) (lf 11363464594523139899412) (lf 15906513101) (lf 679987)) (node (node (lf 14966579355) (lf 131957099724906) (lf 14966579355) (lf 14966579355)) (lf 11584834534455804051498) (lf 1794139) (lf 3227907)) (node (lf 1035927981128999074) (lf 140200686117051) (lf 195720318304292) (lf 3277117))) (node (node (node (lf 1425566) (lf 3473791) (lf 1425566) (lf 1425566)) (lf 12819243183) (lf 1646665) (lf 69826572574767)) (node (node (lf 10404224882845128286226) (lf 139650460008506) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 855785096552431766) (lf 132505178579145) (lf 2072701)) (node (lf 2886000675) (lf 33539064504349) (lf 122060556427418) (lf 3326221)) (node (lf 128104447402121) (lf 9371810785588751483038) (lf 1071984270166769830) (lf 3195211))) (node (node (node (lf 46732801155093) (lf 100066832859176) (lf 46732801155093) (lf 46732801155093)) (lf 11216124835161333678124) (lf 1044949476249747652) (lf 140203907735727)) (node (node (lf 6241361947) (lf 138551887888456) (lf 6241361947) (lf 6241361947)) (lf 66524279119913) (lf 46734814781461) (lf 210015244632158)) (node (lf 10773132750418941878306) (lf 103916399665325) (lf 139103053766813) (lf 3277089)) (node (lf 102816082665643) (lf 141300197728417) (lf 1117024664621220008) (lf 3375461))) (node (node (node (lf 47832446984211) (lf 109963242962996) (lf 47832446984211) (lf 47832446984211)) (lf 3959857203) (lf 128656552321218) (lf 141303419363505)) (node (node (lf 8117414157133615939732) (lf 138552827412566) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115288703129) (lf 52232641372183) (lf 141304358969585)) (node (lf 56628540137507) (lf 69823350956091) (lf 140202699612319) (lf 3309873)) (node (lf 4094009387) (lf 13356277955) (lf 1941613) (lf 3285391)))) (node (node (node (node (lf 13423149193) (lf 3187075) (lf 13423149193) (lf 13423149193)) (lf 3288719403) (lf 56630687899719) (lf 139104396091565)) (node (node (lf 101715094462613) (lf 138550679928886) (lf 101715094462613) (lf 101715094462613)) (lf 12148056213) (lf 8707854109071898132676) (lf 2039989)) (node (node (lf 1318945) (lf 136355548954736) (lf 1318945) (lf 1318945)) (lf 105016045559963) (lf 52232909905995) (lf 3416479)) (node (lf 26940786663461) (lf 140200686117039) (lf 1892455) (lf 3375425))) (node (node (node (lf 5570207763) (lf 100065759117336) (lf 5570207763) (lf 5570207763)) (lf 16040452267) (lf 4899528713) (lf 69826438324303)) (node (node (lf 120407060603027) (lf 119859653066816) (lf 120407060603027) (lf 120407060603027)) (lf 31339772813353) (lf 5839167571) (lf 208915598639164)) (node (lf 11208532131) (lf 35738221977645) (lf 1810525) (lf 3260687)) (node (lf 128105521225897) (lf 35738356260913) (lf 132506789404841) (lf 3244369))) (node (node (node (lf 99516071190675) (lf 117659019165736) (lf 99516071190675) (lf 99516071190675)) (lf 132503030849709) (lf 1044949476249747592) (lf 140203773452463)) (node (node (lf 6241361941) (lf 1736788) (lf 6241361941) (lf 6241361941)) (lf 66524279021593) (lf 12544200348022960848916) (lf 141304358887647)) (node (lf 99517413531813) (lf 139100906021021) (lf 1135028616360984732) (lf 3227943)) (node (lf 129205167038635) (lf 9445602264933595545776) (lf 13355938164705535475786) (lf 3539301))) (node (node (node (lf 100615582834835) (lf 126455917625396) (lf 100615582834835) (lf 100615582834835)) (lf 3691405347) (lf 7315497035) (lf 141303419347121)) (node (node (lf 6375612447) (lf 138553095848026) (lf 6375612447) (lf 6375612447)) (lf 136901614280857) (lf 14430027926) (lf 141304224751809)) (node (lf 96218610196643) (lf 69823350956079) (lf 139652943757470) (lf 3424565)) (node (lf 7315267629) (lf 1613893) (lf 7315742797) (lf 3441009))))) (node (node (node (node (node (lf 141841429446674) (lf 3424627) (lf 141841429446674) (lf 141841429446674)) (lf 11611234469) (lf 5704884293) (lf 68727060930637)) (node (node (lf 118208171532435) (lf 139650057355316) (lf 118208171532435) (lf 118208171532435)) (lf 33538930286643) (lf 7315628109) (lf 9445818464107210014896)) (node (node (lf 6375858207) (lf 2064508) (lf 6375858207) (lf 6375858207)) (lf 9150449853405433594024) (lf 5839167513) (lf 1157564759124345024)) (node (lf 127005875314855) (lf 69823216672815) (lf 7181492323) (lf 3424567))) (node (node (node (lf 1417373) (lf 3441021) (lf 1417373) (lf 1417373)) (lf 4228243499) (lf 118210990497987) (lf 1957999)) (node (node (lf 828750302635278484) (lf 117660227125306) (lf 828750302635278484) (lf 828750302635278484)) (lf 11437233557518980268054) (lf 5302214727) (lf 2039929)) (node (node (lf 106113677893785) (lf 139654889193596) (lf 106113677893785) (lf 106113677893785)) (lf 855787295844155546) (lf 12765561280206010400794) (lf 3178761)) (node (lf 10920724719606218129416) (lf 140200551866543) (lf 131407277777095) (lf 3490115))) (node (node (node (lf 10403094675) (lf 1245208) (lf 10403094675) (lf 10403094675)) (lf 1450033) (lf 110514274869385) (lf 110621361578709332567638062)) (node (node (lf 120409073868947) (lf 136352327729216) (lf 120409073868947) (lf 120409073868947)) (lf 66524816023607) (lf 5839151171) (lf 17249050813)) (node (lf 29139809902627) (lf 68723570810925) (lf 68725718556701) (lf 3227927)) (node (lf 8560118009301034123400) (lf 106115691421881) (lf 136905372803241) (lf 3391835))) (node (node (node (lf 117108525703317) (lf 131952670539816) (lf 117108525703317) (lf 117108525703317)) (lf 132503030833321) (lf 12175256455500821782594) (lf 1974385)) (node (node (lf 14832345243) (lf 138552693194836) (lf 14832345243) (lf 14832345243)) (lf 106115288719529) (lf 120960574849172) (lf 140754603065534)) (node (lf 98967590600869) (lf 7084401006900703232156) (lf 69825364451407) (lf 3162411)) (node (lf 837765199746654370) (lf 1597507) (lf 130307900137643) (lf 3359083)))) (node (node (node (node (lf 13020446866) (lf 3375481) (lf 13020446866) (lf 13020446866)) (lf 12685025453) (lf 117111747289283) (lf 110016824881924623630434348)) (node (node (lf 963857191877664914) (lf 117659958689846) (lf 963857191877664914) (lf 963857191877664914)) (lf 11363464596172608782372) (lf 15906480331) (lf 9445818463007429755056)) (node (node (lf 14966595743) (lf 136354877866086) (lf 14966595743) (lf 14966595743)) (lf 1531963) (lf 5704851481) (lf 3187075)) (node (lf 127005875364007) (lf 106115691405495) (lf 7315677221) (lf 3440955))) (node (node (node (lf 385055) (lf 3383707) (lf 385055) (lf 385055)) (lf 7449600047) (lf 117661167575234) (lf 62129856897103)) (node (node (lf 1269787) (lf 131953878499386) (lf 1269787) (lf 1269787)) (lf 104465954168998) (lf 7449862223) (lf 16712016057)) (node (lf 1335331) (lf 35738222026805) (lf 121510733373595) (lf 3244301)) (node (lf 97318121824393) (lf 7084410014100092207262) (lf 130857454854342) (lf 3227975))) (node (node (node (lf 29138736029715) (lf 138548666662936) (lf 29138736029715) (lf 29138736029715)) (lf 62126769446953) (lf 128107132035269) (lf 132507192090799)) (node (node (lf 1286173) (lf 128656283091016) (lf 1286173) (lf 1286173)) (lf 35737953542169) (lf 1744981) (lf 1153060608667254972)) (node (lf 3020234789) (lf 106115557187757) (lf 139103053766869) (lf 3277083)) (node (lf 10994736874783114616866) (lf 141300197744801) (lf 1117024664621465768) (lf 3318163))) (node (node (node (lf 954862087519273109) (lf 100067638165556) (lf 954862087519273109) (lf 954862087519273109)) (lf 1080961229026328744) (lf 129207314784459) (lf 141303419363561)) (node (node (lf 12684861589) (lf 128657222615126) (lf 12684861589) (lf 12684861589)) (lf 136901614297257) (lf 5839052823) (lf 141304359002361)) (node (lf 56628003282983) (lf 9298023808193998979228) (lf 12913148743045081579550) (lf 3309867)) (node (lf 1053944579064422562) (lf 5033746499) (lf 1071986469458493610) (lf 3178861)))) (node (node (node (node (lf 110512261243017) (lf 3473785) (lf 110512261243017) (lf 110512261243017)) (lf 15906349229) (lf 116561924366530) (lf 139104127639757)) (node (node (lf 3825410069) (lf 128655075131446) (lf 3825410069) (lf 3825410069)) (lf 11363464596172608667668) (lf 14832738501) (lf 203416228479026)) (node (node (lf 12819095703) (lf 136355146301546) (lf 12819095703) (lf 12819095703)) (lf 11584834534455804051482) (lf 52233044189259) (lf 3260675)) (node (lf 1035927981531660455) (lf 106115691372719) (lf 195719646969892) (lf 3277119))) (node (node (node (lf 1204243) (lf 3539327) (lf 1204243) (lf 1204243)) (lf 16040468655) (lf 44535120453701) (lf 69826438324327)) (node (node (lf 10404368998033204142098) (lf 109964048269376) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 104465886920854) (lf 14027423944) (lf 68726792364093)) (node (lf 3422871587) (lf 68723570860085) (lf 999920078253801626) (lf 3162383)) (node (lf 128104984289445) (lf 9371810785588483047582) (lf 130857387475110) (lf 3293515))) (node (node (node (lf 46732801187861) (lf 102265856147496) (lf 46732801187861) (lf 46732801187861)) (lf 11216124835161333661736) (lf 936859236700815496) (lf 140203773485287)) (node (node (lf 2214830101) (lf 139651399532616) (lf 2214830101) (lf 2214830101)) (lf 66524279119897) (lf 6241820741) (lf 210015244632126)) (node (lf 95119098552483) (lf 103916399665309) (lf 139103053717709) (lf 3359011)) (node (lf 129204361732267) (lf 141300197695665) (lf 1925227) (lf 3391845))) (node (node (node (lf 47832447049751) (lf 116560312827956) (lf 47832447049751) (lf 47832447049751)) (lf 3557187619) (lf 128657491853515) (lf 141303419347177)) (node (node (lf 1302559) (lf 139652339056726) (lf 1302559) (lf 1302559)) (lf 136902151184565) (lf 122609976533143) (lf 141304358969537)) (node (lf 56628540203047) (lf 35738356211759) (lf 140202699579551) (lf 3195187)) (node (lf 7315234859) (lf 13624713411) (lf 7584194667) (lf 3309935)))) (node (node (node (node (lf 368669) (lf 3219847) (lf 368669) (lf 368669)) (lf 3288719399) (lf 56630687883331) (lf 1135039063399416012)) (node (node (lf 88520954929289) (lf 139650191573046) (lf 88520954929289) (lf 88520954929289)) (lf 846777897163456660) (lf 5436465227) (lf 2072789)) (node (node (lf 35736342732825) (lf 138554572243056) (lf 35736342732825) (lf 35736342732825)) (lf 103916399583387) (lf 52232909840411) (lf 3449251)) (node (lf 31338833174565) (lf 140200686117023) (lf 1612349146651181126) (lf 3408193))) (node (node (node (lf 1812127763) (lf 102264782405656) (lf 1812127763) (lf 1812127763)) (lf 12819226791) (lf 5436416069) (lf 69826438324271)) (node (node (lf 120409073885339) (lf 1572928) (lf 120409073885339) (lf 120409073885339)) (lf 31339772813337) (lf 6107603027) (lf 1711436585126035516)) (node (lf 11476967587) (lf 35738221977629) (lf 68725718605909) (lf 3293455)) (node (lf 6789194545579406164104) (lf 11806208975238779568176) (lf 136904835915977) (lf 3342673))) (node (node (node (lf 117108257235091) (lf 119858042454056) (lf 117108257235091) (lf 117108257235091)) (lf 106114751783081) (lf 1044949476249731208) (lf 1144046262788374758)) (node (node (lf 6241624093) (lf 126458065109076) (lf 6241624093) (lf 6241624093)) (lf 106115288719541) (lf 14832804037) (lf 141304358887615)) (node (lf 810742502202319010) (lf 106115557138605) (lf 1826911) (lf 3309863)) (node (lf 102816082649251) (lf 9445602264933595545760) (lf 13355938164705535475754) (lf 3359079))) (node (node (node (lf 118207768879251) (lf 128654940913716) (lf 118207768879251) (lf 118207768879251)) (lf 3691405331) (lf 5436448837) (lf 141303419314385)) (node (node (lf 4228112411) (lf 1884262) (lf 4228112411) (lf 4228112411)) (lf 106115288604825) (lf 122060220711062) (lf 141304224686273)) (node (lf 100616656707747) (lf 69823350956063) (lf 843875) (lf 3473717)) (node (lf 4094009381) (lf 4899512387) (lf 7315742765) (lf 3457393))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2374494c50511d9 0x21ca496c9051257 0x21ba497c2c1058e 0x24c6497888b05a2) (w 0x142647685091199 0x24ce44582d910a9 0x13f249ac2d11115 0xfdc2f54937810a)) (q (w 0x200c417880e9273 0xb1c49dc6970d52 0x24fe38f8826927b 0x1ce401849418d72) (w 0x1c4440f87389287 0x5dc4a2c0070062 0x1014466494782ea 0x252e21584f89293))) (q (q (w 0x18044a6c3410d75 0x25461c086d6929f 0xb24a9c34d0649 0x1e0a4aac6190c2e) (w 0x25664078957905e 0x94386881d0e55 0x17c24aec00712b7 0x1c34003495f88e2)) (q (w 0x258631485a08e1b 0x94396c7130e59 0xd24b2c73912c7 0x5140a149678cb6) (w 0x85c247802c92d3 0x25524b5c5ed0be6 0x154c016496d86ba 0x1c0a9895a92df)))) (q (q (q (w 0x1f0639287c092b7 0x25c638e877b0521 0x23724b9c4f91259 0x1cc15249759292) (w 0x25e60a8886092ef 0x164c3edc7210fb5 0xc924bec81712f7 0x31c29a497f8726)) (q (w 0xea42bb86ec9303 0x1f9640087e49307 0x2616423805510f5 0x1d603b8075128d) (w 0x1f5c4c3c8251021 0x262e37886e49313 0xea44c6c3a70069 0x26460ea8326931f))) (q (q (w 0x23fa4c9c48f0a71 0x16042f149958c52 0x266637a86e4932f 0x1f9a4cdc2430069) (w 0x267e410899d905e 0x16042fd894d0bba 0x16042fd85dc9343 0x6042e085b29347)) (q (w 0x16042fb85de934b 0x26a632e8034934f 0x1c4c3888583000d 0x26ae25f86968e27) (w 0x165a4d6c57f0b29 0x20bc3ef49af880a 0x9d419b828e9363 0x1d3c3fa876c9367))))) (q (q (q (q (w 0x261e4c3877a8edb 0x16ca3d7c80d0f5d 0x205441949b58856 0x26e63eb8596936f) (w 0x1e2a4ddc42b09f9 0x26f618a878b8e4a 0x165a3aec80d0eb9 0x1c743eb89bf8afe)) (q (w 0x15c428049c19022 0x204c40a87fc9387 0x271e4d8880e938b 0x203c4e4c82f1059) (w 0x1f6c3bf49cb8dae 0x26e638e89b88eff 0x2044412877b0525 0x273e1b1802c939b))) (q (q (w 0x14023c0c7230f01 0xb7c15849d18ae6 0x275638e87e093a7 0x208a4ebc9570ef1) (w 0x20bc40149d9904a 0x1d8a4edc6970ef2 0xcc435e47218e42 0x205c3f285a08ec7)) (q (w 0x1c943fc866a93bb 0x9ac1f149df905a 0x278e30089ac93c3 0x2dc39c881f0e95) (w 0x12bc36b47398062 0x204c354474b8db2 0x203c35449e58e3e 0x27a6416872513cf)))) (q (q (q (w 0x20743a449eb8dae 0x27b64f486d88e93 0x26fa4f7c71f1025 0x27c641687250faa) (w 0x27ce3c1882f0f39 0x272a4dbc9b70dad 0xb24e5c6a90c5a 0x20943eb461d8c3a)) (q (w 0x27de4f486d493eb 0x1aa24fcc8250ef5 0x1e4c1a549cd939a 0x27f625286d493f7) (w 0x20b24ffc41b0b3d 0x8fc01a47c18f82 0x280e21585ae9403 0xf123b0c9f50ec1))) (q (q (w 0xe941924a058f3e 0x28260c385b0940f 0x1682505c38f0561 0x168a506c57f0c5a) (w 0x15fc2cf4a0f8afe 0x1df2509c62d1423 0xe6c4e94a15927e 0x186e30d861c93a7)) (q (w 0x20b439287d50b2d 0x285e50a86bc8c3b 0x1f5250cc341052e 0x190436a4a1b9392) (w 0x1d963918764943b 0x279c39287df141d 0x287e063832a93cf 0x1ae2510c2730525)))))) (q (q (q (q (q (w 0xcdc18b4a238c02 0xc438d8740944b 0x27f23a0c7d10e37 0x180435d49fd8946) (w 0x1e5a514c331144f 0xe2c3cbc73d0fea 0x26c43ea4a2b8062 0x1f063e086d4945b)) (q (w 0x1f52517c37b0db1 0x209c35c4a31905e 0x28d632689989467 0x1b6a51bc9c91041) (w 0x1f543168725105a 0x28e640886a88db7 0xdec36b4a3b8e3a 0x28fe0b485b6947b))) (q (q (w 0x7123bdca3b0ef5 0x205c3544a3b82fa 0x290e2dd85b09483 0x1ba2522c6530069) (w 0x147434b4a478736 0x1c943f388030bba 0x25ba28ec6bf1042 0x125c20b47e78aaa)) (q (w 0x292617382ae92df 0x194c525c18b0b61 0x273e1b289ce949b 0xda2527c187038d) (w 0x105a1b4c36b004e 0x1eca1b5c3f70916 0x1dfc2ca47b3903a 0x1cfc3e787f694a3)))) (q (q (q (w 0x1f62322c0310c8a 0xa42529c5931282 0xd0435e4a5580aa 0x29662fd86b894af) (w 0x9e4386c70f0e19 0x296e20285928e1f 0x92409c9411025 0xcbc147472b8e56)) (q (w 0xf024a0c2d104ea 0x18dc51e4a5d865e 0x297e2fd894c947b 0xc2530c2730549) (w 0x207c388496592ca 0x298e2fb85928e23 0x26dc3c34a658b02 0x17ec35d4a678546))) (q (q (w 0x17f4203859294d3 0x5c42d14a6b8b02 0x29be1b982a494db 0x157c299407380e6) (w 0x29ce263870c94e3 0x168253ac4030b25 0x24fc3ec4a778c6e 0x29e60ce866a927f)) (q (w 0x167a53dc93f14d1 0x1f542ca4a7d8c6e 0x1c8e39187a294ff 0x14ca3d1c4750a75) (w 0x16042ca4a8188ea 0x1c743eb85949507 0x189c37247d79022 0x2a1e31586d4950b))))) (q (q (q (q (w 0x19aa544c6270b3d 0x5441494a8b849e 0x2a3e20d8456951b 0x1a5a548c151052d) (w 0xc5a401c7251006 0x5d42d04a93865e 0x2140554a958afe 0xa4c26c8596952f)) (q (w 0xa3c3bf89ae9533 0x20543f149af82a2 0x1e1a54ec8331537 0x2a7e4198787902a) (w 0x2a861bd8a2f0546 0x1a5c2d089d51009 0x15414949d582e2 0x2a962fa85929547))) (q (q (w 0x1c7c553c8330da9 0x28c43c1471f8fc6 0x28c60a889ac8f07 0xa3a544c41b1511) (w 0x161c2cf4aa984e6 0x10ac2e74aab8c52 0x2abe0a8828e955b 0x1af44f2c9e5104d)) (q (w 0x2ace40986a89563 0x1af255aca370da9 0x19942f54ab7946e 0x1c944108a229573) (w 0x20bc3fc4abb905a 0x2082416c82d157b 0x15fc5364abf9362 0x1aa430088129583)))) (q (q (q (w 0x1c7441186b89587 0x1c9441086b88e3b 0xb4435447258fbe 0x2b1e19b86bc958b) (w 0x164a50bca17051d 0x1c41524ac98c02 0x2b364f28a569597 0x1e8a567c99f0bbd)) (q (w 0x1ae2568c00b018e 0x1bcc5234ad38bf2 0x1b6454f82a495ab 0xc254fc38104f6) (w 0x1d4151473b8e76 0x17dc5414075854a 0x2b6620e8a1095af 0x1ffa56dc3750dad))) (q (q (w 0xdc415747ff9002 0x2b7e31385ea95bb 0x13e2565cacb09f5 0xbfc1ed4ae18836) (w 0x2b9631385ec95c7 0x296e2bf860114b5 0x1e8a573c6010cd1 0x1e22574c00b0092)) (q (w 0x1e1c15247898f4a 0x189c5084aeb904e 0x18043928a1295db 0x295c15d8aea8e4b) (w 0x2aec36b4aeb84e6 0x2bbe1bd8aea9577 0x1f62578c3af0dd9 0x1c743fd47d9902a))))))) (q (q (q (q (q (q (w 0x195c372471d8cd2 0x1f0e40a87c295e7 0x24a57ac24f0cd9 0x2bde05580ad008a) (w 0x24b257cc275051d 0xe543854afb89d2 0x164a57ec6ed0dca 0x11d2516c59f145a)) (q (w 0x1dfc1474aff87ee 0x25ee4bd88089603 0x69239bc81d0e6d 0x160448547618ec2) (w 0x2c045184b038afe 0x15dc3744b0182a2 0x2c12583c3ad160b 0x26aa584c035131e))) (q (q (w 0x22224bdc40512f6 0x1b9a4d5c27504e6 0x13ea585c655074e 0x201434b4b0d822e) (w 0x2c3e1b982a2900b 0x2c4e1618b1184f6 0x230a58ac495096d 0xac258bc8ad0662)) (q (w 0xed258cc3990102 0xac1b34b1b8236 0xf241574b1d8052 0x155c01643c987a2) (w 0x261c14745578ab2 0x93c1ba83be8ab3 0x218448189091152 0x1f8e4db87e2963f)))) (q (q (q (w 0xec61d980330761 0x222a0c6c18d056d 0x254436b83b386ea 0x9ec1c08316936f) (w 0x2c8e0c38a489643 0x1022592c187055d 0x2c9e2ca859b0b06 0x187e30f802b0c41)) (q (w 0xcac19180e512d5 0x1aec4ec87fa8c43 0x1682595c66b1653 0x131446d4b2d8afe) (w 0x2cc60458034965f 0x1f7a599c5cb0d65 0x180459547df957a 0xff42588456957b))) (q (q (w 0x4240708128966b 0x2ce60f18620966f 0x15c43764b3b806a 0x2cfe21384f8967b) (w 0x106c36a855f09f1 0x2d0e0f283229683 0xe325a2c6370da9 0x18bc31880310f2e)) (q (w 0x1e5e31386ec871b 0x7025a3c2070645 0x2d26153814502d2 0xc8a5a5c0170155) (w 0x12943364b4d8282 0x2d3e09f8164894b 0x2d4602380e300d9 0x1ea25a9c5cb1259))))) (q (q (q (q (w 0x78c19147a9903e 0x88410f82a296ab 0x1eae40687aa96af 0x1cb6012872d0ee5) (w 0x1c440034b5984a2 0x2ca659486688e23 0xf8a5adc5c70d65 0x17e435d4b5d821e)) (q (w 0x20944118a2696bf 0x943e787329047 0x2d8606e82908e67 0x2d8e02983490521) (w 0x2d96117822d0545 0xc25b3c3490d79 0x37435e47378e6e 0x2dae0ee832296d3))) (q (q (w 0x2db630986150059 0x1fa25b7c1150649 0x20543be47e9904a 0x14e25b8c28f0efb) (w 0x5c0564b738bce 0x1fb640087ec96eb 0x19a2400c2bf12ed 0x49c1f24437886e)) (q (w 0x20b641686d696ef 0x15745bcc02b06dd 0x8141384b7b81e6 0x9f40aa859496fb) (w 0x122c57f4b7f8d26 0x2d3e1038b4e95ff 0x2d2a58cc2e91631 0xc145994b81860a)))) (q (q (q (w 0x28b62bf8a2c9707 0x25ea1c6c62d0719 0x1c54003497b8b02 0x1c5e38b80068e2b) (w 0x92003c719000d 0x1cbc01247198e62 0x9639a80248e5f 0xc2398c73d0061)) (q (w 0x1d5c09d40318e7e 0xa0e3bb82828277 0x1a5a1f9c7a707e5 0x201c34b47359012) (w 0x1a5e40586968e7b 0x1e421f9c7d307e5 0x20bc3e2473f8f4a 0x4ee417813a8eaf))) (q (q (w 0x1f1a3bbc8250f19 0x2094402478d904a 0x1cf640a873c8f23 0x1da23b3c81d0ecd) (w 0x207c3da4769903e 0xa0e40f82828f4b 0x1d1a3a1c80d0e85 0x203438a4747901a)) (q (w 0x1c5e3fa87168e2b 0x1cc238cc7f50e31 0x1f3c3db47318fea 0x1e3e780068f4f) (w 0x92018c7cf0061 0x8c45be40258f36 0x1ed61398b7e8f37 0xefa3dbc14f1359)))))) (q (q (q (q (q (w 0xb0c0b882a313e6 0x57a3e2c27b06e6 0x82c2f9415f840e 0x11c41fd47c78bd6) (w 0xdcc16183be8f9f 0x9d41668aae8fa7 0x15443e3802c8feb 0x5444d948058a56)) (q (w 0x57e09f815e900f 0x20262f587c70c49 0x168c279c4f3054d 0x202e2bf81710f22) (w 0x1aea406c0290191 0x18044038815942a 0x8142f6481d866e 0x209604482b0903f))) (q (q (w 0x211a402c54d1009 0x21ba417c8ed0a16 0x8e401a4aaf900e 0x26564ca890096fb) (w 0x24125bfc1190125 0x103422b4b85905e 0x2e262088456970f 0x24144668513108d)) (q (w 0x2e2e08c808e8a27 0x2e3633786770bd5 0x19945c7c0330af9 0x244c560889e9723) (w 0xe0436c4ac190da 0x18042fd89149727 0x2e5e2c08592972b 0x2e664508a2f1111)))) (q (q (q (w 0x2c0c5cdc5fb0b25 0x2e7e5cb891a973b 0x225a5d0c1150191 0x2e8e5c98899150e) (w 0x2e7c5d2c5fb1235 0x1b645c983b2973f 0xdd41c0888a8767 0xece1d98b98974f)) (q (w 0x24253bc58714ed 0x16ec2d740918232 0x2ea65b685ea9733 0x2eae0f28b6d0bd9) (w 0x50a5d6c18b0b6d 0x4a25d7c23d0482 0x4c0d34bb1821e 0x17ec44b401385ba))) (q (q (w 0x2ed61fb85389767 0x2ede16582c91071 0x2edc42a82dd1079 0x2ee631485de976f) (w 0xefa310c1e50c41 0xd25ddc3730662 0x75c2f74bbd8aee 0x2f0613d82a2977f)) (q (w 0x242447c856311d9 0x1fd619787f49787 0x2f1642982c110a9 0x2f1416482d510dd) (w 0x27bc5e3c6a9178b 0xb544394bc99066 0xb444294bcb90b2 0x25125e5cbcb05b2))))) (q (q (q (q (w 0x1545464bcd8b0a 0x2f362c18bcc951b 0x2e4c5e7c7911061 0x2f4e34c890697a3) (w 0x24b23a3c7470e75 0x9d43c84bd597a6 0x1f1612787c497af 0x73a3a1c7430e5d)) (q (w 0x1d123b5c7150ed6 0x1aa25ecc0590e2e 0xe0c4b24bdb85aa 0x1a7c4834bdd870a) (w 0x1b525eacbd517bf 0xe041524be19062 0x237428188cc97c7 0x2f9e3d9872a97cb))) (q (q (w 0xa3a5f4c17114ed 0x2fb61998beb829a 0xba45f7c0850561 0x5bc0b6894497e3) (w 0x2fd604284fa97e7 0x26ea5fbcb190af5 0x2f2c3544bf9810a 0x183c01287f297f7)) (q (w 0xdd416c89ec8fe7 0x1336266871493db 0x2ff62af807109f5 0x2ffe26084c30e19) (w 0x165a4ebc9d70fe9 0x3006149869109aa 0xb545f6c27517d9 0x23fc31689029807)))) (q (q (q (w 0x301e32585ae980b 0x240c604c42b0b76 0x166c2868603119a 0x2404386872b080e) (w 0x160402b805111fe 0xa4c2c185850afe 0x27d44fc87911806 0x9d40a886a91022)) (q (w 0x2414605c2d5097e 0x237443088f917a6 0x2f5643d8bdf17aa 0x166a39cc2290e71) (w 0x1dec57c4c0d82a2 0x17f42ef477b82a2 0x3046123866c981f 0x144a609c1690345))) (q (q (w 0x15c1484c1597ea 0x306613a8335182f 0x231260dc1db0bd9 0x73a60ec8c30c56) (w 0x23023b6c0b70eda 0x1d1c03c4c1f8c5a 0x1e3a03cc2a516ca 0x8a418d474793de)) (q (w 0x1c543a7873b016e 0x8b40d147178e2e 0x2bc29a422d8446 0x308e2c089169843) (w 0x227a53fc80314fd 0x23da612c8cb06e6 0xe5c01a4c27897a 0x30ae04282b11853)))))))) (q (q (q (q (q (q (q (w 0x30be1818c2d9632 0x20c41528bfd0db1 0x5040f34bfd8f0a 0x130426187109863) (w 0xad4042892c8983 0xf7412381a302d2 0xdc41c0889305d2 0x18ac4804c33899e)) (q (w 0xba46154c359206 0x160c38b4c2b9632 0x12f42b688030b0a 0x4141524717895e) (w 0x23b4615889300f2 0x1b6436b84af0e2e 0x14402a88471866 0x1c844ab89c90526))) (q (q (w 0x205c40789f90eee 0xcb419a86a91022 0x145448282d50ef6 0x1c5e34c815104ea) (w 0x15ba615c77b1209 0x1d443e881210a0e 0x12bc06887370e36 0x1b641e081010452)) (q (w 0x1e7c18b83150dae 0x1de44fc878b1392 0xb34197837504ea 0x1d4631b890081a3) (w 0x22fc068c0d10fe9 0x242443085150e2e 0x1c5c34f88dc8e2f 0x1c4a38bcbd5120e)))) (q (q (q (w 0x10ac2db47138b0a 0x2f562dd8a028fa3 0x30ce43f862b1101 0x30de440862d10f9) (w 0xc6238bc71710f5 0x1d9c2c680b7039e 0x1cbc38a88030e92 0x51c02884d30e56)) (q (w 0x2be460c8291090e 0x1ddc56386bb1806 0x204440789d913f2 0x1aa416a8275066e) (w 0xe1428a890505aa 0x201a2c6c8610706 0x2b1c4138c398efa 0x23fc2bf89ae9877))) (q (q (w 0x240c2e285b9119a 0x9d419b86b3103a 0x26be45f82eb10c2 0x283461ec7e50e69) (w 0x240c47f81690afe 0x1acc2e285bf055e 0x30bc47684bd17ca 0xbac4d782d3108e)) (q (w 0x16344308893117e 0x1c5c1b8838106ea 0x2da2c6c4cf04ea 0x9d460c829100a2) (w 0x30fe2ed81ce935f 0x2414620c2d50ef5 0xc5a621c861066e 0x20843be878b135e))))) (q (q (q (q (w 0x1de2622c275104e 0x1cac5f681f7137a 0x2b1c35d85450a8e 0x1cc439b874f188a) (w 0x1caa4dec275066e 0xc5c2a289af0e92 0x1ddc60c8bed158e 0x20cc418877d13b2)) (q (w 0xcdc4de874b135f 0x14414a4c4584ea 0x7c0a680b7188f 0xc5409c85db039e) (w 0x1df439e878b062e 0x176e13a88271042 0x15142a3860d0e55 0x1dbc2ed8ac70d76))) (q (q (w 0x1cc401887370e9e 0x176e19b86d70e96 0x7dc399876f039d 0x15142a385d90272) (w 0x1ddc56386bb062a 0x20cc418873d13b2 0x23b425e85db1893 0x224c45f8847185e)) (q (w 0x311415e82cd05a6 0x218428a8275066e 0x30e43c745db9886 0xcdc1148315188b) (w 0x26bc36b4c4b84ea 0x26be13a83371896 0x211c626cb190069 0xb341698893117e)))) (q (q (q (w 0x176c10d89af057a 0xc5a10dc8610a2a 0x9d419b8101188a 0x1b6461c88328bb7) (w 0x312436c45db8bb6 0x30bc47684bd0ada 0xb4c44988bf108e 0xbc2ed82bd059a)) (q (w 0x16344308c430436 0x242413a8717066e 0xe43a780b68437 0x9d45f682910e32) (w 0x176e2dc86b28b1b 0xa522ecc5d9039d 0x24fc35d49af829a 0x1d0e3a180589873))) (q (q (w 0x1dea621c9d917f9 0x1c643e5477b866e 0x24122a4c5490f97 0x23743bd8c458d36) (w 0x1dec16a8c448ef7 0x86c38b886111ba 0x1dee51b86d88437 0x30ea615c3371855)) (q (w 0x1a6c46e4c3b8a7e 0x23e46158c3b188b 0x30ae430821b0e2e 0x30ee2af8bf51785) (w 0x1b5425480b31799 0x1d5c4e485210a46 0x2b1c41388210e7a 0x30ec46e853f097e)))))) (q (q (q (q (q (w 0x224c48288470d36 0x1c5c1c2838311f2 0xb5415e821b04ea 0x2b1a059cc2b05a6) (w 0x237436c853f146e 0x2414423869b1876 0xb4c05988f91126 0x86c38b82bd05aa)) (q (w 0x2ce48488611856 0x86e4a1860b12c5 0x2fd238bc489096d 0x183435d4bcd8abe) (w 0x3d261dc3391857 0x2cc43d4c4980c2 0x2f8e13d8be28167 0x250a627c60d0f6d))) (q (q (w 0x17b21c1c3850706 0x51c1494c518396 0x31563b481ce98a7 0x2d8262bc48712c5) (w 0x3444304335866a 0x18b44a588fe96c3 0x2d8445f86ff1206 0x23345fa889312a2)) (q (w 0x2d8628a89290a1a 0xc5402881010e71 0x1ce613a8291062e 0x211c2af8b6111b9) (w 0xe045fa889296c3 0x23e46058bc298b3 0x237443080b316c2 0x24a25b0c8dd0a22)))) (q (q (q (w 0x224c42382e917de 0x1aa440889f9151a 0x1b641b88375117e 0x237416a8b611726) (w 0x9d44838861120a 0xcd613a8334951b 0x5c435489591781 0x38c023806a96c3)) (q (w 0x316e0c482ae9817 0x1d5262ec18f0b6d 0x45429c47558e62 0x2a365ef8a8c98bf) (w 0x2412630c767039d 0x20cc4f7886117b6 0x31044304a8d951a 0x2a364828a8d066e))) (q (q (w 0x104a5edcc5f0a65 0x213a62fc3f5088a 0x1a6c5464c6397ea 0x9d419989ae98cb) (w 0x26be5d085388667 0x14ca633c3750db1 0x280a364c5eb0d92 0x3a40954a038b7e)) (q (w 0x289e19b8a2698d3 0x73a635c2d31039 0xcce00080390666 0x2952636ca150521) (w 0x28545634c6f85a6 0x208e4118830942b 0x8a44a1862b18a9 0x1d2c36b81470202))))) (q (q (q (q (w 0x2be418b83150db2 0x1df43bb89c917da 0x2c7c3d0879f0f3a 0x240c1ba832f059a) (w 0xc3c37e86fb117e 0x2f72114c86104ea 0x18cc2a285470c12 0x20ac36a8ac70d76)) (q (w 0xcdc3bc87811392 0x54462387128df7 0x237437ec4bd0e7a 0x1e745f788ec8f3b) (w 0x272436a86330706 0x211c51388271042 0x218413a86fb18de 0x2cc1148907066e))) (q (q (w 0x2a341c0889306e2 0x15ac47646fb91ba 0x18245ee879d97ea 0x2b1c35d85450a8e) (w 0x157c1c08893066e 0x1e762af879c963f 0xe0c19b82750df9 0x31643be88ed11ba)) (q (w 0x211c58f88270f3a 0x237437d855f18d6 0xe0444982eb18ca 0x1c1c481890710c2) (w 0xe0e0598a8d0452 0x1bee19b88230db1 0x165237ec77d0521 0x54430083330e26)))) (q (q (q (w 0x18d431589430ed2 0x272418b83150dae 0x20843ec877d0f16 0x23b42b68a27104e) (w 0x211c449879d17ea 0x157c40e82d3057a 0xcce19b82750df6 0x26f209cc1390bb1)) (q (w 0xc5c56381010a7e 0x1de43c0878b1056 0xcdc13a82d318de 0x240c1c1833285a7) (w 0x2a34114890710c2 0x3e42c643338166 0xc5c1e0853f0a8a 0x1ddc3918c19158e))) (q (q (w 0x20c441b877d13b2 0xb3419b82751066 0x2b1c29f80d08707 0x4043aa812081a3) (w 0x1c8c60c83170782 0x2084415877d0f16 0x312c16980d1104e 0xe0c36c874b0dae)) (q (w 0xdd4166869b11ba 0xcdc1998701117e 0x2a344308229120e 0x244a059c2750166) (w 0x2cc48440d18afe 0xb4e19b8c408453 0xcce1fb848b0825 0xe0e2c5816d0b41))))))) (q (q (q (q (q (q (w 0x26b21ccc3991851 0x1636506860114f2 0xce42ecc6090d75 0x18263d5872e8673) (w 0x21ea37dc33b0d79 0x141445c42298452 0xb5416688c68eab 0x208e2c387908f3b)) (q (w 0x69c0d2821f04a9 0x101453241a5802a 0x29e631a86d6937b 0x216a546c7db0e69) (w 0x286c5434b1f8a0a 0x242a623ca6517db 0x312e36a8a870c5a 0x15ba56bc15115ad))) (q (q (w 0x140c46a47418e82 0x29561678a5498ab 0x148262cc73f1055 0x73a632c8210eae) (w 0xa420f9c13303e6 0x12fc2914987930e 0x31be2b386d498d7 0x16c2638c4c70e21)) (q (w 0x159c50e4c738c96 0x25862c3896098eb 0x257263bc01708b5 0x165c305860d07fe) (w 0x13c34982770b2a 0x1f6414b828f00a6 0x14e1a082cf0efa 0x31e602782790521)))) (q (q (q (w 0x31ee25581071285 0x19aa63ec1110119 0x8ac1108a0d0fbe 0x31ea3efc62d0c02) (w 0x37c3ef8c7f92c6 0x1aec36b81ff0806 0x27244d685930d72 0x1fec3fc87d913b2)) (q (w 0x18b42bf86010ffa 0x100c21d86688807 0x164a201c62d0c02 0x20d43ec87ff086e) (w 0x180420186d51066 0x552201c62d0afe 0x1dcc3ad8251129a 0x87c06f89630e66))) (q (q (w 0x19ac0ff81310906 0x28342c686b90d76 0x27643ff89ad0b26 0x20c441a87d91536) (w 0x18b42bf86011066 0x12ac23f84b28263 0x1ae424084b282ab 0x5542c987db1052)) (q (w 0x180433487370f72 0x1b5c3ef81070afe 0x4c436a84ab0806 0xb9415741558c5a) (w 0x1ea426b840885cb 0x13ac21144378906 0x1ae41f484370f5a 0x1fec3ec89d90b26))))) (q (q (q (q (w 0x100c25581550ffa 0x4c436a857f0c02 0x10fc25941558c5a 0x7fc01289fd0f7e) (w 0x26b435d866901be 0x120c4fa89d90ffa 0x28b439287e11536 0x18b409881550b3e)) (q (w 0x1e42012c6010afe 0x30aa098c58504ee 0x5a456e4155868e 0x52c4ad44038dae) (w 0x161413b873c886f 0x3cc246802c8877 0x164a21fc5350a76 0x11ec204447f951a))) (q (q (w 0x1c961d283228b1b 0x16543adc693051d 0x2b5a3dcc7d90efa 0x1fea3dfc581151a) (w 0x18ac2c98a8b13ea 0x5443dc47df8b02 0x7323fcc341059a 0x1aa23fec225026a)) (q (w 0xe324adc669138a 0x168415382a30206 0x1f541a089b112ae 0x15fc5188b0102e2) (w 0x824195438d84e6 0x8241b749c5864a 0x25c43c24a8d8656 0x2b763f085a092e3)))) (q (q (q (w 0x14e2615c3f50865 0x10844a24c81817e 0x9c311441f883e 0x54c54144218052) (w 0x2a0e087812a8c47 0x2082641c113075d 0x10044ae4c859006 0x1ba2643c057080e)) (q (w 0x10ba644c3950dee 0x12e422f4c8b8b7e 0x2a4085812a991b 0x93c3e9410b815a) (w 0x205640a82908fa7 0x323e2c185850e19 0x1cc43e685050add 0x1cc63eb86a88adf))) (q (q (w 0xdec15147cd82a2 0x32460f185ec8faf 0x324e1c38b650dad 0x32560c183970569) (w 0x9ba64bc25f0489 0x161c4ea4c99846e 0xd4c19149d58c52 0xb244ee86a89937)) (q (w 0x15d429949dd82e2 0x327e1f58466993b 0x1c643ca4ca18952 0xd1c2ec47958696) (w 0xc8c11c81e8868f 0x328e01c80b48bb3 0x3034652c4830d71 0x41436c4ca78c16)))))) (q (q (q (q (q (w 0xe261c482a51953 0x1cda655c4a90a51 0x6442db4cad8c7a 0x32c60c885b0995f) (w 0x32ce38085c50d65 0x1d0256ec17115b9 0x297265ac6d90e96 0x305a52ec2bb06e6)) (q (w 0x1dc1524c17867e 0x1de13982bb06f2 0xefa1bcc1e90651 0x158c5504cb78682) (w 0x158c3bd8a569543 0x67465b4cb98a7e 0x1e1c391828f0546 0xaec41988370efa))) (q (q (w 0x6761a0837b04e6 0x32ee0f183a70655 0x167a65ec243076d 0x13dc22b4cbf8956) (w 0x330e0f1832a9983 0x13ea662c5bd0b61 0x1c2a663c0a51506 0x7e41df4cc98c9a)) (q (w 0xc8a665c33d051e 0xcf45f54ccd874e 0x333e29f86bc97d7 0x334613f84c30f21) (w 0x334e115821f077d 0x335637c839b0dcd 0x64a66bc2790f21 0x2145054cd9847e)))) (q (q (q (w 0x1ba266ec2e919b7 0x9c266fc6ed0cde 0xab42804ce1846a 0x3ec07e86d899c7) (w 0x339637886e881f7 0x1b9a673c37f12c9 0x305c3954ce9874a 0x1a0e34181c899d7)) (q (w 0x33b61ff85830b2d 0x1c0a677c6370dad 0x33c61ef83db0d02 0xada2b5c56b1439) (w 0x15a436c4cf38116 0xcbc13a8b0099eb 0x92c0a781a299ef 0x33ee2b984fa99f3))) (q (q (w 0xcf619e8153052d 0x33f630683430d75 0x1b9a67fc6f10dcd 0x19646484d018cae) (w 0x26ce50a89b29923 0x28560a582770525 0x340e173838f1649 0x53c0a4c14912b9)) (q (w 0x5bc11685a0829f 0x68c0fe896292bb 0x522682cbf31286 0x34120a4c9ad0f6e) (w 0x15fc0a7814912ba 0x101c20084368293 0x10de1a086c0829f 0xb0413985590d51))))) (q (q (q (q (w 0x1b0610381e68ab3 0x11ca3dbc0e50191 0x158c36a4d058916 0xe3615e838c9a0f) (w 0x342607980e7064d 0x220443987c510e1 0x342e429887d10de 0xa8a686c0ef00d5)) (q (w 0x2992687c2730576 0x1d6a688c6a91312 0x10a40074d138b1e 0x22cc587889c9a2b) (w 0x88c4a14b0f9192 0x345e36b874b01f6 0x197468cc39d0dcd 0x1ba268ec6f31a37))) (q (q (w 0x182c53a4d1f873e 0x34860c285b094eb 0x1d6c2cb4d238b7a 0x1332692c7d90efa) (w 0x3cc01644cb8996 0x163c3c844cd8936 0x29e61108a789a4f 0x34a61aa83570059)) (q (w 0xac2695c1e50be1 0x13ca66cc2b319b2 0x17dc2ee44f38d2a 0x54452887f49a5b) (w 0x34be1b2895494a3 0xf6a698c26b0d0d 0x50407081610352 0xa7c1578323064a)))) (q (q (q (w 0x34ce013838f05be 0xe3c69980e312a5 0x34d61fc85ea9a67 0x34de22e8c2b08bd) (w 0x34e62cb86930525 0x71a629c27718a5 0x2c0269dc18705da 0x31c29c4d3d857a)) (q (w 0x1f6c414894e9a7f 0x350e3008a529a83 0x2da61a48b69052d 0xca26a2c5fb0b29) (w 0x26242cb4d47818e 0x352e0fe83be9a93 0x25da6a6c4710a65 0x12bc3344d4f86f6))) (q (q (w 0xd0c1df44a38946 0x354619886ba8687 0x354e1be86430dad 0x1b5a6aac055052d) (w 0x209a6abc635070e 0x356e4a68d598ff2 0xd0413989711a9d 0xaa26aec2c500aa)) (q (w 0x6745174d5f858e 0x35862a386bc833b 0x15044b14d63868a 0x9cc1484d658a86) (w 0x35a606c83c09acf 0x27ae1bd82c713d5 0x2a2a6b5c3f90861 0x1682416c62b105a))))))))) (q (q (q (q (q (q (q (q (w 0xdec2bf81710fc6 0x35b6302872a8fc7 0x50a6b7c2d90d51 0xdfc36c4d7182ce) (w 0x35d60fd82529ae7 0x20026bbcab70dad 0x27d42c9480184e6 0x2cb26bcc8110afe)) (q (w 0x35ee32186d70456 0x2922521c6511485 0x255c5e04d7d8736 0x9cc1534d7f8ef2) (w 0x360e20b845e9b03 0x117a6c2c00d082d 0xe543734d878b96 0xf1411082529b13))) (q (q (w 0x18041c643c58782 0xbe40348b74871b 0x362e004806c85f3 0x17b2520c7db1481) (w 0x27fc22b4d8d83ca 0x363e09f816093ff 0x1aea6c8c37b1a1d 0xcc43e94d93866e)) (q (w 0x15415f82908fa7 0x365e19b88149b2b 0xaca6ccc00b0191 0xaba6cdc08505c6) (w 0xaec5544d9d874a 0x367e1c08bc09553 0x3686421869f109d 0x20726d1c05f0095)))) (q (q (q (w 0x12463e4da5859a 0x1b0609f86c098fb 0x4e2618c2391861 0xfac2c6413983ee) (w 0x16361738c9483ef 0x348a64ac6570b6d 0x161c53e4d238ca6 0x2fae1668bea94fb)) (q (w 0x34b267bc2cd19ed 0xb543e64d2d8b02 0x2ce36880b28f9b 0x8a26d3c6d10451) (w 0x38c0164da98336 0x188e2ff86229b57 0x353a5cec5d71739 0xa140594d4f858a))) (q (q (w 0x1f7e2fb87de8167 0x224a6d4c2851b51 0x36b647684fb0116 0xd26d7c08b09f5) (w 0x5c0e34db18482 0x36d600b81c89b67 0xd0430082cd1601 0x36de45d88f110ba)) (q (w 0xeb46dcc3ab0069 0x36f608b899a9b77 0x36fe2fa85eb1729 0x116c22e8491082d) (w 0x370e4ed87f49b83 0x19824b8c97112ed 0x196c37349778486 0x36c26e3c3ab1b8b))))) (q (q (q (q (w 0x3bc1b74dc98232 0x3a400b80a89b97 0xaba6e6c12b025a 0x20c27d4dcf8306) (w 0x39c24b855c9ba3 0x374e1b5853b0a66 0x15726eac4890971 0x14ec29980e70926)) (q (w 0x77c1914dd79baa 0x376e0078dd9874e 0x2aac2cf8adf119d 0x22dc21b88271536) (w 0x10146a1443790ea 0x15fc21b88dd0afe 0x1a7448188ff0c02 0x1bdc20d8bd30d36))) (q (q (w 0x21d66ed8034886f 0x32424d8437084e 0x39c29e8b7b0aba 0x14ec29981110092) (w 0x1bdc34d86990d3a 0x36ec62d443789f6 0x111c225849c95bf 0x3c56f808c9bb7)) (q (w 0x14fc47c4ddd806a 0x284447f4ddf91ba 0x378e2bf85929bc3 0x1ae44138a9b1bc1) (w 0x230c57588969bcb 0x17ac1b88dbb10fe 0x167c55586270dda 0x1a7448188ff0afe)))) (q (q (q (w 0x1a6c5e98ddf0dee 0x13ec575c0711536 0x377c35c88270836 0x379e5e984370d36) (w 0x196c376823b0be5 0x37863138de09bd3 0x2a6c27d81170dda 0x379c30f8de9006a)) (q (w 0x106c34c86b9104e 0x1a6c5e984371bbe 0x13ec2fa8aea9bcf 0x220452b88c495d7) (w 0xd26f4c6b90c02 0x1bb42f681170476 0x11cc2478de11bd7 0x13e420d83f908f2))) (q (q (w 0x37a44138a9b09f6 0x2bac6f344799bbe 0x1bdc6f4882708f2 0x377c27c841b0d3a) (w 0x1b9223cc69b17a6 0x322575c6e91b7a 0x14d41918de18092 0xa4015848d06de)) (q (w 0xd432d823d08ea 0xaec5a48aa89bcf 0x2d263c3877d0682 0x23126f4c601115d) (w 0x2b1c4138b490c02 0x2d266f489ab1b5a 0x37945a486011101 0x1574195802704e2)))))) (q (q (q (q (q (w 0x14d423785e90a7a 0x20c08886610032 0x1b7c6f380330116 0x13a45e9869d0c4e) (w 0x1ab437b80710836 0x10dc6b5845f07f2 0x11e46e986ab1bae 0x1a6c27c84fb15d6)) (q (w 0x9c2ae4b498d32 0x14d40b2848d1b5b 0x6463e80090382 0x1a6c34c869d1bba) (w 0x13ec57586ad0d56 0x11d2356c4f907f2 0x59c01582151bd6 0x1fc00b800f0286))) (q (q (w 0xd411d82350d5a 0x1bb408b8a011b76 0x35ac1fc845f1692 0x11e46e98dd7086e) (w 0x13e427d8aeb0d56 0x10de34d86990d3a 0x115423cc3f90865 0x14cc07380c88d5b)) (q (w 0x45c1d74b498a76 0x21c41988d0a875f 0xb3442a4d0b90e6 0x2abc42a4ddd8576) (w 0x37960a88856955f 0x215c455838d1111 0x321435c4de7915e 0x29be15d8a6e9bd7)))) (q (q (q (w 0x10da6f6c571086d 0x123423a44379296 0x21c413d886e9bdf 0x37ce20e8a2c9be3) (w 0x11c42174df5880a 0x2e6e2c08b9a9bef 0x19126fcc18b0285 0x1b54290822f0952)) (q (w 0x37ee4e487570db2 0x35423f1c6370fc5 0x28dc6334dfd93b2 0x1cac3b381cc9bff) (w 0x4f464b81668ecf 0x46c50085b0992f 0x380e34e887a9c03 0x2962702c4611345))) (q (q (w 0x10145164e07956a 0x21c061804a945b 0x382e0c081c49c13 0x383656d8a371aa1) (w 0x72c2ef4e0f90e2 0x384e2dc8e009c23 0xac2102c20504d9 0x21c270ac1190236)) (q (w 0x6340074e178452 0x1ec0074e198186 0x38761828b749c37 0x12a70fc18b0069) (w 0x141443c4e21822e 0x38961ce80349c47 0x9743454e27873e 0x38ae0e582189c53))))) (q (q (q (q (w 0x149c29081011945 0x334c09a8c608203 0x121c06a85f90e56 0xce45e08317062a) (w 0xcc413d87631aa2 0x255c408877713b2 0xce640d8723101e 0x21ba290c017037d)) (q (w 0x5c57b4c618596 0x334e2e48db29947 0xca2716c63710fd 0x44c29a4e2f817e) (w 0x862719c11b1c63 0x4446f04e35828a 0x38de32e86ec9bc3 0x26d271cc089056d))) (q (q (w 0x17042d849b58b86 0x38f61fc84729c77 0x2d6e180870116b5 0x2ea271fc23b03cd) (w 0x8f40f34e418c9a 0x14e20f3c5f10bd6 0x2a745964e438a9a 0x36c39b89fa9c8b)) (q (w 0x12b408181fb077a 0x25740d1828f0526 0x2cb42d182a3054e 0x26c44ab87650f02) (w 0x5442cb87d50fba 0x40e15e81710afe 0x2dba1dec761137d 0x8f437647618236)))) (q (q (q (w 0x37823b2c3a70646 0x36f42d849fb81ce 0x25542f64b6f8566 0x391e2df84549b7b) (w 0x392610b8215053d 0xce616383390d51 0x392e449817111fd 0x3936490837b1189)) (q (w 0x393e3738db1056d 0x31e2728c5750069 0xbb45f74e53859e 0x395e10981649cab) (w 0xada6a2c5811a89 0x24ea72cc2af0142 0xb272dc27505a2 0x2a5a72ec5510a9a))) (q (q (w 0x80c1474a9785da 0xb272fc153135a 0x398e0ee8e61817e 0xd2732c323064a) (w 0x399e2f585f1047a 0x352a734c64f0069 0x1d2c3224d4b8406 0xb6445d46458dae)) (q (w 0xe3c1574e6b90ba 0x39be1748b849cdb 0x160453485fb159d 0xd741ad802c959f) (w 0xd441a7802c9ce3 0x1aa43a3831486a3 0x1974373474786ea 0x7860f080349ce7))))))) (q (q (q (q (q (q (w 0xaba19cc3730671 0x1c7c53b4e6f9cde 0x1dfc403471f8c6e 0xb6c165888a9ceb) (w 0x2104163883c9cef 0xd6c5b54e779cee 0x1cf42c4807496d7 0x36462b40758f0e)) (q (w 0x253452b81fd1a2e 0x209c4198cb70782 0xb20fec3410f42 0x14d429980bf08de) (w 0xd841af802c8b13 0x1a0433b821886bf 0x315e0c382b286c3 0x9ba656c63f1959))) (q (q (w 0xe943764d178466 0x39ee0b0829e9cf3 0x16d273ec70b0dc9 0x29a44674e7f8b86) (w 0xb846e74e8191aa 0x71410682709d07 0x14f46104e85838e 0x1ba2743c763062e)) (q (w 0xb845924e898e16 0x384670883229d17 0x1402746c47103cd 0x3a3e2bb808b0b5a) (w 0x266a748c0890a01 0x8d43454e938236 0x3a5e21685b69d2b 0x33ca74cc3410781)))) (q (q (q (w 0x3a5c0074cf3875a 0x33ce6798e391352 0x3a74bc08b1351 0x11c42f54e9b885a) (w 0x33163288cc49d3b 0xd274fc25f037d 0x60c15b4ea1875a 0x3a9632a8cfe9d47)) (q (w 0xad604282e90569 0x364c62ccc59062d 0xeb44cd4ea7866e 0x1402754c6e90dca) (w 0x1bb474b818d1d36 0x16b471c4eab9b76 0x3aac6dd8e910dda 0x3a4432e8bbc9d23))) (q (q (w 0x3aac6dc86e69d57 0x38e2755ce910aee 0x2eb2756c035031e 0x63c15b8cf309ee) (w 0x3aac37086dd177a 0x7a2748ce911d57 0x45419587610412 0x3ac603e830c9d5f)) (q (w 0x39fa759c36b08b1 0x20c01a4e7f8856 0x3ade0ae829e9d6b 0x253a75cc6570dd9) (w 0x3af61688ebb93ca 0xfea705c1591c15 0x102c22c8ebf8912 0x3b0e57f85389d83))))) (q (q (q (q (w 0x3b1613585bd038d 0x167c2ef87e90fc1 0x3b1e2fc86290b0e 0x2cb44e3c9c70d51) (w 0xa4015836c9d93 0x444024809286db 0x3b3611f83b69d97 0x3b3e08b81110655)) (q (w 0xb4768c46f1751 0x2fc07783289da7 0x120624085489dab 0x105a76bc35d0059) (w 0x24bc6884ed98d3e 0x3b6e437888110fe 0x232448c82d11a21 0x3b6c4414edd923e))) (q (q (w 0x3b7e4a688be9db7 0x211a770cedd1245 0x23b446e8ee38a0e 0x23c453288ee9dcb) (w 0x238462388e29dcf 0x311c48c4ee991d2 0x166a775c91f124e 0x9447f4eed972a)) (q (w 0x3bc650d85929ddf 0x1f642cd4ef38db2 0x16043e64ef59066 0x219c48e88811def) (w 0x1c7c4884ef9922a 0x40a77dc9271232 0x21ac44e888504e6 0x3bc462541039222)))) (q (q (q (w 0x2e943e688869de3 0x1a2a77ec92510da 0x3c061368eff8e0a 0x165a77ecefd124d) (w 0x2945c24f038fb2 0x1aa2783c4e51e0b 0x26245cf4d499a92 0x33bc50d8b9c9e13)) (q (w 0x3c2e48b890f1246 0x3522786c5fb0f99 0x3bf47858bcb1606 0xf2c3454d499606) (w 0x2e6c49143cb879a 0x2a45c24f0f922e 0x21fc0a888649e23 0x2c0c789c597173a))) (q (q (w 0x3c5e41986d89e2b 0x13e278cc0c90a71 0x12f44524f1b888a 0xe6c73e4f1d914e) (w 0x3c8672588609e3f 0x3c8e47184bd11e1 0x1b2792c5870b41 0x3a605480ab01d2)) (q (w 0x3c12793ca651231 0x9d45124f298126 0x3cae5ca8592944b 0x3c9e7958f27123d) (w 0x8a44584f2b93ea 0x3cbe28489049e5b 0x322798c2291165 0x944574f3381c6)))))) (q (q (q (q (q (w 0x8a445a88ab1e6b 0x22b279ccf311e6f 0x2cc45988571e1a 0x3c660048f189e77) (w 0x3cf608d81130a6d 0x1aa44924f199e32 0x1f6c4e488170db2 0x35bc4924f3f8faa)) (q (w 0x205c36c886d1196 0x165c3ea87db1392 0x24927a0cb030abe 0x1b644844f0b9e16) (w 0x1f547a2c9c91e87 0x2c0c7a3c55f0b2e 0x18a41988abc9e93 0x246c4658921049e))) (q (q (w 0x21b44938913116a 0x3d3630e86d89e97 0x105c1b580291e31 0x8ec2f64f19801a) (w 0x35bc4654f4f8486 0x26c44b04f5190da 0x227c5cf81710faa 0x249c489891b1242)) (q (w 0x16047a3496190da 0x3c247a84f539236 0x25a47a04f09924e 0x34427a0c3711a56) (w 0x232c490889f058e 0x5147a34f519236 0x27bc35482b9037e 0x17247a886d91066)))) (q (q (q (w 0x157c1b88f0b1e82 0x24927a0cd2b1606 0xc743674f519ea2 0x1aa27aac5390e12) (w 0x17247aa4f579cee 0x3d04350814302ce 0xe9c1c881df1402 0x46c01a83a1046a)) (q (w 0x24642fb891e9e83 0x1f647934f55972a 0x2584793c6d91066 0x3d6e2af8f599606) (w 0x17147ad86a11ae1 0xe845d68f410b96 0xd450081df074e 0x1114299811b1d26))) (q (q (w 0x10540158d2b08a6 0xdc41fe841706d6 0xd26b8cf19001a 0x77c0a14f198752) (w 0x26e27aec23f1e83 0x1a6c5c249b9828a 0x24c2098453014a 0x3ccc07085710052)) (q (w 0x2bfc76185330192 0xcc6b8800d0012 0x59a7afcf4f1b76 0x247a7b0c5bd0d46) (w 0x3b0a7b1c919188e 0x2420980290192 0x2eb27b2c033001a 0x3d961218f65088a))))) (q (q (q (q (w 0x3d7c1b883fd1e91 0x2457f8b491eca 0x8fc11d8143028a 0xe5c4b04f498066) (w 0x3d3c7a44f4b9e96 0x35127a4ce33006a 0x249448b86d91436 0x1b646df8ef49ebf)) (q (w 0x3d840a28f511ec6 0xdc41fe84130056 0xe841c88243001a 0x1a7c57f85330abe) (w 0x38cc01a8f5d074e 0x3d7a6dfcf491ae2 0x1a8c7b186d91792 0x36fc2dd85c31ea2))) (q (q (w 0xdc41fe8f5d028a 0x2bfc299855f0742 0xd41d3869f0722 0x2f267a48d711c66) (w 0x36fe20984911dfd 0x17240168e351a91 0x27a26a4c3fd0822 0x35246df4e35858e)) (q (w 0xb40ab82189a93 0x35247ac85cd0822 0xdc41fe8bc90d46 0x8d411d8243001a) (w 0xd41d083a70722 0x14cc2af80bf1c66 0x3b0c18e869f15fe 0x2c0218ecf491ae2)))) (q (q (q (w 0x2e9413982bd0682 0x227c43689131196 0x35045cf4ba5910e 0x2f2644389211196) (w 0xc726a0cb951de6 0xd47a78d710d36 0xfd420a431d9c66 0x12443454d49888a)) (q (w 0x113c24884189ae3 0x1064005880c9b7f 0x1fd4435480d882a 0x3bd645988851192) (w 0x238277fcb9f124d 0x24727a4c8cf0a1a 0x8a44544f59804a 0x3d7e5ca86ba9ebb))) (q (q (w 0x3d8648c8a63123d 0x3c9e5818f271211 0x1c127b1cf330159 0x3d8c63e4f658dc2) (w 0x15f47b1c4fd0092 0x3d941cb83cb079e 0x352434586e10b8a 0x114c11a82431b7e)) (q (w 0x35421e5c033101a 0x11fc3ed8f1d1052 0x26ac7534f1d8b26 0x2bc5ca8e031bce) (w 0x9ec25e89d49ecb 0x247c44e886b11ea 0x22cc48c88e71222 0x24b42df85cb1eca)))))))) (q (q (q (q (q (q (q (w 0x20341b883ab0ae2 0x3bcc48449d58066 0x3bac5ca85b71606 0x11c7994ef38abe) (w 0xdc41fe8ef29e67 0x3d9611f82431a92 0x3d923dfc4bd0f7d 0x14e429983cb13aa)) (q (w 0x366420b43cb86d6 0x1b3c3508b1d01ca 0x2756019839d0dc2 0x21ec1148de51e8d) (w 0x9c0728161053e 0x15f427e82ab1bc2 0xdc42dd85c91606 0x29944904b1d9e66))) (q (q (w 0x35242db4a659236 0x1b3c0728de09b33 0x24927b2c70909fa 0x24727b3c8f70a0a) (w 0x3b9c282891714c6 0x3d9c36c88330fb2 0x3ba46cc8f651606 0x35241b883fd163a)) (q (w 0x20342af823f0486 0xf2c29989d50762 0xcc1b5831d0a72 0x1a2a531c3cb0d32) (w 0xf3c7b14b1d8dfe 0xf1c0df4d99879a 0x366435086cf1cae 0x15f434c85b70b9e)))) (q (q (q (w 0x27545318397163a 0x14cc40684530796 0x90c11f82350a72 0x35241b5831d0066) (w 0x1a7479b43c79b7e 0x16fc2e583cb920e 0xdac79e803493ab 0x3c3a1e3c3c714c7)) (q (w 0x1b6441989ef0d52 0x1c1258ecf3f1dfe 0xff4779868b0d56 0x226a6cccdbf1a92) (w 0x1e1c4f786a914c2 0x3c3e4848f171dcf 0x231a49ac92f1269 0x24d649a889b0576))) (q (q (w 0x15f4787807109f9 0x24d4787c55f1a92 0x3664350869910f6 0xe9c11a83a10a66) (w 0xdc4121823f0722 0x298c1e3836b1e7a 0x298e063800e878f 0x17046574d998a72)) (q (w 0x3cf60b182189e2f 0x1be40b183690431 0x14ca79fc6810b92 0x124425b4f6395fe) (w 0x34444574f65889e 0x3a9a7b3c8ad1162 0x24d47b38ee1172a 0xff43518edb1356))))) (q (q (q (q (w 0xe74345869b015e 0xd41b882350756 0x3d8c37186e11eca 0x3b861e38ec30226) (w 0x24647b4c6371221 0x21c42fd8ef69ed7 0x22b445988b110ae 0x1240474f6d8452)) (q (w 0x3dbe1fa842e811f 0x3d94345869b0e09 0x3b841da8243046a 0x144a7b8c3c71c66) (w 0x13dc2ea82b305da 0x22b27b9c5b7088a 0x35066a082290b02 0x249c43587df123d))) (q (q (w 0x17046a089191192 0x157c1fe8f730d3a 0x3506044800e8fbf 0x3dce222840d09fa) (w 0x1f7c7b9869b0b99 0x11147b747df8afa 0x3d8c7b887de9edf 0xed41d88243047e)) (q (w 0xf1c719831d06e2 0x38cc61447df9dc2 0x1a8c7b64c298fbe 0x17ec7534f6d8b7a) (w 0x2bc4448897113a 0x21ec76189ab0582 0x3c2c58e83710d46 0x157c1b883fd1eda)))) (q (q (q (w 0x3d8c7b2868b0e02 0x30a41dc8243046a 0x1f7c77083c71c66 0x1f7e716887c8773) (w 0x8a4614cde510e1 0x3d7c146887a9bcb 0x27643518eed163a 0x1b6441988310fb2)) (q (w 0xff477583711212 0xee47b1869b0abe 0xf1c34f83c71dc2 0xee62068f2e851b) (w 0x1732716c3a10069 0x3d9434d87050d16 0x3c1fa840d0b6e 0xedc65e8ecd046a))) (q (q (w 0x1a7c7198e2d131a 0xa3418e8ec3018e 0xe4401a431d878e 0x38cc146831d078f) (w 0x230c67788c0851b 0x2a4e13a8a92863b 0x38b645685f9115d 0x23da770ca9d14f9)) (q (w 0xc5a776c8d70a06 0x3db6458888304ea 0x3a9a29bcde10a6d 0x247444182750bf2) (w 0x221a7b8c8b1122e 0x3bb44744c339866 0x3a9e13a8ea69ddb 0x22744888be910d5)))))) (q (q (q (q (q (w 0x2a746774f759232 0x3de612185ea9eef 0x24944918f59121d 0xa367a7828c9eb3) (w 0xa361468e330069 0x1aa27bdc5711259 0x26040074f7d858e 0x39c08980c89eff)) (q (w 0x3b40528ee49f03 0x36ec2ae809301e2 0x3e0429d811b0ae2 0x3e0429d4f838016) (w 0x3e1e4b7800b1f0b 0x294a7c4c36b051a 0x3e2e7aa8a539606 0x2b43828397176d))) (q (q (w 0x2e5415c85c90d16 0x3b45298f0b163a 0xdc42db855d01e2 0x8fc121855f0a7a) (w 0x67c7a34397846a 0x2444435871f163a 0x3bac2c085bb0b92 0xdc41cb8919124e)) (q (w 0x1b6c48843978abe 0x2c0c7c5891f1ec2 0x17142e585bf1e96 0x157c29e8371072e) (w 0x3e0c7c4811b006a 0x36fc6a4836b07fa 0x125c20c845312de 0x1a6449646db851a)))) (q (q (q (w 0x1b143454a538ae2 0x3d4c30e8c4a972b 0xaac0df81451206 0x2c0c11a837109fa) (w 0x8fc08d857d0b6e 0x3d4a155c55f0486 0x273c10c81451e9a 0x8ec1b882ab0762)) (q (w 0x8fc2db8b03046a 0x2e542e7855f0486 0x90c11f82350b6e 0x294c08d80350fce) (w 0x3e0436d853b0d32 0x25bc20c800b08a6 0xff41b58d491b7e 0x14ea155c28d092e))) (q (q (w 0x21aa1d8c11315fe 0x2324488891f0f8a 0x2e1230ec8b3113a 0x61c2db46db95ee) (w 0x2e561218e9494a7 0xaae14684df0555 0x24444918b6110d5 0x3e1a5b0c8b3113a)) (q (w 0xcc44394c4b86d6 0xcbc30e4e95866e 0xa3426f8c4a8c3b 0x3d1e08d80349897) (w 0xa34625852b1ef2 0x50c00742ab8556 0x3d2e12186e49897 0x2b1c4408ad310fd))))) (q (q (q (q (w 0x239c25e88f49e9b 0x3d3471686b89ea7 0xd412185b69c5b 0x22d27a6c11b1402) (w 0x11c47c24f838452 0x2b1c4414f858016 0x342c4424f879162 0x3e262958ab89a17)) (q (w 0x3d3c0ee86650bd9 0x3e364b7828c9f17 0x1aa27c7c57109f1 0x3e324becf5512fa) (w 0x213a7c6c28d09be 0x23d4442889d1002 0x15c44cd86e49003 0x3e4e1d180349f23))) (q (q (w 0xedc08b811b09fd 0x46c1d84f959f26 0x3e5e2e484128763 0x2b264908ac9124d) (w 0xe5e08d83970069 0x46c1cb8f4f0069 0x125c20c845307fa 0xfd46df898f051a)) (q (w 0x3e666e982ab1f1a 0x205c18e8d6f10c1 0x165c3ea87db1392 0x231a7cdcb031212) (w 0x21a4487889b0fc6 0x5147cd8925122e 0x8ec11a83a10432 0x3e5449647e386e2)))) (q (q (q (w 0xf1c1ad898f0fc6 0x3e341fa83fd0762 0x125c20c85c90b76 0x3e64155828d0fce) (w 0x3e560ee85f08fc7 0xa347cc87e70fc6 0x1f8e7c683f70556 0x1f8e3f184df0519)) (q (w 0xff46e9898d072d 0x10642298dbf07ea 0x3e341d8828d092e 0x3d3427c43978556) (w 0x3e667c7892c9e9b 0xca27cdc3a11f25 0xedc11d84f90a5a 0x24b41e387e706b6))) (q (q (w 0xec41cb8f991f36 0xa347c683f50556 0xc847a3853a872f 0x3d1e1fb85f11e9e) (w 0x10342e68f4d1e5d 0x3d1c1fa87e3072e 0xde21cbc2ab1f1a 0x8d410c43798742)) (q (w 0x137c20b47e38476 0xde47ad4f4d892e 0xb405f80f30a76 0x15727adc3710fce) (w 0x26347ad80270d32 0x10642e285cb0b7e 0xe5c146849707fa 0x3d1c1d883f7001a))))))) (q (q (q (q (q (q (w 0xa3426f82ab1f1a 0x243431b8914851b 0x18b4315890a8557 0x296458b42ab8556) (w 0x2cf479743978d7a 0x3cba58bc5bb0ca2 0x125c2998f478ae2 0x24b27adc3330826)) (q (w 0x364c4584f8d8d46 0x1f6c40b88290d52 0x201a7cecf150bf6 0x1f7445688650f02) (w 0xae443d8f151f3a 0x8e479f478198b6 0x12405e82b7005a 0x19543738781001e))) (q (q (w 0xff426f8ec30822 0x11147c78f8d0d4a 0xa3458b8f5b0b92 0x241c1468cdf1ca2) (w 0x1e047528e508f03 0x2d823c0c28d19be 0x227446482c906e6 0x1f76459892310d6)) (q (w 0x3b2c35183071e21 0x24b426f8ec31e66 0x1a2a58bccdf0aea 0x394432a8b6184c6) (w 0xa3458b86f919be 0x11147c785c908a6 0x1e067ad844f0f02 0x221258bc54f12dd)))) (q (q (q (w 0xe047854f1182a2 0x230a78ac8b11136 0x3c2a79fc8ad06ea 0x3c2e45888c706ea) (w 0x3e7645983751191 0xccc20984970a65 0x3e86351887a9f3f 0x165a7d1c0c30069)) (q (w 0x3e964568c290b02 0x21ec1148f3b1161 0x225c5d98b969e77 0x2e6e5cd88ac9767) (w 0x246444e863712a1 0x3cea7d3c8b31222 0x374c7d4c9090d46 0x3bfc49f8a589f57))) (q (q (w 0x3eaa77fc91b124e 0x3e7c2dd85c91606 0xe045cd4fab8f02 0xe0444e4b9b9766) (w 0x39542894bb39166 0x3e9c5cd86d89cab 0x204440789f51392 0x24bc49a886e9f4f)) (q (w 0x3e9c5db86a8925f 0x3d7278ac9091e2a 0x10c427e4fa78d46 0x37847d385bd1e5e) (w 0x104c20a80291c86 0x13f42be4fad8666 0xa46f081151f5f 0x25bc20b836b0a72))))) (q (q (q (q (w 0xd462d800e9f63 0x15cc7dac8251f67 0x2c0c7d48fb09f6f 0x3eb422285bb0b92) (w 0xada3c0cfab0f02 0x27d45cd4fa9831e 0x2c743548bb31022 0x2e4c50d8b969737)) (q (w 0x245c491889b0bf6 0x3da436a4a1b9162 0x203c4fa89c9173a 0x2c743548f3f1022) (w 0xae414f8bca9ed3 0x13cc2d14fab9ed2 0xdaa279c9b112ae 0x10524d8c5330d3e))) (q (q (w 0x3ee63c08fad8d3e 0x3eee6f084fd1259 0x3cca7dec0290a72 0x11147dd4fbf822a) (w 0x105c1b585390052 0x1e0458b8fb90d3e 0x3ee61c0888c8f03 0x16ec68083331719)) (q (w 0x37c64d58df09f77 0x3d46188e590259 0x75c01a4e59804e 0x13941b48e591da6) (w 0x17b41b585310d46 0x337c3738575171a 0xa343c0864d19aa 0x396660d800e971b)))) (q (q (q (w 0xdcc42c880710e5 0x22aa7e0caaf054a 0x255c7e08c29137e 0x204440789f513f2) (w 0x3f066f88bc5178e 0xb0c52e8ee70f41 0x226c463888306e6 0x1c47e088b110d2)) (q (w 0xc1c08e812d0152 0x3b4c0258e588587 0xb0c57b80f50122 0x1a8c2728369060e) (w 0x337c1b585750a62 0x19341fe87dd0bd6 0x11147c785c908a6 0xa343c08fbb1eb6))) (q (q (w 0x1be437342c3971a 0x1e04326828d0586 0x3efc29c42c39e9a 0x27043544b8d8a66) (w 0x3b9e5e589f69383 0xadc1578eb1001d 0x30c72c802c9d63 0x76c2f84f5b8176)) (q (w 0x3efe0f085ec9f77 0x27027e0c3370631 0x30a443888ab05aa 0x270611488b110ae) (w 0xccc7cb86a30b76 0x17ac7e1c46f06d6 0x39a4161878107fa 0x3f0c5ed4fc58f02)))))) (q (q (q (q (q (w 0xb0c3c083fd1f8a 0x193467f42c39e9a 0x22841bd888899ff 0x399e5ed8e669f87) (w 0x2c5c3c0869f06d6 0x17247d642c38586 0x8641ea8f048f03 0x3f166a48f989f5b)) (q (w 0x3bbe4848eef1205 0x21ea7e3c55f1dd6 0x97c1f14fc99b26 0x3f2e15c8bb11cee) (w 0x3c2a76dc9351db5 0x3eb40164f699ed2 0x58c3858ecb017a 0x8e4119818f001e))) (q (q (w 0x19742db8bad0dce 0x3b0c7b18f8f1ca2 0x24b427286a30822 0xdac7de4fad9f1e) (w 0x2ebc5d64fcd882e 0x3eb47d38fcc9f9f 0x111422985cf051a 0x16da7d6c2c30baa)) (q (w 0x23a7e6c65d030a 0x60c15782b705da 0x38417f8a82811f 0x3b2c5c280a50152) (w 0x3f342e68453011e 0x15d42b88e511ede 0x3f147b184e51d86 0x364c48c4fcd9e9a)))) (q (q (q (w 0x1f6c4ce88290bba 0x22a415585930faa 0x2c0c7aa890910f6 0x170c230836b0d46) (w 0x3d341fe8f9f0a66 0x35247de4fd19f9a 0x3ef67a6841706d6 0x9145cd825f1db5)) (q (w 0xd42d585a71436 0x3cbc2af84fd1d5a 0x37845d0800903da 0x173448480290056) (w 0x16ae08a83fd0826 0x164c756c93f1b25 0x170c58188a910f6 0x3ef43518ec30b56))) (q (q (w 0x157c7758f4d1eaa 0x16ae1fe8fcd1fa2 0x3eb27dec08f0069 0xb0c1468f4d0b56) (w 0x2f6c0f081e68b57 0x105c1b5802b0be2 0xb5452041e792de 0x30a44388de90b36)) (q (w 0x3cc41148f2d10ae 0x32545be85ec9f5b 0x3f3668085750dba 0x3ae27d6c6a31f59) (w 0x11140f38fad1f9a 0xa341fe85d50b9e 0xd27d6c5ab0586 0x17ac7218659022a))))) (q (q (q (q (w 0x79c19984131f3e 0x289c43e41e78b86 0x3c12721c8ab121a 0x196c01a81090222) (w 0xa3429a84e50dda 0x11147c78dd308a6 0x3eb40f382c30b9a 0x75c2f64f058b56)) (q (w 0x3c127e8c65b1f9b 0x1992782cdd309be 0x3ef47944fd38066 0x3ca605d80bd01c2) (w 0x3f5601986651eb5 0x29405482ff0255 0x3f660ab81429faf 0x3ca46f08fd71709))) (q (q (w 0x139427c85351faa 0x374c2088f051e9a 0x17342228453051a 0xb0c2d58fad03ce) (w 0x3ca60be81429e0b 0x17aa7a6c65b177d 0x2424b3c36b12ce 0x12c0df8a4905fe)) (q (w 0x14c461882310e16 0x17b4373800f02ca 0x15d432d8fbf0bd6 0x13943518e511fa2) (w 0xa347c7857512ce 0x79c2e6844508a6 0x3c1416185ab1f5a 0x29266f08fae92cf)))) (q (q (q (w 0x3ca60eb8f29001d 0x6fa068c0d11591 0x1b540684ac982ae 0x204440789f51392) (w 0x3ebc49786a89f5f 0x3edc0468b75024e 0x3efc5d786270376 0x157c14683fd001e)) (q (w 0x3ec435184e5006a 0x3c144b38f5909fa 0x3eb40f385cd088a 0x22527dbc2c30b56) (w 0x22ba7edc8ab1726 0x3f6c31688991726 0x27d44e480d11fb7 0x346408880f1f5e))) (q (q (w 0x97c1ee80eb07c5 0x3443548f570572 0xff47db808900fe 0x13f401a855f051a) (w 0x3c144b387031eb2 0x3eb40f385cd088a 0x3f2a068c2c30b56 0x1aa40078f7300fe)) (q (w 0x189c1208faf1fb2 0x34401681d70bda 0xa341fe803509fa 0x10447ac87030abe) (w 0x111478289671f62 0x16ac7d681e70b9a 0x3c144b3857d0586 0x4640878f0681a3)))))))))) (q (q (q (q (q (w 0x259c7d880d10ae6 0x173422984451e0a 0x16ac1618fad03ce 0xb0416b883c81a3) (w 0xb0e11c85b683cf 0x16ae2f5823d0be1 0x15c44b3c69f1259 0x3c160688b171362)) (q (w 0x35240148a490a71 0x2c5c4d8841706d6 0x22624d8cf0501a2 0x26c2524c897188e) (w 0x3a4d8c0d10d3e 0x261c3544045808a 0x2bfc2378ed8930f 0x34458b89b117b6))) (q (q (w 0xd45d6800e81a3 0x2c5e13d87909363 0x2cda76cc2e11f65 0x3c161ee83e105fe) (w 0x3a783c1270149 0x3f4401a4f57817a 0xada7b9cf57005a 0xd044504fad8312)) (q (w 0x3ec67e8802c9f5f 0xb27d9c035017a 0x89c0e74fb78176 0x6fa0e7c319062e) (w 0x312a184c01b0612 0x14d2625c5ed1b62 0x227a7e5cfd50ae6 0x231219cc8cb0672)))) (q (q (q (w 0x7840a14c1f983e 0x312e0f08c4a9fab 0xf827eec25b0431 0x22a20deccf1037a) (w 0x22ba7efc8bf15b6 0x3f6c36a4fe1950e 0x309e61388e89fb7 0x23027f1c1110a01)) (q (w 0x22d27f2c8ab06ea 0x1240074c25984a 0x22b4059887e9fcf 0x22bc05988809fd3) (w 0x1d563aa88ba9fd7 0x22d44908339124d 0x2e8c7f088ac8673 0x3f862fc866a9747))) (q (q (w 0x3f9219cc3391249 0x3cfe36c8f3f0c6e 0x3fb64518375116d 0x276157809d056d) (w 0x18ac16a8a7113ed 0x3fac7f4885710e2 0x2172538cf830452 0x20401a4b1f963e)) (q (w 0x3a547d788709f07 0x21c452b88a09fd3 0x2c4a7f5c6bd1d2a 0x37fc3b14b1382e2) (w 0x3e3c2d38b3c9bff 0x187630e88c89fdf 0x22fa5f2cbe511d9 0x241c430887b1b4a))))) (q (q (q (q (w 0x180467b4da59206 0x3fc642d88b910ee 0x3696454869d1b49 0xf741f083030251) (w 0x1b9c1b685751932 0x369437b869d0dd2 0xa401585c50b96 0xa340688417082a)) (q (w 0x379e6f3887086db 0xdb6068869b06d9 0x10527f9c69901a1 0x3fde2df8ff58d36) (w 0x13ea1b6cff306d9 0x16ac55c45378a6e 0x3fce57f8b8c9573 0x16fc79c869d01a1))) (q (q (w 0x34420a85c50b96 0x63c157436d86da 0xdb434d80d09ff3 0x3b4a068c0d10d32) (w 0xb644fb436d8c9a 0x3d067a080349ff7 0x2492595cb2b1c99 0x35ec4b24f099e12)) (q (w 0x230c6b7886492cb 0x2cac7794ffd922e 0x3b6419682ab1492 0xc8c123825f1212) (w 0xd40ef817d048a 0x14cc5ed855f1dd6 0x34ac7aa8f990cbe 0x34fc1fe85cf001e)))) (q (q (w 0x1a846a4828d06d6 0x6247a04a4981a2 0x8cc3454b2b806a 0x3b6601a8f41175e) (w 0x244446486371ff5 0x2e72779c92310d6 0x24047798a7b94f6 0xc8c196834d1e12)) (q (w 0x2f6c2af803503be 0x3c6958fc50a66 0x34fc1fe8a490b92 0x1a8420a828d06d6) (w 0xa4981a2 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,222655534088210),(9,89464975092337560468619289),(18,69827377897575),(24,222656339492894),(34,106663500767381),(41,127244054529256658508742681),(57,767549120891854861372280422425),(58,8539149485082608230779554481233970),(59,11437373174605322559519),(60,421968579764885573702909716409178833223698),(71,64684541936385620895318171),(72,1004420376862851223),(78,855784545655660693),(89,92367500042293),(104,8707912661913830965434),(116,64079857652126527008161928),(125,210015244001311),(128,7018411948854286449054533474811925),(129,623991299749885082857206480954),(133,7084378472408079827080),(152,229253677752355),(156,1342132618984276011),(157,124825206662251983023669283),(164,3992318001811002084079546990054010034137038866),(167,3136257270044453732370),(170,208915598319661),(175,98967523492005),(198,1040435979809480854),(206,38388006882157006476976169),(210,413832544966538669154628069132443368849432),(222,42540448221153377254909311631744114848),(231,6369414459848786694579663816376346),(240,129204093214878),(243,819738703185780789),(249,1342130966160039973),(251,1459212463790161989),(254,126941897095516477280682037),(258,864788446912536744),(269,37782953604471293047193628),(276,139650057699387),(278,10920972421984172711972),(321,118779101842672837326028818),(326,1062977619862528191),(341,1080992568865448047),(346,7932969250889076621465),(353,1071983718196175019),(361,563016477834649641),(370,1121500773102297254),(380,7859218298442515480729),(388,41210124826677110246101892497390469272),(398,115461049885357058189426750),(409,13624737989),(410,11363613216609780801565),(412,628949711434274931322868121726),(414,11363487114170745593876),(417,96718677547956825762431021),(419,1711436585461260333),(424,112163139592379),(431,112163139592373),(432,77682376290325531360313508),(436,1135012671898730676),(437,14228742341),(438,9408924974309382127772),(444,579413671530262612657850040474),(449,1612349146650714147),(452,115463853326510728799469599),(454,37783101291020471216021545),(459,14020579443897663463516),(460,12953575607),(471,7084410014100092207255),(472,1053962722549948575),(473,14094177265709348806750),(476,1117010369627857091),(478,31132348864494847419252744),(482,6491123774564741343056225133461536),(483,106115691405470),(484,1157531219791372454),(485,76776087826070366255005864),(505,129660910084843282132140099),(513,14094141235259371274279),(527,31133049908326391303356434),(528,138554371817629),(539,9408961005855381840073),(541,231452701007907),(543,999919526484476058),(572,126458200154311),(575,486442641329258546),(576,3431499767861364490268),(593,1657386792527847503),(594,13577312606038266601520),(608,216059739791394),(613,218259165700130),(614,130306960498860),(633,1022569605905532881016069742630),(644,14362935417),(649,16644636824),(654,20771418766623103065175181218470658098),(656,60755311630180695435149465),(667,67103500542410880850542748),(676,3431499767861028945948),(683,139103053717676),(684,544968543952085028),(693,1720444883556819023),(695,36573511330087238292062238),(708,8670969634721742938284),(710,869295345141883030),(725,129758144315567),(748,70729171056983362176868514),(749,1153058409979633848),(772,178675740147740),(781,139104396091548),(782,41875550215040179770996641312555884597),(783,138554573168874),(784,1071985916682657955),(785,195720250826797),(802,945824577541351404649922805790),(833,636374026533547846395690778760),(843,237501088940082),(854,70126184003807081618022596),(864,102266259726501),(868,77682819034727140338393290),(877,74961296851332954252886152),(893,1711436584052023325),(894,15532428756830967447572),(902,213859441066002),(903,1751936542488027170),(904,216058464321554),(905,26374594578),(906,218257487577106),(907,14027415752),(908,220457182003228),(909,224855362748446),(910,4612194985665668808784),(911,572015983461122086),(912,3481897),(913,3547457),(914,1148521271623344298),(917,213310356422684),(918,167680623869980),(919,217708402933788),(920,544994935116857380),(921,222656205258780),(922,233103042428978),(923,213860246470686),(924,28685404098480700806685072708070102317776863928348),(925,217708537167902),(926,231453774987314),(927,3547451),(928,3505286745255513014302),(929,25390246315180194898550802),(931,314473342382876910356147879978),(932,3186971),(933,210015244378174),(936,128651384184935),(938,963886881375723584),(939,3383643),(941,11363640238757300838436),(942,3252519),(944,122608164495519),(945,1711436584052072507),(946,1148539963388158127),(947,22971730602180279628218396),(948,3219755),(949,32038969397195177791340562),(950,17614096474918247351157474233877225490),(955,3416379),(957,209465488687166),(958,3449141),(959,2924853),(960,9335137996913556078761),(961,2924855),(963,3449143),(964,3547447),(965,3383611),(966,3416411),(968,229254751731762),(970,37479504601416623416770588),(971,140202632265839),(973,131954281685163),(974,1116998264529788969),(977,8634076146023561445530),(978,3219787),(979,3318091),(980,3219781),(981,3252549),(983,3252551),(985,3187019),(986,107605171330660042675683368),(987,851282594758877330),(988,15532644931812305838116),(991,34156102399204948412088361),(992,187475256262750),(993,3449173),(994,34155954726159423440871465),(995,130857655943341),(997,191869879681052),(998,544994935116832809),(999,1058466322244468931),(1000,1071983719337238694),(1001,96718677764131257345040425),(1003,93696436785893249061896230),(1004,3449189),(1005,3481957),(1006,623996741687014832859635843196),(1007,8634112153374935605300),(1009,8707723493685574607012),(1010,3481959),(1011,139103053766828),(1012,3416427),(1014,3481963),(1017,37480832969676653955743772),(1018,1387144423317872681),(1020,15532721519394854182953),(1022,1342104577746755623),(1023,3481969),(1024,767598994579597709721581092926),(1025,227055728476210),(1026,8781708647608557986005),(1027,11363757331797856657449),(1028,9298240007917838893258),(1029,8458651263486426340319734364782633),(1030,7822320315492702863515),(1033,207266331328604),(1034,37782916629923850497703956),(1038,4612194957624632320041),(1039,1071986469458288813),(1041,1878059875398467634),(1042,968378385838825619),(1046,38387564223372722646269993),(1047,14362542201),(1082,9408713279286224863378),(1172,14362288213),(1173,14363033721),(1174,16644751572),(1175,9150449851756031451193),(1176,864791196093849657),(1177,7084369471803746623542),(1178,9150449851756030926901),(1179,118210789040281),(1180,1071986469458452675),(1181,544989436484976690),(1182,4464553463685533065266),(1183,3121509),(1184,11363739320698083385380),(1185,215509513912350),(1186,2877989338365145890834),(1187,31132717844420014532444178),(1188,13422469189),(1189,127008492937417),(1190,1711436585125814325),(1191,1711436585461358645),(1192,1720444884026351671),(1193,869299194237984922),(1194,139104127639708),(1195,3383607),(1196,3088695),(1197,4464621033075992297528),(1198,886454532439454422123831173156),(1199,1062978719374139562),(1200,5152356033651507408373378666446916),(1201,216059135492124),(1202,7748766872050261587590893558546460),(1203,16980574422),(1204,93469629767717),(1205,1071985916615409820),(1206,1139541013624758459),(1207,121510263562434),(1208,1764723158218520291320311362822164),(1209,136354341748934),(1210,14228717637),(1211,1080995317913796799),(1212,11274723365),(1213,3984978655114875707442),(1214,76171182126785858426667064),(1215,869298094726176922),(1216,999920078253678739),(1217,1148548761293119647),(1218,98966247743509),(1219,4464382312605236477972),(1220,3088741),(1221,1148557009375576286),(1222,140200551866526),(1223,17114325179),(1224,7010609527555657932954),(1225,1067474072664383642),(1226,128658296414319),(1227,1630363545428901930),(1228,1148554810352320734),(1229,16040583326),(1230,3383659),(1231,3121515),(1232,4612181473215237333045),(1233,1630371791967707210),(1234,1121523314097201315),(1235,1630365194897940522),(1236,140203773452446),(1237,102266795630643),(1238,195720318345252),(1239,67405731997307390244651154),(1240,8781690619464340717714),(1241,4612100382032457539620),(1242,1040449724912836774),(1243,14094177263506634424379),(1244,229259248156740),(1245,127008023060630),(1246,1603343596932210761),(1247,195719982514212),(1248,76775940166519693489012804),(1249,1148538315932745878),(1250,104466155413658),(1251,24093073464),(1252,3383679),(1253,4686017992406457630776),(1254,4464364296557258113044),(1255,139101912703165),(1256,986406529182982294),(1257,1148524020133961878),(1258,76776087826070366456455354),(1259,1400655222199984169),(1260,3416445),(1261,169881123831858),(1262,4464607518428148195369),(1263,1724940787072729136),(1264,77380144655278989221634208),(1265,1603350194404778020),(1266,25569468472),(1267,544992184458739750),(1268,25703686200),(1269,572023680512041015),(1270,4686017981958547005481),(1271,3449209),(1272,210563389489188),(1273,2629943),(1274,3416421),(1275,572023680512278584),(1276,3416373),(1277,121508518387863),(1278,210015244394575),(1279,886427939687426135477235540066),(1280,12819161246),(1281,1121527164602867913),(1282,15347983836291233349664),(1283,1148521271623344282),(1284,1071984270166646953),(1285,869297544769233046),(1286,1612358493171146790),(1287,196819494158374),(1288,196819964190790),(1289,1612358493171146822),(1290,1387139475112747028),(1291,37782326334113491792052260),(1292,37782326356631489928790036),(1293,5111781309108729951427243186831428),(1294,1720444883556876367),(1295,986392784549527699),(1296,11363446581224343371796),(1297,208915598811228),(1298,11585118262331840045082),(1299,1711436585461309493),(1300,1711436585461358651),(1301,23576414949485369715179550),(1302,4058770141606411051078),(1303,1720444882952658999),(1304,1603340847884443689),(1305,230905831325788),(1306,1148554810352296158),(1307,3137917),(1308,27918278712),(1309,70124486727690471777525896),(1310,14093884488297558319159),(1311,130857387474983),(1312,23958855736),(1313,1148550411634417830),(1314,132507192058014),(1315,1153061707239137463),(1316,41210855094948433513406917012583104693),(1317,1071984270166581411),(1318,1085495069048692899),(1319,70126220762173494508462216),(1320,3984938108422833217577),(1321,1071983718196240553),(1322,93090424349585941761245209),(1323,1711436584052072501),(1324,208915598762076),(1325,13134644792563941941321),(1326,11806208973589176557600),(1327,1711436585058705461),(1328,11437260579666835972118),(1329,986394983572717723),(1330,13135225826743652696132),(1331,38387453335714659312222246),(1332,208915598762044),(1333,195720251088973),(1334,13208332681418425950249),(1335,93694149362605961423241238),(1336,42207857223898392751818128437783363705),(1337,1751948089373245458),(1338,1603350193397932105),(1339,1612358492768493606),(1340,1720444884227596335),(1341,1035896640953155644),(1342,1612358492768493638),(1343,486442641329111076),(1344,8634076146574323974338),(1345,122608432717980),(1346,140754602934383),(1347,1720444884228071518),(1348,1612420071593664610),(1349,13577312605488510672937),(1350,623979815249787191905165213850),(1351,936859236566106183),(1352,11363464596172608708628),(1353,11584848046354197815322),(1354,1612349146650828835),(1355,7932924203346387214472),(1356,881506398875245757379910189092),(1357,3449191),(1358,3137895),(1359,4685896365526550503446),(1360,314464276250909056229360156710),(1361,93090424309049696622772249),(1362,195728975347780),(1363,230905965559902),(1364,11363487116369903132708),(1365,1612350796187099206),(1366,74962256302719313584382120),(1367,762626076966171254961583095862),(1368,563016480049299512),(1369,563016481123303480),(1370,209465488818270),(1371,210564866080828),(1372,9372026983113165684938),(1373,4686036006805437120574),(1374,563012083210747952),(1375,3121511),(1376,108208232837426736717086790),(1377,563016481458847800),(1378,206716306726965),(1379,1711436584052023349),(1380,55617081735402543207702664),(1381,93699942342810496584310834),(1382,4612231004564197146677),(1383,563010433741979690),(1384,8634076146023561388179),(1385,1711436585461702748),(1386,1148557008100139191),(1387,1603343596931948585),(1388,1612349146651091017),(1389,1720444884026400827),(1390,15348186521916783648809),(1391,1148519072331587747),(1392,14899929159),(1393,58337681405927365620793497),(1394,129758144053359),(1395,1657393389933281360),(1396,8634076146023561093267),(1397,140754602934423),(1398,196828621234246),(1399,38388006873149807222235158),(1400,631421359313030172756741046430),(1401,1153061708111864030),(1402,13577312604387119996969),(1403,64684320570944889677881480),(1404,11363464597822077575204),(1405,16644735063),(1406,77078319276470424458477755),(1407,15705137349),(1408,32644797429120939409686569),(1409,15705358435),(1410,1153061706769350815),(1411,1153061706769293471),(1412,1153061706769326254),(1413,1153061708514156719),(1414,122060220653727),(1415,6288170956947120013103123057229862),(1416,11437274092115052650534),(1417,11437445232199628939305),(1418,15906513096),(1419,1878054926186668087),(1420,106115154305177),(1421,9371950397727291424942),(1422,628949711434247855841114308664),(1423,963886879765110824),(1424,11585127268431583174682),(1425,1040437629546848425),(1426,1040435979876753577),(1427,107606351922296704683540516),(1428,4612194985665668710460),(1429,842273746639413406),(1430,196819964190758),(1431,981901272838471763),(1432,118209782333591),(1433,1153058407294894249),(1434,905332385880088645),(1435,10805797016),(1436,1071985916682657967),(1437,1071985916682657950),(1438,1148548761561784510),(1439,122060220735683),(1440,1720493263679242311),(1441,1058450378654703779),(1442,1720444883825385566),(1443,855787295844180133),(1444,8191340768108593004690),(1445,7416419872882147139734),(1446,855787295844130979),(1447,12080996517),(1448,116560313409685),(1449,1049456375150223529),(1450,1058450378654703791),(1451,11437233557518980358191),(1452,22971951976621062603735068),(1453,136905372475561),(1454,77379480572492335677833375),(1455,1711436585461702716),(1456,77380144857966262831554735),(1457,93091900048575593386844185),(1458,11437481256048577101871),(1459,1711436584051974173),(1460,114859316620719919984836637),(1461,1139539911093215405),(1462,132507057873052),(1463,8560329686730864517286),(1464,15532428756830967447588),(1465,8744815157811736830106),(1466,7416419872882147139732),(1467,77378373745326615895974041),(1468,9298082356639026282652),(1469,9298154425228381888692),(1470,11476983966),(1471,1004420376862843026),(1472,9187383865151929393302),(1473,1153058407294771353),(1474,16644751512),(1475,7859249834636969795720),(1476,7859249836836194402440),(1477,1004420374849577106),(1478,990912328102264981),(1479,139652943757487),(1480,9372026984762097524950),(1481,1720444882952609847),(1482,9445818463005819003055),(1483,195720318378052),(1484,1085498367583789254),(1485,345768760504157697594550693127412781711416),(1486,1603407919570575428),(1487,13135225823437870047300),(1488,1004404981955256466),(1489,115461271264297046370148446),(1490,5152311464786228842970836133462141),(1491,864791192536604731),(1492,1085498367852232860),(1493,8892402629444485013660),(1494,1071983718196175011),(1495,131403384914083),(1496,122606352302232),(1497,9297996782744386895935),(1498,990912327766794394),(1499,819747501359702073),(1500,109411956125732189210689578),(1501,96718677547955176495046704),(1502,140202699579566),(1503,8781713157803979694253),(1504,11437260581316170539046),(1505,139652608213087),(1506,819754099503210553),(1507,1693453527530406009),(1508,628946084140091073988266008644),(1509,864790095776915513),(1510,118209782161503),(1511,210563054059570),(1512,38387010757986372278476850),(1513,2039932),(1514,1085498367583903945),(1515,1878054926186668085),(1516,25389877335262724433813522),(1517,120960977551519),(1518,38386272807148185243189276),(1519,1745020),(1520,228706942304350),(1521,11437553315291949621270),(1522,14363033800),(1523,181974275031068),(1524,13208440772759499759657),(1525,11363487112521276825641),(1526,1607854893543809118),(1527,968378385838825625),(1528,968380035508920473),(1529,31132717844412317951049746),(1530,122060220588185),(1531,9371950412021076779161),(1532,1040449724912951449),(1533,1693459025088544889),(1534,125736217911864370571698226),(1535,213860716535842),(1536,881506398395621404264207106084),(1537,11363739317399145783337),(1538,131956831412335),(1539,1085496718383702214),(1540,1085496718316462281),(1541,98966449619093),(1542,1603340845535633449),(1543,13355938164155175510058),(1544,1657421977235587152),(1545,10921224623563372568612),(1546,1117014767808610487),(1547,93090424349583742737989661),(1548,11363577187812761837597),(1549,1071986469458256035),(1550,8855491103255029473344),(1551,8855473088856519991360),(1552,122060556427291),(1553,136355146301539),(1554,9371810782839703584831),(1555,1144031967324389459),(1556,837768498012176421),(1557,126458200121541),(1558,968380035106267289),(1559,1121514517668749465),(1560,102266125508775),(1561,9372026982009962094644),(1562,131957099847791),(1563,8855473082259450224692),(1564,196271215050812),(1565,208915598368813),(1566,197368914526258),(1567,90069069184355891866329122),(1568,544968544220520489),(1569,115158116990236365293019186),(1570,2039892),(1571,572019282264440900),(1572,66498779238544706291056787),(1573,71335294200766263400317074),(1574,106115154428057),(1575,1603350193733214249),(1576,130857723322411),(1577,11363446580124026429460),(1578,1135017065582354517),(1579,1040432681274646678),(1580,14056698240332883968026),(1581,855785096552505507),(1582,1071983718196240559),(1583,128106796474565),(1584,6715425557287482589209),(1585,9298158930476672188440),(1586,14056842373115293614154),(1587,1720444882952659003),(1588,105563922088085),(1589,12765570287955625025562),(1590,14056689230934203318292),(1591,1720444884026613839),(1592,1769962487882727442),(1593,1085496718383702182),(1594,1720444883556851791),(1595,8560194582591139291289),(1596,11363464596172608577555),(1597,1765463285496799278),(1598,100065961246871),(1599,28714792440736857998065692),(1600,990912328102273181),(1601,7084410014100092207259),(1602,209463542431794),(1603,25692219556208013668950034),(1604,1148554809076883643),(1605,9187528014428489965762),(1606,8855482102657811251336),(1607,26106159122),(1608,1062978720179380399),(1609,115463853326510728799469615),(1610,1148547113099509926),(1611,4827691387954879765471482304831651),(1612,1080995314088116392),(1613,1139516821349032106),(1614,1148538865957027999),(1615,12175256455500821782597),(1616,12175351037690066329669),(1617,529899092125799959949621837977),(1618,1711436585125912645),(1619,14021128846211247677481),(1620,1720444880804896791),(1621,104576178997238185388007450),(1622,1751970081485447198),(1623,71939609554645283163668642),(1624,71939646596752218285998242),(1625,1121528811856863416),(1626,115457101651563058035015710),(1627,96718677547956825762471984),(1628,314474552268048828302413512757),(1629,1148547110146531482),(1630,9372022455321329320094),(1631,13208364209366475989071),(1632,67405547480326508163293320),(1633,1058450378587496602),(1634,1148550411634155686),(1635,64986847056656287185141896),(1636,77682892884760977926348992),(1637,792374714829109685930913316909),(1638,1148521271623278762),(1639,1711436583985127484),(1640,1878054926387961875),(1641,72845197051658138817970329),(1642,1148550412104114359),(1643,1878054926186618899),(1644,8486331036854419472534),(1645,7932969249239876427929),(1646,968380035307593881),(1647,1148550411768807614),(1648,1080969476504428716),(1649,8191322751511396016295),(1650,1148557009375445182),(1651,314460346836166942910618894364),(1652,1153061708312830135),(1653,7870337522973525783415710835687468),(1654,195717969240100),(1655,1720444883825385534),(1656,5152356036069321987485702773211296),(1657,77077544364573049471942818),(1658,1720444882751307807),(1659,3984960626420970070057),(1660,10920765256401179451430),(1661,120410952949910),(1662,208915598417965),(1663,1148557009375551678),(1664,1153061708111863998),(1665,1040437629345521833),(1666,119860392140994),(1667,1720444884026613847),(1668,995399983804268701),(1669,5111761500859396944701739247140916),(1670,851279295821291666),(1671,11437274093764252966950),(1672,544997684500004920),(1673,11363685296194319745077),(1674,1040442028197167250),(1675,1080961228892078247),(1676,1153061708312879279),(1677,1153061707843117231),(1678,1148557008704118959),(1679,1153061707239137439),(1680,1071984270166581417),(1681,132506654728361),(1682,15532464787827211018276),(1683,1878060973500547109),(1684,112162871140533),(1685,1062978718233223331),(1686,1630365194897940554),(1687,1139541013624791229),(1688,77380144857966264442167465),(1689,7121289991998452179101),(1690,1071986469458469059),(1691,8560325195777231626376),(1692,107605761446326966176481300),(1693,70126220757666046120501384),(1694,32644797429120389653872681),(1695,990912328102273171),(1696,968380584794800279),(1697,563012082405703748),(1698,195721459228708),(1699,986391685037899923),(1700,128107333345477),(1701,11806407135271785529389),(1702,1058467972988494019),(1703,93696436884977388666372121),(1704,1711436585125814331),(1705,1720444883556638767),(1706,93090424327065744601022489),(1707,1720444884227645487),(1708,14056981993498090053673),(1709,563009331411722281),(1710,314474552120465857517694918681),(1711,93696215424967663082061846),(1712,1711436583582269469),(1713,1711436583582310429),(1714,1769983379275210796),(1715,11363464596172743024660),(1716,96717496956336108619628573),(1717,126457461932231),(1718,1747458785142210588),(1719,206716306726953),(1720,77380144857966262630260912),(1721,1720444882952658975),(1722,11216124833512066236456),(1723,4686036005154961473596),(1724,207265190436932),(1725,1720571878760570927),(1726,1148524020133863590),(1727,11400367093168751435814),(1728,11437233557519181594646),(1729,70125519893996631152410760),(1730,116561924366499),(1731,9187415407943923081352),(1732,1153061708312879291),(1733,954862087989067925),(1734,1071986469458370723),(1735,94569476980901),(1736,11437553318590417379366),(1737,1711436585125765173),(1738,93090424327065194845323289),(1739,37782916625420250870333460),(1740,8117553791814291906722),(1741,968374537346662553),(1742,1148520721666203814),(1743,11437553315291949621286),(1744,83571205898264),(1745,959351393294139539),(1746,9298280541411111026856),(1747,98967321829435),(1748,139641936584745),(1749,112161730027669),(1750,1135028616360984749),(1751,122060220588191),(1752,16040386718),(1753,70125113957525223174881433),(1754,70125113957525223174865049),(1755,4868308201247853055022547970990130),(1756,140200551833758),(1757,17114325175),(1758,1139541563380416668),(1759,128107333427397),(1760,8560244123836442230920),(1761,29621708139352918076047401),(1762,1153061708111528111),(1763,1153061708111470767),(1764,131406606164119),(1765,9298023808193998979221),(1766,60755606814114671471345814),(1767,855785096552505513),(1768,122060220391577),(1769,1135029166586626245),(1770,16107839691),(1771,9298239999120672194769),(1772,1148521271623278755),(1773,71334740848004541286244489),(1774,819747495520706613),(1775,119860995530845),(1776,102265051635863),(1777,195720318345284),(1778,1144016572014460965),(1779,594280738954618922648581677114),(1780,1080966173539803194),(1781,4612172461069388365874),(1782,9408961005855918743767),(1783,128657693171906),(1784,102266796671027),(1785,4058770141606545268804),(1786,4058770141606545367113),(1787,8670956120623252308167),(1788,1040427732599865507),(1789,68623971425746554798507030023783464990),(1790,1878069771338522683),(1791,4686035996358868475963),(1792,1071984270166974655),(1793,2039860),(1794,1630414673927848043),(1795,4686036005155968368732),(1796,986406526565646483),(1797,70126220762172394527023240),(1798,4686036005156035239995),(1799,460568100962080125731371229236),(1800,896326019355865019238262333538),(1801,9187564047074940674239),(1802,122607896027295),(1803,1144016572014460980),(1804,571994493996662073095202496662),(1805,873787398823288983),(1806,9187383865151929393300),(1807,127004801523870),(1808,860274950338150547),(1809,963869284424654900),(1810,140200686117022),(1811,17114341567),(1812,77380144857966262831407277),(1813,8707709976289488437291),(1814,114856808354489731648561244),(1815,986391685037899933),(1816,999920078253711519),(1817,120960977461407),(1818,210564597424183),(1819,1148544913472209071),(1820,968378385771577491),(1821,1121527164602491046),(1822,119860459299015),(1823,860289794953273506),(1824,1148550411902861468),(1825,114856808336475333139079270),(1826,210563859537958),(1827,9187518994583979081924),(1828,1067454278904684692),(1829,126456051343399),(1830,9372026958915654115383),(1831,9445881488110156759190),(1832,140202699612334),(1833,11363487116369768685587),(1834,9150553444443737219241),(1835,103915929772194),(1836,8781713157803442806930),(1837,4464553463685533098037),(1838,121510733455532),(1839,107605761603952953134563373),(1840,986400481130938523),(1841,8670956115124620189851),(1842,8670956115124821655739),(1843,1062978719441445066),(1844,132507192090782),(1845,7896071247043240837177),(1846,869297544769233062),(1847,9150548936995819151526),(1848,139101912670395),(1849,1153061707843092655),(1850,13171538251021392715817),(1851,864791194214801465),(1852,1148548761762881719),(1853,56826302738952798155849876),(1854,77078319276470424458477760),(1855,8781690628810659405990),(1856,14020660531781639405628),(1857,855784546662473897),(1858,594281343638898662748470952072),(1859,63144699026110621330755484294800957490),(1860,77078319276470423384490174),(1861,1040435979809628329),(1862,71335294313373298058428578),(1863,77077839584549566758051999),(1864,140203236450487),(1865,16040845503),(1866,864790092890742843),(1867,9408915964910835785879),(1868,96718677547956825762471968),(1869,1040449724778561682),(1870,1071986469458632899),(1871,58337459986447837458366600),(1872,140200551833774),(1873,855784546259771542),(1874,1148557009375183023),(1875,4612172441275964235802),(1876,140754602934455),(1877,1148544913539522743),(1878,1607853793696243765),(1879,70730388551099426396192927),(1880,5030517960476306921193488325591202),(1881,70125519893996081396629640),(1882,118209178181783),(1883,6936804533563641110676),(1884,1148547113099706558),(1885,4612231016109069238325),(1886,563016481458626613),(1887,941365035351441603),(1888,8560212598639050645640),(1889,1053963273782206618),(1890,72846303896839356083912840),(1891,4612194984016065642538),(1892,544996034964029478),(1893,117659959255191),(1894,9371810785588482990238),(1895,102815747006615),(1896,8892402629446632841372),(1897,8892402629446632571036),(1898,986391134141128853),(1899,1139522868595876012),(1900,633898146602546536484873461918),(1901,614090803668666511792611557433),(1902,623994323982949522102007922741),(1903,1711473419906547765),(1904,1724948483452756038),(1905,10201260117),(1906,14363033752),(1907,58035080926043300332159070),(1908,76775645036643200524779588),(1909,76776087785534663959494724),(1910,1144031967324995710),(1911,139654084739197),(1912,579425456306167770690660057156),(1913,5111781307900025429691104012099678),(1914,93096586134132991183880316),(1915,544994935720812585),(1916,74962256307203669542961260),(1917,76776087758510867172016166),(1918,628949711434247903126825713762),(1919,9372081025201866506308),(1920,345768760504175044473128956632009121562792),(1921,231453774872612),(1922,77378373754336014174068891),(1923,7121150361716091158664),(1924,628949711434247909723895480388),(1925,42208100647480189318005848325865013316),(1926,4612231012812748922921),(1927,345768095585896434259546384034245336563765),(1928,1135006070465699877),(1929,881484038617951225741583335492),(1930,345768760504157710892882530564745301049412),(1931,616566079247609626062098907298),(1932,140200551866542),(1933,1049460773398061253),(1934,4340960597977777256502593405329458),(1935,631425591512845717163849801911),(1936,126456052383783),(1937,1080981572541087827),(1938,1612349146919657510),(1939,628949711139100025430297051198),(1940,71031550027285117208395922),(1941,15385719596536963022916),(1942,9372062984418702459000),(1943,16644751560),(1944,9372080998817211940988),(1945,102265185853589),(1946,8855274894738653503546),(1947,76775645018614514136187005),(1948,76776087785532469097693352),(1949,5152356036069358849443153899937890),(1950,584364524697841972512619298978),(1951,945856920660845053127605215326),(1952,842264400790577310),(1953,210023767326782),(1954,227066197557310),(1955,1148554259388391624),(1956,1053958874460004458),(1957,1153061707239121071),(1958,9408902456310104449197),(1959,129758144225455),(1960,628948502213280389916307472452),(1961,1135024768069632083),(1962,138554573144173),(1963,986394981894955163),(1964,9372081032906099441784),(1965,589330793994154389098380648603),(1966,139650460450984),(1967,1711499815500619836),(1968,107603696185707707914534980),(1969,1053964373361123525),(1970,15638077637),(1971,74962256307206961366515768),(1972,345768760504157710893103909485484444254264),(1973,9298212981914779746415),(1974,777501304935034428973220593690),(1975,128107467563205),(1976,5030631863653494694638757029068826),(1977,5172598827662191152701037746569371),(1978,886441239089080152942978261116),(1979,1616862092395864126),(1980,1062978718233256111),(1981,1148554259388391636),(1982,206716306726967),(1983,8191345281054606319778),(1984,995400533492850834),(1985,100616992137367),(1986,71032583252144118314819770),(1987,114857103286218826661691484),(1988,5152326321881675633142842877763758),(1989,628946084214071732559234425005),(1990,16644751541),(1991,140202431144134),(1992,9445881504055223115934),(1993,105015911309486),(1994,1062978718233223341),(1995,8892380094404589273257),(1997,12819325111),(1998,9298023806541174374463),(1999,999919527222878402),(2000,1744948),(2001,120408201453715),(2002,107603031859696990631264314),(2003,139652272439464),(2004,1040435979809579158),(2005,1557204060962882941419105059597039431715407542335348392004),(2006,855784546259722390),(2007,7084387462558729584693),(2008,9408902456310238666908),(2009,631420755329857318442534920339),(2010,7932973754488771240094),(2011,986400480124199067),(2012,7822239212209657339963),(2013,1062978718233108643),(2014,7896062248093545119899),(2015,1071986469458174110),(2016,94905288791508336031121434),(2017,7084387493899240202298),(2019,76776087785534671074091076),(2020,1711466822836781115),(2021,345766766418777594156586245783378139299999),(2022,1071986469458272429),(2023,1040440377319129251),(2024,1148547663123570861),(2025,1144046262788341919),(2026,1058437182904361118),(2027,51082945752491039426510984),(2028,779216205366214819),(2029,115461271246282647860666462),(2030,71333744647248522018898084),(2031,1720480623255085166),(2032,13577366650333441122352),(2033,999917328065093787),(2034,8486367067297953923135),(2035,106663500800151),(2036,864793395117137981),(2037,14020390289414376366172),(2038,7379562422875380580415),(2039,9408888943313340260542),(2040,4300346259357100267581540548640827),(2041,8634067138823836876949),(2042,136902621044930),(2043,1121524415823651010),(2044,1040435979876753583),(2046,13873068564792917426282)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2438909,get4 s2438909 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2438909 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x77c7a0829b0645 0x24b214dc0350316 0x3e66524828d1fde 0x198c19581410b6d) (w 0x34ac14d8033018a 0x29242dd8f99001e 0x344146836b1a7e 0x2a2a14dcd49082a)) (q (w 0x247c48c88c90c52 0x1fec7af886b1222 0x164c3ed89f51052 0xa6a524cb031eaa) (w 0x1f9453e429b8d3a 0x25bc14d4a8b902e 0x794195429b8d46 0x35261a08b5e92df))) (q (q (w 0x3e66460837b1129 0x2312726ce4d1131 0x3f1631586d303fa 0x3f144908d491195) (w 0x221477b89189f8b 0x3c444354ef790d6 0x18dc6928aa69e23 0x19823cec1510f3a)) (q (w 0x50a553c6e7175e 0x387c7a04fef83b2 0x2f6c0b3800f1ff7 0xdac01585c31a7e) (w 0x34414d8417082a 0xd432e89b09fff 0x3dbe7b185711ede 0xc8c1098e1f1fdd)))) (q (q (q (w 0x1754208802d03b2 0x387e76180bf018a 0xcb43138ab51ebd 0x77c0db8323048a) (w 0x242477580351ff6 0x6de2af81810d3e 0x277e543862b13bd 0x387c2e181b71f3d)) (q (w 0x3140638f6f001e 0xa341fe8fff1d86 0x5442ac41b781a2 0x245c43f8865112e) (w 0x31c62648c70956b 0x104c01581671ff5 0xa6c2de8d3f001e 0x6dc2dd833317b6))) (q (q (w 0x139402541b781a2 0x34fc01a836b0232 0x32447bf800f018e 0xcaa209c1b701a2) (w 0x3dbe01a8e1f818a 0x6dc648841303ca 0x3c920dbc0d1051a 0x221c48d89271f8a)) (q (w 0xdec46144139226 0x1b5c7cc8f25112e 0x1f944e484130556 0x205c40789ef13b2) (w 0x104e49786a91022 0x14cc29a848b1cc1 0x3dfe57f8d989cc3 0x29ec4914fc581a2))))) (q (q (q (q (w 0xae44be8fef922e 0xb40ab8259037e 0x2c0c1fe892d0822 0xc8c196817d017e) (w 0x3b0c062803503be 0xb4208892c92fb 0x77c191897d06b6 0x114c2228f8f006a)) (q (w 0x6dc14685cf0b9a 0x3b0c05f80c51f8a 0x1be45b0497d81a2 0x255c6c04fff8caa) (w 0x40c53d8ab4a003 0xdbc12e82450312 0x77c191832d1ffe 0xc3c1fe8e510caa))) (q (q (w 0xd2801cec3017e 0x113c7b190031d4a 0x6dc14d828d0ba6 0x34476180c51f8a) (w 0x984122444f92fa 0xd432a81df02fa 0x3b0c062897d089e 0x113e7e280d1051a)) (q (w 0x104c4becedb13ed 0xaac7ec816902fe 0x3d642e783fd1212 0x764191835b069e) (w 0xaac36a44139cc2 0x1f644e48b9f1d4b 0xd25cfc8271042 0xcb47acc32303be)))) (q (q (q (w 0xff47758b9f1ebe 0x6ec0a14b9f8abe 0x3d02801c17f055e 0x31f40be8b750376) (w 0x400c49684fd006a 0xc7c22285cf0256 0xb4208806d06a6 0x17345ed8b9f06b6)) (q (w 0x2bfc29c80bf0012 0x6dc7e2844f0826 0x104e068828d0536 0xc8c5a68b4f1e81) (w 0xa3457f8bdb0826 0x104e0688fc50536 0x231c48786371341 0x268644189171246))) (q (q (w 0x2c0c7898f110b2d 0x2e7e5fd881113ea 0xd6c1a78efd1342 0x172423081d90646) (w 0xff47cf85331cc2 0x3f14581829b051a 0x104c0db844f01a2 0xb420886a49343)) (q (w 0x2bfc29c80bf069e 0x3e7e5cf8fee9dfb 0x3bf61fe832d1dfa 0xc8c5a6815f1e81) (w 0xa342e98efd02bf 0x2bfc5ed81b71f8a 0x249a77ec29b01a2 0x3b62801c91b14f6)))))) (q (q (q (q (q (w 0x1b544198f03028a 0x5f412286270cde 0xdbc1359003006a 0xa341fe832d063e) (w 0x157c0db8fc51606 0x2bfc29c80bf17b6 0x113c14d80d11342 0x3bf47cb84910056)) (q (w 0x3f141468f590826 0x3b660688aff17b6 0x544431863710c9 0x2c0c77387df0b2e) (w 0x3bf65fd881113ea 0x245c434879d121d 0xd4c4848efd1106 0x57c2af83fd065a))) (q (q (w 0x113c7e2829b051a 0x268457f8bdb036e 0x9120afced901a2 0x1e040af41b782fa) (w 0xd20afc4131db2 0x84c0078621175e 0x31414683231302 0x3442c481dd0a6a)) (q (w 0x32ec01a441382be 0x12a227c575018e 0xc7c2f847818232 0x1e0401a479d8a72) (w 0x78c01680ef001e 0x14c44b7832b03ba 0x122c73247818f3a 0x34ac298896e9343)))) (q (q (q (w 0x3c0e29883249db3 0x366414680d10826 0x3440af84131db2 0x122c3c04ed9851a) (w 0xa342098ed90f3a 0x36620afc15f01a2 0xa340688b431e06 0x104c4d085328827)) (q (w 0x3fd2209c0d1051a 0xdaa3c0c15f0b8a 0x1e740af89a18d36 0x3dfa209c41301a2) (w 0xa3457f8bdb1eb2 0x3d823cec41301a2 0x20c43ec89d91ebe 0x400c15586d51066))) (q (q (w 0xff43c08d999606 0x104c1968ff70abe 0x2c2a3c0c15f0f3a 0x172c0b34ed98dea) (w 0x2a9c34d8213082a 0xd476c8ff70d56 0xa6c1468f7f0f02 0x104c57f8bdb02be)) (q (w 0x57c34c80d10f3a 0xa6c4d085328537 0x97c0db415f82be 0x8f46b8802c8537) (w 0x28bc44b441383aa 0x18dc4e487819186 0x2c744fb880f1f32 0x400c7f7892f0d52))))) (q (q (q (q (w 0xcb41a88f9e8f3b 0x2a9e0ea83229343 0x103c3524b1d806a 0x2c74781c02d1ae3) (w 0x1e727b0c0bf051a 0xcb41fe835117de 0x241c53d8f488f3b 0x6fc00d879d081e)) (q (w 0x189c6d889f70572 0x3d942be82610d16 0xcb472b8fef006a 0xff42e989091ec2) (w 0x399c2af800d051a 0x57c1fb853917b6 0x75412e82188f3b 0x26840068163006a))) (q (q (w 0x1e7420585c9005a 0x2f6c73380bf07fa 0x1e760af83f70a72 0x3d242868a7b11cd) (w 0x1b5441889d91d02 0x1244207868b0c4e 0xcb46948fef2006 0xd413084130646)) (q (w 0x157c14683fd0ba6 0x3a060ea80349343 0x102c0168d291639 0x2fc146879d1342) (w 0xfdc29c8bdb1cce 0x104c10c479d82be 0x16da4d0c03504ba 0x194c7b0c68b0466)))) (q (q (q (w 0x58c4d08f029eff 0x3d9434549a1801a 0xd4329802d041e 0x14e405f85bd1342) (w 0x1e740af83f717b6 0x12445b0836e9e07 0xd43298f030056 0x14e45ed80bf1342)) (q (w 0x1e742de815f07ee 0x104e11884129343 0x21625b0c323006a 0x24cc781c2c70592) (w 0x12447bf80349267 0x1e744d08b611a52 0x2fc5ed83f5051a 0x1e760af83f70a72))) (q (q (w 0x23324d0ce810059 0x3a0646e8b618a1a 0xc8c4d0840b081e 0x1f544ce85de9eff) (w 0x243c5ce85fb0c6e 0xff47bf8923122e 0x242419181cb1606 0x60c1224f7f851a)) (q (w 0x1c146b883509f2f 0x5a453d8efa9ae3 0x103c01a8f49048a 0x3fbc6b88d290816) (w 0xff47bf832d063e 0x19bc05f855f051a 0xb0c0f44efb8d02 0xa3419189a10056))))))) (q (q (q (q (q (q (w 0x19bc05f83f5001a 0xd3438242c39df6 0x14e43ce82c31ae2 0x57c1fb8e6717b6) (w 0xb41968b1c8587 0xff42e6840b1b32 0x2fc5ed855f051a 0x57c1fb8e670a72)) (q (w 0x7547ee479d8586 0x1e045438e4c9ae3 0x1c0c78247818db2 0x24745f68b969b33) (w 0x3a2c5e44bed922e 0xb41468b1c9df7 0x294a782c0bf081e 0x272436a87810c4e))) (q (q (w 0xd4435d8bc91042 0xfd4782832d1a52 0xff42af8eeb1eaa 0x294e20685d5081e) (w 0x102c2ea825f1b31 0xd41468aa7005a 0xd343524bc9817e 0xc8a5e4ca531792)) (q (w 0xb40ea86a51a52 0x2fb26ccc035051a 0x1a947458f5116c2 0x2f246cc840b0baa) (w 0x1e747aa8a531dd2 0x157c14683fd0586 0x399c29c80bf17b6 0x862161c15f07ee)))) (q (q (q (w 0xee4496479d8466 0x57c1618a538ae2 0x5444f886d48587 0x243c43488830c6e) (w 0x17244848efd122e 0x1b3c34f86ff0832 0x157c1fe802d06b6 0x2fc16186a11cce)) (q (w 0x27c60af83f70a72 0x230c44b837b1e1d 0x2f2637f887f1236 0x27dc36c86371f31) (w 0x3666354880f1392 0x157c4978bc91212 0x15f42e98e550dfe 0x2f6c14686cf120a))) (q (q (w 0xfdc73382c30d42 0x57c4f8840f0816 0x24bc6cc8f489793 0x241472a855f1212) (w 0x174c5e483530afa 0xa344f8840b081e 0xb0c3508e6717b6 0x2fb2207c15f07ee)) (q (w 0x27c648b891d0bee 0xa34016835b1639 0x14e405f82c317b6 0x16da58ec15f07ee) (w 0x1766367866f0bb2 0x16dc11986c70d15 0x103c2ec80350ca6 0x2f6c1fa800d051a))))) (q (q (q (q (w 0xb0c34f8dbf1cce 0x57c58e802b07ee 0x8e411e85b6881f 0xc8c5e4c1e90bb3) (w 0x25f64be8f5097db 0x27d44e486d514c9 0xae43548811101e 0x16dc313897d164a)) (q (w 0x17542e68035030a 0x2fb41a989050abe 0xac205840f0b9a 0x3414683fd163a) (w 0x1a847338bdb07ea 0x3dec0af83f70586 0x1b52161c2c30d3e 0x6cc122440f9e7e))) (q (q (w 0x286a4bec25f07b6 0xae417389091736 0x29962e9826b07b6 0xae45cd82df1eb9) (w 0x39d44414b1d9212 0x286c2fd82df172e 0x22c4491891710d2 0x29942de8909163a)) (q (w 0x3c5250dccf10572 0x17244e082df05ea 0x157c6788a1b0b76 0x400c19888ca9383) (w 0xd250dc8b5124e 0x1a8c49782af0306 0x286c7858f690572 0x29962af83fd0ba6)))) (q (q (q (w 0xd43298f651ec1 0xfd420c8a650e0a 0x2e8407089c10052 0x399c29c800b0f6e) (w 0x57c16183f717b6 0x3c2a532c3fd051a 0x286c0b08b1d9f56 0x270453285bb0b92)) (q (w 0x2e342af800d07fa 0x3840138bdb0f6e 0x399c29c800b1742 0xa340af82c307ee) (w 0x6f638181bc9437 0xf8464c8d170b6d 0xfd40de85cf0e06 0x2e8407080270f6e))) (q (q (w 0x3bec19c41bd8016 0x1a8c0428eda8673 0x27c44fb851309fa 0x6142db862707fa) (w 0x175419c8f2f006a 0x3bac1fa84190b9a 0x22fa19cc3fd0abe 0x27c4454886113da)) (q (w 0x170c7e34a659e12 0x286c0de833914ca 0x2f6c2af828d07fa 0x2c5d080291cce) (w 0x57c1fb85390586 0x6f4529815e837b 0xce61968f5e837b 0x17244848efd1e59)))))) (q (q (q (q (q (w 0x157c37886ff0b76 0x173c4be80349437 0x29c44f8465f8cbe 0x1c2432f85c31212) (w 0x14e44068a1b0abe 0x1a847bd83fd17b6 0x384367869f03da 0x399c5d087b7004e)) (q (w 0xb0c0de853917b6 0xfdc006800b051a 0xc3415841bd82be 0xfdc0de853283db) (w 0x160448c41bd82be 0x197e1b783228587 0xd2406c80d0a71 0x1a6c0de497d9db2))) (q (q (w 0x20cc3ec8f1293e3 0x36c415781030daa 0x98c357868b0c4e 0xff4380869d006a) (w 0x2c0c187855f051a 0x25f448485c71b7e 0xfdc73389f117b6 0x25f60de85b902be)) (q (w 0x1aac34e84130cbd 0x2fc146897d006a 0x57c1fb8bdb0a72 0x17144f884190056) (w 0x104e0de8699037a 0x197e20c8029135d 0x8a441987d91f49 0x27c432f440f881e)))) (q (q (q (w 0x104c0de85c50016 0xb2209c15f07ee 0xf7232fc3511ae2 0x21924bec3230462) (w 0x21fa4d7cb97181a 0x1f644d7c9af172e 0x286e7aa883313e3 0x294e1a682f712f9)) (q (w 0x1f647aa8b030b25 0x25841fe8ea51066 0xfd400683fd1e2e 0x27c64f8882692c3) (w 0xcb47aa89071ebe 0x1aac357869d12fa 0x3bc44814a6587fa 0x29942e089091606))) (q (q (w 0xa341fe80351eaa 0x104c2af8e67037a 0x29960af83f717b6 0x58c2e8840b0cbd) (w 0x172c5f245d1801a 0x39cc34d85d114e3 0x15c437b803514a6 0x104c0de828d14ca)) (q (w 0xfdc29c80bf17b6 0x2f6c01a45d182be 0x8e41574a5387ee 0xdbc0568323011a) (w 0x1abc34e84fd00da 0x299620c801d0056 0x7545cbc32d0645 0x102c2df802d1492))))) (q (q (q (q (w 0x2c1fe8a651493 0x29962be8a8307ea 0x39347cc8025120d 0x373a5cdc9091e4e) (w 0x29942e08b9b05de 0xa341fe8a530d36 0x104c2af8e67037a 0xfdc29c80bf17b6)) (q (w 0x2f92529c5d102be 0x1a6c53883fd1492 0x17445298571006a 0x104c73381bd051a) (w 0xfdc29c80bf17b6 0x15cc01a45d182be 0x64c1728f369493 0x344b08be50b7e))) (q (q (w 0x292453882e5920e 0x25862af86630d36 0x1a6c4ea80331019 0x399c0de828d12c2) (w 0x1744209815f07ee 0x258634d8418901b 0x27567618ba10052 0x1bdc1f08c990dcd)) (q (w 0x27542e58da514a7 0x2e843db802701c2 0x17444068ec30aea 0x399c0de800b051a) (w 0x14cc209815f07ee 0x57c1fb81bd0d32 0x6f60ec832a82bf 0x104e29689c51cb9)))) (q (q (q (w 0xa340688497082e 0x29241dc40d182be 0x3440af852b0b56 0x14ac2d58a49125a) (w 0x356453443b982be 0x137c0af45ab8bf6 0x2c723dbc92d0ba3 0x17240b083251382)) (q (w 0x15c420c8eff0b76 0x14f414683fd0f6e 0x344006852d0abe 0x3b407880270772) (w 0x125c2e8855d01e6 0x30d436a480d82be 0x3bfc35c88211392 0x24b42b88f551dd6))) (q (q (w 0x157c29e83fd101a 0x20362e883b902be 0x3d9401a86551c51 0x20343f385750de2) (w 0xd6c4c849c182be 0x2ec405084fc9323 0x1bfc4e783e107ba 0x24243508efc87c3)) (q (w 0x103a4eac55f07fa 0xf844ea89250d42 0xff420c85bb0b92 0x17441fa855f092e) (w 0x29244c8825d0aaa 0x20343f380d10f6e 0x2704146815f0a5a 0x8e43ce40d18772)))))))) (q (q (q (q (q (q (q (w 0x240c623890087c3 0x3441fe855f1212 0x3461dc87b70ae2 0x57c24b85c512c1) (w 0x1a6c06843b981a2 0x7a468482e487eb 0x16fc0138b911f12 0x10642ae800d0b96)) (q (w 0xa345c783f5082e 0x3440af855f092e 0xb9606886990772 0x172c52983251b49) (w 0x9c07680f30832 0x14b424b83f50aba 0xa3406883b902be 0xb96068869905ca))) (q (q (w 0x1062207c351064d 0xfd40af8419892e 0x157407983248f3b 0x1edc4c887e68f6f) (w 0x1edc34c83ca8f6f 0x1e742e585bf006a 0xb942b8857307ea 0x14b424b828d0772)) (q (w 0x862068c0d102be 0x3faa146c26906a2 0x295c46142e593b2 0x2e9c61243b990fe) (w 0xf861f081928797 0xfd646383411105 0x3446e9479d9fde 0x317c4b947b78ba2)))) (q (q (q (w 0x17440af849701a2 0x14ea068c7b70d32 0x7540afc035018a 0x1ede109836e8ba3) (w 0x2442406c1fd1231 0x1f7c4068cef03fa 0x7a218ec31d0dae 0x1f7e19283290476)) (q (w 0x203c4f789c90639 0x36b218ecbcb17f6 0x5b409d480d8056 0x2ce209dc14704ee) (w 0x25867a781478c9e 0x13e24c8cf4f16a9 0x10fc19249c18862 0x27564ec8b5e887f))) (q (q (w 0xc8a529c9c5087d 0xcb47084a658396 0x3cc246855c94e3 0x2714192853b1cba) (w 0x14ca58ec0c71302 0x2e6e29e8b9188c2 0x2e9e48c8aab123d 0x14cc05f846b0059)) (q (w 0x109c1fd4bb18a6a 0x17b4120866497db 0x2ae2678c1e50286 0x31401a4d5988e2) (w 0x366619582451ae3 0x369632a82630489 0xdba6d6c3fb001d 0x397429a4e11817e))))) (q (q (q (q (w 0xd3c10583229c53 0x14e42f383289cab 0x9d418a4e7386a2 0x72c5724e75866e) (w 0x1e3c41983150dae 0x3a2e160889295cb 0x312c0074ea590f6 0x312e27d80890116)) (q (w 0x20d276dc07d001d 0x30547974ee98fda 0xb6416d8838982b 0x3bc6213800e9dd7) (w 0x296429e8e050a65 0x21f452f88c09c0b 0x54426d82969df7 0x23841dc8f130682))) (q (q (w 0x2c0c461887f10ca 0x29a42fd8a7089b7 0xc741b88b031e76 0x136c77d86370fd2) (w 0x20444fa89d913f2 0x381226dcbcb17f6 0x157c538c7e913b2 0x3bec31b8ee71c0b)) (q (w 0x3bf65fd881113b2 0xa5c782c04d09cd 0x54429e83fd1e13 0x21941dc8f130682) (w 0x136c77e88c310fe 0x27644fa8bcb1606 0xee65fd881113f2 0xfa43fe8467132d)))) (q (q (q (w 0x165c2fe87690f4a 0x1f3425584db98f6 0x3c44187837d0c46 0x3dac4428a7714fa) (w 0x3e74464886b1de6 0x1f941dc89111232 0x204440b89f50fd2 0x2c0c28a831d17f6)) (q (w 0x18dc70289f6863b 0xee65e38811178a 0x218c43e81511a89 0x2f1c40889f50772) (w 0x177c1c78a648773 0x29a42fd8c29065a 0x27643f482291a8a 0x29f22fec63713ea))) (q (q (w 0x29963f088311682 0x2c0c49686370bfa 0x3c3443e43b98772 0x2c0c1dc85fd90c6) (w 0x36a451543b99202 0x28ae67784ab020e 0x120c5a0c0df0a91 0x188c7898a5914d2)) (q (w 0x2992614c9f513b2 0x18240fb4a658c6e 0x268c24181ff01be 0x3c4c6a28a5914d2) (w 0x7de4fa89d90fd2 0x13ac42e87cd10f1 0x20c45328a7d0daa 0x18dc2fd81f70fc2)))))) (q (q (q (q (q (w 0x17f42678b03086a 0x1ea420441f79606 0x167c36b8c7b07d2 0x272440b87e513ee) (w 0x24022fec6a9101e 0xc742e983b903ee 0x27245158a7c83ef 0x203c0b781710fca)) (q (w 0x1aa44fb8ec9102e 0x21ac7b5888505aa 0xeec0fb89111232 0x54426d41f7863a) (w 0x8ac2558da90f9a 0x28540bc431d8c46 0x29ac395875f00ae 0x216c39b803106f6))) (q (q (w 0x12ac311831d10b2 0x1ff21dcc22b020e 0x119c2ee85e30bfe 0x1e44001c2830006) (w 0x29ac3b487a50982 0x31ec5f4838306ea 0xee4429887310ee 0x27d45e58b030a2a)) (q (w 0x12ac40887e913f2 0x8ac31b8ee714fa 0x29dc40789c919de 0x1a7c5fd88170fca) (w 0xc74677428383ee 0x1fa43f289c914fa 0x204440b880f13ea 0xb5435489f71d92)))) (q (q (q (w 0x9cc3c8431d8c6e 0x1e6450a838b0982 0xc44a18c1900ae 0x33bc083822b18fe) (w 0x27e44e4862314d6 0x1aa4408880f13ea 0xee653e84ab14ee 0xacc41c8085163d)) (q (w 0x136e15c8bc505ae 0x5a426d83b913ed 0xee642d863714ee 0x144436a8bcd1071) (w 0x205c41a8bc7163e 0xc7442d83b90fca 0x1a7c43d86370a2a 0x7dc58182830776))) (q (q (w 0x130466b428391fe 0x12ac0838c7b17e6 0x272440889f70dae 0xe0c2cf85a1101e) (w 0xb5435488170fca 0x205c3f2872112ba 0x20444fa85970802 0xc760a882d50d52)) (q (w 0x1ccc07d833f0781 0x183c3f787f10e6e 0x9e40a443839a96 0x1fbc307801f1cbe) (w 0xe0a00fc2d50e6e 0xc74320801f06fe 0x1c8c40789c913f2 0x1f94390895d1036))))) (q (q (q (q (w 0x10043e68485102e 0x1aa440889f50b2e 0xa4a00fc15105aa 0x1ccc02b8c530e1e) (w 0xb5430787ef0fe2 0xe0e1a986ce8293 0x7c460187e7115a 0x7c46186ff0292)) (q (w 0x1a7c24288e10802 0x20444fa89f90b2e 0x54416a85f50d52 0x242c43f88650f9a) (w 0x199c0fb86b50506 0x120c2fe41499606 0x18dc4738b9d14b2 0x1aa440889d913ea))) (q (q (w 0x1e943b4800283ef 0xc445348f9c8007 0x13043c88003061e 0x14544a187e913b2) (w 0xfbc4cb4003850a 0xe2c140831317e6 0xc426087990f22 0x5b40b8816f18f6)) (q (w 0xeec08384ab0fd2 0x5bc31b8a6b0006 0x12ac4fa816d02e2 0x108a001ccef020e) (w 0xa0625584f107e2 0x27dc00186a303ed 0x204431b8ec902de 0x272440b87e514fa)))) (q (q (q (w 0xe35086a9101e 0x351447a8c631ee9 0x29dc53e819f09d6 0x178a0fbc55f05ba) (w 0x108c39a83ef0626 0x1e643d7838b0502 0x12ac08380310e76 0x119c3d287ac8507)) (q (w 0x265c60783ef0846 0x12ac2758283044e 0x120c26b8b40844f 0x2e746278a5914d2) (w 0x14544fa89d9120e 0x1f6c4ce82268507 0x29f467781f70faa 0x145414187e11062))) (q (q (w 0xb6431b8b03086a 0x351448341f78592 0x1c7c419819f0fb2 0x1a840fb86370daa) (w 0xe58184350006 0x7fc24180df18fd 0x29a453e8d7b19de 0x27246a28b9d14b2)) (q (w 0x203c4fa89d90fca 0x21720cfc811102e 0x29f420d84eb09f2 0x18dc4358a710fc2) (w 0x4dc3c841f78abe 0x1d7c3d781790502 0xdf408380310e76 0x29f46778a3d0956))))))) (q (q (q (q (q (q (w 0x205c40787e51392 0x18dc3548ec91022 0x7de35081f6844f 0x37c2538be7193d) (w 0x29a44d1848303fe 0x1f647038d45173a 0x20c43f489d91066 0x1a8443542818daa)) (q (w 0x20cc54d8a7d0502 0x18dc00181f70daa 0x23fc0a485d30a2a 0x13d408287408007) (w 0x5260b885a30552 0x7de203860b0b25 0x140b684230b45 0xa0e6b18ce682db))) (q (q (w 0xaa61fe8aa501a1 0x3582001c0031201 0x92c1a143118692 0xc4e237849c8497) (w 0x15ba1a1c7e70b11 0x1b4c083859f0956 0x272440b87e51af6 0x1c52083c57f101e)) (q (w 0x1eb40b68bff19ae 0x258c395872f0802 0x27640a883110b2e 0x7dc62788170fca) (w 0x5b62bf881113ea 0x27d43058ca51bc5 0x35a435e41f793b2 0x1c8c40889d9068a)))) (q (q (q (w 0x121c2c9438b9036 0xfbe6948e648773 0x2cb2233c3711f3a 0x16220b7c16f0c86) (w 0x17d430a86b90a7a 0x91c198868b1152 0x250c07e83c30782 0x41c36b874b0c4e)) (q (w 0x157c28a8d6312c6 0x1c8c40789c913b2 0x205c3f2816f1036 0x20444fa8c4f03ee) (w 0x141427c88ec81fb 0x157c46e80fd0892 0x3f61dd8705120e 0xb7c21383991f69))) (q (q (w 0x3dc43d84f9094f 0x15bc44988ed02da 0x41c3a581490a0a 0x157c21a8515117e) (w 0x15fc40789571392 0x237440b87e502de 0x211a07ec0fd120e 0x526449810797ea)) (q (w 0xb7446e855f1252 0xc2e980fd0592 0xb2416e814881fb 0x157c07e86a9125a) (w 0x8ac0d140fd90c2 0x88611686d70442 0x21ea07ec0fd11fd 0x7742f6422b8d42))))) (q (q (q (q (w 0xc741a18627045b 0x1a84114887b1152 0x23742bf855f0c22 0xc07e88ff10c2) (w 0x27640fb828281fb 0x119c00f88848507 0x287436c8283063b 0x204440789c90bae)) (q (w 0x205c3f2816f0afe 0x257c00742838776 0x119e73183228687 0x1b641418c4f0639) (w 0x27d440789c90bae 0xa0e1dd857f1022 0xc761af846712a5 0x3c0434582310bdd))) (q (q (w 0xac309846f096a 0x199c4fb82830c4e 0xeec3828d6f05b2 0x3f400185d311ba) (w 0x2f742a386fa8507 0x5b443d831d1152 0x27d44ec81f7189e 0x272436c83711022)) (q (w 0x14140018907101e 0x22fc35489f70c82 0x174c21a80fd0506 0x5b40148ed082db) (w 0x3f44fb86270006 0x224c616884682db 0xb2416e892d117e 0xa0c0b6831d8572)))) (q (q (q (w 0x3b5a0b6c86111ba 0x1272141ce6516d6 0x8aa233c46f096a 0x1ad42eb8667003e) (w 0x39947ae401f8afe 0xdc445f89cf0d42 0x154c24e44c18db2 0x135e308846f096a)) (q (w 0x130218ec31d0d51 0x7c18e880f1392 0xdc4141401f89ae 0x203c45289c90db2) (w 0xca218ecd6f13da 0x7747ca84c18a5e 0x1b3c11487e7114a 0x22e437f89cf0d42))) (q (q (w 0x135c308801f063a 0xc76250859e803f 0x218430880d1003d 0x3f400185d302da) (w 0x13042f7401f91fe 0x397207ece5d03ba 0x39642c4416d845a 0x189c0b68d4d1302)) (q (w 0xc00f855f0dae 0x26fc0a8887a82db 0x34a448381f70bfa 0x5b41b886d31cca) (w 0xc00f84cf086a 0x15fc40889f50ba6 0xb6440b87e502de 0x5be1b88e6482db)))))) (q (q (q (q (q (w 0x8a479881fd10e1 0x128616c89ef0d46 0x5b425086d31fbd 0x3f20b6c8bf003e) (w 0x306c79e40fd86a2 0x3f42c4826903ba 0x3f61a8855f0d46 0x3f4313816f0dad)) (q (w 0x7c0b68fa706a2 0xdc41ee416d8006 0x189c33786710dae 0x385a07ec35101fa) (w 0xb5445f80fd0d46 0x5b46b786a90572 0x3e8207ec003003e 0x20cc4f786a905aa))) (q (q (w 0x2fea07ec01f01fa 0x3f4430416d8d46 0x26b43518de481fb 0xae41f2816c82df) (w 0x5bc3ed88170d52 0x38a4070858901ca 0x19dc33c8b6d1cba 0x157c07e85f50c2a)) (q (w 0x127207ec003003e 0x11bc25a84110a9a 0x3f447f416f8c26 0x174c001801f02de) (w 0x1af40ee8b9681fb 0xa5a250c53d1cba 0x21ec35e815101ba 0x7dc6278963068a)))) (q (q (q (w 0x241c4fc89d913ea 0x22fc36c837f1286 0x203c32086431392 0x2fec5e58ee71022) (w 0x3992260c8610d46 0x136e45484d786a2 0x136a275c16f09ad 0x203c4e486d906e2)) (q (w 0x136e114816f0982 0x136c35482d510f5 0xc00f80fd0d46 0xdc427544db8ba6) (w 0xe3c73244eb8db2 0x13ac41989ef178e 0x1a8c114885706a2 0x5bc07e84c109b6))) (q (q (w 0x136e2e98003003e 0x230425083411e11 0x272436c84eb06e2 0x204440789d913f2) (w 0x22ac0a882d50d52 0x2444351822910fa 0x7c06884db10c6 0x128607e85d30006)) (q (w 0x215a26dc0bf1ce5 0x1302275c8710f9a 0x17d42bf84eb09b6 0x130635182291cba) (w 0x22ac6ad84db1181 0x1304431891110fa 0x2db472e86a30452 0x3f425085f50c2a))))) (q (q (q (q (w 0x174c001801f02de 0x2fb2001c01f0d3e 0x39742c4401f88e2 0x313c49f8cfc81fb) (w 0xe441c980348943 0x136e0b482ae8983 0xd2001c0031209 0xcac2b984f183c6)) (q (w 0x3a27ac0c7163a 0x8622a3c6211d3a 0xd5413381dd02ba 0x5fc4978ec88adf) (w 0x57a2fec62702d2 0xd2304c47112c2 0x3a02307cb1d1c42 0x19e600186718b92))) (q (q (w 0xe8c02f81990611 0x1a2c5ca8e690c1e 0xd3c1098705096e 0x3c0638b1d1a8e) (w 0x99c0ee802b0c12 0xc262af80fd0ade 0x306c7ec828d0bf9 0x774015830902ae)) (q (w 0x23fc2af80fd0ade 0xa3600185c90cf2 0x3a02184c46f1a55 0x1724146861501fa) (w 0x1f1a146c55f0006 0x76c10c45fd88e2 0x305475246d382ae 0x2b1c43d46fb8d52)))) (q (q (q (w 0x20444ec870f9152 0x172429e86a30df6 0x157c14686790006 0xf8c0d981428e3f) (w 0x76c369866f06d2 0x3d6c089810902ae 0x9c01580c9001e 0x6ce29a8d4d04ce)) (q (w 0x30c7348fcd0069 0x1c7c29a86a30366 0x157c14686790006 0xfec5448ba88367) (w 0x6cc483471f88e2 0xd43278fbe8367 0x3a323d4c00f0f33 0x55439547af801a))) (q (q (w 0x1fc66d584e68fdf 0x3974714853308de 0x6cc068855f0cf2 0x1ff67e488a88367) (w 0x5f44b448398d46 0x24440078035135a 0x20444fa89d91072 0x2f42f386a30df6)) (q (w 0x38a42998d4d0176 0xc2e48e811cba 0x18542fa828d0abe 0x24020d9c1b316da) (w 0x1bea0cfc8ff033e 0xc2af85c90d46 0x241c33c81b3033e 0x6ce30a856e833f))))))))) (q (q (q (q (q (q (q (q (w 0x5520cfc19f1209 0x2412146c623127e 0x2fbc289456f8cf2 0x163401a46799e5e) (w 0x218e351856e9073 0x1f1c0f18a4901f9 0x13d400784710be6 0x189c1b886211e5e)) (q (w 0xc2e486d50db2 0x224a4aec56f033e 0xb4416088bf19b6 0x3cbc28982b910f6) (w 0x257441989ef0d52 0x218e00185c910c6 0x22fc44982ff0cf1 0x22a42898c671726))) (q (q (w 0x1b641b880030b92 0x1ea233cc863033e 0x33c2fa805f0e3e 0x14f42a48d9309ce) (w 0x1bec387887b0ae6 0x7dc2bf82a90d46 0x144c48388ff1876 0x27bc4ec88a91e5e)) (q (w 0x20cc41887d91536 0x172428a88630cf2 0x15be2b784cf0006 0x2db42388e5d1901) (w 0x18842a3800f0c2a 0x15be2b789048a8f 0x3b8233cc7510da9 0x233c31b86d50502)))) (q (q (q (w 0x36606c83c48503 0x24045ce843914f9 0x19e441987d91536 0x17240cf856f0502) (w 0x241c47f85150006 0xa0634f8e80833f 0x10e6454827510f5 0xefa2b7c5c90501)) (q (w 0xa387c32f05a2 0xe482819f0ade 0x67e179815d037d 0x27d44fc8c010f21) (w 0x2db43278bbe85e7 0x1c7e13a88028adf 0x2fc431c23b0649 0xbcc3f0495d9c5e))) (q (q (w 0x15fc0a882bd17d2 0x130c0a7496984e6 0x165c3bf8aa8932f 0x28ae118868a93db) (w 0x3b2251ec1330ecd 0x56c1b04a6582d2 0xc48441d983b2 0x2a2620d8a0e8007)) (q (w 0x2a9652b853d09cd 0x2c7e478802511e9 0x2dae471802511cd 0x23fc48380251205) (w 0x7940a14b958006 0x2efe1608a60972f 0x24225e6c17d1d3d 0x89c4fb4b95972a))))) (q (q (q (q (w 0x2e465c88d2c844f 0x2e525f3c7e91a59 0x26dc4544bf38d42 0x1aa440789c9136f) (w 0x3d3c157892f1803 0x189c29786650652 0x6ec1098dbd0be2 0x2fcc2e78b4f035a)) (q (w 0x2e543f386190aaa 0x9d457241ad8006 0xa0a0ddc375065e 0x1f9c30c85531f16) (w 0xcbc13a87468507 0x36f445582d10396 0x189c60f862d186e 0x9643328dbc8e8f))) (q (q (w 0x312c49646658f36 0x153c11c81991f12 0x2e543f386191ab2 0xbb46004ae58006) (w 0x86457281bf0572 0x240c3a386650da6 0x173c00b8bf30506 0x1f9c30c85550b9a)) (q (w 0x2b960d68003172a 0x37323a3c7471205 0x1f40558825021a 0x24bc0bf800f125a) (w 0x30060b480171d92 0x30044608adb1155 0xb4443e4c038e8e 0x27bc50686a91182)))) (q (q (q (w 0x5a460188331536 0x300e4818017037e 0x203c4e48747136d 0x300c15c82ed0d52) (w 0xd6c104820f12be 0x155430c81ad15ca 0x17342e7854f0fce 0x6b65f98b950006)) (q (w 0x15fc31682a913fd 0x1d1e33484b106b7 0x205c4fa87ff0fca 0x21da4ffc62d1022) (w 0x2b143aa4ae59c46 0x2dcc717475595ca 0x38cc6e64ae5817e 0x24bc5f78085152e))) (q (q (w 0x27fc35487550572 0x17342e7801717e6 0x17d448188ff0006 0xc38486cf0d3e) (w 0x240a0d6c1ad172a 0x1d2c39c47558006 0x1ddc4e48adb0db2 0x2044407805713f2)) (q (w 0xb4413a86a9130e 0x21f446f8fe51156 0x1f941ad47399182 0x1aa4408881713ea) (w 0x6fa43ec0170572 0x2dd25b9c213041e 0x2dcc1b380eb01de 0x1ce4316887d1802)))))) (q (q (q (q (q (w 0x2ae46ea846f1ce2 0x2e5428a869f1ab2 0x17342e7801717e6 0xc3aa81ad065a) (w 0x6b65ca81ad0d9a 0x1f6454d87ff0e8d 0x1daa1b3c833106a 0xfc418a8135044a)) (q (w 0xdc3bb8a0d1426 0x3c4188a9b0e7a 0xcbc13a8adb0376 0x356445886d306ea) (w 0x155414181f10cca 0x2e542e786cf0fce 0x231c5f988830bae 0x2474487862d0afe))) (q (q (w 0x265c2c941bb8006 0x20cc3ec873d135a 0x2394458827515b6 0x33c2aa869f15ca) (w 0x1c240dd85f512aa 0x231c5f98883172a 0x2474487862d0afe 0x36b20ddc003035a)) (q (w 0xc241898d3f0892 0x344738855308de 0x5e40f98aa88507 0x894003875f0ede) (w 0x3db418a8043026a 0x1ddc5068a1307e2 0x20c43be8a9b0e7a 0xdd413a8adb1066)))) (q (q (q (w 0x18b42bf88831162 0x8944b68282844b 0x247446381bb065a 0x17342eb81ad121e) (w 0x2e5400185cf0336 0xb4411341ad97e6 0x24344628881122a 0x17dc48041bb8556)) (q (w 0x21ec45f8ac513fe 0x66c21a81bb002e 0x2fcc0d68b0311fe 0x241400185cf0b9a) (w 0x34bc2378ab8835b 0x12e41ad41bb939e 0x204440b89f50fca 0x224c0928838844b))) (q (q (w 0x21ec03f82c10156 0x89e17f8017001e 0x2fcc00f82250d52 0x173c2e681ad002e) (w 0x34449687550006 0x1f9c30c82650da6 0x2e540d6854f0aa6 0x224a112c0030b9e)) (q (w 0xd41608f4f18b6 0x1aa417f822710f6 0x284c7e587e5102e 0x11bc22b841b0866) (w 0x3446ac8ab91baa 0x17340d6801717e6 0x8943aa80030b9e 0x14d41b58cc0844f))))) (q (q (q (q (w 0x38c49684b90a72 0x49c05680ab00ce 0x894113861712aa 0x2e540d682ff002e) (w 0x6ec00185cf0b9a 0x38e0018b95035a 0x2d14160855f0291 0x17dc4ff83670d52)) (q (w 0x254316890110f6 0x1d540718967002e 0x173c2e68b9517e6 0x2f82001c8ff0006) (w 0x5040cc40e397ae 0xc48241ad8472 0x6ee0ee8d468007 0x211a112c51111b9))) (q (q (w 0xa0e46e82278a22 0x24140018b950d3e 0x26b40a785928007 0x1e9c3ba42ab8afe) (w 0xd6e028814e8613 0x10fa001c0031211 0x17ac295852f1e32 0x2034001864d12c2)) (q (w 0x3c0c2b8814886cf 0x24b20a4c6a9125a 0x3d3c1d7843f89f6 0x3cc14f8cdf05c6) (w 0xdb46c7852b01e2 0x19341b385ed0bd6 0xd9e2e4880d0006 0x185e406836d0005)))) (q (q (q (w 0x18662ae846f1c81 0xa7c1858dbb19bd 0x17b42f58d8f0a56 0xd9c30b80f101e6) (w 0x2034001864d0b92 0xd9e03f800e8617 0x3c62185c30b16c1 0x3cc73286179976)) (q (w 0x229430c802901ce 0x35bc40889d90ec6 0x14f400185c910b6 0x3a0418588b911ce) (w 0x1bac296895281cf 0xe7c3cc430b872a 0x17ac29586eb1c7e 0x203437c830b0bda))) (q (q (w 0xc350864d01ce 0x7740dd834281cf 0x119c0168d291836 0x344001864d0ba6) (w 0x11bc2f541bb81ce 0x6ea185c64d005a 0x6ce001830b0366 0xfba0ddc471001d)) (q (w 0x6cc01480bf0c2e 0x15d429a41b38006 0x11c40078fa3006a 0xb460d85eb1fa2) (w 0x34407385d308ce 0xc2e33880030c9a 0xd0e7ab8f7b0a69 0x1e642ba8f5b0a69))))))) (q (q (q (q (q (q (w 0x1ebc01480e70686 0x9c001864d0366 0x15d437540e78616 0x15c437241b3873e) (w 0xd0e1ce8da48617 0x39c33b830b1259 0x39e35180030c9a 0x8b6001864d0459)) (q (w 0x394466f8e310069 0x306c0b1836103ae 0x203411683690c9a 0x1f8c01a43ef8006) (w 0xfbc37286e70aea 0x193460d816306d2 0xd21f7c003045a 0x8244b544679ef2))) (q (q (w 0x15d4233852b0d9e 0xfbc37886e50dce 0xfbe001864d004e 0xc233c98f19bd) (w 0x193427885ec8ba7 0x13c600185d30aea 0x1a922e9cfeb0fb9 0x1e6471f461781ce)) (q (w 0x1f9c67f85ed1c66 0x19341f784f10c2e 0x1b9a1f7c0e70006 0x13c637c81b31c4a) (w 0x19c400183ef0c9a 0x185e2388e6687df 0x1ea230cc64d0dc9 0x162422786170aea)))) (q (q (q (w 0xfbc001822d1cba 0xd41d685d2845b 0x14f45fd881113b2 0x306c0b1836103ae) (w 0x8b41b485c90c9a 0x397400186f101ce 0x174e0018cdf07de 0x3dca332cf570191)) (q (w 0x14d4338cf5b0f32 0xc32685d31a9a 0xd22e9c3ef02de 0x15d472e852b1e9a) (w 0xd860eb83608d9b 0xb4030c06109cd 0xd40b7800f06c2 0x1e640b186cd0c2e))) (q (q (w 0x3442e485d30aea 0x39c116836907de 0x20421b0c0030de2 0xd8429e86fb05ca) (w 0x1bc448380e7045a 0xc4c33842e58006 0x19341728d4d0a6a 0x3d1c33f80d10006)) (q (w 0x1864172c00306c2 0x1f8c37343138006 0xdb21b0c3690c9a 0x185c007836100c2) (w 0x172401a879902c6 0x193418580d11e5e 0xb9418986cd0aea 0x18600180e707de))))) (q (q (q (q (w 0x182172c5c91e5d 0x1861f7869f045a 0x182116c6f91a31 0x186001864d09e2) (w 0x13aa189ce950d75 0xd21b0c8ab0afe 0xd8418987dd1b8e 0x17245fd881113b2)) (q (w 0x39c37285751e5e 0x19dc18586110bea 0x39e03080030c9a 0xe9c1b0c621001d) (w 0x113c238803507df 0x154407e85390aea 0x2fc001864d0c2a 0x24b40308b6d01ce))) (q (q (w 0x18433b864d0616 0x1b9c00140e78006 0xc0d98035073a 0x1934030867701ce) (w 0x172437d40618006 0xe5c48340e797f6 0x2282275c9d90a7a 0x21ec51288ad14be)) (q (w 0x14d40578cdf06e2 0x2a4c1b88cde89e3 0x13c446488b3110a 0x1ddc2758535015e) (w 0x184073881113b2 0x39e35180030de2 0x3a0411285c90291 0x8966a888be8293)))) (q (q (q (w 0x13ae45489010bf6 0x2044278c9d9120e 0xc37880e70292 0x30a445640e780c2) (w 0x2be443f414990e2 0xc4c74a85fb0b22 0x27e44fa8f130292 0x17245fd8bcb1022)) (q (w 0x5263518b031e5e 0x39c2b880610a2a 0x5b22c8c4cf0006 0x241a0b6cf2f0b92) (w 0x5b440889d90b22 0xc07385710de2 0xc0738571125a 0x16462b88b0c81cf))) (q (q (w 0x174e2b88cdf1f22 0x145440889d90291 0x39c2e984cf00c2 0x39c2e9816d0006) (w 0x13ea0a4c9070006 0x185e496857115d6 0x185a30cc3ab0dcd 0x52607380030292)) (q (w 0x39c0a4869f0c2d 0x9cc56540e78006 0x240452c889d110a 0x204440789d912ae) (w 0xdc4351892f0d52 0x14f40018b3d1cf2 0x131c26489468293 0x1dc31c85a30f22)))))) (q (q (q (q (q (w 0x23d456c841d04e6 0x232446a889d110a 0x20444ec8a591222 0x203c4ab88170fca) (w 0x1840a48f2e8ce3 0x19bc00186f101ce 0x52c3b341499d02 0x120c1a485e10c76)) (q (w 0x29a42fd89a31a8a 0x1b363118efb173a 0x1e444a1817518e1 0x1dc5b286390b46) (w 0x227456c841d04e6 0x244446488d511ea 0x1fa44ec89f50d9a 0x255c40b87e51022))) (q (q (w 0x21ec3548671101e 0x11846b584f91202 0xc3c0308b030a66 0x19bc73c892f0292) (w 0x52600186f101ce 0x10762998d6b09f1 0x524338c6a31d01 0x1b364c78b3c8293)) (q (w 0x21fc46183411569 0x9cc40546cf9232 0x221447a889d10d6 0x276452c86fb9222) (w 0x205c3f288111796 0x1c265fd880f12ae 0x17840ff863b1479 0x3514538848301be)))) (q (q (q (w 0x3c4c77d8a690bf6 0x1fa44ec89f51606 0x14cc2308bfb1022 0x20445e586fb0a7a) (w 0x203c4ab88170fca 0xc3c366870917f6 0x5242e48e790d9e 0x18407386f10cde)) (q (w 0x1b3449641498006 0x19bc07381490d46 0x12744d041498006 0xc943928531017e) (w 0x29a452c832d0a7a 0x21ea31dc9070aea 0x2f2c37d8b031852 0x1724480863b1202))) (q (q (w 0x27643f289571e5e 0x5b44088817101e 0x39c0308515099e 0x1bc433b80d10cfe) (w 0xc0a486e10ae2 0xc0a48571125a 0x177c65085e082db 0xc8c39581cb0f66)) (q (w 0x120c19680df03fe 0x2e7453485fb1a8a 0x3e340b6463b94b2 0x52600181490ae2) (w 0x5b6001846701cd 0x5240738b0b0069 0x39e001816d0aea 0x24020a4c2d5100d))))) (q (q (q (q (w 0x2a14538406180c2 0x1be42e982e482db 0x3462172c00301ce 0xc37c84678caa) (w 0x1840b68575006a 0x241c00180e70df2 0x195401a40618d3e 0x2f1c5238cd50aea)) (q (w 0x18440886a30df2 0x186172800301ce 0xc07386f90c2d 0x3142030c90500c2) (w 0x1ddc6a883150bea 0x226a073c33113b2 0x1954373416d9626 0x19fe59e892c85cb))) (q (q (w 0x1b3613d83371a79 0x18ea0ecc35503b1 0xd564fa89d90fd2 0x19541d3844f0a8d) (w 0x123429d444f9ca2 0x18ee08480348a8f 0x1b3e1d48b1d001d 0x1bae32a839d0dd5)) (q (w 0x23d20b6c16d121d 0x139a37dc8e70a0e 0x328c41747099e66 0x1ce600b8a8e8e4b) (w 0x16461ce85910069 0x169654d85a511fd 0x368444e82cb1d91 0x169441386bd1222)))) (q (q (q (w 0xcb41e88b7302d2 0x14f42f282650432 0x14ec71481db02ae 0x22c088800f0a6a) (w 0x196c01a8083010e 0x11342c88b3d0c4e 0x3c6c7c7801f0836 0x1c92165c4cf09f6)) (q (w 0x1b7c78f83cd079e 0x115a1e6c70b073e 0x257c21941b5836a 0x138410b820908ae) (w 0x5c09280ad07b6 0x99425c882f05fe 0x196c01a8e5d0a9a 0x6d47ec45918dda))) (q (q (w 0x17a4007802d01a2 0x2ec6ea846f0bca 0x14d464e84330186 0x196c01a85911a9a) (w 0xf6a0dac2cb0dda 0xf340da459184ca 0x173c2e6870b0596 0xd20dac00300c2)) (q (w 0x44c37642cb873e 0x50c0d886d2879b 0xe7437645a582ae 0x14d23aac0350e8f) (w 0x1d5400147638e12 0x1bb23aac0610e16 0x1c2c0018755073e 0x1e8a3b3c0610eab)))))))) (q (q (q (q (q (w 0x13ec7c78de1084e 0x20bc39c859e8ed7 0x209c54d876b11fe 0x15442a686b90972) (w 0x3447aa8b030a7a 0x198401987630c3e 0x173c00187670c4e 0x6d430f80d10b9a)) (q (w 0x22620dac90700c2 0x13ea3b5cf23162e 0x196c141892d1d6a 0x1d9e0da80030ece) (w 0x2a6c2cf87390505 0x240c5c889008f47 0x1fac41386b90a7a 0x189c7aa8dd70f46))) (q (q (w 0x17342e7875511fe 0x187c0688b03036a 0x9420dac0610ece 0x6d448343098612) (w 0x180419888c4836b 0x276435c86bd1bd2 0x45c05547559022 0x36e457b4767821a)) (q (w 0x1a8c49747a38ece 0x14d429e87550d52 0xd41cf8113075a 0x6d437486e50486) (w 0xc30b800300c2 0xcbc4c341b5836a 0x6d60da89068eab 0x3a223d3cfbf1ee5)))) (q (q (q (w 0x14d23d4c3ad1632 0x124574853b091a 0x202e01986608f5f 0x51418a82471c55) (w 0x9d44a0832f0e1e 0xee624183b88e1f 0x11bc7d98fbf0cc9 0x1b2429a8d4d1c66)) (q (w 0x1b9437686c50d86 0x1db2241c1b50006 0xefc1e0821d01f2 0xc362861681f3) (w 0x3a30bc1b50d3e 0x2ec061802d0b4a 0x169436386e88b4b 0x17942f480351c66))) (q (q (w 0x14d46a6853308de 0x120c32d81b50c2e 0x120e03085cf0006 0x225a2d2c3ab0dd9) (w 0x11d22f4c8c3058e 0x378401484f9084e 0x14d4299896709f6 0x120c2e681b50c2e)) (q (w 0x18c455e41b580c2 0xdcc62c42498492 0x120e13d83311aa2 0xd6a0dac1b51209) (w 0x1bcc374435b80ae 0x14cc4fd853a8b9b 0x199661e8a6c8c2f 0x6ca362c2bd1105))))) (q (q (q (q (w 0x17145f241b39016 0x1a6c0da86f50ba6 0x18dc47445d3836a 0x35ac30b46c791c2) (w 0x3ee445246c989f2 0x1b1c2fd8e0c8edb 0x22e445288e111d2 0x140c477482f91ce)) (q (w 0x22b662a88f490fb 0x17ec31b8df311d9 0x2334202890910fa 0x100c446487d91ba) (w 0x1f844188be914ee 0x1b1c11482f714e2 0x2294470885b11d2 0x1b1e2e989088807))) (q (q (w 0x17ec31b8ae11459 0x100c36386379202 0x171c2e985c510fa 0x1a741144403836a) (w 0x171420188a30d8f 0x241c0da85c70ba6 0x233c7f68cee8807 0x13ac41089c90c6e)) (q (w 0x1714484882f10fa 0x3cc231bc1b50ba6 0x171c20186370d3a 0x1a6c47f81b50ba6) (w 0x1b2427d4403836a 0x2f940da85c50ba7 0x3e9a31bc1b50b8a 0x6d451a86370b8e)))) (q (q (q (w 0x140c46844038806 0x9658f8b6b004a 0x6d231bc6f7148d 0x1dac56e46c98d3a) (w 0x1ba23b5c8671132 0x22d2417c6f71c4e 0x100c79c487d9e6a 0x141c42848c38d92)) (q (w 0x3bb2467c8e911ee 0x1892012c907004a 0x1bec42748f78936 0x22b645688e68df7) (w 0x172c20185d30049 0x207615e881c804b 0x960da80251185 0x2292461c40511a1))) (q (q (w 0x1cf2468c8e31fe2 0x15fc486c4bd0872 0x21e413a8db6922b 0x172c1898827122a) (w 0x240c45489158c02 0x2f9448385cb11a2 0x3c3588ade91a3 0x13e42138aeb006a)) (w 0x174c27d80890116 0x6b1836a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1144050660432199899),(3,222655534088210),(9,89464975092337560468619289),(15,8670956121172873871555),(18,5152356031535739614086734833729639),(24,222656339492894),(34,106663500767381),(41,127244054529256658508742681),(48,1117025214377279707),(57,767549120891854861372280422425),(58,8539149485082608230779554481233970),(59,11437373174605322559519),(60,421968579764885573702909716409178833223698),(71,64684541936385620895318171),(72,1004420376862851223),(78,855784545655660693),(89,92367500042293),(104,129758010237125),(108,53175285961242823747539360430483111965),(113,38387453497865138430500917),(115,1032513932520806920036964327474),(116,64079857652126527008161928),(124,29231214808626033813761762493379106538569716686866),(125,210015244001311),(126,8670969634171584471212),(128,7018411948854286449054533474811925),(129,623991299749885082857206480954),(131,122060220588056),(133,7084378472408079827080),(152,229253677752355),(156,1342132618984276011),(157,124825391345871549815398435),(163,1085496715564769455),(164,11363757365882918445097),(167,3136257270044453732370),(170,208915598319661),(175,999919527357014190),(182,767597786244073872459924201513),(183,8892389109851255054537),(198,1040435979809480854),(206,38388006882157006476976169),(207,58337349310489194053025928),(210,413832544966538669154628069132443368849432),(214,126456052408487),(217,633902377990606257510164209823),(218,9150634525731852083386),(219,71938096822548198619160739),(221,1058466322579734674),(222,855786745148760218),(231,6369414459848786694579663816376346),(236,77682376290324982141395107),(240,129204093214878),(243,819738703185780789),(246,614076294935477124259111960726),(249,1342130966160039973),(251,229256563843149),(254,126941897095516477280682037),(258,864788446912536744),(269,37782953604471293047193628),(272,115463336817676664395079716),(274,1711473419906547771),(275,10201538645),(276,139650057699387),(277,2072628),(278,1148550412104114351),(292,4612194981814492168239),(293,96718677547956825762406441),(320,16980181113),(321,14228324473),(326,68726657818669),(333,71938207566063035659657379),(340,1603409575146987618),(341,107598382906339412232339474),(346,7932969250889076621465),(353,138554169589859),(357,140200686117038),(361,563016477834649641),(370,1153061708514181295),(377,126034132639500296744484900),(380,7859218298442515480729),(388,12212032834112997130280),(389,1153061708313092311),(392,1711436583582212125),(393,14020390286112150356027),(398,13208364209366475874383),(409,13624737989),(410,11363613216609780801565),(412,1711499815501144189),(414,11363487114170745593876),(417,9408924951216685138086),(419,1711436585461260333),(424,112163139592379),(426,1032511513009239980310021292122),(429,382843905034723349),(431,112163139592373),(432,8781708631663558746258),(435,968380583385440407),(436,1135012671898730676),(437,14228742341),(438,9408924974309382127772),(444,579413671530262612657850040474),(449,9445872506202152771771),(452,115463853326510728799469599),(453,13909408017268712341533),(454,37783101291020471216021545),(459,14020579443897663463516),(460,12953575607),(471,7084410014100092207255),(472,1053962722549948575),(473,14094177265709348806750),(476,195719647174733),(478,31132348864494847419252744),(482,6491123774564741343056225133461536),(483,106115691405470),(484,1157531219791372454),(485,9371810782839703068731),(486,1148548761762652315),(496,584377218714082317750443999394),(503,77077802709064273244840082),(505,129660910084843282132140099),(506,9150449850652828827709),(513,76171219015830337924849850),(519,7527140881267734954138),(521,8228243272802927886523),(524,121510263587013),(526,8486502193984647651528),(527,31133049908326391303356434),(528,138554371817629),(539,9408961005855381840073),(540,12483723315),(541,231452701007907),(543,136354341748886),(551,77077913389544660568547515),(563,1153061708514205871),(572,126458200154311),(575,486442641329258546),(576,3431499767861364490268),(577,4612172442925231693850),(592,563006582632587305),(593,1657386792527847503),(594,13577312606038266601520),(595,64987179291726390381420702),(608,12953575611),(613,218259165700130),(614,130306960498860),(619,8670956115125022998715),(621,104465954168871),(629,1711496514147663997),(632,1878139598783643834),(633,1022569605905532881016069742630),(634,76170997591842810142089363),(644,14362935417),(649,16644636824),(654,20771418766623103065175181218470658098),(656,60755311630180695435149465),(667,67103500542410880850542748),(675,999920628009640090),(676,3431499767861028945948),(683,139103053717676),(684,544968543952085028),(693,1720444883556819023),(695,8892389100502855819420),(708,8670969634721742938284),(710,869295345141883030),(712,58337681405931763935813792),(722,1148548761762848943),(725,4612167939325671415849),(742,1148557008100139198),(744,8191340768108660236459),(745,8486502193434623279290),(748,127006881996971),(749,1153058409979633848),(756,8633941017688204460089),(766,1071985918628880557),(772,72846488553452171605598395),(775,623988883263336443551304286355),(779,999919527357005975),(780,1153061708312797359),(781,139104396091548),(782,41875550215040179770996641312555884597),(783,138554573168874),(784,1071985916682657955),(785,195720250826797),(795,1148554809076883639),(797,11678261403),(802,945824577541351404649922805790),(815,71334150498142738969821340),(818,31133455786248804363550761),(824,13423255673),(828,1720503709039648862),(831,9408956501156041490622),(833,636374026533547846395690778760),(843,237501088940082),(854,70126184003807081618022596),(856,631419848451038685782603153591),(864,102266259726501),(866,9150395774467387613225),(867,139654688211003),(868,8597218688323435315381),(870,37782916823580283876319273),(871,631425590553520425547173478559),(873,71335294173751263377039523),(877,74961296851332954252886152),(885,9445881516150320799919),(893,1135024768069861500),(894,15532428756830967447572),(900,8117526766917455691931),(902,213859441066002),(903,435613608105202313630284802313653013930037),(904,216058464321554),(905,26374594578),(906,218257487577106),(907,14027415752),(908,220457182003228),(909,224855362748446),(910,4612194985665668808784),(911,1860040527677186101),(912,3481897),(913,3547457),(914,529899092125799959949621837945),(917,213310356422684),(918,167680623869980),(919,217708402933788),(920,544994935116857380),(921,222656205258780),(922,233103042428978),(923,213860246470686),(924,7674750865951757115463),(925,217708537167902),(926,231453774987314),(927,3547451),(928,3505286745255513014302),(929,25390246315180194898550802),(931,1148548761762930863),(932,3186971),(933,210015244378174),(936,128651384184935),(938,36572404385815282674188308),(939,3383643),(941,11363640238757300838436),(942,3252519),(944,122608164495519),(945,67103500542409780936261790),(946,1148539963388158127),(947,860288694569083016),(948,3219755),(949,39881180834144246624989111109590728763),(950,7822257256847622438975),(955,3416379),(957,209465488687166),(958,3449141),(959,2924853),(960,945862965659067162234245341278),(961,2924855),(963,3449143),(964,3547447),(965,3383611),(966,3416411),(968,229254751731762),(970,37479504601416623416770588),(971,140202632265839),(972,1085497268340285598),(973,131954281685163),(974,5111781309110353309970863294971972),(977,77076917067184852211802248),(978,3219787),(979,5172603779725170112495647458574491),(980,631425591512845708365139271833),(981,3252549),(983,1053964373293457555),(985,3187019),(986,107605171330660042675683368),(987,9298023808193998921884),(988,15532644931812305838116),(991,34156102399204948412088361),(992,187475256262750),(993,3449173),(994,34155954726159423440871465),(995,130857655943341),(997,191869879681052),(998,544994935116832809),(999,1058466322244468931),(1000,1071983719337238694),(1001,96718677764131257345040425),(1003,93696436785893249061896230),(1004,3449189),(1005,3481957),(1006,623996741687014832859635843196),(1007,8633923006041897058458),(1009,8707723493685574607012),(1010,3481959),(1011,139103053766828),(1012,3416427),(1014,3481963),(1015,14316384837781590286364),(1016,8117526771316173406363),(1017,37480832969676653955743772),(1018,1387144423317872681),(1020,15532721519394854182953),(1022,1711470125062791276),(1023,3481969),(1024,767598994579597709721581092926),(1025,227055728476210),(1026,8781708647608557986005),(1027,11363757331797856657449),(1028,9298240007917838893258),(1029,1080995317913796767),(1030,138553297895597),(1033,207266331328604),(1034,37782916629923850497703956),(1038,4612194957624565211177),(1039,1071986469458288813),(1041,1878059875398467634),(1042,968378385838825619),(1046,38387564223372722646269993),(1047,140204444467393),(1052,869295344739139734),(1073,846779546028302490),(1082,9408713279286224863378),(1086,9372026955617991974970),(1110,1135024768070254716),(1121,1080973869248585797),(1127,1144031967324602494),(1128,41875732781497805944541901599697961063),(1147,1135039063399309484),(1158,15532996278556757254229),(1162,22747295637564727235763479473568527459880215945275),(1172,14362288213),(1173,14363033721),(1174,16644751572),(1176,864791196093849657),(1177,864791195288543289),(1178,9150449851756030926901),(1179,118210789040281),(1180,1071986469458452675),(1181,544989436484976690),(1182,4464553463685533065266),(1183,3121509),(1184,11363739320698083385380),(1185,215509513912350),(1186,2877989338365145890834),(1188,13422469189),(1189,127008492937417),(1190,1711436585125814325),(1191,1711436585461358645),(1192,1720444884026351671),(1193,869299194237984922),(1194,139104127639708),(1195,3383607),(1196,3088695),(1197,4464621033075992297528),(1198,986391685037940893),(1199,1062978719374139562),(1200,1085497268340482223),(1201,216059135492124),(1202,7748766872050261587590893558546460),(1203,16980574422),(1204,38387342839913744695730217),(1207,1058450378587398298),(1208,1764723158218520291320311362822164),(1209,136354341748934),(1210,14228717637),(1211,1080995317913796799),(1212,11274723365),(1213,3984978655114875707442),(1214,77378373754336014912389295),(1215,869298094726176922),(1216,999920078253678739),(1217,1148548761293119647),(1218,98966247743509),(1219,4464382312605236477972),(1220,3088741),(1221,1148557009375576286),(1222,140200551866526),(1223,17114325179),(1224,1062978717293699247),(1225,1067474072664383642),(1226,128658296414319),(1228,1148554810352320734),(1229,16040583326),(1230,3383659),(1231,3121515),(1233,1630371791967707210),(1234,1121523314097201315),(1235,1630365194897940522),(1236,140203773452446),(1237,102266795630643),(1238,195720318345252),(1239,13135135721761327120452),(1240,8781690619464340717714),(1241,4612100382032457539620),(1242,1040449724912836774),(1243,14094177265709348806766),(1244,229259248156740),(1245,127008023060630),(1246,1603343596932210761),(1247,195719982514212),(1248,1035949974515941570),(1249,1148538315932745878),(1250,104466155413658),(1251,24093073464),(1252,3383679),(1253,4686017992406457630776),(1254,4464364296557258113044),(1256,986406529182982294),(1257,1148524020133961878),(1258,1878069771674411068),(1259,1400655222199984169),(1260,3416445),(1261,169881123831858),(1262,4464607518428148195369),(1263,4685981960860928294960),(1264,77380144655278989221634208),(1265,1603350194404778020),(1266,25569468472),(1267,544992184458739750),(1268,25703686200),(1269,572023680512041015),(1270,29621191630519404098658340),(1271,3449209),(1272,14057472925446804701252),(1273,2629943),(1274,3416421),(1275,572023680512278584),(1276,3416373),(1278,210015244394575),(1280,12819161246),(1281,1121527164602867913),(1282,15347983836291233349664),(1283,1148521271623344282),(1284,1071984270166646953),(1285,869297544769233046),(1286,1612358493171146790),(1287,196819494158374),(1288,196819964190790),(1289,1612358493171146822),(1290,1387139475112747028),(1291,37782326334113491792052260),(1292,37782326356631489928790036),(1293,115763945468106458602471492),(1294,1720444883556876367),(1295,986392784549527699),(1296,11363446581224343371796),(1297,208915598811228),(1298,11585118262331840045082),(1299,1711436585461309493),(1300,1711436585461358651),(1301,77380144857966262831407275),(1303,1720444882952658999),(1304,1603340847884443689),(1305,230905831325788),(1306,1148554810352296158),(1307,3137917),(1308,27918278712),(1309,70124486727690471777525896),(1311,130857387474983),(1312,23958855736),(1313,1148550411634417830),(1314,132507192058014),(1315,1153061707239137463),(1316,122610245099694),(1317,1071984270166581411),(1318,1085495069048692899),(1319,70126220762173494508462216),(1320,3984938108422833217577),(1321,999919526551707802),(1322,93090424349585941761245209),(1323,1711436584052072501),(1324,208915598762076),(1325,13134644792563941941321),(1326,11806208973589176557600),(1328,11437260579666835972118),(1329,986394983572717723),(1330,752167665607172152),(1331,38387453335714659312222246),(1332,208915598762044),(1333,195720251088973),(1334,13208332681418425950249),(1335,93694149362605961423241238),(1336,15385584476995955048555),(1337,1751948089373245458),(1338,1603350193397932105),(1339,1612358492768493606),(1340,1720444884227596335),(1341,1035896640953155644),(1342,1612358492768493638),(1343,486442641329111076),(1344,8634076146574323974338),(1345,122608432717980),(1346,140754602934383),(1347,1720444884228071518),(1348,196825936879654),(1349,1697926885688533062),(1350,623979815249787191905165213850),(1352,11363464596172608708628),(1353,11584848046354197815322),(1354,1612349146650828835),(1355,7932924203346387214472),(1356,881506398875245757379910189092),(1357,3449191),(1358,3137895),(1359,4685896365526550503446),(1360,314464276250909056229360156710),(1361,93090424309049696622772249),(1362,114855812059152071080288309),(1363,855787295844196525),(1364,11363487116369903132708),(1365,1612350796187099206),(1366,74962256302719313584382120),(1367,762626076966171254961583095862),(1368,563016480049299512),(1369,563016481123303480),(1370,74962034712087604405026876),(1371,210564866080828),(1372,9372026983113165684938),(1373,4686036006805437120574),(1374,563012083210747952),(1375,3121511),(1376,108208232837426736717086790),(1377,563016481458847800),(1378,206716306726965),(1379,1711436584052023349),(1380,55617081735402543207702664),(1381,93699942342810496584310834),(1382,4612231004564197146677),(1383,563010433741979690),(1384,8634076146023561388179),(1385,1711436585461702748),(1386,1148557008100139191),(1387,1603343596931948585),(1389,1720444884026400827),(1392,14899929159),(1393,58337681405927365620793497),(1395,1657393389933281360),(1397,140754602934423),(1398,196828621234246),(1399,38388006873149807222235158),(1400,631421359313030172756741046430),(1401,1153061708111864030),(1402,13577312604387119996969),(1403,64684320570944889677881480),(1404,11363464597822077575204),(1405,16644735063),(1406,77078319276470424458477755),(1407,15705137349),(1408,32644797429120939409686569),(1409,15705358435),(1410,1153061706769350815),(1411,1153061706769293471),(1412,1153061706769326254),(1413,1153061708514156719),(1414,122060220653727),(1415,6288170956947120013103123057229862),(1416,11437274092115052650534),(1417,11437445232199628939305),(1418,15906513096),(1420,106115154305177),(1421,9371950397727291424942),(1422,9298158932676165722259),(1424,11585127268431583174682),(1425,1040437629546848425),(1426,1040435979876753577),(1427,107606351922296704683540516),(1428,4612194985665668710460),(1429,842273746639413406),(1430,196819964190758),(1431,981901272838471763),(1432,118209782333591),(1433,1153058407294894249),(1434,905332385880088645),(1435,10805797016),(1436,1071985916682657967),(1437,1071985916682657950),(1438,1148548761561784510),(1439,122060220735683),(1440,3431499767861029085228),(1441,1058450378654703779),(1442,1720444883825385566),(1443,855787295844180133),(1444,8191340768108593004690),(1445,7416419872882147139734),(1446,855787295844130979),(1447,12080996517),(1448,116560313409685),(1449,1049456375150223529),(1450,1058450378654703791),(1451,11437233557518980358191),(1452,22971951976621062603735068),(1453,136905372475561),(1454,77379480572492335677833375),(1455,1711436585461702716),(1456,13422764117),(1457,93091900048575593386844185),(1458,11437481256048577101871),(1459,1711436584051974173),(1460,114859316620719919984836637),(1462,132507057873052),(1463,8560329686730864517286),(1464,15532428756830967447588),(1465,6973698017312745242760),(1466,7416419872882147139732),(1467,77378373745326615895974041),(1468,9298082356639026282652),(1469,9298154425228381888692),(1470,11476983966),(1471,1004420376862843026),(1472,9187383865151929393302),(1473,1153058407294771353),(1474,16644751512),(1475,7859249834636969795720),(1476,7859249836836194402440),(1477,1004420374849577106),(1478,990912328102264981),(1479,139652943757487),(1481,1720444882952609847),(1483,1058448727910678691),(1484,1085498367583789254),(1485,122060488286283),(1487,623992510446646178358049579076),(1488,1004404981955256466),(1489,115461271264297046370148446),(1490,5152311464786228842970836133462141),(1491,108208159095515022501929030),(1492,1085498367852232860),(1493,8892402629444485013660),(1494,1071983718196175011),(1495,131403384914083),(1496,8191345281054673428652),(1497,9297996782744386895935),(1498,990912327766794394),(1499,819747501359702073),(1500,109411956125732189210689578),(1501,96718677547955176495046704),(1502,140202699579566),(1503,11437526295343385714710),(1504,11437260581316170539046),(1505,139652608213087),(1506,819754099503210553),(1507,1693453527530406009),(1508,8634116666873188016290),(1509,864790095776915513),(1510,58337459986447837324140680),(1511,210563054059570),(1512,38387010757986372278476850),(1513,2039932),(1514,1085498367583903945),(1515,1878054926186668085),(1516,25389877335262724433813522),(1517,120960977551519),(1518,38386272807148185243189276),(1519,1745020),(1521,11437553315291949621270),(1522,14363033800),(1523,1878063174403317834),(1525,11363487112521276825641),(1526,968384984049549507),(1527,968378385838825625),(1528,968380035508920473),(1530,122060220588185),(1531,9371950412021076779161),(1532,1040449724912951449),(1533,1693459025088544889),(1534,125736217911864370571698226),(1535,213860716535842),(1538,131956831412335),(1539,1085496718383702214),(1540,1085496718316462281),(1541,98966449619093),(1542,1603340845535633449),(1544,1657421977235587152),(1545,10921224623563372568612),(1547,93090424349583742737989661),(1548,11363577187812761837597),(1549,1071986469458256035),(1550,8855491103255029473344),(1552,122060556427291),(1553,136355146301539),(1554,9371810782839703584831),(1555,1144031967324389459),(1557,126458200121541),(1558,968380035106267289),(1559,1121514517668749465),(1560,102266125508775),(1561,9372026982009962094644),(1562,131957099847791),(1564,196271215050812),(1565,208915598368813),(1567,90069069184355891866329122),(1568,544968544220520489),(1569,115158116990236365293019186),(1570,2039892),(1571,572019282264440900),(1572,66498779238544706291056787),(1574,106115154428057),(1579,1040432681274646678),(1582,1071983718196240559),(1583,128106796474565),(1584,6715425557287482589209),(1586,14056842373115293614154),(1587,1720444882952659003),(1588,105563922088085),(1589,12765570287955625025562),(1590,14056689230934203318292),(1591,1720444884026613839),(1593,1085496718383702182),(1594,1720444883556851791),(1595,8560194582591139291289),(1596,11363464596172608577555),(1598,100065961246871),(1601,7084410014100092207259),(1602,209463542431794),(1603,25692219556208013668950034),(1604,1148554809076883643),(1605,9187528014428489965762),(1606,8855482102657811251336),(1607,26106159122),(1608,1062978720179380399),(1609,115463853326510728799469615),(1610,1148547113099509926),(1611,4827691387954879765471482304831651),(1612,1080995314088116392),(1613,1139516821349032106),(1615,12175256455500821782597),(1619,14021128846211247677481),(1620,1720444880804896791),(1621,104576178997238185388007450),(1622,1751970081485447198),(1623,71939609554645283163668642),(1624,71939646596752218285998242),(1625,1121528811856863416),(1626,115457101651563058035015710),(1627,96718677547956825762471984),(1628,314474552268048828302413512757),(1629,1148547110146531482),(1630,9372022455321329320094),(1631,13208364209366475989071),(1633,1058450378587496602),(1634,1148550411634155686),(1635,64986847056656287185141896),(1636,77682892884760977926348992),(1637,792374714829109685930913316909),(1638,1148521271623278762),(1639,1711436583985127484),(1640,1878054926387961875),(1641,72845197051658138817970329),(1642,1148550412104114359),(1644,8486331036854419472534),(1646,968380035307593881),(1648,1080969476504428716),(1649,8191322751511396016295),(1650,1148557009375445182),(1652,1153061708312830135),(1653,7870337522973525783415710835687468),(1654,195717969240100),(1655,1720444883825385534),(1656,628946084214071732558965801123),(1657,77077544364573049471942818),(1658,1720444882751307807),(1659,3984960626420970070057),(1660,10920765256401179451430),(1661,120410952949910),(1662,208915598417965),(1664,1153061708111863998),(1665,1040437629345521833),(1666,119860392140994),(1667,1720444884026613847),(1668,995399983804268701),(1669,5111761500859396944701739247140916),(1670,851279295821291666),(1671,11437274093764252966950),(1672,544997684500004920),(1673,11363685296194319745077),(1674,1040442028197167250),(1675,1080961228892078247),(1677,1153061707843117231),(1678,1148557008704118959),(1679,1153061707239137439),(1680,1071984270166581417),(1681,132506654728361),(1682,15532464787827211018276),(1683,1878060973500547109),(1684,112162871140533),(1685,1062978718233223331),(1686,1630365194897940554),(1688,77380144857966264442167465),(1689,7121289991998452179101),(1690,1071986469458469059),(1691,8560325195777231626376),(1692,107605761446326966176481300),(1693,70126220757666046120501384),(1695,990912328102273171),(1696,968380584794800279),(1697,563012082405703748),(1698,195721459228708),(1700,14020088508102268690485),(1701,11806407135271785529389),(1702,1058467972988494019),(1703,93696436884977388666372121),(1704,1711436585125814331),(1705,1720444883556638767),(1706,93090424327065744601022489),(1707,1720444884227645487),(1709,563009331411722281),(1710,314474552120465857517694918681),(1711,93696215424967663082061846),(1713,1711436583582310429),(1714,1769983379275210796),(1715,11363464596172743024660),(1717,126457461932231),(1718,1747458785142210588),(1719,206716306726953),(1720,120409074024603),(1721,1720444882952658975),(1722,11216124833512066236456),(1723,4686036005154961473596),(1724,207265190436932),(1725,1720571878760570927),(1726,1148524020133863590),(1727,11400367093168751435814),(1728,11437233557519181594646),(1729,70125519893996631152410760),(1730,116561924366499),(1731,9187415407943923081352),(1732,1153061708312879291),(1733,954862087989067925),(1734,1071986469458370723),(1736,11437553318590417379366),(1737,1711436585125765173),(1738,93090424327065194845323289),(1739,37782916625420250870333460),(1740,71939166796761466028769446),(1741,968374537346662553),(1742,1148520721666203814),(1743,11437553315291949621286),(1745,959351393294139539),(1747,98967321829435),(1750,909835989534654610),(1751,122060220588191),(1752,16040386718),(1753,70125113957525223174881433),(1754,70125113957525223174865049),(1756,140200551833758),(1757,17114325175),(1758,1139541563380416668),(1759,128107333427397),(1760,8560244123836442230920),(1761,29621708139352918076047401),(1762,1153061708111528111),(1763,1153061708111470767),(1764,131406606164119),(1765,9298023808193998979221),(1766,60755606814114671471345814),(1767,855785096552505513),(1768,122060220391577),(1769,1135029166586626245),(1770,16107839691),(1771,9298239999120672194769),(1772,1148521271623278755),(1773,71334740848004541286244489),(1774,819747495520706613),(1775,119860995530845),(1776,102265051635863),(1777,195720318345284),(1779,594280738954618922648581677114),(1781,4612172461069388365874),(1782,9408961005855918743767),(1783,128657693171906),(1784,102266796671027),(1786,4058770141606545367113),(1787,8670956120623252308167),(1788,1040427732599865507),(1789,68623971425746554798507030023783464990),(1790,1878069771338522683),(1791,4686035996358868475963),(1792,1071984270166974655),(1793,2039860),(1796,986406526565646483),(1797,70126220762172394527023240),(1798,4686036005156035239995),(1799,460568100962080125731371229236),(1800,623987975572856566946932818075),(1801,9187564047074940674239),(1802,122607896027295),(1804,571994493996662073095202496662),(1805,873787398823288983),(1806,9187383865151929393300),(1807,986392784549527711),(1812,999919528095088794),(1814,114856808354489731648561244),(1815,986391685037899933),(1817,120960977461407),(1818,210564597424183),(1819,1148544913472209071),(1820,968378385771577491),(1821,1121527164602491046),(1822,119860459299015),(1825,114856808336475333139079270),(1826,210563859537958),(1827,9187518994583979081924),(1828,1067454278904684692),(1829,126456051343399),(1830,9372026958920352137279),(1831,9445881488110156759190),(1832,140202699612334),(1833,11363487116369768685587),(1834,1067459227311104173),(1835,103915929772194),(1837,4464553463685533098037),(1838,121510733455532),(1840,8191345281054807646380),(1844,132507192090782),(1845,7896071247043240837177),(1846,869297544769233062),(1847,9150548936995819151526),(1848,139101912670395),(1850,11585118262331840045098),(1851,864791194214801465),(1852,1148548761762881719),(1853,56826302738952798155849876),(1854,77078319276470424458477760),(1855,8781690628810659405990),(1856,14228717689),(1857,855784546662473897),(1858,594281343638898662748470952072),(1859,63144699026110621330755484294800957490),(1861,100063678767157),(1863,77077839584549566758051999),(1864,140203236450487),(1865,16040845503),(1867,9408915964910835785879),(1868,96718677547956825762471968),(1869,1040449724778561682),(1872,140200551833774),(1873,855784546259771542),(1874,100067638714425),(1875,4612172441275964235802),(1876,140754602934455),(1877,1148544913539522743),(1878,1607853793696243765),(1879,70730388551099426396192927),(1880,5030517960476306921193488325591202),(1881,70125519893996081396629640),(1883,6936804533563641110676),(1884,1148547113099706558),(1885,4612231016109069238325),(1886,563016481458626613),(1887,941365035351441603),(1888,8560212598639050645640),(1889,1053963273782206618),(1890,72846303896839356083912840),(1891,4612194984016065642538),(1892,544996034964029478),(1893,117659959255191),(1894,9371810785588482990238),(1895,102815747006615),(1897,8892402629446632571036),(1898,986391134141128853),(1900,1148554810351902895),(1901,873798943896707223),(1902,623994323982949522102007922741),(1903,1711473419906547765),(1905,10201260117),(1906,14363033752),(1908,3137899),(1909,756688308402659385),(1911,139654084739197),(1912,968384434159239314),(1914,93096586134132991183880316),(1915,76170960522688434302558316),(1916,74962256307203669542961260),(1919,9372081025201866506308),(1922,120960574849045),(1923,7121150361716091158664),(1928,1135006073419169829),(1931,616566079247609626062098907298),(1932,140200551866542),(1934,4340960597977777256502593405329458),(1936,126456052383783),(1937,1080981572541087827),(1938,1612349146919657510),(1940,71031550027285117208395922),(1941,15385719596536963022916),(1943,16644751560),(1945,102265185853589),(1952,842264400790577310),(1953,210023767326782),(1954,227066197557310),(1955,1148554259388391624),(1957,1153061707239121071),(1959,129758144225455),(1961,1135024768069632083),(1962,138554573144173),(1963,986394981894955163),(1964,855787295844098206),(1965,589330793994154389098380648603),(1966,139650460450984),(1967,1711499815500619836),(1969,1053964373361123525),(1971,74962256307206961366515768),(1973,9298212981914779746415),(1975,986392784549560490),(1976,5030631863653494694638757029068826),(1978,886441239089080152942978261116),(1979,1616862092395864126),(1981,1148554259388391636),(1982,206716306726967),(1984,995400533492850834),(1985,100616992137367),(1986,71032583252144118314819770),(1987,114857103286218826661691484),(1991,140202431144134),(1992,9445881504055223115934),(1993,105015911309486),(1994,1062978718233223341),(1995,71938096854073946102120617),(1997,12819325111),(1998,9298023806541174374463),(2000,1744948),(2001,120408201453715),(2004,1040435979809579158),(2006,855784546259722390),(2007,7084387462558729584693),(2008,9408902456310238666908),(2011,986400480124199067),(2013,1062978718233108643),(2014,7896062248093545119899),(2015,1071986469458174110),(2016,94905288791508336031121434),(2017,7084387493899240202298),(2023,1040440377319129251),(2024,1148547663123570861),(2025,1144046262788341919),(2026,1058437182904361118),(2027,51082945752491039426510984),(2028,779216205366214819),(2029,115461271246282647860666462),(2031,1720480623255085166),(2032,13577366650333441122352),(2033,999917328065093787),(2035,106663500800151),(2036,864793395117137981),(2037,14020390289414376366172),(2041,8634067138823836876949),(2044,1040435979876753583),(2045,1040434329266970782),(2046,13873068564792917426282),(2047,9408924974858399916207),(2048,15237262836703349227542)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2438909 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x220446282751b85 0x15fc4578f2310ce 0x18dc35888d0925f 0x940da86c90806) (w 0x1dac37b8a848d63 0x1dae2bf88af125e 0x21dc42d86cd1119 0x3c842d048d1914a)) (q (w 0x24be25e87910fc2 0x21e442e86cd111d 0x18042bf85cb125e 0x245637b891490f3) (w 0x2454372862710f1 0x37c43b5860111a2 0x1dae0da85cb1bce 0x20bc46489d7161d))) (q (q (w 0x227444282bd02e2 0x172c3b588b310d6 0x9420181b517ca 0x1dae36486b11be2) (w 0x28c442a8a6f10b1 0xc4c41387d90f0e 0x37c46f389030c02 0x187445948799a16)) (q (w 0x2bac37b8d0b10f2 0x174c2e584fb00e2 0x6d401286b10ed6 0x3e2012c6c90806) (w 0x1a6c01244038296 0x20b2012c8ff036a 0x1f644d6461d8bee 0x23b43df89008d63)))) (q (q (q (w 0x1b2621c886110f6 0x2334281c50311d9 0x2260448cd88ed7 0x960da86990049) (w 0x6d601282f70d65 0x1a3a3dfcee311d9 0x3b41f2468f8926 0x94359482d81e6)) (q (w 0x1a3e24d868e90f3 0x1a3e347882d0ab9 0x218448089691125 0x20b646e890910f6) (w 0x21e20dac7010369 0xe046bf48798e02 0x21844498f21100e 0x241c454890910f6))) (q (q (w 0x21e415c830105d6 0x1e146a741b5836a 0x86a403c27b0f22 0x358c67e86430ada) (w 0x3f7c2b58c671dbe 0x2f5c39e8831104e 0x12f434e887b0872 0x241c45488dd11da)) (q (w 0x24242bf81b5117e 0x1bf40fe421b91fe 0x29ba2b5c2cf00aa 0xaec03881fd0f0e) (w 0x211c5fa889309f6 0x1a7443d84390ad6 0x22fc19883750436 0x241c46e88a91212))))) (q (q (q (q (w 0x1cf40fe41b5836a 0x374c6eb845e8437 0x3b9437ec0170adb 0x2346777890690f3) (w 0x234248ac7070d65 0x268c47041b5836a 0x12f44d188ee925f 0x20a439e87ed125e)) (q (w 0xfe44e184eb104e 0x37c4230848d08ea 0xe7c1d6853b0a6a 0x2f4c01a8113022e) (w 0x2c0c37a86e90d3a 0x266432a8627146a 0x32144a748ef836a 0x23b443d857f097a))) (q (q (w 0x23fc48188bf0872 0x174a497c8ef11ba 0x23bc0da892f086e 0x22ec2838840925f) (w 0x2f4c34e892e928f 0x25ae37b86b2925f 0x25b601281b5125e 0x180443d86cd10c1)) (q (w 0x379c48188ff1126 0x23bc4b682f70602 0x2f4c0da892f0c6e 0xaec15f8840836b) (w 0x9ec162807285ef 0x18de18186b280e7 0x23be17b82c51075 0x25c2497c3050d65)))) (q (q (q (w 0x29ca4b6c055057e 0x20b447f49718992 0x210c039888c905b 0x1e424cbc8d91172) (w 0x1a640da49a19606 0xac432a8f82836b 0x32147f549a38dda 0x275e01c81ce939f)) (q (w 0x5ce31881730b41 0x13324fdc2ff1b69 0xfdc68244cd842e 0x27fe23d8c9e87ef) (w 0x1baa49ac2851269 0xeec47746eb8df2 0xf2e18783ca91df 0x3f02516cf851a99))) (q (q (w 0x162c09d4a3d84ea 0x67e132819e8277 0x15ba1f7c65b07dd 0x9d46cb456f804e) (w 0x29be2708ff294bf 0x3aba0b9c58b02e5 0xcc047458b8066 0x25f61c8897c811f)) (q (w 0x1422539cb4f192d 0x31c30747258e4a 0x1e0636887808c1f 0x17cc7a7848f1c79) (w 0x28042db80350476 0xc2c68086e50aee 0xd5c6994a8f8cae 0x162e08d858a86af)))))) (q (q (q (q (q (w 0x25b2044c0090111 0x29cc0b2496d84e6 0x2b6600b8fd694e7 0x15aa56ec39b1cdd) (w 0x54c4d6456b8682 0x6d449646058c0a 0x2b9625e88ec95bf 0x209c39e8ae991ba)) (q (w 0x1a1a587c27509d6 0x8d42fa88610b8e 0x22fc01a8edf0fea 0x9d440188210ef2) (w 0x1bd432686e715ca 0x2b96587857511ba 0x20cc45f8c671211 0x237447684bd0e7a))) (q (q (w 0x22a42af827515ca 0x2c3e24a84b895cb 0x200c4818821129d 0x134478e4b1784ea) (w 0x22fc58b8f230c02 0x22a457288dd04ea 0x2f62268cadf17a6 0xaec55482910296)) (q (w 0x2c5e269829095cb 0x15f408c810f1701 0xb925b5cbe5163f 0x2e461ce82e58dea) (w 0x2f945cac3031965 0xe746e24b9d9dca 0x196c5af890097af 0xe7440186e71042)))) (q (q (q (w 0x240c4838035066e 0x1a6425e82750dee 0x2e742ba88dd11da 0x2dac1144b5f9152) (w 0x2d7e5af8ee5050a 0x22a243ec87d1165 0x134656f84d116be 0x1a363468b150d0d)) (q (w 0x9ac2be811b16b9 0x23fa56fc7010602 0x13462688b158afe 0x24ba5aec0191a6d) (w 0xc04599492f8b8e 0x380c268892c96bf 0x2dae5ca8ee489a3 0x662268c4d11259))) (q (q (w 0x2f660e481c50466 0x1ba25e8c27b17a1 0x394437a8ed91e32 0x3a5f0c4d11db2) (w 0x7a25f4c47103ca 0x2fa65f48475001a 0x157419480f10c1e 0x14ec2468b7b101a)) (q (w 0x2fce01980c50a6a 0x2e9458085f512c1 0x9cc1a0891310da 0x21b6465889f0576) (w 0x2c0609580eb12b9 0x3b7c5d2c5fb1201 0x300658188031042 0x2db42c48b7b12b9))))) (q (q (q (q (w 0x224a601c9610c2a 0x23b425e8c0104e6 0xd4601890711ba 0x134434c8bf31c06) (w 0x21841a085aa9803 0x3ef448388bf1202 0xd41d08c0314a6 0x380c2688bf31802)) (q (w 0x12c5f445ab8d32 0x14e41b7802901de 0x46c5bd832b138a 0x2e3c3b081150232) (w 0x1a6426885ab0afa 0x9cc6f545ab97c2 0x1dee3bd8ede97c3 0x9cc1bd82bb0435))) (q (q (w 0x2fa63be8ae48437 0x1d844e28dcb0095 0x167c317873a9803 0x131c264841f0e2a) (w 0x1e1c13980770e7a 0x15d45f940779536 0xbbc6ce8183006a 0x52c03b888d181f)) (q (w 0x1f643fc89e310b6 0x15fc124894f104e 0x305630088b90682 0x307e1d3865b1671) (w 0x238a614c80d11ed 0x134446c88df182a 0x9cc6424c158b56 0x240c449894f186f)))) (q (q (q (w 0x218261ec57f097a 0x253c41387f9181e 0x22fc61e89030c02 0x23fc60a85ab09a2) (w 0x307c01a47f991da 0x172c37e490b9216 0x16ac3fc88d08dfb 0x11c42f945ab920e)) (q (w 0xfbe32d81e307de 0x1b3c3fcc47102bd 0x3144b780330aea 0xfbc0638cba8d9f) (w 0x303e1d486ce87df 0x3b922d5c5ab10f5 0x1a642d54c159706 0x15d41d486e88b57))) (q (q (w 0x30f605f832a983f 0x1cac00a814d034d 0x27140f440158e4e 0xb405f87de829b) (w 0x23dc4c947279a52 0x303c01a47df8c4a 0x1c524c9c3ef11ef 0x1a742d54c4b84fe)) (q (w 0x307e60f80348b57 0x2342627c2eb1b39 0xfbc60f4c518d32 0x16ac2688c510dee) (w 0x233460a8860983f 0x241c4498df5071a 0x237447f887b1206 0x36c462786991eaa))))))) (q (q (q (q (q (q (w 0xe540d986e70c4e 0xc3c60f8c510dee 0x6ce34e85ab09a2 0x6ce0d98b9d0b55) (w 0x23b21c6cc6d0d79 0x280415941b38366 0x16ae10b87de89a3 0x71a10bc21706dd)) (q (w 0x2fcc0464b9d846e 0x8540b34c1f89f6 0x314e1098166989f 0x14ea4c8ccf11322) (w 0x13e427d83f918fa 0x298615d8a6098ab 0x373a53ecf7714f9 0xbbc5994c598742))) (q (q (w 0x13ec3d78c1e9667 0x14ec6f78534983f 0x2402631cc7d18b7 0x31b648188cd137a) (w 0x211c43d832f14a9 0x295645488dd117e 0x117422d84910971 0xdec139856a98e3)) (q (w 0x241c449884710f6 0x318a63dc8dd117e 0xd2631c4fb18aa 0x31645244c7f97e6) (w 0x325e27d8c8185de 0x1a6434e8c8118fd 0x32060d982ef18b2 0x27b2601cc0318fd)))) (q (q (q (w 0x7047178145065a 0x9844b08a0116da 0x15fc202814703c6 0x232444e88d5006a) (w 0x1dee2fa877a98ff 0x258601a837b12c2 0x31fe63f88bf1126 0x22e4446896111cd)) (q (w 0x31fc1828c7a92c3 0x157c2b9896111fe 0x1a640d98e031806 0x29ac67549618b8e) (w 0x27d44fc815317fe 0x2ff4179879102ea 0xdec13982bb14ce 0x232444e8f6b1232))) (q (q (w 0x1e4458b86bc94cf 0xaec5fe89d913f2 0x2c5e139834106f6 0x2c0c5338893117e) (w 0x225458b891097fb 0x2ff65818bfd1182 0xdec13982bb1885 0x2234473834114d2)) (q (w 0x380c5fe88b911c2 0x314434c81b312c2 0x2e9435d49619902 0x242434e896097fb) (w 0x325c62c8b3092c3 0x28046694bff85de 0x15cc01a814704c2 0x1a6434e83051806))))) (q (q (q (q (w 0x1a7434c8bff18f6 0x31fe0d98c5112c2 0x334a640c5fb10fd 0xd4007826102fa) (w 0xc145f9842700fe 0x1a7460f84f909f6 0x3b540364c1f8d32 0x2e04056823900fe)) (q (w 0xd41308b0119a6 0x31ec34e8305002e 0x1a645ff8c1f0ae6 0x31444b0869d18fe) (w 0x21ea036c9090366 0x22fc4498861033a 0x23342878846833b 0x29241d0814692c3))) (q (q (w 0x1a7434c81b31806 0x24042fd8a3097ff 0x209c3ec88ff10c2 0x241c701834117fa) (w 0x31445ff88bf0d32 0x21b401a4bff80da 0x305c5f587f290db 0x1e144fa89f91462)) (q (w 0x9cc0b884070fae 0x2324435889d0206 0x40e4738911110a 0x2ff23ebc8630651) (w 0x19e447f4863946e 0x20b233cc8211392 0x1a740368c511806 0x40a5f5cbff0d32)))) (q (q (q (w 0x199c0ce88c91bba 0x249a081c5d7061e 0x157c081419d90da 0x2fac2b9819d105a) (w 0x1a64701869d17fe 0x1b662881b300da 0x22fc4498b1310c1 0x13445f741039152)) (q (w 0x13460c181c6833b 0x1dec7a7486d84c2 0xdc401a8909120e 0x241c33c84ea8ef7) (w 0x60c157877b1212 0x15cc2af82ef006a 0x380c0d9806d036a 0xbc40ce46798d32))) (q (q (w 0x19e47ae419d810a 0xc5233cc69d00da 0x2be46658a930806 0x1df43bb87231832) (w 0x20cc41888370986 0x15fc19782bb17a2 0x22cc464889d0766 0x100e47389271f3a)) (q (w 0x39d40e58e690bd9 0x3b7c2fa88a90796 0x2422261c9d90eee 0x130c41883b38766) (w 0x130c20189108987 0x100e6f885150bae 0xeca261ca67124d 0x239a1d9c8211392)))))) (q (q (q (q (q (w 0xecc27588ff0986 0x15cc62884031606 0x1a7434c86791c06 0x6cc03681b50abe) (w 0xf8c38088d080db 0x8cc11c832b166e 0x22c1578bef006a 0x1a640d982eb1416)) (q (w 0x14ea1d9c06d071e 0x1574201c0bf0376 0x19e626084f48987 0x57c0f4848d081d) (w 0x2a8a3bdc033018a 0x2d6c46842bf857e 0x107241bc06d0d32 0x3a261c1b30986))) (q (q (w 0x130e26186130c12 0x19e4261800d1381 0xf1c27a44c38366 0xe440a343c78ae6) (w 0x130c0a3c573006a 0x1a6403681b318a2 0x13d41c8860e8987 0x2eba304c00f008a)) (q (w 0x2ce472a867982ce 0x1a7401a83911322 0x109c30481e51d9e 0x3a4c8c4f909f6) (w 0x17c47a08499003e 0x36c4015846f02ce 0xe440f18b3909ae 0x15cc1e3869d006a)))) (q (q (q (w 0x1a6441b806d1322 0x2321e3c1b30986 0x182452980090726 0x51c27d8c5518fa) (w 0x6cc26183c7172a 0x51e34c83b300da 0x20dc1d9869d1059 0x218c36a4147828e)) (q (w 0x31445ad8f5c8767 0x1b634e814700da 0x260c1d486cf1015 0xf1e1ca86e8828f) (w 0x1bd4261cf910dd1 0x1a6434e8ded17e6 0x1b42b881b51912 0xcc3fc406d8366))) (q (q (w 0x2c744b7800e8367 0xf020d9c1b3018a 0x9cc6ca41b581f6 0x1b3e3bc8aa88c13) (w 0x3a3fcc87d1155 0x26040ef81d51762 0xbee17d86b2905b 0x59241bcaa70059)) (q (w 0x72c1224863842a 0x264661e87b690fb 0x24624e0c273179d 0x247c464886b0c3a) (w 0x83c7084a67924e 0x2a4e6cc83230656 0x36ca551c2ef18b1 0x3a554c5cb060a))))) (q (q (q (q (w 0x16ba589c42f134a 0x2c9259bc5b31b62 0x251c45c4bcf85de 0x2aa65548ee4928f) (w 0x16dc4d881411c3d 0x62c0a08f6e97a3 0x30d44844beb8b62 0x300e31588e097ff)) (q (w 0xd260bc6631e2d 0x353400786210cb2 0x307e58e806d0366 0x30f62e081850b65) (w 0x16cc2d782410cc5 0x3156648803498a3 0x1edc6fc41b38366 0x20b4214800f0646))) (q (q (w 0x2c7460f803518a2 0x2fc34c869d17e6 0x1b45f285bf14a6 0x31440ef8d14983f) (w 0x2dec0d98323006a 0x2f942df8c1f1852 0x1a6434e8b1d17e6 0x3a6c27c4c1f80da)) (q (w 0xc8c3db8ffb18f7 0x2fc0628035105a 0x260429a869d0d32 0x15745e48d0898fb) (w 0x3c74d83fb091a 0x2dec7ac4bc9901a 0x6cc5e4869d17e6 0x2c746e98c7d1852)))) (q (q (q (w 0x2f260368c1f0d32 0x16241a78b43001d 0x16265e489811a9a 0x20b45d8834f0645) (w 0x170443c8b12983f 0x1a747fd802b02ce 0xd460f800f08ea 0x14cc29a80c50b12)) (q (w 0x2f2434c898100da 0x2ff44ba89f08b13 0x241c7aa832d069a 0x2c4e2df8be490f3) (w 0x1b434c8c290365 0x97c0e04c1f8b12 0x2f920e0c301030a 0x2c4c6288c7d8852))) (q (q (w 0x1b434c8b1d001e 0x2aa40b34c7f983e 0x2ebc11e8323069a 0x10bc2d68663046e) (w 0x1a644068c5117d6 0x198a554c00d00da 0x21e45e88323047a 0x2aa42e085bf085e)) (q (w 0x2c7460f8c7f001a 0x16240368bc90d32 0x35342f283608b13 0x1b40d98c290a66) (w 0x2c7463d4361963a 0x21e603686990b12 0x24042c089490b31 0x241c5fe88270fb2)))))))) (q (q (q (q (q (q (q (w 0xd3c0b388dd136a 0x62c0a28323065a 0x31401a8ffb03be 0xd847aa887914a6) (w 0x2f2434c85890d3a 0x2dec193436180da 0x36c40f480c50d3a 0x16e42d985af0ca6)) (q (w 0x162634c880d00da 0x2c740d9840316d9 0x2cdc1fc800e8367 0x100e2998535018a) (w 0x8cc24d84930d11 0x194c05f85b10aba 0x16241fc815f0a76 0x16e40d9800f0806))) (q (q (w 0x126e34c8b1d00da 0xd42c4c0c514a5 0x16e424d8599949a 0x194c346449b80da) (w 0x2cdc01a842904c6 0x3c201880d0ef6 0x2c7403685b90366 0x126c2cc87010d32)) (q (w 0x6ce1b0806d0b72 0x198a1b0c23f0b6d 0x266c2d842438486 0x1a745f9449b9402) (w 0x6cc036849b0b33 0x183c007477b8d32 0x30a42ae8f4f01e2 0x14ec29a848d08e2)))) (q (q (q (w 0x257a078c6990366 0xc840078d4d1852 0x1a640d980f1018e 0xfe41b08c1681e3) (w 0x20345bd847506f2 0x1a6429d8535091a 0x6cc3bd80f10486 0x2f92190c06d0d3a)) (q (w 0x31c50085b71d36 0x6cc1218321018a 0x1b43bd85bf01e2 0x1662078c1b30982) (w 0x1b4190c49b0726 0x32421bcc1b30d32 0x166401a8ffb189e 0x3c434c806d0d3a))) (q (q (w 0x123603683790b82 0x59c015880d1501 0x1b434e85991ff6 0x1704078848d001a) (w 0x130434c806d06f2 0x151c56840f18366 0x1b42dc832086f3 0x3c607886990366)) (q (w 0x22fc4498d0f10f5 0xc860148b788367 0x20c44ec8bfd120d 0x31c1bc8980891b) (w 0x23241bd8a6686f3 0xc8a2a3c927113a 0x4f409f85b10486 0xe4c3318bd08b33))))) (q (q (q (q (w 0x183e00680090066 0x1dee0ee86150bd9 0x22da43ccc0311c5 0x286c4ec8405129a) (w 0x16c2471cf551062 0x235a4a4c239047a 0x23a4490891b137a 0x20843ec89c90f02)) (q (w 0x8cc2d848d7904e 0x287c0dd4921846e 0x6ee32c81e30be6 0x46c0a6c14d0655) (w 0x3c401a899b818a 0x126c50f8e9a9437 0x286c0198b8f1292 0x286e078806d18a2))) (q (q (w 0x294e08c811b1801 0x11c45ed8b7b0649 0x31408d8a53001e 0x299e50d869d01e2) (w 0x2cdc24d84f51d35 0x1b450d8a670afa 0x3a6c59b44f581e2 0x90c1b04a1b8afa)) (q (w 0x232c47187808487 0x235c7aa894d1172 0xdec30e43618a8e 0x21fc437887310a6) (w 0x151e1b08881110e 0x17cc29885ab0fad 0x16ae648865903c6 0x3c1fd85310655)))) (q (q (q (w 0x3c42ec8243143e 0x2ac037424380da 0x1abc58087d701de 0x3a6c27b80c70096) (w 0x3c42be80350486 0x16fc2e0801d0d3a 0x187c068858b00da 0x1f3a121c4f501e2)) (q (w 0x30a42f580d10b4e 0x294c007847117b6 0x90c2d58035018a 0x1b434e80f109ea) (w 0x16ac4c885988487 0x126c01a8ffb03be 0x25bc3318bea89eb 0x13d401980c50236))) (q (q (w 0xc8c7cd836089eb 0x3fec0ef85ab18a6 0x1704701855f006a 0x1a7412184f50b7e) (w 0x151a1b0c06d01e2 0x31408d8e1512de 0x17042df86af06c2 0x1b434e824309ea)) (q (w 0x90e34c80f10abe 0xd862dc800b1435 0xd427ac949143d 0x16e424d8361001e) (w 0x1b407882430b16 0x126c0dd803486c3 0x23241bd889c8377 0x294c63e800e8a8f)))))) (q (q (q (q (q (w 0x3b4c05f81bb0ae6 0xd843258c070ef6 0x90c2dc86990d3a 0x1b520ddc06d01e2) (w 0x2b3c4934361891a 0x72c31383611236 0xcac4b78beb065a 0xd4062811b0ec2)) (q (w 0x16e434c81bb149a 0x3c42af806d0486 0x252450f8a1a8377 0x90e078849b006a) (w 0x12ec24e436180da 0xc040e38ddb082a 0x14c41a8861f18a6 0x62c19583230a5a))) (q (q (w 0x1a741b0800d1ff6 0x25244908b370376 0x1b4078849b006a 0x14c4235840e86c3) (w 0xe442ec83fb081f 0x105474d857c882b 0x21e220ac00b006a 0x240436a8a871186)) (q (w 0x2ff441089f11392 0x31c01a87d7065a 0x24244838415001e 0x17040dd80f10abe) (w 0x187c0688f550b7e 0x1056036869d06c2 0xd47fd8c5312f9 0x1a7420a86ab0d5e)))) (q (q (q (w 0x1b41b085c10376 0x16ac01a43618d32 0x1b407883610d32 0xd84019899a86c3) (w 0x322c5f5441581e2 0xcc331800d0c1e 0x15cc0dd806d082a 0x105607883610236)) (q (w 0x1b52246c2eb1c29 0x241c48484bb956e 0x2f6c2f5853d0c4e 0x2714196846f0fbe) (w 0x1a642af876109ae 0x6ec08d80c5082a 0x90a1b0c0f106c2 0x90e03683610b72))) (q (q (w 0x90c20aca4d0069 0x90e03683610b72 0x6442d8864b0299 0x53226bc5b9001a) (w 0xecc37d45998066 0x16cc2178b95119e 0xcac313832d0282 0x157c2cc8beb0ec2)) (q (w 0x2b7c24684d70d32 0x15cc062811b0b72 0xd84121803301e2 0x32c21d9c06d0376) (w 0x12341d9864b12de 0x2b7c08d80c50066 0xd842dc81bb0ae6 0x3c6078824300da))))) (q (q (q (q (w 0x12e20ddcee90bc5 0xe9c71b42438926 0x1b41d9c03506c3 0x10a42d7442f81e2) (w 0xd4246c65d001e 0x15c45f280f100da 0x2faa26bc0f1085e 0x16ae01a898f0cba)) (q (w 0x135c01a83a709e9 0x2c4c078806d0b56 0x3c4036842f0ae2 0x15d41d48588885f) (w 0x2d22217c0f1085e 0x357441f44d788e2 0x21c445288a11112 0xbbc5b78b2489eb))) (q (q (w 0x196469042ef830e 0x1bdc2ba8d1e8b13 0xa944f98e988bb3 0x34c5f445e386e6) (w 0x364c40a8483104e 0x2e72307c2bb0662 0x2ca230ec0351b62 0x30ac63846298c52)) (q (w 0x1e0632889988d5f 0x14ec00683f91e2d 0xcc376811318b6 0x14ec1fc85ae8f9f) (w 0x1f7e376811318b6 0x37822dac1850b69 0x185c23a8c5b0052 0x2206214845490a7)))) (q (q (q (w 0x2182461caaf1111 0x233e482887b0f9a 0x261a46bc69b1e5d 0x17ec49148e38682) (w 0x494571491b922e 0x26461d384129243 0x22744428f110ab1 0x21ac56b88849333)) (q (w 0x2074441499b9232 0x248c43488b11136 0x27c632e8d20903b 0x228442b8d5b10e1) (w 0x108406449f38626 0x3bd2210c0d11d86 0xe5e4fc89d9072e 0x1c2a50dc6f91a35))) (q (q (w 0x2936372839d0d3e 0x294e34d865d1c6e 0x299e372839d0e15 0x32ba540c65d1c6e) (w 0x316c29d800d07f2 0x126a554c113075a 0x862557c5350226 0x6ae13283db0356)) (q (w 0xd255bc49b0dd9 0x3ae429a8a530226 0x2b8e165870a95a3 0x3ae434d854f1502) (w 0x2b44580c6570dca 0x14d41b08d7095a3 0x44c3844b138ae2 0x2ca62b88535167a))))))) (q (q (q (q (q (q (w 0x2ca42d38fe30069 0x14d41998b1314a6 0xcce46b85710a66 0xc2a2d3c5a709f1) (w 0x15c45408b3d15c6 0x169c2a7869b11ae 0xc2e46b85710666 0xd84199c9830069)) (q (w 0x3142d545a78ae2 0x31ea201c5350806 0x26a41d480c5037a 0x169c1bc84031cba) (w 0xc2e46b830b0ae2 0xde6216885309f5 0x235c2b8840389f2 0x30c62d430b8616))) (q (q (w 0x22143e6886a8b57 0x235c32885a694a7 0xde42db4ae38616 0x194459e8a010ae2) (w 0xde646b8ae30616 0xcc3ef85bd1551 0xc2c3288b3d06f2 0x169a185c8d70ae2)) (q (w 0x15c456843798cae 0x1e9a2d3c30b11ae 0x2abc23781130cee 0x28b432b85330a6a) (w 0x2c3401a4aa99d72 0x15445b68f4f155f 0x15c475c83791552 0x235c1858a8f0b4e)))) (q (q (q (w 0xde634d8f468617 0x36b22d3cdd90069 0x1f5c06383250a62 0x2a3e2ba85a7074e) (w 0x2aa649882911901 0xc2c1bc841d11ad 0x27cc35b8aa8883b 0x27646f887dd072e)) (q (w 0x1be43744aa993f2 0x271432a8d7095c7 0x5740e44b0d9cf2 0x51c2614b1384ce) (w 0x2c320a3c69b0e16 0x153c48344c3874a 0x279452c4b0d883a 0x2c344988b299202))) (q (q (w 0xde418581470986 0x153c46b8e5d0a7a 0xde418585d3083a 0x1744191414791ae) (w 0xe541a784f91ad6 0x235c72e83790616 0xc2c2e98147083a 0x241435188d706f2)) (q (w 0x202c1e641478d36 0xd41cf8ae2879b 0x22ac2418894883b 0x39f2261c8c11222) (w 0x293459e45d18d3e 0xde40a3865b0d36 0x1a7c47b869b1e5e 0x174c46b4895828e))))) (q (q (q (q (w 0x22561bc830b112a 0xc2e1bc830b0ba5 0x2cf4372839f0e15 0x19343bd80fc8ba7) (w 0x51e0a3837901fb 0x11bc05d8b6d1eb5 0xde66a685330a6a 0x22540a3830b11ad)) (q (w 0xc2e3a385d0828f 0x21d22e8c7f510d1 0x1a7c30f47479a7e 0xfec11c840e90eb) (w 0x103e20684290b6e 0x25242db844d0db5 0xf441ea83c90472 0x31c50f87d70472))) (q (q (w 0xac5398ffb001e 0xd443a343c98e16 0x1c2c20783c908ea 0x15c40a3869b0dce) (w 0xf2634f83a70aea 0xe9c207c70b0dcd 0x2bda36dc69b0d3e 0x21921eac3d107aa)) (q (w 0x70c77c8a531d8e 0x3d540e582390462 0x294c31488648e8f 0xf441ea8c591df2) (w 0x1f343a38323065a 0x139c035887b11fe 0x3d5420d84491bb6 0x127425880291606)))) (q (q (q (w 0x2754408406b8822 0x3be45298bc7156a 0xcb418f8b2b0536 0x1ac1fd8a8f001e) (w 0x15d42b88531018e 0x2c0c34f8f5510ea 0x1044373869b0792 0x1b6c0158a73028e)) (q (w 0x17c273406b874e 0x3c1e4cb85063f 0x14e4235832b03be 0x15c40a3841100d6) (w 0x20da035c3a70d36 0x1ac1a883d592ba 0xd435186db074e 0x27644f9406b8aea))) (q (q (w 0x115c00b85ce8893 0x1b6e219849d88aa 0x27d44ec87fd1335 0x170c77c8bc71022) (w 0x3c36d818b0b62 0x375434f8f5508d6 0x86419c899a8e8f 0x8cc11c89f513b2)) (q (w 0x2f1c77c85b71022 0x115c00b81630b9e 0xb400683f908aa 0x3d5430f874708ea) (w 0x115219ccdd50d3e 0x62400785cf07f2 0xeac04e818f0306 0x2e340338dd50672)))))) (q (q (q (q (q (w 0x15c40a3869b09ce 0x10a41fd433980d6 0x20de5c684e68e8f 0x2e1243ace431221) (w 0xce62b8869b0672 0x1abc5c28017119d 0x10840078a4b1606 0x51c34d8339081a)) (q (w 0x3d5403585750ae2 0x1a6c1e443398d3e 0xac244ac3390ae2 0xae45e58bc5073a) (w 0x1aa44c489ae91af 0x2e1246bcf5511ae 0x2f402488d715b2 0x22541fe8a6f1d86))) (q (q (w 0x51c34d869f0672 0x1a8c03585750ae2 0x3bda035c575006a 0x3d545e28ef91586) (w 0x1f9435c8ba68673 0x2256408881713b2 0x23fc44a8e8b0d51 0x115c22f841b0b86)) (q (w 0x3d5443d8339002e 0x2e2a4c4cb8512bb 0x266e7d48ff905d2 0x2b743e6818310c1) (w 0x1c2c4cd8b0310f6 0x14f44c483ab0dce 0x350c52949899eaa 0x266e5c280171df2)))) (q (q (q (w 0x292c4d7cb031a6e 0xff420680d1001e 0x15c40a3869b1312 0x187c2a684b90a7a) (w 0xd4035854f1eaa 0x1f402549898aea 0x2e1402f895d13ab 0x3d9c4d98edc93e7)) (q (w 0x70c15c82ff028a 0x9640c28017038e 0x9644ea833884b3 0x26bc1fe8b8510f6) (w 0x27cc1fe8a6f01a2 0x1a6c4c480351322 0x14f42ba8571028e 0x153425c852d1cba))) (q (q (w 0x1ac2a78f550c3e 0xd54488406b8d46 0x18a444c42599216 0x12c42ac889d112e) (w 0x345d786db028a 0xae429046299eaa 0x1f9440b86a9178e 0x395c1fd841b0b3e)) (q (w 0x139c04e8629001e 0xcb45c2887b11fe 0x15c419583230a62 0x15d46d886e30c4e) (w 0x8dc11e81470d3e 0x1a6c035865d1606 0x375423c849c8a43 0x14845c284e7171a))))) (q (q (q (q (w 0x19740a385710d36 0x3ef4498449d80d6 0x3cac40886a917f6 0x19e2290c5a706a2) (w 0x2e1401386af002e 0x34400785211742 0xff420684111d86 0x1b8c2ba8571093a)) (q (w 0x2c0c0a3869f0c3e 0x127634d806b0cba 0x2f40248ad911ad 0x17c18f83fd1d86) (w 0x15c434d849d170a 0x12760a3869f0aea 0x38b422b80171e21 0x27d44ec841b0b2a))) (q (q (w 0xaba290c811112a 0x257429086a90572 0x3d542098b8511fe 0x148629e8b030d3e) (w 0xff4068899b0d5d 0x14f42a684b90a42 0x36c43718571093a 0x1a7c7aa861f0aea)) (q (w 0x1ac32e8b03028e 0x15d401a86a30d36 0x2272035c69b120a 0x3d7a24ec8850ab2) (w 0x225a290c5dd133e 0x1274290887f0ab2 0x2ec40078baf028a 0x274196870b069e)))) (q (q (q (w 0x19844bb87650dd2 0x260427383b31606 0x2bfc3138f5508c2 0x1a7c57e85331b62) (w 0x1ac29a80c50d36 0x127660584e6869f 0x14cc29a8aff069e 0x1ce45d3434f80d6)) (q (w 0x2c0c7aa8a531222 0x19e60a2865e8c53 0x227431482c1138d 0x19e42ca4629910a) (w 0x1f644f786a91262 0x3d5430f86291466 0x15342a784b91606 0x51c1a7853d0aa2))) (q (q (w 0xea406289c48c53 0xecc31486608cf3 0x153c57e8e5d0cf2 0x1ac1a784df0d36) (w 0x1b8e6318b848c53 0x18a634d806b0c52 0x1c2c1a883d50cc1 0xecc31483a50dd2)) (q (w 0x15342a78afd0cf2 0x1ac34d834f1cba 0x33321a7c69b120a 0xe9c55343b3905a) (w 0xd3e351834e8c53 0xd233cc46b001d 0x19e633c802d0176 0x115239cc2ff1695))))))))) (q (q (q (q (q (q (q (q (w 0x59c0a185a90b5a 0x1c2c2738c0b0e72 0x18ec08986e90dda 0x375401480c91bc2) (w 0x1a7c540867903d6 0x1ac29985350d36 0x14d43f88147069e 0x1a7c5408fa300d6)) (q (w 0x7ae34d806b0a6a 0x19ac19682470431 0x205c4ec87ff1ebe 0x3be40b18bc71022) (w 0x241c2738c0b0e72 0x378434f8f550c3e 0x116233cc535004e 0xadc58c80190b52))) (q (q (w 0x189c0f786791646 0x1bb400684290e16 0x44c08484750dd2 0x1a7c54085331baa) (w 0x378401581470d36 0x14d41a781eb004e 0x1a6c540803500d6 0x1c220f5c06b0d3e)) (q (w 0x14d41a781eb079a 0x1e5c29041eb80d6 0x3dc42c0833706e2 0x245c44189231162) (w 0x2bc34f8f5503d6 0x1a6c299853508c2 0x2e120f5c34f00d6 0x63438583390e72)))) (q (q (q (w 0x3e0400781090dd2 0x153c34d853d1692 0xd3c6f0806b1296 0x7ac29787470aa2) (w 0x153c5408fa3028e 0x7be035869b03d6 0x170c19c87a90031 0xd42148b8708aa)) (q (w 0x153c540853d001e 0x14ec6ea81470d36 0xce60f5806b03de 0x153419c800d08e9) (w 0x7ac03581ef0a76 0xce400584748673 0x153403581ef0a76 0xf345a441ef83d6))) (q (q (w 0xd3c035853b03de 0x2e1456c88ce8673 0xce4061804709f6 0x51c34d853b0c2e) (w 0x3d542a8834f00d6 0x7bc58181eb0a9e 0x30e1fc8c5a808f 0x11c6ea852f08aa)) (q (w 0x1ac0a381ef004a 0x1a6c48281eb069e 0x1ac2998aff008f 0x11e351804709be) (w 0x11c035c3ef1ca1 0x3efc10a8df883d7 0x11bc007802d03c2 0x139c41b806708e2))))) (q (q (q (q (w 0x15c434d8b85063e 0x195c72881eb0aea 0x318441d41ef808e 0xeac75141e783ce) (w 0x11c46ea86da863f 0x1c2a19cc4e7171a 0xd3e0c18dc71afa 0x51c34d83391709)) (q (w 0x7bc0f58571008e 0x24d4498888283d7 0x1a6c2b88b8483df 0x201432d8e508673) (w 0xc2a0f5c1eb008e 0x10cc22a430b8cb6 0x378456884fb004a 0x353427380671326))) (q (q (w 0x1a7c2998dd5008e 0x14d424e81470a6a 0x1bb21e6c6a303d6 0x1a6c32d845994ce) (w 0x11a297c0470a9e 0x284443a45a991ee 0x204440b89d90fca 0x1b6e40e891c8cf3)) (q (w 0x2e1400b8b19178e 0x1ba4313870b0cf2 0x10cc51684d70bfa 0x106c22f869b1cba) (w 0x940a384b908aa 0x15342a7852f0b52 0xf3402381eb1602 0x79e0f386a88ecb)))) (q (q (q (w 0x243c7c38abf141d 0x19e40b481e71246 0x174c00c86271fb2 0xd40ed808b0106) (w 0x1d9400f800f09f6 0x12e422a845f0836 0x14f40a385a9004a 0x14bc2a7854d1cba)) (q (w 0x11c0f583cd1602 0x3824219401f8d36 0x9425c803508aa 0x138c00f800b11ee) (w 0x153c2a681470a5e 0x11c0f583cd1602 0x1114525401f8d46 0x195c4d88e51001e))) (q (q (w 0x3ab46f141e78aea 0x220c4588923121e 0x27646f1887483d7 0xd21e6c81113ea) (w 0x173c31282151e52 0x1116208840d01a2 0x3f540c483cd178d 0x17d4312821503d6)) (q (w 0xd40f0865b0bda 0x1114357800f002e 0x1ac2ba85710822 0x51c20681e70d3e) (w 0x1a6c023801f07fa 0x1ae34d8571170a 0x38cc24d8c5f1361 0x11c5808eb90cae)))))) (q (q (q (q (q (w 0xf360a38411081a 0x7aa222cfb71c51 0x7ae48e89230c02 0x27d44ec89bf10e9) (w 0x2f1c10c8811028a 0x2c6439c83d107ae 0x17943858b85014e 0x76c37686e909f6)) (q (w 0x38cc084811103d6 0xd4607800f088a 0x139418585330a6a 0x1ac1e6869f09be) (w 0x10341fe80470d36 0x1ae0a3801f0822 0x280424d8c5f0b6d 0x3444a485ec879b))) (q (q (w 0xa9c461889c87af 0x204440789f912ae 0x14be35484459be2 0x63c2a6c6db178a) (w 0x82c1228169030a 0xf341eb86250422 0xf3600b8d368417 0xb0444e8d931111)) (q (w 0x1f6c40b88290d52 0xaa606882a90bea 0x34dc00b8f210a99 0x21ec47f857f0552) (w 0x12e404883fd03d6 0x24634f80710822 0x1f41a785cf16b9 0x12c038820b0122)))) (q (q (q (w 0x1a7c27288090a62 0x12e401a83ef0cb6 0x11c34d85710aea 0x1ac0a3801f0822) (w 0xc2c7d185348123 0x1a6c035809109be 0x7e351801f008e 0x3e5a023cd790d51)) (q (w 0x62c007406b84c2 0x962048c7471486 0x204440b87e50b46 0x82e0b481eb8d52) (w 0x12d41ea87b70386 0x145413080171a6e 0xe9c34f8575028e 0x1a6c030857100ce))) (q (q (w 0x9664988b03003e 0x24c412c8f2103d5 0x15d41d3869f0a2a 0x82a0f5c41b1606) (w 0x7ac7de809d1796 0xe9c34f85750a2a 0x7ae20d8b030ae2 0x226c49a82731029)) (q (w 0x1f645188869011e 0xfd44878a69104e 0x245c44189231236 0x14c40f583fa811f) (w 0x15c41d3804d011e 0x26620f5c69b0d3e 0x20445818ab506aa 0x1edc00b8b2b17f6))))) (q (q (q (q (w 0x10cc2d3845b065a 0x18404781eb001e 0x1a6c28a85310122 0x15c400f869f028e) (w 0x19c02683a70aea 0x23c54687d6811f 0x23e1d3869f00ce 0x23c6058d0d0fad)) (q (w 0x62c246408f89ce 0x2fea0c5ca430b76 0x116c00b8aa91022 0x139c0268b8d08f2) (w 0x15c434f8147170a 0x7ae00f869b00c2 0x11ac33d83e10059 0x3c0c1845502c6))) (q (q (w 0x19c04e84790312 0x7b204ec4e7171a 0x1b9c04e8b8b063e 0x15c40a3869b0756) (w 0x7c34f83690caa 0x24d47828a5e813b 0x220c45889231236 0x1a7c047809d03d6)) (q (w 0x1a6c0a3818b00c2 0x7c32a822d003e 0x29a04ec991011f 0x138c0c5cad9060e) (w 0x21b20f5ca8316fe 0x20420f6c2ed002e 0x2e12105cbfb072e 0x2e2c18f41eb83d6)))) (q (q (q (w 0x14f410581eb03da 0x9d4039860e83d7 0x226c0f68b8480e7 0x209c434878700e6) (w 0x273c26384c919ee 0x231c4878a5904ea 0x22c449188f31236 0x2740f589171106)) (q (w 0x14f434f8575099e 0x1a6c03085710aa2 0x23c29580911606 0x19541168147003e) (w 0x2bda039ce51003e 0x5f4344830708a2 0x2a4c068825d0312 0x77c10b836f1506))) (q (q (w 0x1a6c1d385a7017e 0x19542ba85710d3e 0xc1a047c147003e 0x24605380a5002e) (w 0x1e74491409d96fe 0x38404e81ed173e 0x29bc2108ba11496 0x1a7c2ba8571011e)) (q (w 0x7c32a83fd0d36 0x3b0c0a3840d001e 0xeac7d6408f80e6 0x15c40478b8481a3) (w 0x7c32a822d0d36 0xeac0c48244811f 0x6f61d381bc8313 0x276541809d1709))))))) (q (q (q (q (q (q (w 0x7ae5e3881314a5 0x226c43486cd121d 0x7ac44188b11246 0x18458186870bea) (w 0x286c37c839d0536 0x74c0c481bd013a 0x397429684e104ba 0x3c047853d0aa2)) (q (w 0x7c34f85710caa 0x51c039840d0d36 0xc82039c6a31ca2 0x11d425a848f1ffe) (w 0x31c69f83a7064a 0x2c00f869f028e 0x15c41e48072811f 0x5b4434409d8d36))) (q (q (w 0x82c3c288b1118e 0x10cc22d8017072e 0x1f3442a40c780c2 0x17d46c085811136) (w 0x1e1440889351ffa 0x58c1cb887b0432 0x16ec4a48d2302d2 0x51c03e80c71486)) (q (w 0x97429e869b0ae2 0x7c34f83691cba 0x15d401a800b1322 0x138c02580710012) (w 0x2e14039809d0a5a 0x1954116869b0ae2 0x1a8c00f8575006a 0x31e2248810813b)))) (q (q (q (w 0x231c4878cf710d1 0x1aa20b1c8831162 0x17d40b18a53018e 0xc1c62e86891606) (w 0x114c22384510572 0x97405280a715b2 0x1820b6c411005a 0x5b45c240618b76)) (q (w 0x1a6c32a85711506 0x23c0248aff171a 0x27476180bd0d3e 0x15d40398035028e) (w 0xd432a822d003e 0x272039c01f0aea 0x1ce351807309be 0x1c22047c91b02c5))) (q (q (w 0xcc29a86ed074e 0x276039801f0caa 0x1cc32a83a70dd9 0x82c0474163803e) (w 0x2344e18b84811f 0x1bac34f808f18ee 0x30c2d785a50a7a 0x58c5a485510192)) (q (w 0x195404e803300e6 0x1a6c0a3801f00c2 0x326095818a811b 0x316c799816d8dc6) (w 0x1694046800b0f5e 0x1bac04e855102c6 0x1cc0a380330caa 0x1bb2046c69b003e))))) (q (q (q (q (w 0x23401a409d8752 0x30c339845482c7 0xea404e853b0dd2 0x7c0308163018a) (w 0x58e039869b028e 0x1bb433986510d59 0x378408984fb0dd2 0x127427380671e66)) (q (w 0x51c03085330a6a 0x58c00f80730d36 0x6f603986ec8317 0x44c0e9c0c30a75) (w 0x1f7c0478c77037a 0x7c030869f15e2 0x58c04680730d36 0x6f60a3818b0a7a))) (q (q (w 0x2bac08684e30149 0x5c22f86730dd2 0x6f4328808f006a 0x1a6c00f80610d3e) (w 0x14f40b1808d00e6 0x23a0dec1470316 0x1ba43288673079a 0x2fd401a83ad0dda)) (q (w 0x7c030869f037a 0x58c04680730d36 0x58e0a3818b0a7a 0x62e34d80730dc5) (w 0x62c01a8daf1709 0x58c04680730d36 0x6f62d5803482c7 0x2340b1841d003d)))) (q (q (q (w 0x1cc7b1808d80e6 0x2c7459e809282c7 0x5b434f898d1cf2 0x58c2a884e1013a) (w 0x23434d80731cf2 0x19540af409d828e 0x1cc00f809d15fe 0x214c064409d811a)) (q (w 0x1a6c37683b11b72 0x29bc0a3840d00e6 0x2340b18551013a 0x1bb41d880348193) (w 0x1cc064818b0b4a 0x5c05240c9811a 0x62c0bf82b682bf 0x6f41d8800f02be))) (q (q (w 0x18ec29e8035011e 0x1954299853b0c2e 0x29bc064865115fe 0x7c34f869b013a) (w 0x51c046840d00e6 0xd41d886e8811f 0x23404786eb0df2 0x1ce3518073003e)) (q (w 0x23623f84f30fa9 0x23e00f844f00e5 0x19c5b68fd106d9 0x312204ec01f09ce) (w 0x27419c40c9817a 0x394204ece5100e6 0x27472e852b0ade 0x17b204ec01f00e6)))))) (q (q (q (q (q (w 0x3ec20b1c67d0462 0x31c5e3416d96da 0x7840db81890fba 0x15d432681e7001e) (w 0x103434d801f0d3e 0x5a429740c7828e 0x179c0e48931048a 0x1c404f80a100fa)) (q (w 0x32402581650a72 0x17d40638009017a 0x23c1b4869b00c2 0x27427286e10d3e) (w 0x5b4013864d02c6 0x7c039814702de 0x2f1c7908444818f 0x1c403e81c31262))) (q (q (w 0x5942288da316fa 0x1e9c2f683d7001e 0x18406387990d12 0x23c206869b0aea) (w 0x19340b1809d0d3e 0x51c0b7816d004e 0xf32063c01f00e6 0x1df43fa88690b12)) (q (w 0x17d433d8d51104e 0x24d42f1889a82c7 0x368c08e807100fa 0x1e643d3800f01ea) (w 0x248c463827502c6 0x193406388831162 0x1a6c2ba857100c2 0x1a7c0478369081a)))) (q (q (q (w 0x5bc0b6809d09ca 0x1f600f8073028e 0x3c29881e10be5 0x1f409680c901ea) (w 0x5bc32684e502da 0x274206857500e6 0x1a7c0478369028e 0x974343407d803e)) (q (w 0x23fa063cb6d005a 0x1e7c74c4047808e 0x22c449188c701ce 0x14c407a811d008e) (w 0x38042f985f5126a 0xdc411d8f4f10f6 0x31c19c80670dce 0x193403e8dc71be2))) (q (q (w 0x1a6c030807302de 0xda40a3809d07fa 0x11e00f869f011e 0x11c72e852b0add) (w 0x1a8c039801f1ca2 0x7c37c8bd6808f 0x23e134868680fb 0x1cc023807d1ca1)) (q (w 0xfbc0198763008f 0x126c75c407d80e6 0x6e4392409d8066 0x3c69b8fd502ce) (w 0x2f4070867b047e 0x1e9c37286ed004e 0x274019816f02da 0x353432685a500c2))))) (q (q (q (q (w 0x7c023853500e6 0x1e9a05ec1470d36 0x226c1b98ea70bea 0x220c4588923118e) (w 0x51c0b7869f0d36 0x169437583ef0066 0x1cc6a6801f0c9a 0x31e0238535015e)) (q (w 0x22742bf832f13d9 0x378a064c8b31192 0x3a9c44482a50f06 0x3f5426181450192) (w 0x124344800f0bea 0x8fc11a887b00e2 0x2cf427d844306e2 0x31c49880bd09f2))) (q (q (w 0x1a7c6f8807d07fa 0x51c030809d0dd6 0x7c32685a50d36 0x11c29a80af1a9a) (w 0x1a8c03983ef0066 0x1242a8816c8093 0x51c00f807302de 0x19341bc80348093)) (q (w 0x1cc0248047003e 0x27607e801e80fb 0x24205ec0490069 0xeb41d78b8500be) (w 0x13ea048c6ed021a 0x2f40078091010e 0x11c34d8147013a 0x2db460d85fd0092)))) (q (q (q (w 0x7c039864d0aa2 0x1bb2024c07d1cba 0x3d6c031804b022e 0x5bc02480bd001e) (w 0x306c2fe8047028e 0x1cc326855116da 0x11e03e8e5d003e 0x2db402386f9011d)) (q (w 0x18403e85511cba 0x1cc32681470d36 0x31b446e401f803e 0x21ec56b8860808f) (w 0x170c2da40499202 0x1ce123887c80c7 0x24b203ec01f1ef5 0x17044f84087803e))) (q (q (w 0x38ea047ca5110b6 0x17dc0474091830a 0x1a7443b88b90b02 0x10bc03688e1114a) (w 0x1b22047c01f00fa 0x15c434e865d0122 0x7c03e842f00da 0x3102047c903011e)) (q (w 0x1434451409d865e 0x1b470982e4817b 0x7c047865500fa 0x1b437b8d1a811f) (w 0x23e00f808f00fa 0x37da063c6f317ad 0x126c64a85f30b7e 0x15d42b8823f0476)))))))) (q (q (q (q (q (q (w 0x32600f806d0cb6 0x1e7a07ec5c10b11 0x9ec1b987d301ce 0x16c2073c89310c2) (w 0x340432d818f0d56 0x4b600f806d0192 0x241c45f80e71205 0x1bbc07e812d1152)) (q (w 0x3241728d010dee 0xfbc32d807d00da 0x15d401a801f011e 0xecc31487e680fb) (w 0x3266ea8eb2811f 0x262a073c359011d 0xe9c2e6412d8caa 0x58e13d89a0828f))) (q (q (w 0x167a0b6c01f15f5 0x5be40b87e515c2 0x62603e836111fd 0x2654354858702dd) (w 0xfbc47689031202 0x5b4498807d06c2 0x1f4073812d028e 0x11845f340e78312)) (q (w 0x240435485331022 0x367436582b91206 0x1ba43138db1011e 0xcc09680e71cf2) (w 0x23e1d3807d07de 0x29c43f08ae11555 0x240c4808995120e 0xd841f7816d11da)))) (q (q (q (w 0x23e0c4807d011e 0xe9c04786550cfd 0x109c429408f803e 0x7c7408f8f09f6) (w 0x224c1b988be81cf 0x39c043412d9152 0x3a073c08f00fa 0x2b2a0a3c03309ae)) (q (w 0xb1c7be880f12ae 0x229445c888d04f6 0x1b0c7df416d803e 0x1f432d86e50066) (w 0x13ec03f884682df 0x5b40b781470a22 0x16940438b3d06e2 0x23c07380c70cb6))) (q (q (w 0x17ec24140c780fa 0x241c4498901117e 0x5b61988e86828f 0x39c32d80c708b1) (w 0x1ddc0b6416f80fa 0xb1c565418993b2 0x169444e88c904f6 0x196c59e83710dd6)) (q (w 0x5b20c5c80f12ae 0x62c44988bf04f6 0xdc440889d90eee 0x1694375892d167a) (w 0x5bc32d80c700fa 0x7c04788a901ce 0x224c7be88be811f 0x5bc375808f018f))))) (q (q (q (q (w 0x1f4073865b0b4a 0x14ec06184f8811f 0x23e04789048187 0x197437286ab156d) (w 0x51c45440e78066 0x1b403e80e6828f 0x2cb2047c01f011e 0x246c35c40e782ee)) (q (w 0x27ec09e819882db 0x62e7508eb882df 0x39a0dbc1410321 0x332437440e78c62) (w 0x38e474d41b98dda 0x3a5c74789c3031a 0x44c0e989c2837b 0x40c47f41e7822e))) (q (q (w 0x7c6e882828207 0x1f40478087006a 0x7ae0628c5a810f 0x1a64043c0871209) (w 0x82e00f8be483db 0x1f7a10bc08f0069 0xeb400f806d0f9e 0x2bc0a342198dda)) (q (w 0x85c03e8218845b 0x16fc4404259810e 0x9741168c5a84bb 0x85c2ec842f00da) (w 0x7b46eb8dd30416 0x21c37a807d003e 0x214c70c8c5a845b 0x374c6eb822d04ba)))) (q (q (q (w 0x7c217806d00fa 0x7b404386f5042e 0x8b612c86df0416 0xec46eb81d31c8d) (w 0x1ba437286510226 0x7b410b807d045a 0x21c00f806d0416 0x51c05780c283a7)) (q (w 0x74c0f685d9085e 0x7c043807d042e 0x74c0f38219037a 0x21c036807d042e) (w 0x30c42f640c3803e 0x16c429a880d1852 0x62c641820b0b7e 0x1b9437b81ed0f02))) (q (q (w 0x1b40618eb90cae 0x21c217808f00fa 0x62c1d784fb003e 0x1bdc75c842f011e) (w 0x1b406186570dca 0x7e043807d003e 0x261a03ec6550c31 0x27bc7be408786b6)) (q (w 0x216416e8840811f 0x51e1d286e88187 0x1a1a0c5c65b0b49 0x21320dec615103e) (w 0xbdc15141d3858a 0x232471a8a8683cf 0x249c4918919113a 0x157c00f869f03db)))))) (q (q (q (w 0x82c34f891e8417 0x221c1ad8d668417 0x272454388e9113e 0x1cc4408880f13f2) (w 0x85e2c089310d52 0x1e443be84d50521 0x9cc49a88331062 0x249444d8883150e)) (q (w 0x85e2c0821711ca 0x21fc2ac8273010d 0x238448b88970bd2 0x2a1c4844087842e) (w 0x24c4354880f1392 0x53a10bc55f003e 0x334404382f3067e 0x311c13989351062))) (q (q (w 0x226c4638883150e 0x17dc10b88e5124a 0x24042af801f0b02 0x7c48440878d42) (w 0x7b41058086842f 0x21e481855f003e 0x127c4ff821d0611 0x269c33481a103f2)) (q (w 0x1fa43ff85951a5a 0x20c441a89df0fb2 0x16042fb89f71066 0x24043158a87188e) (w 0x85c1dd855f0a2a 0x21e48280871206 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1144050660432199899),(3,222655534088210),(9,89464975092337560468619289),(10,64473561576999749432685049346540142616),(15,2089179),(18,1049465171914481850),(24,222656339492894),(34,106663500767381),(35,1603413424444440776),(36,1603410122285318257),(41,127244054529256658508742681),(48,1117025214377189577),(49,8781690621113876734121),(53,72846562137745039782396073),(54,136904634491092),(57,8781505959233354866731),(58,8539149485082608230779554481233970),(59,69952915445511680435715880672016318498),(60,421968579764885573702909716409178833223698),(62,1153061708514123951),(67,74962256307227312466083964),(68,8486470648993630453907),(70,59318990067184335194146815802289307686),(71,231455318351927),(72,1121527164602540201),(78,544971292999589929),(89,92367500042293),(94,900822188176351290),(97,7084306412612870471737),(99,206721072414841),(100,72544109421002686637588616),(104,1148518522038804630),(108,53175285961242823747539360430483111965),(113,38387453497865138430500917),(115,1612350795918270511),(116,64079857652126527008161928),(120,1144051209248342203),(124,29231214808626033813761762493379106538569716686866),(125,210015244001311),(126,1121525515335098537),(128,7018411948854286449054533474811925),(129,11438017259179817222312),(131,122060220588056),(133,7084378472408079827080),(150,105565600006207),(152,229253677752355),(156,1342132618984276011),(157,15237474504785585840163),(163,1153061707239088311),(164,11363757365882918445097),(166,8633932013241286017178),(167,3136257270044453732370),(170,208915598319661),(175,7416352313939464470676),(177,15385638526235911348279),(182,114857251139424280049025116),(183,38552277329681633377334761016601665689),(185,1612350795918204963),(196,1032509096227232651161559851058),(197,1148547112495407279),(198,1040435979809480854),(206,1121514516997456025),(207,7121258459103539544200),(210,413832544966538669154628069132443368849432),(213,4787126568747871563520468321624224),(214,126456052408487),(217,11437846116896015368230),(218,945882908765365463143800045599),(219,819750801170038951),(220,77078319276467674605420734),(221,14130701415250976653354),(222,9445818464107142906029),(224,75264192600698495897510052),(231,6369414459848786694579663816376346),(233,9150269673678358126647),(236,77682376290324982141395107),(240,129204093214878),(243,767580858404366724462570520614),(245,8634076146022890299551),(247,1116998272919437369),(249,1342130966160039973),(251,229256563843149),(254,126941897095516477280682037),(258,864788446912536744),(267,1794174),(269,38388006900180751506399285),(272,115463336817676664395079716),(274,1711473419906547771),(275,10201538645),(276,139650057699387),(277,2072628),(289,16107938001),(292,4612194981814492168239),(293,96718677547956825762406441),(320,16980181113),(321,14228324473),(326,68726657818669),(341,107598382906339412232339474),(346,7932969250889076621465),(351,93090424304546096995401753),(353,138554169589859),(357,140200686117038),(361,563016477834649641),(375,1121523866067722409),(377,126034132639500296744484900),(379,864774695164502069),(380,7859218298442515480729),(381,1153058409375244457),(392,1711436583582212125),(393,14020390286112150356027),(398,13208364209366475874383),(399,1148518522038853782),(400,1135019818925662388),(409,1148548761293119662),(410,11363613216609780801565),(414,11363487114170745593876),(417,9408924951216685138086),(419,1711436585461260333),(424,112163139592379),(427,869297544702107805),(431,112163139592373),(432,1148544913472184495),(435,968380583385440407),(436,1135012671898730676),(437,14228742341),(449,9445872506202152771771),(452,115463853326510728799469599),(453,13909408017268712341533),(454,37782326334113491792052244),(460,12953575607),(476,195719647174733),(478,31132348864494847419252744),(482,6491123774564741343056225133461536),(483,1153061707239137467),(485,1144019870682701883),(505,129660910084843282132140099),(507,14631395525),(513,8634116680070482026682),(519,77078319276470424458231998),(521,8228243272802927886523),(522,1085495069048594590),(524,121510263587013),(527,31133049908326391303356434),(535,136903896236219),(539,9408961005855381840073),(540,12483723315),(541,231452701007907),(543,136354341748886),(563,1153061708514205871),(575,486442641329258546),(576,3431499767861364490268),(577,4612172442925231693850),(589,127558852534430),(592,563006582632587305),(593,1657386792527847503),(594,13577312606038266601520),(595,64987179291726390381420702),(605,4686036005155095937084),(608,12953575611),(613,218259165700130),(614,15906611389),(616,70124486763723117825433736),(621,104465954168871),(629,1711496514147663997),(632,1878139598783643834),(634,35228436571512879133138696365775970362),(641,14361993289),(644,14362935417),(649,16644636824),(654,20771418766623103065175181218470658098),(656,4868357698597777092816961115078716),(667,67103500542410880850542748),(675,9298023804342151118911),(676,3431499767861028945948),(683,139103053717676),(684,544968543952085028),(693,314474552046588807580907618329),(694,623994323909297706028901146760),(695,1085496716369977517),(708,1058473471284469929),(709,1053964920901877919),(710,869295345141883030),(712,58337681405931763935813792),(716,8633932013240480686234),(725,8634076146022890070163),(744,93096438452057718848446517),(749,1153058409979633848),(770,1603343596663513133),(772,11363577188362450542617),(780,1153061708312797359),(781,139104396091548),(782,8818588603513128075400),(783,138554573168874),(784,1071985916682657955),(785,195720250826797),(788,1148521271623278765),(795,1153058409375342745),(797,11678261403),(802,945824577541351404649922805790),(815,71334150498142738969821340),(818,31133455786248804363550761),(824,13423255673),(833,636374026533547846395690778760),(838,9445818464106941317296),(839,5192920853160968376632733330768048),(843,237501088940082),(855,72544109502073527244202120),(856,231454446247972),(864,102266259726501),(866,9150395774467387613225),(867,139654688211003),(871,15200409883701489868836),(873,71335294173751263377039523),(885,1148550411030372527),(893,1135024768069861500),(894,5111783786803525583862964728176793),(902,213859441066002),(903,435613608105202313630284802313653013930037),(904,216058464321554),(905,26374594578),(906,218257487577106),(907,14027415752),(908,220457182003228),(909,224855362748446),(910,4612194985665668808784),(911,1860040527677186101),(912,3481897),(913,3547457),(915,70730241040197231972810914),(917,213310356422684),(918,167680623869980),(919,217708402933788),(921,222656205258780),(922,233103042428978),(923,213860246470686),(924,7416460405278793474198),(925,217708537167902),(926,231453774987314),(927,3547451),(928,3505286745255513014302),(929,25390246315180194898550802),(931,1040442578087477443),(932,3186971),(933,210015244378174),(936,128651384184935),(938,36572404385815282674188308),(939,3383643),(941,11363640238757300838436),(942,3252519),(944,122608164495519),(947,860288694569083016),(948,3219755),(949,14362935381),(950,7822257256847622438975),(955,3416379),(957,1085498367852109997),(958,3449141),(959,2924853),(960,1148554810352263390),(963,3449143),(964,3547447),(965,3383611),(966,3416411),(968,229254751731762),(970,37479504601416623416770588),(972,1085497268340285598),(973,131954281685163),(977,77076917067184852211802248),(978,3219787),(981,3252549),(985,3187019),(986,107605171330660042675683368),(988,15532644931812305838116),(991,14362542165),(992,187475256262750),(993,3449173),(994,34155954726159423440871465),(995,130857655943341),(997,191869879681052),(998,544994935116832809),(1000,1071983719337238694),(1003,103366643802266),(1004,3449189),(1005,3481957),(1006,623996741687014832859635843196),(1009,8707723493685574607012),(1010,3481959),(1012,3416427),(1014,3481963),(1015,14316384837781590286364),(1017,37480832969676653955743772),(1020,9372081028507381481530),(1022,1711470125062791276),(1023,3481969),(1024,767598994579597709721581092926),(1025,227055728476210),(1027,314466391871169947972151992345),(1029,1080995317913796767),(1030,138553297895597),(1034,37782916629923850497703956),(1041,1878059875398467634),(1042,968378385838825619),(1047,140204444467393),(1052,869295344739139734),(1073,130304208838818),(1084,8855491114250145751124),(1110,1135024768070254716),(1128,139654890127590),(1137,37783396267787765082898452),(1143,810731500172943415),(1158,15532996278556757254229),(1162,76776087826070366389272760),(1168,58337681405927365620785305),(1172,14362288213),(1173,14363033721),(1174,16644751572),(1175,1153058409979125913),(1177,864791195288543289),(1178,1116998272918429749),(1179,118210789040281),(1180,1071986469458452675),(1181,544989436484976690),(1182,4464553463685533065266),(1183,3121509),(1184,11363739320698083385380),(1185,215509513912350),(1186,2877989338365145890834),(1187,963886881375977536),(1189,127008492937417),(1190,1711436585125814325),(1191,1711436585461358645),(1192,1720444884026351671),(1193,869299194237984922),(1194,139104127639708),(1195,3383607),(1196,3088695),(1197,4464621033075992297528),(1199,1062978719374139562),(1200,13423018069),(1201,216059135492124),(1202,7748766872050261587590893558546460),(1203,16980574422),(1204,38387342839913744695730217),(1205,1148554809747972280),(1206,26297272802366881110859801),(1207,1058450378587398298),(1208,213860850753570),(1209,136354341748934),(1210,14228717637),(1212,11274723365),(1213,3984978655114875707442),(1214,9445602263834016809135),(1215,869298094726176922),(1217,1148548761293119647),(1218,98966247743509),(1219,4464382312605236477972),(1221,1148557009375576286),(1223,17114325179),(1226,128658296414319),(1227,767587509710569431545368182843),(1230,3383659),(1232,1878129702909657138),(1233,77077913330979721121816729),(1234,1121523314097201315),(1235,1630365194897940522),(1236,140203773452446),(1237,102266795630643),(1238,195720318345252),(1242,1040449724912836774),(1243,14094177265709348806766),(1244,229259248156740),(1245,127008023060630),(1246,1603343596932210761),(1247,195719982514212),(1248,1724932538856038453),(1250,104466155413658),(1252,3383679),(1253,4686017992406457630776),(1254,4464364296557258113044),(1255,475425196777588976188991881266),(1256,986406529182982294),(1257,1148524020133961878),(1259,52178243255081260601996605983754985491),(1260,3416445),(1261,169881123831858),(1262,4464607518428148195369),(1264,77380144655278989221634208),(1265,1603350194404778020),(1266,25569468472),(1267,544992184458739750),(1268,25703686200),(1269,572023680512041015),(1271,3449209),(1274,3416421),(1275,572023680512278584),(1276,3416373),(1277,70125113998057619821199513),(1278,210015244394575),(1280,12819161246),(1281,1121527164602867913),(1282,15347983836291233349664),(1283,1148521271623344282),(1284,1071984270166646953),(1285,869297544769233046),(1286,1612358493171146790),(1287,196819494158374),(1289,1612358493171146822),(1290,1387139475112747028),(1291,37782326334113491792052260),(1292,37782326356631489928790036),(1294,1720444883556876367),(1296,11363446581224343371796),(1297,208915598811228),(1298,11585118262331840045082),(1299,1711436585461309493),(1300,1711436585461358651),(1301,77380144857966262831407275),(1303,1720444882952658999),(1304,1603340847884443689),(1306,1148554810352296158),(1307,3137917),(1308,27918278712),(1309,70124486727690471777525896),(1310,11585118260682169860122),(1311,130857387474983),(1312,23958855736),(1313,1148550411634417830),(1314,132507192058014),(1315,1153061707239137463),(1316,122610245099694),(1319,70126220762173494508462216),(1322,93095110394607094419619890),(1323,1711436584052072501),(1324,208915598762076),(1325,13134644792563941941321),(1326,11806208973589176557600),(1327,4612172439626495467540),(1328,11437274093764252966934),(1329,986394983572717723),(1330,752167665607172152),(1332,208915598762044),(1333,195720251088973),(1334,13208332681418425950249),(1338,1603350193397932105),(1339,1612358492768493606),(1340,1720444884227596335),(1341,1035896640953155644),(1342,572015983460925502),(1343,486442641329111076),(1346,140754602934383),(1347,1720444884228071518),(1348,196825936879654),(1349,1697926885688533062),(1352,11363464596172608708628),(1354,1612349146650828835),(1355,7932924203346387214472),(1356,881506398875245757379910189092),(1357,3449191),(1358,3137895),(1359,4685896365526550503446),(1360,314464276250909056229360156710),(1361,1121499123834806441),(1362,114855812059152071080288309),(1365,1612350796187099206),(1366,74962256302719313584382120),(1367,122060220653742),(1368,563016480049299512),(1369,563016481123303480),(1370,74962034712087604405026876),(1372,9372026983113165684938),(1373,4686036006805437120574),(1374,563012083210747952),(1376,108208232837426736717086790),(1377,563016481458847800),(1378,206716306726965),(1379,1711436584052023349),(1380,55617081735402543207702664),(1382,4612231004564197146677),(1383,563010433741979690),(1385,1711436585461702748),(1386,1148557008100139191),(1387,1603343596931948585),(1389,1720444884026400827),(1391,76775977109567780056211625),(1394,419241834279351912785577028532142443003922),(1395,1657393389933281360),(1396,14363033683),(1398,196828621234246),(1399,38388006873149807222235158),(1401,1153061708111864030),(1402,13577312604387119996969),(1404,11363464597822077575204),(1407,15705137349),(1409,15705358435),(1410,1153061706769350815),(1411,1153061706769293471),(1412,1153061706769326254),(1413,1153061708514156719),(1415,16108069073),(1416,11437274092115052650534),(1417,72846340749793457857699976),(1418,1884259),(1419,532352604899613700607397257269),(1420,106115154305177),(1421,9371950397727291424942),(1423,76775977028498038088605849),(1424,11585127268431583174682),(1425,1040437629546848425),(1426,1040435979876753577),(1427,107606351922296704683540516),(1428,1053911040402358328),(1430,196819964190758),(1431,981901272838471763),(1432,118209782333591),(1433,1153058407294886057),(1434,905332385880088645),(1435,127558852591774),(1436,1071985916682657967),(1437,1071985916682657950),(1439,122060220735683),(1440,3431499767861029085228),(1441,1058450378654703779),(1442,1720444883825385566),(1443,855787295844180133),(1446,855787295844130979),(1447,12080996517),(1448,116560313409685),(1449,1049456375150223529),(1450,1058450378654703791),(1451,11437233557518980358191),(1452,22971951976621062603735068),(1453,136905372475561),(1455,1153058407294967977),(1456,13422764117),(1457,93091900048575593386844185),(1458,11437481256048577101871),(1459,1711436584051974173),(1460,114859316620719919984836637),(1461,9187564033879525892289),(1462,132507057873052),(1464,15532428756830967447588),(1465,6973698017312745242760),(1466,7416419872882147139732),(1467,77378373745326615895974041),(1472,9187383865151929393302),(1473,1153058407294771353),(1474,16644751512),(1476,7859249836836194402440),(1480,1148554810351952047),(1481,1720444882952609847),(1482,1121528811856863385),(1483,1058448727910678691),(1484,1085498367583789254),(1485,122060488286283),(1489,115461271264297046370148446),(1490,15704498285),(1492,1085498367852232860),(1493,8892402629444485013660),(1494,1071983718196175011),(1495,131403384914083),(1497,9297996782744386895935),(1498,990912327766794394),(1499,819747501359702073),(1500,109411956125732189210689578),(1501,96718677547955176495046704),(1502,140202699579566),(1503,11437526295343385714710),(1504,11437260581316170539046),(1505,139652608213087),(1506,819754099503210553),(1509,864790095776915513),(1510,58337459986447837324140680),(1511,1121523313560445097),(1513,2039932),(1514,1085498367583903945),(1515,1153061708111552687),(1516,574473698252265855907775398024),(1517,120960977551519),(1518,38386272807148185243189276),(1519,1745020),(1520,37782916801080429493280821),(1521,11437553315291949621270),(1522,14363033800),(1525,71939646596772560325009571),(1526,968384984049549507),(1527,968378385838825625),(1528,968380035508920473),(1530,122060220588185),(1531,9371950412021076779161),(1532,1040449724912951449),(1533,1693459025088544889),(1534,208922913775676),(1535,139654084771951),(1538,131956831412335),(1539,1085496718383702214),(1540,1085496718316462281),(1542,1603340845535633449),(1544,1657421977235587152),(1545,10921224623563372568612),(1546,9445854479708478578857),(1548,11363577187812761837597),(1550,8855491103255029473344),(1552,122060556427291),(1553,136355146301539),(1554,9371810782839703584831),(1555,1144031967324389459),(1556,1135039063399309524),(1558,968380035106267289),(1559,1121514517668749465),(1560,102266125508775),(1561,9372026982009962094644),(1562,131957099847791),(1563,1715925339601297461),(1564,196271215050812),(1565,208915598368813),(1566,1121523314097250473),(1567,90069069184355891866329122),(1569,115158116990236365293019186),(1570,2039892),(1573,1787965339641208866),(1574,106115154428057),(1578,1062978720179380382),(1579,1040432681274646678),(1586,14056842373115293614154),(1587,1720444882952659003),(1588,105563922088085),(1589,12765570287955625025562),(1591,1720444884026613839),(1592,1080991467408244872),(1593,1085496718383702182),(1594,1720444883556851791),(1595,8560194582591139291289),(1596,11363464596172608577555),(1602,209463542431794),(1603,25692219556208013668950034),(1606,8855482102657811251336),(1607,26106159122),(1608,1062978720179380399),(1609,115463853326510728799469615),(1612,1080995314088116392),(1613,1139516821349032106),(1619,14021128846211247677481),(1620,1720444880804896791),(1621,104576178997238185388007450),(1622,1751970081485447198),(1625,1121528811856863416),(1626,115457101651563058035015710),(1627,96718677547956825762471984),(1628,314474552268048828302413512757),(1629,1148547110146531482),(1630,9372022455321329320094),(1631,13208364209366475989071),(1633,1058450378587496602),(1634,1148550411634155686),(1635,64986847056656287185141896),(1639,1711436583985127484),(1640,1878054926387961875),(1641,72845197051658138817970329),(1642,1148550412104114359),(1646,968380035307593881),(1648,1080969476504428716),(1649,8191322751511396016295),(1650,1148557009375445182),(1652,1153061708312830135),(1654,195717969240100),(1655,1720444883825385534),(1657,77077544364573049471942818),(1658,1720444882751307807),(1660,10920765256401179451430),(1661,120410952949910),(1665,1040437629345521833),(1667,1720444884026613847),(1672,544997684500004920),(1673,11363685296194319745077),(1675,1080961228892078247),(1678,1148557008704118959),(1679,1153061707239137439),(1681,132506654728361),(1682,15532464787827211018276),(1683,1878060973500547109),(1684,112162871140533),(1685,1062978718233223331),(1686,1630365194897940554),(1688,77380144857966264442167465),(1690,1071986469458469059),(1691,8560325195777231626376),(1692,107605761446326966176481300),(1693,70126220757666046120501384),(1696,968380584794800279),(1697,563012082405703748),(1698,195721459228708),(1700,14020088508102268690485),(1701,11806407135271785529389),(1704,1711436585125814331),(1705,1720444883556638767),(1706,93090424327065744601022489),(1707,1720444884227645487),(1709,563009331411722281),(1711,93696215424967663082061846),(1714,1769983379275210796),(1718,1747458785142210588),(1719,206716306726953),(1721,1720444882952658975),(1722,11216124833512066236456),(1723,4686036005154961473596),(1725,1720571878760570927),(1726,1148524020133863590),(1728,11437233557519181594646),(1729,70125519893996631152410760),(1730,116561924366499),(1731,9187415407943923081352),(1732,1153061708312879291),(1733,954862087989067925),(1734,1071986469458370723),(1736,11437553318590417379366),(1737,1711436585125765173),(1741,968374537346662553),(1742,1148520721666203814),(1743,11437553315291949621286),(1747,98967321829435),(1752,16040386718),(1757,17114325175),(1758,1139541563380416668),(1759,128107333427397),(1760,8560244123836442230920),(1763,1153061708111470767),(1764,131406606164119),(1765,9298023808193998979221),(1766,60755606814114671471345814),(1768,122060220391577),(1770,16107839691),(1775,119860995530845),(1776,102265051635863),(1777,195720318345284),(1781,4612172461069388365874),(1784,102266796671027),(1789,68623971425746554798507030023783464990),(1790,1878069771338522683),(1791,4686035996358868475963),(1792,1071984270166974655),(1793,2039860),(1796,986406526565646483),(1797,70126220762172394527023240),(1798,4686036005156035239995),(1799,460568100962080125731371229236),(1805,873787398823288983),(1806,9187383865151929393300),(1812,999919528095088794),(1818,210564597424183),(1821,1121527164602491046),(1822,119860459299015),(1826,210563859537958),(1828,1067454278904684692),(1829,126456051343399),(1830,9372026958920352137279),(1831,9445881488110156759190),(1833,11363487116369768685587),(1835,103915929772194),(1837,4464553463685533098037),(1838,121510733455532),(1840,8191345281054807646380),(1844,132507192090782),(1845,7896071247043240837177),(1846,869297544769233062),(1848,139101912670395),(1850,11585118262331840045098),(1851,864791194214801465),(1852,1148548761762881719),(1853,56826302738952798155849876),(1855,8781690628810659405990),(1856,14228717689),(1857,855784546662473897),(1858,594281343638898662748470952072),(1861,100063678767157),(1864,140203236450487),(1865,16040845503),(1869,1040449724778561682),(1874,100067638714425),(1876,140754602934455),(1877,1148544913539522743),(1880,5030517960476306921193488325591202),(1883,6936804533563641110676),(1885,4612231016109069238325),(1886,563016481458626613),(1887,941365035351441603),(1888,8560212598639050645640),(1889,1053963273782206618),(1890,72846303896839356083912840),(1892,544996034964029478),(1893,117659959255191),(1894,9371810785588482990238),(1897,8892402629446632571036),(1900,1148554810351902895),(1901,873798943896707223),(1905,10201260117),(1906,14363033752),(1909,756688308402659385),(1912,968384434159239314),(1916,74962256307203669542961260),(1919,9372081025201866506308),(1922,120960574849045),(1923,7121150361716091158664),(1928,1135006073419169829),(1936,126456052383783),(1938,1612349146919657510),(1943,16644751560),(1953,210023767326782),(1954,227066197557310),(1957,1153061707239121071),(1959,129758144225455),(1961,1135024768069632083),(1962,138554573144173),(1963,986394981894955163),(1966,139650460450984),(1967,1711499815500619836),(1971,74962256307206961366515768),(1978,886441239089080152942978261116),(1982,206716306726967),(1985,100616992137367),(1993,105015911309486),(1994,1062978718233223341),(1997,12819325111),(2000,1744948),(2007,7084387462558729584693),(2013,1062978718233108643),(2015,1071986469458174110),(2017,7084387493899240202298),(2023,1040440377319129251),(2025,1144046262788341919),(2029,115461271246282647860666462),(2031,1720480623255085166),(2032,13577366650333441122352),(2035,106663500800151),(2036,864793395117137981),(2037,14020390289414376366172),(2044,1040435979876753583),(2048,15237262836703349227542)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2438909 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15220d0c62b1a59 0xd243c8872f0996 0x296453483b90516 0x52c31189d90b02) (w 0xa4a0f6c9f51a8a 0x7e616b8279009e 0xcc219800b0125 0x3adc016420b8332)) (q (w 0x49c248821986be 0x5c5ba845d08b6 0x28041ed421d85fe 0x8b6019825f038e) (w 0x71c1ed82ad0331 0x97c0e3422d845a 0x16440164259830a 0x116c248825d86be))) (q (q (w 0x2dd4214806508ba 0x1ec08b8125001e 0x170c17f80171c16 0x5c2e18259006a) (w 0x994116407b85fe 0x114205835f005a 0x56451d8034845b 0x24c12f84d08523)) (q (w 0x8b422d8427006a 0x19404c8291008a 0x1ec17f801700ba 0x82c03f8ef0845b) (w 0x27ec0e381590306 0x1ec17f801704be 0x82e1168035043a 0x20c17c869d1259)))) (q (q (q (w 0x23aa105c20b024a 0x82a10ec4bf097a 0x7c001422d96a6 0x8b6351822c8007) (w 0xa460ac8bcd0069 0x19412e840b008a 0x20c17f801716ea 0x5645e6429b845a)) (q (w 0xd410c840b001e 0x5c14d8099024e 0x8b4041807f05fe 0xa96148800e8537) (w 0xbfc032809904b9 0x2dd4093821884bb 0x115c75f82ff04ba 0x5c14d82a5084e))) (q (q (w 0x8b4041807f05fe 0xfec24484768433 0x49c5ba425d9b7e 0xaa617f80650537) (w 0x5740cf87e30331 0x115c205835f005a 0x5c006842704ba 0x1ec10585cb0006)) (q (w 0xaa411680850d46 0xbfc00b861f054a 0x8b4041807f0b92 0x2fb203dc2190416) (w 0xb4007840b08da 0x8fc0df819f02b2 0xbfc00b803504be 0x8b4041807f0552))))) (q (q (q (q (w 0x1ee350821900f6 0x5662bc801f0af9 0x1ec39c812509fa 0x1740ac82911de2) (w 0x49400b82ff0152 0x13fa0aec07b0e72 0xa745ec419f9de2 0x3c21480350b1a)) (q (w 0x2a402e81250522 0x1ec39c801705fe 0xa440cf806916a6 0x1740ae8739024a) (w 0x1ec00b82ff0152 0x1244589802c8417 0x2d4c69b845b18e2 0x170c12c80348433))) (q (q (w 0x1ce4092801705fe 0x67c105821900f6 0x174092815d0522 0x2a4154873900d2) (w 0x1a603d82ff002e 0xbfc00b816f038d 0x27ec0c0816480f7 0x1a413582ff1d8a)) (q (w 0x1d9c0d5415d802e 0x57410a82070426 0x3b144fd8035024a 0x5c17f825904d6) (w 0x5be08c815882bb 0x1caa0cfc5c105dd 0xa5c13c870d067e 0x6ae4fc87910262)))) (q (q (q (w 0x108a105cddf120d 0x18043dc421987d2 0x61c4da422d82a2 0xa463018d6c84bb) (w 0x22fc449837b14c1 0x372c19242a590f6 0x3ebc40a42a9938a 0x14fc45c42ad94be)) (q (w 0x87459742c59192 0x22441bd88bc85bb 0xbe620288d485cb 0xc1e61283cb1f85) (w 0x87616e821d11b1 0xca419181131979 0x309c00f821c85bb 0xc2e4b088dc8613))) (q (q (w 0x223219cc0270ab5 0x30321a7c83d0a0e 0x17721aac6b9127e 0x29121acc4630c72) (w 0xd6e4dd8bd50106 0x13e459b811909f9 0xdbe21585bf06db 0xde627b8119166d)) (q (w 0x20c03f8415001d 0x9c0ee8dbc80ff 0xeae2af8b92872f 0xeb638e8b351a85) (w 0x1dc408fc11f0789 0xec616881fc875f 0x1e421d9c21104e1 0x1e521e4c14b0996)))))) (q (q (q (q (q (w 0xa4c14780db0406 0xd41cf8b048407 0x1bdc1e5cbd7073f 0x210428788b8879b) (w 0x5c6c343d5916e 0xf8617f89e087af 0x8be36a822f0db1 0x21454b810f1b99)) (q (w 0x20821f4c01717ea 0x36c3a143ef8eae 0x52c0008a15051e 0x10561718bee87eb) (w 0x15dc21580630069 0x10760b889e680c7 0x10860428bf709f5 0x110e0c385bd18e5))) (q (q (w 0x2ea205dc0bb0a71 0xa430986890912 0x4a41ed44458c96 0x1126315891c8253) (w 0x2122141c2831209 0x23c2227c8510c56 0x1872228c84b0a16 0x22a2229ce850066)) (q (w 0xca222cc8931726 0x2d44154446383ca 0xafe13982be8553 0x341a235c65b1779) (w 0x90c69b44778c5a 0xc8c08983b68487 0x12fc47c43b78652 0x12361d08cc288f3)))) (q (q (q (w 0x3552248c2e71415 0x2704517449d8682 0x17cc2478472893f 0x28dc18944bd8bda) (w 0xc7433443138dae 0x319435c431d8c5e 0x100434a81aa8987 0x165c19e8293090a)) (q (w 0x15fc4fa89f91462 0x9ba0d5c2cd02a2 0x8d61ef83e5046a 0xd2137c11b02b1) (w 0x3e52149cdc7160e 0xe741f144d187ee 0xb2c37443e384c6 0x135637b8d888597))) (q (q (w 0x237226bc42b06d9 0x240447c88cd12f6 0x12e025800e89bf 0x216a271c76d11d1) (w 0x237a279c85f097e 0x198a27fc8fb097e 0xbdc439450b977a 0x17dc48142f791de)) (q (w 0x18041aa450f9202 0xd04116882686ab 0xd52116c2cd129e 0x8fc0cb4355880a) (w 0x101621685ae832f 0x23344de877f14a9 0x13d627a88a68a57 0x2374481852b1201))))) (q (q (q (q (w 0x71c17783011be2 0x8dc34e80f10036 0x17040c085b10cc6 0x3b9211bc01f00da) (w 0x3c4d282370856 0x30f4331423780da 0x342e08e9b080a 0x7c03682371dca)) (q (w 0xc1c18984f4846f 0x13d600585aa85df 0x97c77280350ae6 0x126c094425f846e) (w 0x594013806f1c12 0x1a7403685c11cae 0x252a037c3010012 0x70400d80350ae6))) (q (q (w 0x97c772806f0392 0x8dc03685c10602 0x209c3ec804680df 0x3c4483836f09d6) (w 0x1bc34c806d003e 0x30cc70788868253 0x383442041c190e6 0x8de428844f107e)) (q (w 0x229443c83750625 0x213a12fc8b911d2 0xab211bc84b046e 0xbbc02a8c1d059e) (w 0x227202acdf10382 0x3d4c47a88c9100e 0x97a0e0c2c31166 0x3d5411b81c100aa)))) (q (q (q (w 0x1bc094819f1212 0x1b400f80f10d32 0x243447640558d3a 0x209c480858111ba) (w 0x7c078890709d6 0x1aca037c6990d3a 0x17040d48e3b0cea 0x21ea094c05500da)) (q (w 0x209c3c3889303ce 0x6a60b4890709d6 0x170434c8129038a 0x1a740cf83071be2) (w 0x4a600f80f100da 0xc1c6f886990351 0x3c4036869d033e 0x310c44941a9803e))) (q (q (w 0x1a64484890709d6 0x7c07883071be2 0x67c2e081c70572 0x6a434e806d00de) (w 0x32dc1ea41c18036 0x13ac415872310f6 0x91c09482b9120e 0xc1c34c801b0382)) (q (w 0x3c4036869d033e 0x15cc522401b803e 0x6a400d894b1cfe 0x2d6c02a806d00de) (w 0x44c1f0401b80aa 0x14d4691863b006a 0x1c04135868f15be 0x1b42e08305003e))))))) (q (q (q (q (q (q (w 0x5c58f856c80ab 0x1a6400f805517ca 0x15603685c10036 0x20c445489d91b25) (w 0x157c201406f9746 0x67c7aa890700de 0x1544848e0316b6 0x1b400f80f10d32)) (q (w 0x1be34c891480ab 0xc1403685c1003e 0x315a089c0550036 0x20c2094c3050102) (w 0x6a648489b709e2 0x6a20e0c08319f5 0x189c0898a450252 0x1b400f80f10d32))) (q (q (w 0x2f92089c0550036 0x24401a801b0382 0x13d2089c06d0226 0x604214800f163e) (w 0x7c01a85b10b5e 0x6a2094c5c106de 0x67c02a80f10d32 0x4a202ac06d003e)) (q (w 0x44c02a86270122 0x1a6c00dc06d0036 0x21bc167888a80ab 0x166a048c2f7107a) (w 0x1d4448440f19872 0x322094c8ff0227 0xecc01585f11c7a 0x7143cd823304e2)))) (q (q (q (w 0x3f401a40c98392 0x6a603681c100aa 0x6320f3c11b0935 0x672119ce9b09ee) (w 0x8ca0cecbf50236 0x2fd449b819d104a 0xd045b8419d85e2 0x54453f423383fa)) (q (w 0x200c367423784e6 0x4aa12fc27302a2 0x2ac054876700ce 0x13b436c42718562) (w 0xa9c2778a0e855b 0xbbe0598e028587 0xa5a17bc69b00d9 0x2c646d84313990e))) (q (q (w 0x1bdc1cd82af0dce 0x1a7407443b38606 0x214178801d0112 0x3a65d988008113) (w 0xf7a1eac5890069 0x89445443e186e2 0x223c1bd88ba844b 0x2e44b744038ac6)) (q (w 0x13b62a38926889f 0x3ae07580e108c5 0x62a1a7c34f111d 0x22f20c5c03302b2) (w 0x2404942c5858a 0x2600480ca8127 0x3a005c00b0195 0x1740074037806e))))) (q (q (q (q (w 0x17e02f800e80bb 0x3a02dc05b001d 0x195c2f5400f8182 0x32e1428e028183) (w 0xd62142c00f0b31 0xb3c24e43598b0e 0x13be21c8a54893b 0xc72278c59d14f5)) (q (w 0x175c290431d8afe 0x2260ce808889eb 0xbce348869505e5 0x15ea1f4c2ed07d1) (w 0x2fbc0368bf50236 0x148634d82f1033a 0x18d4295c37d0dad 0x14be0fb89648a5b))) (q (q (w 0xb9e1cd82e707b9 0x88e25782230e6d 0xbce0a582f30261 0x1aea298c6f5125d) (w 0x27643c889e30516 0x35ca145c57f13ea 0xff478245478ad2 0x15461bd83b08a9b)) (q (w 0x15b663981bd1861 0x15c616082730711 0x32fa2bac5c30005 0x2a2bcca1d0c82) (w 0x222becfe70222 0x254c2bec57d0222 0xd5c16f838f1416 0x3dd4354816c85bf)))) (q (q (q (w 0x20c454d89ef13b2 0x19446c4416d9066 0x9a401643578df2 0x16361cc84148b0f) (w 0x2cda03fc42d00fd 0x3d722c8c4fd0106 0x7c34e842f0036 0x16661a084ba8037)) (q (w 0x10ba2cfc1510441 0x169e45485a58d36 0x16a613989db0c11 0x2d9a1cfcb91073d) (w 0x43c63445ab8a86 0x2c222dac0ab0152 0x6d22e6c6f51db2 0x3b6c05441b586fe))) (q (q (w 0x17666d388a88ba7 0x380a197c32f12d9 0xc8c45442bd857a 0x25322eec32d066e) (w 0x178e139837b1886 0x2ef22f2c42f1151 0xe9e37286e7074e 0x179e319856713ed)) (q (w 0x28322f4c5c31411 0x275a23bc477153a 0x31ba2fbc0590002 0x17f62a38737195a) (w 0x17b2304c5c3149d 0x2ffc4a8460f8c96 0x2fba30bc8931212 0x1a6c5f2461d9f36)))))) (q (q (q (q (q (w 0x240c2df89948c3f 0x18964ca89028c47 0x21ea317c6a311cd 0x241c43088bf045a) (w 0x18942e089030196 0x242431589028c63 0x1afc19b8e028c73 0x82c02387db1052)) (q (w 0x22a47aa86230d36 0x189c318863909aa 0x85a311c901120e 0x188e34c8623186a) (w 0x2402031c0631295 0x8b443046319a92 0xbf4182890310f6 0xbf634c88bf120e))) (q (q (w 0x1f6c41486b9120d 0x12448146398416 0x1a6c0658f550c72 0x32e34c8bff003e) (w 0x189c06580630615 0x2ffc34d82fd0c4a 0x1bb408b849a80c7 0x16d418542fd89f6)) (q (w 0x2ef41bc8185003a 0x280c2d8869b05fa 0x18c31186250c4e 0x242200ecc351212) (w 0x188c00e8c3512d6 0x6161b7830a80c7 0x189400e80630606 0x3804372401d8d36)))) (q (q (q (w 0x126e37b80638dce 0xd86019815906c1 0x16d6481822d1c05 0x24043188581186d) (w 0x224c70188f9098a 0x7c313849b117e 0x18ee6dd8bce8c73 0x240c3118bff0c72)) (q (w 0x23b40658bd30c4a 0x3e6c191401d803a 0xedc11f85b08197 0x17c216ec32305ba) (w 0xc4c692447388e6 0x183413c82770efa 0x295c6ad8a17104e 0xb360a882cd0682))) (q (q (w 0x1c4a172c40305c9 0xc4e6a184dd0072 0xc4c23d840108d1 0x18cc07f89430f4a) (w 0x1f0c36a86d9045e 0x1ae441089c9104e 0x1b5a117c5230c02 0x3b4a172c6d505ca)) (q (w 0x75e32785ed03ae 0xac2189cf571c51 0x12a201cff91f06 0x3cc07780bb08e2) (w 0x2f6c0ac85328177 0x117c215800281df 0x3144bf40f388ae 0x17c61988ab088f7))))) (q (q (q (q (w 0x1e42311c5431561 0x253c48146258a36 0x183c036463993b2 0xcdc2678ccf11f2) (w 0x189446d464f93b2 0x1a6c46f806d0afe 0x18e45d2864f0c1e 0x17d473a8a250396)) (q (w 0x9d44a6837514ae 0x2b1a312c77713b2 0x18e64ec86b50416 0x240a312c625117d) (w 0x15b42f6464f8b72 0x364c5fe85f50c96 0x289c3278337061e 0x240c31c806d13b2))) (q (q (w 0x240c38089d9144e 0x15b631289d9144e 0x15b2312c02f016d 0x85e31c82170d36) (w 0x1804481456d8d36 0x193e4ec8d930c73 0x15641e4cd130791 0x27e466a88930582)) (q (w 0xb441e489408cbb 0xf264fc833704ea 0x1cbc1e4865d117d 0x121c48285430c9a) (w 0x364c35e8155174a 0x15b44ec833704ea 0xf2600f88f90c9e 0x146c26581331479)))) (q (q (q (w 0x7ce0f98e748a37 0x1ddc13a851b1a4d 0x276419b86bd1b26 0x289431281388a37) (w 0x1e4405b80ff1cea 0x1ddc13a84d300a2 0xc4419b86bd1b26 0x17dc0e7853f13b2)) (q (w 0x1ccc3a787450ede 0x9d40aa81310e32 0x3746c984870eee 0xa544ec83370d7a) (w 0x2e942eb89f9066e 0x14613a89d91b26 0x1440278c8f0fdd 0x3746c984870f22))) (q (q (w 0xcdc14a89d90d7a 0x1c62027c9f904ea 0x364c243874502aa 0x1464ec83370d7a) (w 0xf4028809700b1 0x37457c804f09a6 0xcdc14a89d90d7a 0x1cba01ec9f904ea)) (q (w 0x1af424385430a36 0x27646c98201066e 0x15b4482404f807a 0xb5c5b1854880a3) (w 0xf410089f904ea 0x364c19b86bd090e 0x1454423805993b2 0x210a04bc4cf00a2)))))))) (q (q (q (q (q (q (q (w 0x14404b822700b2 0x16442240978a2a 0x1ad435e820b099e 0x25c02789d9066e) (w 0x131c003405980a2 0x73c3c8876f0992 0x1ddc4ec8a690b1e 0x3fc0f940078402)) (q (w 0x73c02180b7005e 0x1d3c3bb827514d2 0x121c399876f0e32 0x364c10083370d7a) (w 0x2da017c03d13b2 0x4cc18a8319070a 0x1e44027802f0002 0x9d438c874f0b1e))) (q (q (w 0x121c01e82010eee 0x27646c983370d7a 0x2fbc00388ec8087 0xae41b881331d16) (w 0x35419a8317147a 0x9d46c986bd0086 0x1ddc4fc89d9066e 0x1e0288059007a)) (q (w 0x163c28d802f0f21 0xf4100872f04ea 0x364c19b86bd090e 0x1c484402f93b2) (w 0x182c39940078792 0xf635e86b9068a 0xf42a185410e65 0x10e53c8250807b)))) (q (q (q (w 0x13e132817f1591 0x14613582ff19a5 0x1bd402cc65100c5 0x2de00b80c8812f) (w 0x32632b8bbd05f9 0x3f4064869b1dc9 0x1bd403140d58b82 0x2d3c43185ec80c7)) (q (w 0x18c34e8be5016e 0x32406a869b060a 0x195c24d85b10302 0x18e07e85c1003e) (w 0x17b41eb86c10d05 0x1c1c5d48b6d06d6 0x2e0405481230552 0x18c2d881811c36))) (q (q (w 0x2e0c34d869d0d32 0x170407e80350ece 0x114a05bc017060a 0x10a405b864b0b5a) (w 0x2de18285c1002e 0x326172842f136d 0x356511894f0589 0x2a8207fc64b00dd)) (q (w 0x227447a82730576 0x4c606a88fd1192 0x10bc4548a271159 0x1a6434d8e030262) (w 0x2ea42228e3c8267 0x12c055805b035e 0x20c27d8115021e 0x187c20280350382))))) (q (q (q (q (w 0x3fc2d8818100de 0x3f42e08305016e 0x1a6c0c2406f80c6 0x35207fc06f016f) (w 0x20c44ec856d0bca 0x35648186fb0192 0x367c445856b1079 0x4e62b68785132e)) (q (w 0x213c473832f11e9 0x26ac09c88c9113a 0xd3a09cc8a9060e 0x209c3c389471b22) (w 0x5a409c85a50262 0x240c06a86270b62 0x1aea06ac0911212 0x27644fc87911a26))) (q (q (w 0x2441a08d910f0a 0x8741a7894704e6 0x5a409c85a50df6 0x24407f80d518e6) (w 0x380c48485c100de 0x18c34d819f0d3a 0x1c1c5c1406f8d32 0x32441889d90266)) (q (w 0x240c701890901aa 0x1a6434e869b180e 0x16cc0b4819f00c6 0x170403785af0c4e) (w 0x1be2e0806f06da 0x71c0e481811cad 0xe0455d409187a6 0x1372064c893120e)))) (q (q (q (w 0x1af441387c312ea 0xcb446e8479120e 0x189c2d881af1242 0xbe206ac04d0416) (w 0x3fe3e084dd0976 0xcb43b080c91151 0x354622847901fe 0x29c2af81e7009a)) (q (w 0x20c09284fb0156 0x240c0d4820b006a 0xdbc05b86370e02 0x67c48480fd0b82) (w 0xc0434c80630d36 0x254444940b780de 0x35605b861e8193 0x35403783011965))) (q (q (w 0x1e1c2b680e881ff 0x22a406488331062 0x2dc34d8c148193 0x33c01740e981aa) (w 0x4bc6c589071152 0x10a45a88045064a 0x31c40488e1d0e72 0x3b9400b81250ece)) (q (w 0x17045e186d51062 0x1bf2017c3011212 0xbc21780c9163e 0x386c39c402f9212) (w 0x6047728045824a 0x189c2d785b10852 0xd407f80e9005e 0x67c03780b701aa)))))) (q (q (q (q (q (w 0x1a64701869d0d36 0xbe03180fd0b82 0xeda037c5c91a61 0xb2048c0330196) (w 0x77400780b908da 0x1a7c21f40b783ca 0x1d8437486ef0222 0x312a05cc3a9064a)) (q (w 0x1f45de40c984fa 0x2ef206aca4700fb 0x3a637386e51e9e 0x3f62e1842b0b21) (w 0xd207fcbf91d01 0x1a443041318dd6 0x1d5c543822e8267 0x130c35c88211392))) (q (q (w 0x4e629f84bf0c02 0x4ce09982c91125 0xe44191823107b5 0x6be351892a830b) (w 0x3f6a0e0c34d12f9 0xbd421581c113d2 0x1c0c48481af0266 0x2a7a0e7c6a10d4e)) (q (w 0x242427e88a900e2 0xbd40e781c1003e 0x1a9c38188930266 0x29242af801f0d42) (w 0x10ac46841c1835e 0x13e40d786a1003e 0x298a0e7c1af0382 0xe443eb832303be)))) (q (q (q (w 0x7961a68427006a 0x39ec53180a31d81 0x7540f181df0e4e 0xbd41c887d70646) (w 0x13e20f3c34d00d2 0x4940f281e71492 0x7ce04c84fc83cf 0x37841b38bb508b5)) (q (w 0xa7c0ad84fd013e 0xd7c2ae802d03e6 0x80609386a305ea 0x12d422e809f09f9) (w 0x80603081e70402 0x1f944e48b931581 0x22a43548817101e 0x125c29b4227803e))) (q (q (w 0x13ec04f80f30916 0x1a425a82270abe 0x79c09388930266 0x10ac20d86a700c2) (w 0x254456040f3835e 0x1a243f289c90c4e 0x1aa42258817101e 0x56c45483670152)) (q (w 0xd7c016829f1c92 0x4cc03482f501e6 0x79c093801f1126 0x10ac20d86a700c2) (w 0x6bc01a8263084e 0xeac45440f3824a 0x1f944e48ac109f6 0x2643548817101e))))) (q (q (q (q (w 0x80420d842b01e6 0x1a40e7806103ce 0x7c0d788930266 0x30fa079c6a10d4e) (w 0x1e44590831b03ea 0xc4020803f0ede 0x324c1c484af00f2 0x25445c9838117c6)) (q (w 0x215a01fc77704f6 0x1e2020c8ab083a 0xe2425780018002 0x25445c98381007e) (w 0x255c560804104f6 0x205c40787e51392 0x13f203cc6a91022 0x1e420d845d0136))) (q (q (w 0x18400f84e9012a 0x20420e7c4b50d4e 0x125c29c41e79372 0x7d60148de10916) (w 0x1154100c41b00f1 0x2540e780a703ea 0x224c099806905ea 0x18400f81af09d2)) (q (w 0x6bc1ad84b50d4e 0x115424b8e60839f 0x11ec0c281e51492 0x18425a81cf069a) (w 0xac0d782f50d4e 0x1741b380a680c3 0x106c2158078830b 0x70411a834d09f2)))) (q (q (q (w 0x25401580610e06 0x224c099806905ea 0x1a9c00f81af09d2 0x792030c0f30d42) (w 0x106c215807908f6 0x224c0998069012a 0x73e00f81af09d2 0x203a0f2c08313a1)) (q (w 0xdc400f86a91e8a 0x157c0e0826307b6 0x79401a813309f2 0x1841af81af039e) (w 0x1b62030c2f501e6 0x1a9c484870307c2 0xf7c34083da81e7 0x7041b88f428383))) (q (q (w 0x16dc2e740f381e6 0x70436e825b1a2e 0x2ef41ce83df07b6 0xbd4353855f01e6) (w 0x1aa440789c909f2 0x1a840d7813300d2 0xe7433b870281e7 0x56c1ed83e50fc6)) (q (w 0x19401a802d04b6 0x61405580ad0106 0x1a9c0798427089a 0x2b635081af05ea) (w 0x7640ea81950489 0x13a420d8079006a 0xa7a079c66f0b76 0x15ec27c419583e6))))))) (q (q (q (q (q (q (w 0x1a404a83cf01e6 0x6bc03081251126 0x802079c2690266 0x15ec01a84f90722) (w 0x16ec13480f307ba 0x4cc03482f5012a 0x1840d784e91126 0x2ab427c40f3824a)) (q (w 0x1a9c079857b039f 0x49403081af00d2 0xa9c13d8f6681e7 0x254c0b483fd1272) (w 0x15f4122836708ae 0x8540ad8071013e 0x1a9c0ca84fd040e 0x2ab412d82f5024e))) (q (q (w 0x1aa425c880f12ae 0xe741ee86f90dba 0xbd43538bbd04b6 0x756093802d00d2) (w 0x3cc0ea8131039d 0x2b40938125005a 0x224c09980690d4e 0x1bb2056c061035e)) (q (w 0x27c1ed825b1932 0xe7420b84b908be 0x2cfc27d80350dd6 0x1a8c03482f51ba2) (w 0x11546c2816081e7 0x194053829f09ee 0x1be412d84b9005a 0x1a417a83df07b6)))) (q (q (q (w 0x73e5de839d0d46 0x27e27e809f18e1 0x75614f815b0095 0x3340ea80a31b05) (w 0x27c21384f70c52 0x96c1ee86f90972 0xe740e78127005a 0xbd40798bbd0aee)) (q (w 0x161c38140cd8d46 0x29c1ef83db00ca 0x15ec27b81250236 0x98c381406585ea) (w 0xd41c883df07b6 0x25403c84fb0106 0x3ce35384e905ea 0x2641b3815b053d))) (q (q (w 0x3cc093802d09f6 0x106c215842700ca 0x4cc03482f50d4e 0x2b406686a11126) (w 0x6ba032c1af00c2 0x15ea079c06509f2 0x18405680cd0106 0x6bc27e80f3035e)) (q (w 0x58c408406580ca 0x1bb435480410cb6 0x189c4ee4041873a 0x1bb434884f309fe) (w 0x1e420d839d0082 0x106c00480350652 0x25427c8dd11296 0x13a4449813300d2))))) (q (q (q (q (w 0xa403081af0d46 0x29a020c13f00ca 0x13ca056c1250106 0x912066c69114da) (w 0x268432d8bd707b2 0x205c3f288ff019a 0x13f420d86a91022 0x29e1ce80a71376)) (q (w 0x69c43389e310d5 0x27d4390824711fe 0x204440b83db0022 0x173c354809f18e2) (w 0x26a42db40118d4e 0x9ec05384f70022 0x2ef41ce83431152 0x2b4004857b0652))) (q (q (w 0x224c099806905ea 0x18435081af0d46 0x10414e80650052 0x5840a2813f027a) (w 0x46032802b00d2 0x1062058ebf08ad 0x12d401a8fcf0b9d 0x1b745d68bbc813f)) (q (w 0x29e11a85cf0e06 0x2ef477f816d0db1 0x3a4c0a185eb0476 0x16ec0e08371032e) (w 0xff424c848b014e 0x6146e0809f08ae 0x157c041809b0082 0x1a9c0ca84f909fa)))) (q (q (q (w 0x184105813300d2 0xac0d786a30d42 0xbd4008829f00ca 0x17cc2478fbe8083) (w 0x9ec06689a103c2 0x1f5c5d788a911fe 0xa60148009006a 0xa409280830155)) (q (w 0x1aa440888170fca 0x1f94014409f8836 0x1c0c40888170aee 0xac35382350d52) (w 0x15ec37c83e28053 0x15dc03c40a7806a 0x13ec01480a70ec2 0x17404f80a30136))) (q (q (w 0x10420d842b084e 0x2540328011053e 0x224c099806905ea 0x1a840d786a309d2) (w 0x2ac4483401180c2 0x184008832d0416 0x4635181330d42 0x226a014c5c307a9)) (q (w 0x1065e288690d8a 0x176482898710f5 0x11bc4b780bb0059 0x1860628325138a) (w 0x1b52032c449122d 0x249448b8c230376 0x3be43158ace80f3 0x16ec55a80871eaa)))))) (q (q (q (q (q (w 0x27dc03c40038006 0x11542198beb0c4e 0x2e1439c80410006 0xadc19089091e5e) (w 0x157c00f86a30d3e 0xcb408c810f0ae6 0x5040e58ec30ec2 0x1184062832b050a)) (q (w 0x104c5ed84750912 0xe34d81eb0236 0x464209806117b5 0x2492020c0030236) (w 0x189c4838d771562 0x1a6c7d085ed126a 0xe4c048832d099a 0x27140ee83710746))) (q (q (w 0x14d4714853d0a9e 0x31400f80030082 0x10659489068007 0x189c2f6801d00c9) (w 0xd47a586e880c3 0xac19c406582b2 0x36ec7e983b480f3 0x26ec2dd8378810f)) (q (w 0x88c39540919296 0x1cec3ae81788137 0x28e0198158813f 0x371c37280870dd1) (w 0x2b613786e6814f 0x29e0a38a35014d 0x2d6205dc3f91571 0xe4c73440cd96ae)))) (q (q (q (w 0x4ce72286d681e7 0x2dd209ec6331285 0x43c055413f85da 0x71a087c16f02b2) (w 0x3b6a0a1c1c5041a 0xbb4054810b009e 0x165c1fe8aa4809f 0xd0414b875b009a)) (q (w 0x42408880aa82b7 0x5860a889cc8213 0x3b603380ed16e9 0x24b42ab8acd120d) (w 0x22fc16881638a7a 0x5b635381af10f6 0x5145ef82d11431 0x1a9c0d7887b125a))) (q (q (w 0x172413381c882f3 0x22a47388a06830b 0x15fc72d89091126 0x5a447f8a0d1b02) (w 0xb440e481bf0b86 0x83c3cd8328832b 0x255c3c881950872 0x203c2bf84c50fca)) (q (w 0x15f403c8811102e 0x15d435488ff11f2 0x6144818c8d0b86 0xb4429e807102f2) (w 0x6bc43d88ed117e 0x13840b6802b009a 0x5c49680ed0216 0x5e63538b850a12))))) (q (q (q (q (w 0x10e45b980b91211 0x1f943c881691426 0x205c2bf84c513ce 0x23e403c841b1022) (w 0x15d422b86a911fe 0x240c64684b90b86 0x22a205cc02b0d4e 0x84c19384390eaa)) (q (w 0x42405c8185040e 0x5e4055812b021a 0x42c02684e102da 0x21ec47688bf05a2) (w 0x2e140768017035e 0x2ae28486a7125a 0x27d44d6895f1749 0x106c2198a0f0fc2))) (q (q (w 0x400205cc8ff18ee 0x1f544498e8b00e2 0x13842cb804f0152 0x1e405c83fd081a) (w 0x23fc2bf869f120e 0x24b407681af10f6 0x81c0a2805102d2 0x172400b8185042a)) (q (w 0x2ac28486a7170a 0x2e1428485c902ba 0xd205cc0ab0d4e 0x32340ab840d008a) (w 0x5c2e1825913f6 0x90a022c2650056 0xb0449d4109802e 0x23fc2bf810b84e6)))) (q (q (q (w 0x4ae37982e6821b 0x22a40df838f168d 0x18b423b80e302d2 0x21ec09589091786) (w 0x2e142848017035e 0x15fc48182650d4e 0xd8c47688f9098a 0x4ac08688928257)) (q (w 0x15d447c8079098a 0x2e402288ff0212 0x2e140d7887b11da 0x2ac28486a7125a) (w 0x209c14486b0808b 0x2b0c30086b91bd6 0x170c48188ff0afe 0x124c262845f0b92))) (q (q (w 0xb447c89070822 0x3b40228e5d0aae 0x6bc43d88ed125a 0x1a9c5c28509002e) (w 0xae40b140458a7a 0x2e1402282ff117e 0x2ae35381af10f6 0xdec57789c90559)) (q (w 0x7c52b89091042 0x6bc43d890700f2 0x1e647688bf0a7a 0x2e61fb8e3d18ed) (w 0x3b62e1864b1752 0x4b44fc82090e1d 0x134440884731152 0x3b464686a9081a))))))))) (q (q (q (q (q (q (q (q (w 0x23fc48085c312aa 0x22fc00b857f0b02 0x127a076c0270056 0x24f2084c9091786) (w 0x23c3c787a101da 0x21ec13988bf0572 0x23e42628509035e 0x224c05580790a9e)) (q (w 0x2e1402282ff05da 0x11647686a7125a 0x31da03cc6a712cd 0x3bc23a8aff07f2) (w 0x10cc0ed860e811f 0x323463b805f0c2a 0x2ae015801709ce 0x1e1441882ad177d))) (q (q (w 0xc45480070702 0x139402788930052 0x22fa076c027002e 0x1aa403d89ef0aa2) (w 0x13c44982c103ae 0x1a9c2ba8027002e 0xda2086c61504ce 0x1b4c3cc89fb0006)) (q (w 0x1854086805f02ae 0x2ac07688d104ce 0x21ec47680ef08e2 0x7c4848907035e) (w 0xac2ba808f00f2 0x1a9c4968b85008a 0x42445f40038a12 0x99c2b7864d00f6)))) (q (q (q (w 0x5c47f86af0afe 0x27da055c893170a 0x2ac32b89091786 0x224c16087c70c4e) (w 0x6bc43d804f09ce 0x23e42628027002e 0x2e1447680450006 0x13e28486a7125a)) (q (w 0x31c435785ad0385 0x1f1c5b68211191a 0x9c01581571f76 0x2ac02f804e8157) (w 0x1a9c5c28017125a 0x38c454404f8a12 0x3e544848bc30afe 0x185432688ff0c4e))) (q (q (w 0x103464687470f8e 0x5c0d7887b009e 0x1424353892d170a 0xc47c84c50056) (w 0x2e1428480b911da 0x13e001802b0d4e 0x224c055c18b1899 0x2b1435488bf0582)) (q (w 0x2344300828b1022 0x17242e1890311fe 0x6bc43d8b85009e 0x1e448385090d4e) (w 0x23b400188f9098a 0xeb46b28772809f 0x2b1420d821f04a2 0x20445558f251fc2))))) (q (q (q (q (w 0x26540f687e10ff6 0x17242e1890311fe 0x2e6480858110c2 0x11fc688828714f5) (w 0x16044818c8d07fa 0xe644d1812881c7 0x224c45f8169165a 0xb041688cd3021e)) (q (w 0x1f8440886a90572 0x23fc480801703da 0xac00b80e304ce 0x224a071cba51202) (w 0x209c39e82731a76 0x57445f834114d2 0x3b62c0801704ce 0x3444144828701e1))) (q (q (w 0x240c64683fd08fe 0x160405c80e301da 0x13140278901174a 0x21ec494800311f2) (w 0x1a9c5c28017035e 0x241c01581f10a12 0xe476886100f2 0x378c13982c10119)) (q (w 0x6040bf88ff1126 0x2e447c404f82d2 0x1f94161408d8aea 0x25c434b87350f12) (w 0x13c306860b0e56 0x224c2bf82730582 0x4bc0c0817f11fe 0x386c0af404f82d2)))) (q (q (q (w 0x12f205cc0670246 0x6b405182410626 0xbb42e940e38332 0x13c05c802901c6) (w 0x218400b81af10f6 0x33c20683fd11da 0x1424208802d00ce 0x1a9c5c2892d0006)) (q (w 0xbb476d82b2809f 0x294070804a81c7 0x3aec2e4890281c3 0x49c05088bf038a) (w 0x131c57240ed802e 0x3df440889f90f22 0x3d417f832d117e 0x3847f380ed16ea))) (q (q (w 0x38c44982730582 0x2e401488ff0afe 0x5c04a8165006e 0xda2014c067019e) (w 0xbfc07a8117089e 0x4fc5ba8ecb0126 0x1c1238a048127 0x3aec48188a919a6)) (q (w 0x3ac45f8fe905a2 0x24c08e81270142 0x1e7c52e40938d6a 0x22fc44988a9000e) (w 0x3c1c176811d01d6 0x5c04980a9014a 0xb4033804f0052 0x2e144948411081a)))))) (q (q (q (q (q (w 0x218402281af10f6 0x23b428486a7125a 0x42c44940298006 0x9cc471404f8566) (w 0xbfc17688bf1126 0x2bb437640938572 0x180414587a30fc2 0x2640b7890311a2)) (q (w 0x5c0e2804f0b92 0x23fc049857f0d6a 0x204138404f809a 0x224c0c180351632) (w 0x283c3f0879104e6 0x1314049804f02d2 0x23fc077857f11f2 0x11b41fd87470836))) (q (q (w 0x13400b816500be 0x13e2738067005a 0x6c41ed832d00b9 0xd463b81250ece) (w 0x24c47188bf0866 0x5f444982730582 0x5c353818102fe 0x17600684e7009a)) (q (w 0x131421c8c850ff9 0x240c47c8d2b0c02 0x17242ba8dd5161e 0x1a9c2198c771712) (w 0x15fc2ce800d002e 0x71c3fd8c10801b 0x18044548093000e 0x125424489031a56)))) (q (q (q (w 0x170c22f84b1096a 0x13c02e800d11fe 0x139c0268067005a 0x5c0d7887b0052) (w 0x24b44308045170a 0xc47685090d4e 0xa617f829a801b 0x1a9c496800d17bd)) (q (w 0x172425a845e801b 0x2aac59188fe809b 0x23463b841b0732 0x204435482c11126) (w 0x2e940f6828d0fc2 0x21ec4948079120e 0x240c0068901035e 0x139c033802d009a))) (q (q (w 0x1145c280170006 0x1424353892d10c2 0x27646a48bde809f 0x22fc16886a91022) (w 0xb40268903009e 0x6bc43d84e700ce 0x24040018b85002e 0x24b44308045001a)) (q (w 0x240a026c5090d4e 0x79c354404f9a22 0x2a476d817f038a 0x1762e4801705da) (w 0x1744a68c371125 0x131434f8907174a 0x13c2e4808f11f2 0x19c01488bf05a2))))) (q (q (q (q (w 0xff4208840d005a 0x344808581009a 0x142443080450006 0x21ec4768b85125a) (w 0x582001c6a7035e 0x1ca40d2400d85aa 0x2da439989630eea 0x1c840ad8155194e)) (q (w 0x205c4fa89d913f2 0x10d448386a91022 0x54433382d5012a 0x21ec284892d170a) (w 0x1a7c00186a7035e 0x2f7a014c6a7125a 0x54434985950c02 0x24b443d82d51482))) (q (q (w 0x240c00181af0d4e 0x14f42a640458052 0x1804561800d0b36 0x29040228079120e) (w 0x21ec16a892d02a2 0x240c00186a7035e 0x1a6c4ba40038052 0x28d42e2890109e2)) (q (w 0x2af2014c3310abe 0x240c430824f150a 0x1162af85b90b82 0xc5c31880a70259) (w 0x1a5c28c88210e7e 0x10e448189cf1006 0x2c5434e802910f6 0x23e4262804511fe)))) (q (q (q (w 0xcc4476855f003e 0x1b1a014c8bf1152 0xa45e180250b82 0x192012c55f1152) (w 0x2f0a014c6e90752 0x157c01280290b4a 0x157c0148bc2804b 0x289470140458b4a)) (q (w 0x20346188060809b 0x3084026404f9852 0x13c3688bc30abe 0x20843c583750d4e) (w 0x942d8869b1aa2 0x1ad47068627180a 0x11431c88bf1152 0xaec03a8826809b))) (q (q (w 0x218417d887b0ffa 0x158444987c504f6 0x196c04388ff098a 0x1b9457988f906e2) (w 0x134484801f0dd2 0x942af88ed1206 0x11445483310c72 0x1762027c901117e)) (q (w 0x147c27a405d805e 0x224c19885810906 0x22fc2af86e91b76 0x7402288a90c72) (w 0x7c47c804f0bae 0x1140268908808b 0x2e945818dea808b 0x1a6c3c0821d1bbe))))))) (q (q (q (q (q (q (w 0xc3c6f8804d8bae 0x1145e18ea90d3a 0xa4454404f8abe 0x13e2af8bc3009e) (w 0x13e02785d700a9 0x13670182750099 0x1a7443d8ba51ab5 0x13c43085d7117e)) (q (w 0x1e142fa8dfc809f 0x5a46188d9f0c1e 0xbdc1878c73037a 0x224c34e887b0576) (w 0x28d44848bc3004a 0x1142af804f1202 0x110c17b4025917e 0x28d45e1869d0452))) (q (q (w 0x62441840618abe 0x9413d86271fbe 0xc3c1ba80611126 0x28d45e18909117e) (w 0x13c48080450abe 0x240451a8bc30b4e 0x962af8045009e 0x1a6c036844300a9)) (q (w 0x7c01286b50e0e 0x13e17788a8808b 0x18600f89090b4a 0x31cc02a4045808a) (w 0x15b43c28d9102d2 0x171c17b869d10f6 0x22a4022889300c2 0x7c38389090b4a)))) (q (q (q (w 0x11601288bf0d6a 0x23e428b85810a39 0x1145e186f5003a 0x9cc6968901004a) (w 0xd0431888290fda 0x22fc481887b0bf2 0x18c48086f5003a 0x1145e1819f1126)) (q (w 0x168a030c69d004a 0x1cf404f8279083e 0x2a6c262856500ee 0x278c251814b11da) (w 0x20a412487d90ffe 0x18044a78341104e 0x15fc34e890310f6 0x945e186f5117e))) (q (q (w 0x23fc0cd804511f2 0x3942be406180c2 0x9437a85b480cb 0x2f0c45f806110c2) (w 0x2e6c35c4025808a 0x1f6c4ce88290342 0x1a7443d8ad70faa 0x157c480805510c2)) (q (w 0x240c30086d11786 0x1a7402e806c808b 0x20bc4848bc3085e 0x15634d80250abe) (w 0x1344544045808a 0x15448087010052 0x242400f80250abe 0x1b4400d8bc28053))))) (q (q (q (q (w 0x6e34d80550052 0x2084184871f10f5 0x160434d8ddf15a6 0x1544808903003e) (w 0x242437b83c71152 0x942af801b008a 0x16e402c401b8d3a 0x8e40db40258dea)) (q (w 0x16c42d78429097a 0x2802014c01f0cae 0x165a022c2b30236 0x67c036404d8812) (w 0x3e007832480ab 0x1664df84d90355 0x13e2178055009d 0x2184349802f09bd))) (q (q (w 0x25d430083551a86 0x133c35a887b11a2 0x14fc28a8667119a 0x23fa02ac69d0da2) (w 0x8b452d886100c6 0x199c46684cf008e 0x11c01788d080bb 0x218441387d900ba)) (q (w 0x1ad443d822d129e 0xbe45f8667099e 0x2c5c119858f0bc5 0x22fc1bd82730576) (w 0x224a02ec69d10f6 0x24243b5805d0a42 0x40c10b878480bb 0x24bc04485cd1152)))) (q (q (q (w 0x1743b586f5004a 0x1a7443d802f1206 0x96267830b099e 0x51c7368dc91415) (w 0xbe26a86f705d6 0x67421786171151 0x1b4402a88d111f2 0x272448189610d6a)) (q (w 0x17626780470faa 0xcdc2ee83951151 0x1a746ef887b0d7e 0x72c02e8909003e) (w 0x1f6c4ce8829134e 0x240c00e80470faa 0x2e944808025099e 0x23fc4b48908803b))) (q (q (w 0x30bc2dc8893073e 0x2d6c31b887b10c2 0x9400e87010d3a 0x763b5890112c2) (w 0x22a400f81a90d8d 0x25842678be5085e 0x24241e68be4808f 0x240c02388f900aa)) (q (w 0x11e267801d004a 0x9446683cd0a05 0x10f4332401d803a 0x3c840a883bd0afe) (w 0x218415e827311fe 0x2d6c70188930b72 0x12fc3b584210c6e 0x25d44b088cd11f2)))))) (q (q (q (q (q (w 0x940238701099e 0x176c036401d803a 0xc0c0238701003a 0x76267802512c2) (w 0x20c45b58c67117d 0x1a74454887b042e 0x7400f842f1212 0x100a012c4cf0036)) (q (w 0xdc41bd889305e2 0x22fc04b89091972 0x3b8c34e8b9510f6 0x742e2802511f2) (w 0xf9c38a402591da 0x1cec13c82b11db6 0x10ec39e82f10c42 0x209c44981130c82))) (q (q (w 0x22a41b8837f06fa 0x32e452b849f0976 0x2e5445f8dff0682 0x23e4574801b003a) (w 0x23b4267806d1bbe 0x23fc2bf8e030da2 0x189c2cc4047804a 0x1efc5ca8047117e)) (q (w 0x377c00d801d1c06 0x11e01284cf00da 0xbc41a0825f1125 0x2e0c35988bf10c2) (w 0x380c2bf87bf172a 0x23fc02389090dea 0x17142678ae9004a 0x14c44304025803a)))) (q (q (q (w 0x15fc10d825f1212 0x1bd435940478682 0x11c44982f10a42 0x23fc7018b95117e) (w 0x22fa023c5c509ae 0x1acc43082eb059a 0x1b46ef8e031666 0x9426785c509ae)) (q (w 0x1c341d74055803a 0xcf42008151029e 0x1df439184dd093a 0x20ac13b82790f86) (w 0xb3c52b838d104e 0x15438088bf0682 0x211c6ef8e030cce 0x23e425f8047130a))) (q (q (w 0x133c2e284d700da 0x15634e801d004a 0xafc3808b5f12f1 0x200c1a08779117e) (w 0x15444982730b52 0x23e425f8047108e 0x135c03688ff0afe 0x942e284cf1c06)) (q (w 0x1a743fe4025803a 0x13c22c883113b2 0x10bc48186010036 0x9400f8909099e) (w 0x72023c01d06de 0x18c014404f86de 0x1a745f0887a8053 0x224c01489010b02))))) (q (q (q (q (w 0x944818601003a 0x11c6ef88f9097e 0xbac4b54029899e 0x21ec430822d117e) (w 0x240c014869d0c76 0x4e44844029804a 0x240c027801b0052 0xa602388f9004a)) (q (w 0x1cea017c02f1151 0xaac18e85230162 0x1fec3ec87570e2a 0x9dc13c84010fc2) (w 0xa2c41388210492 0x253c1a08deb1a86 0x141c42383b3117e 0x15fc30088ed0036))) (q (q (w 0x6e25f80251206 0xfa45de8aa309dd 0x218459984370dee 0x21ec3ec877d1462) (w 0x22fc19b802e808f 0x11c413894f0d7e 0x74267887b0036 0x6e01289030c02)) (q (w 0x23e42678ddf0d3a 0x19b412687b4805f 0xc743ac84b315ea 0x2a6c3ff870d0f7a) (w 0x9f413f80c90fb2 0x209c4148401080e 0x22fc35c8d431bd6 0x15fc300801d086a)))) (q (q (q (w 0x2182023c0251206 0x1bdc43d823716be 0xbc44980470d3a 0x23e46ef857f097e) (w 0xa403688ff11a2 0x180400e84cf0d6a 0x224a014c0251206 0x180443d801b046e)) (q (w 0x23442e588611206 0x15fc6ef80250d6a 0x1b447c84bf11fe 0x133c00e80290b7e) (w 0x34c05a401b8d3a 0x814345401d8072 0x47c39540258bda 0x54c0a5870d0ee2))) (q (q (w 0x164c0298a7507fe 0x28c42bf882b0e46 0x1df472982cf0fb2 0x2dda014c341104e) (w 0xc43ba402f85fe 0x1aa44ac8d5e808f 0xa8a027c2d902e2 0x30a029c17706ee)) (q (w 0x2c2c58440559dd6 0x186325868880bb 0xa031cdbb19c9 0x1941914067977a) (w 0x15fc2bc852e80db 0x78c05b803480eb 0x1e61398c9280ef 0xcaa043c2e90805)))))))) (q (q (q (q (q (w 0x226065806580ca 0x2eec18a816900e5 0xdcc13d83311622 0x203c4ab88110eee) (w 0x82a039c81b0e46 0x394004408d8d46 0x1be468f81308013 0x23c2338bbc811f)) (q (w 0x24e001808f8df2 0xb2a04bc6f30795 0x2ef204cc6f31a3a 0x9e438a40a19a3a) (w 0x29e6dd8414814b 0x1d2c13d8001007d 0xc3426d8a768003 0x6c46e403f8336))) (q (q (w 0x22fa00dc699120e 0x2a635d887b0682 0x1960a080651699 0x23e200dc69b0035) (w 0x18645de40b1803e 0x28404c40b78dca 0x78c1d0806a8133 0x28600d840e80d7)) (q (w 0x17aa025c05b0095 0x299202dc5ed00ee 0x248c15882b70572 0xcaa03bc01b0c4e) (w 0x31aa004c3230012 0x7c47c88e70416 0x7a4013857c8173 0x6c4964027829a)))) (q (q (q (w 0x1f942d088fe8187 0x32e58186a9102e 0x2442067c01b1209 0x1aa4067407780ee) (w 0x2e94054882713de 0x61c15c8e7900ee 0xe9415882e1056e 0x2ef40ac40778922)) (q (w 0x5fc03b80e18b16 0x1b203bc3a5056e 0x21fa013c14d004e 0x1fa42ef88650f9a) (w 0x1b658186a91022 0x33a4727823d0111 0x38e01983a5003e 0x139a020c2b90081))) (q (q (w 0x10c4663855b088e 0x17c051801f126e 0xc3419086a50016 0xcac1e8829901ca) (w 0x90411c8e790646 0xcc07180d1063e 0xe9415882b7003e 0x1dc0c9400b8036)) (q (w 0x2e00583a5056e 0x39e431380cb1209 0x5041958009022a 0xadc0b4801f0016) (w 0x6c1d282b10572 0xb7c0248ef88013 0x63c0c680e08017 0x17e00483a5056e))))) (q (q (q (q (w 0x3d5400f800b0e15 0x61c354881113ea 0xadc06782b10572 0x17c0a38009074a) (w 0x2e94054400b8036 0x19440338e7880bf 0x240c780cf0016 0x562004c3a5056e)) (q (w 0x194473c81191d56 0x234c20683fa8017 0x21342f0802908c2 0x245c4878883118e) (w 0xae44f787ed0d52 0x20a46a0808509ee 0x17c0518d9d104e 0x39e40e5823903be))) (q (q (w 0x38c32a80890df2 0x2c0c33383a5003e 0x2e00d8ba50016 0xd4040808b1709) (w 0x2435289070016 0x44401a400b8036 0x1946ce8299140e 0xe9400f8029804e)) (q (w 0x3674020890480cf 0x82c03380890472 0xe9400f800b0d46 0x1b2005c01b0012) (w 0xb7c0678ef9132a 0x3d54679870b1afa 0x77c0e580e30016 0x22411c8d9d0572)))) (q (q (w 0x6c00f8009074a 0x22411e8e790146 0x10600f8009074a 0x7c1d280090052) (w 0x20444fa80488053 0x51a024cd7d0d52 0x6c4d481190e16 0x10400580a10cc2)) (q (w 0x3be2033c3a50012 0x33c0338d7d0092 0x367415c800b1eaa 0x24020802700ca) (w 0x6c014801f074a 0x226c0e988c68013 0x5c01b1cee 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,4650225376860451096516206047551847865478529048),(1,1753209),(3,229256563482677),(4,1148556459149582519),(5,105565331324985),(6,544964695325745172),(7,7158192487895150117023),(8,7416460412427028340857),(9,89464975092337560468619289),(10,64473561576999749432685049346540142616),(13,249),(14,1270046982769172501),(15,2089179),(18,5192893617573557370556499038159016),(23,77378373745322217379700889),(24,222656339492894),(27,13020446739),(30,14943574136288721772588),(31,487325559393346328502659381616284395167785),(33,945878073062303178507988336680),(34,1004407732613603478),(35,167680758104094),(37,7158066370060938846358),(38,881511234578519723293373120548),(39,36573806365389781033361430),(40,8892235973167320187033),(41,93695551342177711003418671),(42,864783497633407033),(44,1032549590962364972152597585956),(45,1071986469458370715),(46,1153061708514386107),(47,1711496514147614845),(48,72846488553457669969150128),(49,1148557009375445175),(52,905329640121639065),(53,72846562340409222574235817),(55,77380144857966262361792681),(57,7647057737465812945945341368664119),(58,8458710699116307488826641302667292),(60,115463853326510728799494191),(61,4706088541220902511881684694409369),(62,9445881516150388089015),(63,72846340961481333786484887),(67,1040437629546848409),(70,138553096314973),(71,140203907539137),(72,132506655056073),(73,140203907358841),(75,1148557008972734657),(76,1148557008704299201),(77,33551196717980477080977436),(78,544971292999589929),(79,23576045938032805247467550),(82,1787965339506991138),(83,1148536114761867417),(84,1711473423597674604),(85,9408897941165001072793),(86,1153061708313125078),(88,2089050),(89,92367500042293),(91,1153061708313059511),(92,104581492371166678135586842),(93,76775645045663053290987715),(94,900822188176351290),(96,1148547663124029642),(97,1753300),(99,206721072414841),(100,218257487749171),(102,51509126458268619621345078602902077468),(103,120),(106,9445881516149851037879),(108,53175285961242823747539360430483111965),(115,1612350795918270511),(116,9445881514501993226455),(121,8892407133044515266747),(124,29231214808626033813761762493379106538569716686866),(125,210015244001311),(126,1040449724912836761),(127,8523364152534212223097),(128,7018411948854286449054533474811925),(131,122060220588056),(148,139653682085999),(150,105565600006207),(153,572017632728301606),(157,15237474504785585840163),(158,14462819373070820950046),(161,8560118007651766681736),(164,11363757365882918445097),(170,208915598319661),(172,14967029918),(173,7708197155790752938143221694242852),(174,72846340961473636802568345),(185,1612350795918204963),(208,1630372891680661578),(213,126034317106945981642252308),(217,11437846116896015368230),(218,115464222261397151128420383),(220,77078319276467674605420734),(222,9445818464107142906029),(246,1878069771271569461),(247,1116998272919437369),(251,229256563843149),(252,11363739314099469885459),(254,126941897095516477280682037),(257,51177793126404014430159200165374083108),(261,138553096568925),(268,12027664488512367419461),(272,115463336817676664395079716),(274,1711473424000327788),(276,139650057699387),(277,2072628),(283,3984938117768413618217),(293,96718677547956825762406441),(302,1040449724912951465),(320,16980181113),(321,16644735128),(325,126035128889809657284673589),(328,213312839983132),(329,1153061708111732919),(338,11437846116896015900694),(346,7932969250889076621465),(361,563016477834649641),(366,628943666177771384689799905450),(377,1878047777616207907),(387,1144019870952112191),(409,1148548761293119662),(419,1711436585461260333),(424,112163139592379),(427,1148550411634352315),(428,13355929156956256428111),(429,1085494518219350169),(432,1148544912935313583),(435,968380583385440407),(449,9445872506202152771771),(452,115463853326510728799469599),(453,13909408017268712341533),(459,1139541563380555949),(460,12953575607),(467,1153061708313059515),(472,126941897095547263807635509),(476,195719647174733),(482,6491123774564741343056225133461536),(484,1878141240735129653),(500,7933005280785607237785),(503,3121499),(505,129660910084843282132140099),(506,6247190154822971281194417232568344),(513,1040435979876753561),(514,1071984270166909123),(522,968378385771700377),(524,121510263587013),(546,8892389116999288594608),(552,1080981568514629744),(561,1058449279075770522),(565,1148549312391405783),(576,3431499767861364490268),(582,1058448729051619482),(584,869297544702009494),(592,563006582632587305),(594,13577312606038266601520),(595,64987179291726390381420702),(608,12953575611),(613,218259165700130),(625,9371900854832250650687),(629,1711496514147663997),(630,9372081002115880681535),(645,8855513644349353812142),(647,16108044397),(649,16644636824),(661,1720444884026400815),(662,1720444884227727407),(663,69293758047160790948467864244087668764),(675,1720444882751332383),(676,3431499767861028945948),(680,126941897095547263807578165),(684,544968543952085028),(696,115463853326546462927396895),(700,14094924830806597451855),(708,1058473471284469929),(710,968380035039142041),(712,1044962121572991129),(719,115463336817676664797782057),(725,1711436583984865309),(744,93096438452057718848446517),(755,4686017992405652463672),(756,1071983718397567145),(760,4612231004564197171256),(766,117582129842010983993188398),(770,1603343596663513133),(772,69822882502625414641688712),(781,139104396091548),(782,968376736571383961),(784,1071985916682657955),(785,4612231004014105788445),(791,138550612820052),(796,16107151469),(802,945824577541351404649922805790),(815,71334150498142738969821340),(824,13423255673),(838,9445818464106941317296),(902,213859441066002),(904,216058464321554),(906,218257487577106),(907,14027415752),(909,224855362748446),(912,3481897),(913,3547457),(917,213310356422684),(918,167680623869980),(919,217708402933788),(921,222656205258780),(923,213860246470686),(924,7416460405278793474198),(925,217708537167902),(926,231453774987314),(928,3505286745255513014302),(932,3186971),(933,210015244378174),(948,3219755),(955,3416379),(957,1085498367852109997),(958,3449141),(966,3416411),(968,229254751731762),(981,3252549),(985,3187019),(997,191869879681052),(998,544994935116832809),(1000,1071983719337238694),(1003,103366643802266),(1006,623996741687014832859635843196),(1010,3481959),(1012,3416427),(1017,37480832969676653955743772),(1020,9372081028507381481530),(1022,1711470125062791276),(1023,3481969),(1025,227055728476210),(1029,1080995317913796767),(1041,1878059875398467634),(1052,869295344739139734),(1128,139654890127590),(1177,864791195288543289),(1185,215509513912350),(1186,2877989338365145890834),(1190,1711436585125814325),(1192,1720444884026351671),(1194,139104127639708),(1195,3383607),(1197,4464621033075992297528),(1201,216059135492124),(1204,38387342839913744695730217),(1209,136354341748934),(1217,1148548761293119647),(1219,4464382312605236477972),(1221,1148557009375576286),(1223,17114325179),(1226,128658296414319),(1236,140203773452446),(1245,127008023060630),(1247,195719982514212),(1252,3383679),(1253,4686017992406457630776),(1257,1148524020133961878),(1260,3416445),(1265,1603350194404778020),(1266,25569468472),(1267,544992184458739750),(1269,572023680512041015),(1271,3449209),(1274,3416421),(1275,572023680512278584),(1276,3416373),(1278,210015244394575),(1289,1612358493171146822),(1296,11363446581224343371796),(1300,1711436585461358651),(1301,77380144857966262831407275),(1303,1720444882952658999),(1308,27918278712),(1311,130857387474983),(1313,1148550411634417830),(1329,986394983572717723),(1332,208915598762044),(1333,195720251088973),(1342,572015983460925502),(1347,1720444884228071518),(1348,196825936879654),(1349,1697926885688533062),(1352,11363464596172608708628),(1354,1612349146650828835),(1356,881506398875245757379910189092),(1365,1612350796187099206),(1367,122060220653742),(1368,563016480049299512),(1369,563016481123303480),(1377,563016481458847800),(1378,206716306726965),(1386,1148557008100139191),(1389,1720444884026400827),(1395,1657393389933281360),(1421,9371950397727291424942),(1426,1040435979876753577),(1427,107606351922296704683540516),(1432,118209782333591),(1436,1071985916682657967),(1437,1071985916682657950),(1440,3431499767861029085228),(1441,1058450378654703779),(1442,1720444883825385566),(1447,12080996517),(1450,1058450378654703791),(1452,22971951976621062603735068),(1456,13422764117),(1458,11437481256048577101871),(1462,132507057873052),(1481,1720444882952609847),(1483,1058448727910678691),(1484,1085498367583789254),(1490,15704498285),(1493,8892402629444485013660),(1499,819747501359702073),(1500,109411956125732189210689578),(1502,140202699579566),(1504,11437260581316170539046),(1509,864790095776915513),(1518,38386272807148185243189276),(1528,968380035508920473),(1530,122060220588185),(1532,1040449724912951449),(1533,1693459025088544889),(1538,131956831412335),(1539,1085496718383702214),(1540,1085496718316462281),(1542,1603340845535633449),(1545,10921224623563372568612),(1548,11363577187812761837597),(1558,968380035106267289),(1560,102266125508775),(1565,208915598368813),(1578,1062978720179380382),(1579,1040432681274646678),(1587,1720444882952659003),(1592,1080991467408244872),(1594,1720444883556851791),(1596,11363464596172608577555),(1602,209463542431794),(1607,26106159122),(1608,1062978720179380399),(1609,115463853326510728799469615),(1613,1139516821349032106),(1619,14021128846211247677481),(1620,1720444880804896791),(1621,104576178997238185388007450),(1622,1751970081485447198),(1626,115457101651563058035015710),(1629,1148547110146531482),(1634,1148550411634155686),(1639,1711436583985127484),(1640,1878054926387961875),(1646,968380035307593881),(1648,1080969476504428716),(1649,8191322751511396016295),(1654,195717969240100),(1655,1720444883825385534),(1658,1720444882751307807),(1660,10920765256401179451430),(1665,1040437629345521833),(1673,11363685296194319745077),(1681,132506654728361),(1684,112162871140533),(1690,1071986469458469059),(1692,107605761446326966176481300),(1696,968380584794800279),(1701,11806407135271785529389),(1704,1711436585125814331),(1705,1720444883556638767),(1707,1720444884227645487),(1711,93696215424967663082061846),(1719,206716306726953),(1722,11216124833512066236456),(1725,1720571878760570927),(1734,1071986469458370723),(1741,968374537346662553),(1757,17114325175),(1777,195720318345284),(1784,102266796671027),(1789,68623971425746554798507030023783464990),(1818,210564597424183),(1822,119860459299015),(1829,126456051343399),(1830,9372026958920352137279),(1844,132507192090782),(1845,7896071247043240837177),(1848,139101912670395),(1852,1148548761762881719),(1856,14228717689),(1857,855784546662473897),(1864,140203236450487),(1874,100067638714425),(1880,5030517960476306921193488325591202),(1886,563016481458626613),(1892,544996034964029478),(1894,9371810785588482990238),(1928,1135006073419169829),(1938,1612349146919657510),(1943,16644751560),(1959,129758144225455),(1966,139650460450984),(1967,1711499815500619836),(1982,206716306726967),(1993,105015911309486),(2037,14020390289414376366172),(2044,1040435979876753583)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2438909 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x2b2013c093117d 0x1bc4326898b01d2 0x9c06740298c22 0x2ef43708b54804f) (w 0x12600180ce8083 0x19344c1898f1675 0x354445440658092 0x1b600d828280cf)) (q (w 0x211c03382db13c9 0x19400d8905120e 0x1de01480270bea 0x241a040cf7d1125) (w 0x20440889d9044a 0x36ec15b40898776 0x13f471e85f31862 0x241400f8089010a))) (q (q (w 0xa4013864d00ee 0x19430a86130bea 0x2fea032c0490036 0x52443d40778ce2) (w 0x27e433888a910c2 0xeec48380771022 0x9c5218cc5120a 0x1bb203bc01b0052)) (q (w 0x21ea044cbbd19c6 0x3cba050c8a90792 0x2e642de81910112 0x5040158e3d180e) (w 0x7c03b8c310472 0x194060864d0bda 0xccc024402b8036 0x194326802b1922)))) (q (q (q (w 0x2ef455786ec8057 0x1947a740778c9a 0x1cc449408980ee 0x241449986a91152) (w 0x1ce00d83bb0fba 0x236014801f0119 0x22a443082d310f5 0x23400d8905120e)) (q (w 0x274435408d8052 0x27600d89231166 0x27bc5fd85d11161 0x2747f588270efa) (w 0x17c2051c01b0776 0x220c44288711796 0x28e00d83bb0146 0x241c45482db0be1))) (q (q (w 0x28c20a8847120a 0x9c0148073011a 0x193404480770056 0x1dc0448b390036) (w 0xfbc29240738c9a 0x17bc05786bd08c2 0x1040f18cbb065a 0x1de00f88f9177a)) (q (w 0x193473c806b1779 0x2b1443d408980e6 0x23648380a11022 0x6c14183e91d01) (w 0x23435183bb0147 0x1e4425f862e811b 0x15fc459889d04f6 0x23e4040881111fe))))) (q (q (q (q (w 0x1cc067808d003e 0x2b601480270056 0x1dd41df805304a5 0xf4198827b058e) (w 0x1834454812d1126 0x1c8c47f80ad00ce 0x203c40d89d912ae 0x7c47c80811022)) (q (w 0x33c046819b0776 0xa4013802b00e6 0x28451c40678cce 0x6c1dd81ef120e) (w 0xa4013808d00ce 0x191a033c0cf00e6 0x5d454a89e7095a 0x1f943c880530996))) (q (q (w 0x1aa44078957102e 0x1044c786ec80a7 0x1fdc0294041865a 0x344c139803d0e5e) (w 0x150c2a0887b0c1a 0x1b442eb80410d7a 0x23e44ec80a913f2 0x224c47f83bb003e)) (q (w 0x28e400d83bb03de 0xeec33381ef120e 0x33c0158029004e 0x1934033808900ba) (w 0x27bc040402b8036 0x2bc03b80b90f92 0xd43768cbb0abe 0x7c1058983131e)))) (q (q (q (w 0x17406780270052 0x193403280670112 0x2414001802b0d46 0x6c2e7401f8036) (w 0xa600d85d4804f 0x1a92015c01b0e15 0x6c382403d8036 0x14e00d830c8083)) (q (w 0x3ac202ec01b0a25 0x6c0dc40658036 0x1ce00d897280cf 0x12a00dc01b007d) (w 0x4d407c403f86ce 0x50c6708b248097 0x23e203bc1870c12 0xb4445f40818a76))) (q (q (w 0x170c03b408990f6 0x21462b4017802e 0x904285407785da 0x28637c80d4811b) (w 0x572043c399010d 0x28c06140ad8b86 0x1e616080788147 0x23e2057c46f11f1)) (q (w 0x15cc47c40b988e2 0x32e2a988f88183 0x23e2062c0c511f1 0x155447c40bf817e) (w 0x35653188f881a3 0x23e2070c53511f1 0x14e447c40e38a66 0x2ee21680ba81cb)))))) (q (q (q (q (q (w 0x95a074c27707e9 0x8fc20a40438086 0x321466740eb9b36 0x1f403140ed897e) (w 0x5cc38d40638de2 0x108c3d687b10e22 0xa9c4d48a3e80fb 0x1cba038c0710106)) (q (w 0x30401a40ef8996 0x3d637f838281e3 0xe840c78053055d 0x197c01a40f99a46) (w 0x3440658b4f018a 0xd4c07a8c9b064a 0x2fd406140f58d42 0x38e23080e28207))) (q (q (w 0xe6c05b808d0569 0x382046c6f315aa 0x2cc415840b781aa 0x1ea085cff90213) (w 0x17241358241015a 0x3f4001405180a2 0xbe1b2802e80f7 0x33a056c0830e71)) (q (w 0x18d4128410d9d4a 0x186c37f802e821f 0x1fc27d402f84d6 0x144037407f8b22) (w 0xb6057802c80a3 0x17aa037c5eb0ef6 0x18d409e402d805a 0xd41a8800e8223)))) (q (q (q (w 0x17ac05c80af0982 0x2b2089cc911b1a 0x12dc03040ad824a 0x5dc0994061888a) (w 0x17aa08ac3870c86 0x2eac06a41178172 0x224a06ac0bf022e 0x242445f812913d6)) (q (w 0x46e34a85268233 0x240447f8bb91205 0x5e1768016823b 0x35606a80c51cd1) (w 0x1a32072c0af01ca 0x9dc052411f84c2 0xb64aa802c814b 0x378a091c1511825))) (q (q (w 0x1cdc4b18291080e 0x35d41e041259286 0x54402c41278786 0x31d4296809e80b3) (w 0x324c322412b8a8e 0x4b64e489570a8e 0x2a6200dc0850035 0x3a02097c7d50ef2)) (q (w 0x28c430413181fa 0x1aa416c81190267 0x4cc4494135917e 0x6ca099cf7d1ade) (w 0x1f445b041398d42 0x255c001813902d2 0x224c1bd8f7d101e 0x189c34f88dd117e))))) (q (q (q (q (w 0x54411541399212 0x35bc40b87210346 0x5a443082d9049e 0xc74087d10bd2) (w 0x240c34f88bf0272 0x5c44941398c4e 0x35bc7be884710c2 0x237445f85111d02)) (q (w 0x4f612e88cc802f 0x224c0018511020d 0x1b5c36a837b0abe 0x5c40789c90272) (w 0x242434f88dd117e 0x3843eb80f0802f 0xb4068835d017e 0x15c0d5402d872e))) (q (q (w 0xdec3a081250256 0x1b54282860506fe 0x15fc76489cb0af2 0x301443d852d05e6) (w 0x1f9446e890311fe 0x27d440789c9102e 0x1a8404486a91022 0x22fc34f8909002e)) (q (w 0x2fd40364017819e 0x4144078957054a 0x157c31e863f0e82 0x4f4029405789d2) (w 0x224c5fa810b0a1a 0x15c36b837106f6 0x272446e88bf0abe 0x1a8404486a9101e)))) (q (q (q (w 0x15e001869f1202 0x1ce53e841b00e5 0x2242558a8b0d51 0xdfc1be86a10e82) (w 0x13a402b88ff00e6 0x1a7c45f89010006 0x3e459840578abe 0x2f2039cbf509f6)) (q (w 0x1ce039806d17f2 0x2140b48a890a01 0x143421240bd9b36 0x324200846507e6) (w 0x160440888190f22 0x4c443040c9897e 0x3242888d6f108e 0x3262ce88ed11ba))) (q (q (w 0x218207cc0ff00d9 0x324449407780ee 0x1c6c39d87b101f2 0x22fc2b485670c7e) (w 0x211a064c56311da 0x1de2888d6f00ee 0x272456d86a100e5 0x27ac4498077101e)) (q (w 0x22fc2af80170192 0x23b434f88dd1202 0x6a039c0570ac6 0xdc404f82b70d42) (w 0x33bc6a98169026e 0x208c3f289c91e4a 0x4d44088817101e 0x23fc094811913d6))))))) (q (q (q (q (q (q (w 0x237447684bf00e6 0x158c2b488bf1202 0x6e34f80570ace 0x1a7c44980f90005) (w 0x23fc40789c9145e 0x240440789c9168a 0x4ca00dc8bf0036 0x6e45f801b0d3e)) (q (w 0x2f402bc0eb01e1 0x33c00d890880e7 0x1de1c48cb48037 0x1ba04fc9c912ae) (w 0x45c6c680b701a2 0x1b5c36c86270abe 0x24244498e350c22 0x24241bd801b002e))) (q (q (w 0x27c407406f9126 0x9ec47f8f7d022a 0xb1c1bd806f1152 0x13a46048893117e) (w 0x1a7c74080c31212 0xc92037c01b002e 0x27e2468e711f26 0x35404f80cb01c9)) (q (w 0x15c081409f8c22 0x1b406180a30452 0x1bc04f869f1152 0x15e06780170036) (w 0x4b2037c9ef018d 0x204440787910afe 0x12fc1398f7d06f6 0x22fc46e889310f6)))) (q (q (q (w 0x242408685d70cce 0xb1c45f409f819e 0x1a8404f40b79126 0x15c00b801b0d3e) (w 0x218402c88fe80af 0x20444fa88dd10f6 0x28c45f8bfb00b3 0x1a7c74080c31812)) (q (w 0x1a8402b80170036 0x1c427e4017819e 0x255c2bf88ff0856 0x1aa4408880f0f22) (w 0x224c13988dd097e 0x1a7c03680c31d02 0x22400b887b0162 0x164354401b8d42))) (q (q (w 0x30c45f80a31d22 0x1a8434f80890036 0x38a00bc0cf002e 0x6e54381a10abe) (w 0xfea02bc803025d 0xd202cc0b90176 0x1b2038c0e1018a 0xfc403e409f8d3e)) (q (w 0x284c3c88cd10af2 0x143407e88ff0afe 0x13a434f88dd1d02 0x9cc40b87e51022) (w 0x255c4e4887b0ae2 0x27c00186a9101e 0x2e6008828080fb 0x1f600b809f00fa))))) (q (q (q (q (w 0x224a038c0f100e1 0x2e4086407d80fa 0x5c04f807d0177 0x3034220801480fb) (w 0xa4401181a70cda 0x36c3c9834b03f6 0x54400687370ab2 0xeec35a82730ae2)) (q (w 0x1ffc40889f5002e 0x355c4ab88170e42 0x56354880f1392 0x80a011c0b9002d) (w 0x18cc4fe895b0c06 0x21ec1398151002a 0x1ad444988610046 0xc3c04a80170776))) (q (q (w 0x203c4e4881113f2 0x2ec04f807d0d52 0x56481809f002e 0xe044a884e90001) (w 0x224c45480030712 0x204440789c912ae 0x540868df10d52 0x6350809f012a)) (q (w 0x22a400b8cdd0005 0x20e200ac001013e 0x3a04011c085015a 0x1a7c00a82290186) (w 0x1a8404f8001002e 0x561cc84028003 0x242203ec3990215 0x26400140018002)))) (q (q (q (w 0x73204cc001002e 0x1eb43b489631832 0x29ac5558a950432 0x378c3028359023a) (w 0x143c480899501ce 0x1f843ea87790fd6 0x200c39e84e9012e 0x15fc001850d0f22)) (q (w 0x237447f8273097e 0x5c43d80b11126 0x1a7c04c810d0002 0xa4c00140979206) (w 0x5c00080970de6 0x564046809e815b 0xe6c373880b15aa 0x43798099012e))) (q (q (w 0x1a84000c0ad002e 0x23c00b408d819e 0x8e0118050811f 0xbc0118e81019d) (w 0x5c04686ff00da 0x8e34f80c30d3e 0x214174804517e1 0x22a2017c06d0206)) (q (w 0x3d72022c9090166 0x23402480630046 0x14466e809e80a3 0x12635080170092) (w 0xc3c2cb84070405 0x8dc02287d50ef2 0xeec35a857f1006 0x4047810d002e)))))) (q (q (q (q (q (w 0x9cc011886102a2 0x12fc43d80491126 0x160402b405191ba 0xc9202bc4bf02a2) (w 0x192c1a9805b0982 0x15c4808611008a 0x2374139805111fe 0x8c430889310f6)) (q (w 0x23c00b8049021a 0xd6c74040458002 0x114001405180da 0xc9405f861a808b) (w 0x3cc00b835301ea 0x23fa00bc017005a 0x218443d88dd12d2 0x3d72016c0231202))) (q (q (w 0x224c1ad802d002e 0x8c484806d1d02 0x402280b10092 0x6067869f0006) (w 0x1b400bc0111d01 0x635080008047 0xb603c859f10a9 0x11605f8b6d01a9)) (q (w 0xd2455880dd130d 0x15e32581128093 0x16e4238cdd1151 0x11a401c85690a51) (w 0x4483400d801a 0xf6000803c80c7 0x250c08889fd15cd 0x23613983891aae)))) (q (q (q (w 0xa5a047c7cb0a95 0x13204bc0dd01be 0x1407485850026 0x88412a81a302f6) (w 0x1eac430800582a2 0x1ccc397875f0eea 0x18c2d5860d0c16 0x27644fc87211392)) (q (w 0x204440b880f13ea 0x167401e84cf0d52 0x4e15083bb10f6 0x250c26585671bf5) (w 0x15642b8816b0d6e 0x27d40a880050346 0x272440b872113f2 0x258c2fd880f12ae))) (q (q (w 0x95439787ab0ebe 0x16ac30587330eea 0x1834354881113b2 0x18c0168861009b) (w 0x203c39089c912ae 0xeec3548013102e 0x21ec2ce803d099e 0xb604b808e8027)) (q (w 0x1cac656852b0bf9 0x2512047c5470fe6 0x148c1f5837d0ace 0x1a5413b811b0782) (w 0x165c01d80d301ae 0xcfc6898a91051e 0x27e44fa802d011e 0x206c39188110f1a))))) (q (q (q (q (w 0x1aa440789c90a8e 0x16dc69a8064805b 0xdc40b48b970c96 0x352c67c81671232) (w 0x21ac2fa81f10bfe 0x1c5201dc0011192 0x404293874d0072 0x34e434885850b06)) (q (w 0x1214243847d0b2e 0xec27640218042 0xb400088c91a96 0x1e3439087230042) (w 0x206c18789f513f2 0x1aa404e8811102e 0x247c4358f111192 0x4c43d803d099e))) (q (q (w 0x1e402640218002 0x27e44fa8859000a 0x255c4e488170e42 0x1ccc3ba875f101e) (w 0x27642d5872f0f56 0x183430586a91022 0x7434a8528805b 0x760a88a91051e)) (q (w 0x42c29484c510b9 0x25463c8053016a 0x7442a83c50242 0x250c2b389f70952) (w 0x151c2a8837106fa 0x1d24016834103fa 0x258c39587750ea6 0x272439185ab0e66)))) (q (q (q (w 0x27644fc878d000e 0x2044407881b13de 0x182c306859d0d52 0xf426780130042) (w 0x32ac4fb401390f6 0x28844a180390ace 0x8843488c8f0ae2 0x27e40a887cd000a)) (q (w 0x272440b87210f1a 0x258c4a6880f12ae 0x1ccc3ba875f0e56 0x27640aa872f0f56) (w 0x1aa440889f50a82 0x133c4308ab30a86 0xf400980630b3a 0xd2002c90910f6))) (q (q (w 0x1845d2400f801e 0x101400740138bea 0x130432585890c42 0x1ff419681ed1202) (w 0xc04880130d76 0x20444ec803d099e 0x14481826b0b7a 0x1142007c06310f6)) (q (w 0xbb415b80350116 0x39346488b25030e 0x7f47af85f506e2 0x22bc4628341129a) (w 0x24438b85ea8027 0x17d432586850006 0x16f402080a900be 0x2764003800f0026)))))))) (q (q (q (q (q (q (q (w 0x1443d881113de 0x2424354800100c6 0x3e6538860800b 0x17d45d280571151) (w 0x3c1a485488027 0x27640aa800f8d76 0x1aa4559881113ea 0x18c009801d899e)) (q (w 0x8a401e800510f6 0x348c07840139206 0xc048805d00fe 0x4c00289030b7a) (w 0x1a1c118826c8027 0x92010c5ed037a 0x842dd87171456 0x2e9432585ed0bd6))) (q (q (w 0x104031801d0bea 0x4c01e800510f6 0x27e40ad401d8002 0x54440889f513b2) (w 0x247c43388c50d52 0x4c43d803d003a 0x244001401d8002 0x3c4329811e8043)) (q (w 0x16f4001805d00fe 0x4c00280410042 0x164818001003a 0x2b9c3368151021d) (w 0x1eec3d584b3164e 0x1ccc4b1872f0eea 0x3af43008ac30a82 0x205c3ff89f50bce)))) (q (q (q (w 0x20444ec83470b56 0x3439b40138d52 0x33b43488693191e 0x1e340a887cd0442) (w 0x203c4e488170e42 0x1ecc354881113ea 0x181c2a08ab2801b 0x1cac0068860803b)) (q (w 0xd1c300801303da 0x7440889d90b56 0x224a006c6a90bce 0x1ff44b18d03011a) (w 0x1ffc4e48957068e 0x205c40788bf13b2 0x1aa400e85431022 0x3475e86011586))) (q (q (w 0x21ec01e84cf00c6 0x3c561400d800a 0x3401e84cf0c02 0x20444ec834713ea) (w 0x21ec00280630d52 0x10c2b88046801f 0x19b444986350c66 0x22fc2408d0315ce)) (q (w 0x180475e819b0ffa 0x255c35d8349068e 0x203c4ec87ff1392 0x2b0c3548811102e) (w 0x18c00784cf0c02 0xf443d8005001a 0x2d642528648800b 0x3639987f716ca))))) (q (q (q (q (w 0x9cc00680cd0cd5 0x160028908801b 0x2e9402f83570ff9 0x20444ec8903003e) (w 0x3e03180050d52 0x642009c7d10051 0x16c4202808706c2 0x7e401b8029108e)) (q (w 0x1f345938c8f086a 0x224a010c86102a2 0x840cd8d03001a 0x24041ca86571686) (w 0xcb43d588bf0ffa 0x1aec0f6872f0e56 0x180400e83470b56 0x1ffc4ab80631d7a))) (q (q (w 0x203c4fa89d913f2 0x199c3548811102e 0x167401e84cf001e 0x1443d80b10da2) (w 0x14bc5ee8cf4800b 0x30ec2bf857903ee 0xcec311400d93b2 0x205c3f28811001a)) (q (w 0x36354880f1392 0x183435d81ff0b29 0x1dd406c8ab0801f 0x35ec03a8031068a) (w 0x49a00ec57f0af2 0x3ec1bf838b0e5a 0x3c40d8723003a 0x7dc2bf89f513b2)))) (q (q (q (w 0x205c3f28d7b1022 0x76354880f1392 0x52c06f80ef1681 0xa2c4f186bb0772) (w 0x5544fa86011586 0x15fc354881113b2 0x9600288fe8043 0x124415b812310c1)) (q (w 0xf9c12a86211a82 0x3dc05287751cd2 0x199c03a872f0e66 0xe3c6bd81f70776) (w 0x9cc44980071152 0x14f424680708053 0xd242d58ab1008a 0x1c8413988930052))) (q (q (w 0x203c4e488170fca 0x15fc4fa89d9001e 0x1aa440880071152 0x7e41f6870c8053) (w 0xb60a8813b137e 0xb4430806b0069 0x39a444981d100b6 0x1cac07b85710ede)) (q (w 0x1243c880750e66 0x22a448080030052 0x255c4fc84cf03da 0x15fc4fa89d9001e) (w 0x35ec40881f7000e 0x205c3f2880f1392 0x21ec484803d0d52 0xec2003c063004a)))))) (q (q (q (q (q (w 0x27bc03a88bf06fe 0x203c4e488170fca 0x27642bf89f5001e 0x25a012c6a91022) (w 0x22fc558801d02a2 0x1aa440889f90692 0x44838667004a 0x23fc003890910f6)) (q (w 0x400288d1000a 0x241c0f68900800f 0xf426786a91022 0x4003801f10f6) (w 0x133c0108902800f 0x241c003887b007a 0x1600288ff0002 0xaa003c0010ab9))) (q (q (w 0x446840218002 0xa60008066804b 0x1fe2004c0010011 0x11ac01440018002) (w 0x33a014c3a7131e 0x1440614005800a 0x43415c8c2c8057 0x211a016c0050112)) (q (w 0x21ec016800505ae 0x160678003019e 0xb635c853f11b9 0x72018c6a30009) (w 0x445588b50cce 0x34039806c8003 0x1440b87e51152 0xc435488ff1212)))) (q (q (q (w 0x26c1df403580c6 0x30ec6338adb036a 0x15144ec89c90e46 0x2044407881b0716) (w 0xde19886a90be2 0xe243a0403991be 0x8e01880228077 0x1da01ec005006a)) (q (w 0x10644684e304f6 0x2e4c649874b0075 0xe0413d89c912ae 0x272465480748077) (w 0x205c407838b0fca 0x1aa4250804f1022 0x22ac45088890002 0xdc4454001860e))) (q (q (w 0x35ec00680410076 0x203c3f289c912ae 0xc427486a9102e 0x18c01e8001060e) (w 0xe4460400d806a 0xc1c0188001001a 0x601a8063007a 0xc5418b804b1781)) (q (w 0x255c391800f14d2 0x27d44ec877719a2 0x2044407881b0716 0xcc413d80ed0d52) (w 0x22d4465889f0afe 0xc4000891311d2 0xd4031803d060e 0x3604980018006))))) (q (q (q (q (w 0x1aa440889d909d5 0x18c000801f001a 0x3e0538004801b 0x22fa01ac0311d01) (w 0xde45489031452 0xc401680ab1749 0x140588011001e 0x20444ec8037006a)) (q (w 0x18c00680010d52 0x36018806c8003 0xc401580018002 0x4417a80148073) (w 0x600680050002 0x1aa440889d9006d 0xc474080390002 0x1a8c017400180c6))) (q (q (w 0x8c0024015800a 0x28a00ac003002a 0xbe00a80238062 0x3ac20a8b1b17e9) (w 0xc002800100aa 0x216a017c015005e 0x39ac28288bf05b2 0xe605b8000806f)) (q (w 0x4200ac015005e 0xc474080050b1a 0x21400140118006 0xbe002801513a6) (w 0x3400280690069 0xc40178016801b 0x2840014017800a 0x1f40138c70805f)))) (q (q (q (w 0xbc001808b094e 0x2edc4e980190572 0x40068017002a 0x5c02e400d800a) (w 0x5e011800d801a 0x5e00b800d0071 0x24cc018800f006d 0x3400a8001002e)) (q (w 0x36ec7418108801f 0xae400a8003000a 0x34007800b00aa 0x1a8c05140018002) (w 0x23fa005c0050022 0xac05b800d803a 0x32007c667117e 0x22fc00180b701fa))) (q (q (w 0x242433380110336 0x2e03180350016 0xb8c000861d0005 0x414297400d800a) (w 0x92c72588ff1abe 0x28bc1c5874b001e 0x1f9445f889306f6 0x203c4ab89c9102e)) (q (w 0x1aa4408881b0e46 0xc4006802b1266 0x18c48480110016 0xb403788268017) (w 0xc4007cba5001b 0x4400080090162 0x2e031800b003e 0x92002cd290009))))))) (q (q (q (w 0x9200ac00b0162 0x2400740178016 0xc400a80170052 0x4400580210002) (w 0x315428740098006 0x3fc001400f8bea 0xfa00ac0090062 0x2bc002800708c6)) (q (w 0x26ec20c808100b2 0xc03880c10106 0x143c0078c91018a 0x401880090bea) (w 0x22002c00b0162 0x4a003c0310262 0x196459c82dd1d9a 0x2404038803303c6))) (q (q (w 0x272435d801b065a 0x204440789d90fd2 0x2400389330d52 0x2c44848001002a) (w 0x240c29e80050022 0x2aca000c0030016 0x3a0403d80111266 0x5400480050002)) (q (w 0x2c31c40018062 0x400a8011001a 0xc403680630062 0x19e) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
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
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1313 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1808 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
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
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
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
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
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
  intro h44 h48 h50 h52 h58 h59 h61 h64 h103 h112 h114 h122 h123 h125
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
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
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3923 u48 48) u112 112)
  have u66 := (R (R Z3924 u48 48) u112 112)
  have u3 := (R (R Z3963 u48 48) u112 112)
  have u67 := (R (R Z3964 u48 48) u112 112)
  have u8 := (R (R Z3999 u48 48) u112 112)
  have u72 := (R (R Z4000 u48 48) u112 112)
  have good : Claims4 f s2438909 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3830,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u6 Z1076 6),(R u50 Z1701 50),(R u50 Z2764 50)⟩,⟨⟨Z506,Z4059,Z506,Z506⟩,(R u57 Z1235 57),(R u6 Z1920 6),Z2903⟩,⟨⟨(R u7 Z701 7),(R (R Z4142 u48 48) u112 112),(R u7 Z701 7),(R u7 Z701 7)⟩,Z1419,(R (R Z2222 u105 105) u123 123),Z3308⟩,⟨Z928,Z1547,(R u57 (R u50 Z2493 50) 57),Z3570⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3873,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u7 Z1118 7),Z1763,(R Z2801 u114 114)⟩,⟨⟨Z559,Z4077,Z559,Z559⟩,Z1322,(R u7 Z1965 7),(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨(R (R Z761 u8 8) u48 48),Z4164,(R (R Z761 u8 8) u48 48),(R (R Z761 u8 8) u48 48)⟩,Z1468,(R Z2297 u61 61),Z3335⟩,⟨Z962,Z1571,(R (R Z2616 u52 52) u59 59),Z3616⟩⟩,⟨⟨⟨(R u1 Z383 1),Z4019,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u71 Z1155 71),Z1812,Z2823⟩,⟨⟨Z618,Z4096,Z618,Z618⟩,Z1379,(R u57 Z2072 57),(R (R Z3184 u58 58) u64 64)⟩,⟨(R u65 Z830 65),Z1494,Z2337,Z3390⟩,⟨Z999,(R Z1610 u64 64),Z2682,Z3707⟩⟩,⟨⟨⟨Z454,(R (R Z4040 u48 48) u112 112),Z454,Z454⟩,Z1196,Z1852,(R Z2855 u103 103)⟩,⟨⟨(R u70 Z661 70),Z4118,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1403,Z2161,Z3247⟩,⟨(R (R Z894 u66 66) u114 114),Z1519,Z2393,Z3509⟩,⟨Z1043,Z1637,(R Z2725 u61 61),Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3839,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1091 70),(R Z1715 u2 2),Z2768⟩,⟨⟨Z516,Z4063,Z516,Z516⟩,Z1271,(R u70 Z1935 70),Z2908⟩,⟨⟨(R u71 Z714 71),(R (R Z4146 u48 48) u112 112),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1424,(R u44 Z2231 44),(R Z3315 u112 112)⟩,⟨Z935,Z1553,(R u57 Z2502 57),Z3579⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3877,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1126 7),Z1775,Z2807⟩,⟨⟨(R Z577 u108 108),(R (R Z4082 u48 48) u112 112),(R Z577 u108 108),(R Z577 u108 108)⟩,(R Z1347 u59 59),(R u7 Z1974 7),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨(R (R Z787 u72 72) u112 112),(R (R Z1479 u89 89) u125 125),(R Z2302 u61 61),Z3352⟩,⟨Z978,Z1576,Z2627,Z3633⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4027,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1172,Z1831,Z2832⟩,⟨⟨(R Z627 u69 69),Z4100,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1384,(R u57 Z2080 57),Z3198⟩,⟨(R u50 Z849 50),Z1500,(R Z2351 u48 48),Z3441⟩,⟨Z1003,Z1617,Z2692,Z3737⟩⟩,⟨⟨⟨Z463,Z4045,Z463,Z463⟩,Z1204,(R Z1875 u5 5),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u70 Z670 70),Z4122,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1407,Z2170,(R (R Z3260 u123 123) u125 125)⟩,⟨Z898,Z1529,Z2398,Z3519⟩,⟨(R Z1053 u69 69),(R u1 Z1644 1),Z2742,Z3803⟩⟩⟩,⟨⟨⟨⟨Z141,Z3859,Z141,Z141⟩,(R u70 Z1099 70),Z1730,Z2781⟩,⟨⟨(R Z525 u67 67),Z4068,(R Z525 u67 67),(R Z525 u67 67)⟩,(R Z1292 u58 58),(R u70 Z1944 70),(R u57 Z2926 57)⟩,⟨⟨(R u71 Z723 71),Z4156,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1429,(R u44 Z2239 44),Z3319⟩,⟨(R Z945 u67 67),Z1562,(R u50 Z2560 50),Z3596⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3882,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u71 Z1139 71),(R (R Z1795 u67 67) u103 103),Z2813⟩,⟨⟨Z584,Z4087,Z584,Z584⟩,(R (R Z1371 u89 89) u123 123),Z2011,Z3096⟩,⟨(R u1 Z795 1),Z1485,Z2317,Z3376⟩,⟨Z984,Z1582,(R (R Z2642 u113 113) u123 123),Z3651⟩⟩,⟨⟨⟨Z431,Z4031,Z431,Z431⟩,(R Z1184 u8 8),Z1838,Z2837⟩,⟨⟨(R u6 Z635 6),Z4109,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1388,(R u44 Z2119 44),Z3211⟩,⟨(R u50 Z860 50),Z1510,Z2362,Z3469⟩,⟨(R Z1028 u5 5),Z1626,(R Z2696 u114 114),Z3757⟩⟩,⟨⟨⟨Z474,Z4049,Z474,Z474⟩,(R Z1213 u72 72),Z1895,Z2892⟩,⟨⟨(R u70 Z677 70),Z4128,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1411,Z2181,Z3292⟩,⟨Z907,Z1534,Z2420,Z3545⟩,⟨Z1057,(R u1 Z1655 1),(R (R Z2751 u113 113) u125 125),Z3816⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3863,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,Z1105,(R (R Z1745 u66 66) u114 114),Z2788⟩,⟨⟨Z554,Z4073,Z554,Z554⟩,(R u122 Z1308 122),(R u70 Z1950 70),(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨(R u71 Z730 71),Z4160,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1453 u61 61),Z2280,Z3325⟩,⟨(R Z950 u67 67),Z1566,(R (R u50 Z2566 50) u58 58),Z3611⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4015,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1148 71),(R u44 Z1801 44),Z2818⟩,⟨⟨Z609,Z4091,Z609,Z609⟩,Z1375,(R (R (R Z2061 u72 72) u103 103) u112 112),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨(R u1 Z811 1),Z1490,(R (R Z2327 u105 105) u125 125),Z3384⟩,⟨Z991,Z1586,Z2678,Z3689⟩⟩,⟨⟨⟨(R Z443 u2 2),Z4035,(R Z443 u2 2),(R Z443 u2 2)⟩,Z1190,Z1848,Z2845⟩,⟨⟨(R u6 Z648 6),Z4113,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1393,(R u44 Z2132 44),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨Z873,Z1514,Z2374,Z3488⟩,⟨Z1035,Z1633,Z2707,Z3778⟩⟩,⟨⟨⟨(R Z496 u3 3),Z4053,(R Z496 u3 3),(R Z496 u3 3)⟩,(R u57 Z1226 57),(R (R Z1904 u69 69) u103 103),Z2898⟩,⟨⟨(R u7 Z688 7),(R (R Z4132 u48 48) u112 112),(R u7 Z688 7),(R u7 Z688 7)⟩,Z1415,(R (R (R Z2217 u105 105) u108 108) u123 123),Z3299⟩,⟨(R Z919 u3 3),Z1540,(R (R Z2430 u103 103) u112 112),Z3563⟩,⟨(R u6 Z1069 6),(R u65 Z1679 65),Z2755,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3833,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u6 Z1077 6),(R u50 Z1705 50),(R u50 Z2765 50)⟩,⟨⟨Z507,Z4060,Z507,Z507⟩,Z1237,(R u6 Z1923 6),Z2905⟩,⟨⟨(R u7 Z703 7),(R (R Z4143 u48 48) u112 112),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1420,(R u44 Z2225 44),(R Z3311 u112 112)⟩,⟨Z929,Z1549,(R u57 (R u50 Z2496 50) 57),Z3572⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3874,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u7 Z1120 7),(R Z1768 u3 3),(R Z2804 u114 114)⟩,⟨⟨Z564,Z4078,Z564,Z564⟩,(R Z1344 u59 59),(R u7 Z1967 7),(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨Z766,Z4165,Z766,Z766⟩,(R (R Z1476 u89 89) u125 125),(R Z2299 u61 61),Z3339⟩,⟨(R Z973 u52 52),Z1572,(R (R Z2618 u52 52) u59 59),Z3619⟩⟩,⟨⟨⟨(R u1 Z386 1),Z4021,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u71 Z1156 71),Z1826,Z2824⟩,⟨⟨Z619,Z4097,Z619,Z619⟩,Z1380,(R u57 Z2074 57),(R u122 Z3195 122)⟩,⟨(R (R Z840 u89 89) u113 113),Z1496,Z2339,Z3415⟩,⟨Z1000,(R Z1612 u64 64),Z2683,Z3710⟩⟩,⟨⟨⟨Z457,Z4042,Z457,Z457⟩,Z1198,Z1866,(R Z2856 u103 103)⟩,⟨⟨(R u70 Z664 70),Z4119,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1404,(R u122 Z2162 122),Z3257⟩,⟨(R (R Z895 u66 66) u114 114),Z1522,Z2394,Z3512⟩,⟨Z1045,Z1638,(R Z2726 u61 61),Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3841,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1093 70),Z1720,(R u50 Z2770 50)⟩,⟨⟨Z519,Z4064,Z519,Z519⟩,Z1274,(R u70 Z1938 70),Z2909⟩,⟨⟨(R u71 Z717 71),Z4153,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1426,(R u44 Z2233 44),(R Z3316 u112 112)⟩,⟨Z937,Z1555,(R u57 Z2503 57),Z3589⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3879,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1127 7),Z1780,Z2808⟩,⟨⟨(R Z578 u108 108),Z4084,(R Z578 u108 108),(R Z578 u108 108)⟩,Z1354,(R u7 Z1976 7),(R u122 Z3089 122)⟩,⟨(R (R Z789 u72 72) u112 112),(R (R Z1480 u89 89) u125 125),Z2304,Z3372⟩,⟨Z979,Z1578,Z2630,Z3635⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z4028,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1174,Z1832,Z2833⟩,⟨⟨(R Z628 u69 69),Z4101,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1385,(R u57 Z2081 57),Z3200⟩,⟨(R u50 Z854 50),Z1505,(R Z2355 u48 48),Z3443⟩,⟨Z1004,Z1618,Z2693,Z3746⟩⟩,⟨⟨⟨(R Z468 u66 66),Z4046,(R Z468 u66 66),(R Z468 u66 66)⟩,Z1207,Z1883,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u70 Z673 70),Z4123,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1408,(R u44 Z2175 44),(R Z3262 u123 123)⟩,⟨Z900,Z1530,Z2399,Z3521⟩,⟨(R Z1054 u69 69),(R u1 Z1647 1),(R (R Z2747 u113 113) u125 125),Z3805⟩⟩⟩,⟨⟨⟨⟨Z161,Z3860,Z161,Z161⟩,(R u70 Z1100 70),(R (R Z1742 u66 66) u114 114),Z2782⟩,⟨⟨(R Z526 u67 67),(R (R Z4069 u48 48) u112 112),(R Z526 u67 67),(R Z526 u67 67)⟩,(R Z1293 u58 58),(R u70 Z1946 70),(R u57 Z2927 57)⟩,⟨⟨(R u71 Z726 71),Z4157,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1439,(R u44 Z2243 44),Z3320⟩,⟨(R Z947 u67 67),Z1563,(R (R (R u50 Z2562 50) u52 52) u58 58),Z3598⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3883,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1142 71),(R (R Z1798 u67 67) u103 103),Z2814⟩,⟨⟨Z599,Z4088,Z599,Z599⟩,(R (R Z1372 u89 89) u123 123),(R (R Z2033 u8 8) u48 48),(R (R Z3103 u108 108) u123 123)⟩,⟨(R u1 Z798 1),Z1486,(R (R Z2323 u105 105) u125 125),Z3378⟩,⟨Z986,Z1583,(R (R Z2644 u113 113) u123 123),Z3661⟩⟩,⟨⟨⟨Z433,Z4032,Z433,Z433⟩,(R Z1186 u8 8),Z1841,Z2839⟩,⟨⟨(R u6 Z638 6),Z4110,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1389,Z2124,Z3231⟩,⟨(R u50 Z863 50),Z1511,Z2363,Z3470⟩,⟨Z1031,Z1628,(R Z2697 u114 114),Z3763⟩⟩,⟨⟨⟨Z484,Z4050,Z484,Z484⟩,(R u57 Z1220 57),(R (R Z1900 u69 69) u103 103),Z2893⟩,⟨⟨(R u70 Z679 70),Z4129,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1412,Z2185,Z3294⟩,⟨Z911,Z1535,Z2421,Z3546⟩,⟨(R u6 Z1063 6),Z1661,(R (R Z2752 u113 113) u125 125),Z3817⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3864,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,Z1110,Z1746,Z2793⟩,⟨⟨Z555,Z4074,Z555,Z555⟩,(R u122 Z1313 122),(R u70 Z1951 70),(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨(R u71 Z732 71),Z4161,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1454 u61 61),Z2283,Z3328⟩,⟨Z951,Z1567,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3613⟩⟩,⟨⟨⟨(R u1 Z376 1),Z4016,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u71 Z1150 71),(R u44 Z1804 44),Z2819⟩,⟨⟨Z610,Z4092,Z610,Z610⟩,Z1376,(R (R (R Z2062 u72 72) u103 103) u112 112),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨Z814,Z1491,(R (R Z2328 u105 105) u125 125),Z3385⟩,⟨Z992,Z1587,Z2679,Z3690⟩⟩,⟨⟨⟨Z448,Z4037,Z448,Z448⟩,Z1191,(R Z1849 u108 108),Z2847⟩,⟨⟨(R u6 Z650 6),Z4114,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1394,Z2135,(R (R Z3237 u59 59) u61 61)⟩,⟨Z876,Z1516,(R Z2379 u112 112),Z3495⟩,⟨Z1037,Z1634,Z2713,Z3780⟩⟩,⟨⟨⟨Z501,(R (R Z4055 u48 48) u112 112),Z501,Z501⟩,(R u57 Z1229 57),(R u6 Z1912 6),Z2899⟩,⟨⟨(R u7 Z694 7),Z4134,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1416,(R (R (R Z2219 u105 105) u108 108) u123 123),Z3301⟩,⟨(R Z924 u3 3),Z1541,(R (R Z2432 u103 103) u112 112),Z3564⟩,⟨(R u6 Z1071 6),(R (R Z1687 u105 105) u113 113),(R u50 Z2758 50),Z3827⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3835,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u70 Z1086 70),(R u50 Z1707 50),(R u50 Z2766 50)⟩,⟨⟨Z510,Z4061,Z510,Z510⟩,Z1269,(R u6 Z1924 6),Z2906⟩,⟨⟨(R u7 Z704 7),(R (R Z4144 u48 48) u112 112),(R u7 Z704 7),(R u7 Z704 7)⟩,Z1421,(R u44 Z2226 44),(R Z3313 u112 112)⟩,⟨Z931,Z1550,(R u57 (R u50 Z2497 50) 57),Z3574⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3875,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u7 Z1122 7),(R Z1771 u3 3),(R Z2805 u114 114)⟩,⟨⟨(R Z575 u108 108),Z4079,(R Z575 u108 108),(R Z575 u108 108)⟩,(R Z1345 u59 59),(R u7 Z1968 7),(R u122 (R Z2998 u114 114) 122)⟩,⟨⟨Z771,Z4166,Z771,Z771⟩,(R (R Z1477 u89 89) u125 125),(R Z2300 u61 61),Z3341⟩,⟨(R Z975 u52 52),Z1573,(R (R Z2619 u52 52) u59 59),Z3620⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4023,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1158,Z1828,Z2829⟩,⟨⟨Z622,Z4098,Z622,Z622⟩,Z1381,(R u57 Z2076 57),(R u122 Z3196 122)⟩,⟨Z845,Z1497,Z2346,Z3417⟩,⟨Z1001,(R Z1613 u64 64),Z2690,Z3733⟩⟩,⟨⟨⟨Z459,Z4043,Z459,Z459⟩,Z1200,Z1869,(R Z2857 u103 103)⟩,⟨⟨(R u70 Z667 70),Z4120,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1405,(R u122 Z2163 122),(R (R Z3258 u123 123) u125 125)⟩,⟨(R (R Z896 u66 66) u114 114),Z1523,Z2395,Z3515⟩,⟨Z1048,Z1639,Z2729,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3854,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1095 70),Z1721,(R u50 Z2771 50)⟩,⟨⟨(R Z521 u67 67),Z4066,(R Z521 u67 67),(R Z521 u67 67)⟩,Z1280,(R u70 Z1940 70),Z2910⟩,⟨⟨(R u71 Z720 71),Z4154,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1427,(R u44 Z2237 44),Z3317⟩,⟨Z939,Z1558,(R u57 Z2505 57),Z3591⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3880,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u7 Z1129 7),Z1786,Z2811⟩,⟨⟨(R Z579 u108 108),Z4085,(R Z579 u108 108),(R Z579 u108 108)⟩,Z1365,(R u7 Z1977 7),(R u122 Z3091 122)⟩,⟨(R (R Z790 u72 72) u112 112),Z1481,Z2306,Z3373⟩,⟨Z981,Z1579,Z2639,Z3644⟩⟩,⟨⟨⟨Z421,Z4029,Z421,Z421⟩,Z1178,Z1835,Z2834⟩,⟨⟨(R Z630 u69 69),(R (R Z4105 u48 48) u112 112),(R Z630 u69 69),(R Z630 u69 69)⟩,Z1386,(R u57 Z2083 57),(R u122 Z3202 122)⟩,⟨Z856,Z1508,Z2360,Z3445⟩,⟨(R Z1025 u5 5),Z1620,(R Z2694 u114 114),Z3754⟩⟩,⟨⟨⟨(R Z472 u66 66),Z4047,(R Z472 u66 66),(R Z472 u66 66)⟩,(R Z1210 u72 72),Z1884,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u70 Z674 70),(R (R Z4124 u48 48) u112 112),(R u70 Z674 70),(R u70 Z674 70)⟩,Z1409,(R u44 Z2177 44),(R (R Z3263 u123 123) u125 125)⟩,⟨Z902,Z1532,Z2401,Z3522⟩,⟨(R Z1055 u69 69),(R u1 Z1649 1),(R (R Z2748 u113 113) u125 125),Z3806⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3861,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u70 Z1102 70),(R (R Z1743 u66 66) u114 114),Z2783⟩,⟨⟨Z527,Z4071,Z527,Z527⟩,(R Z1294 u58 58),(R u70 Z1947 70),(R u57 Z2928 57)⟩,⟨⟨(R u71 Z727 71),Z4158,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1450 u61 61),Z2276,Z3321⟩,⟨(R Z948 u67 67),Z1564,(R (R (R u50 Z2563 50) u52 52) u58 58),Z3602⟩⟩,⟨⟨⟨(R (R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72) u103 103),Z3884,(R (R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72) u103 103),(R (R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72) u103 103)⟩,(R u71 Z1144 71),Z1799,Z2815⟩,⟨⟨(R Z601 u5 5),Z4089,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1373 u123 123),Z2049,Z3158⟩,⟨(R u1 Z804 1),Z1487,(R (R Z2325 u105 105) u125 125),Z3380⟩,⟨Z987,Z1584,(R Z2645 u123 123),Z3663⟩⟩,⟨⟨⟨Z437,Z4033,Z437,Z437⟩,(R Z1187 u8 8),(R Z1846 u108 108),Z2841⟩,⟨⟨(R u6 Z642 6),Z4111,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1390,Z2126,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨(R Z866 u2 2),Z1512,Z2365,Z3472⟩,⟨Z1032,Z1629,(R Z2699 u114 114),Z3775⟩⟩,⟨⟨⟨Z490,Z4051,Z490,Z490⟩,(R u57 Z1223 57),(R (R Z1901 u69 69) u103 103),Z2894⟩,⟨⟨Z682,Z4130,Z682,Z682⟩,Z1413,Z2188,Z3295⟩,⟨Z913,Z1538,Z2424,Z3550⟩,⟨(R u6 Z1065 6),(R u65 Z1670 65),Z2753,Z3823⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3866,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u7 Z1113 7),Z1754,Z2794⟩,⟨⟨Z556,Z4075,Z556,Z556⟩,(R u122 Z1315 122),Z1952,(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨Z739,Z4162,Z739,Z739⟩,Z1457,Z2287,Z3331⟩,⟨Z952,Z1569,Z2594,Z3614⟩⟩,⟨⟨⟨(R u1 Z377 1),Z4017,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u71 Z1152 71),(R u44 Z1808 44),Z2820⟩,⟨⟨Z613,Z4093,Z613,Z613⟩,Z1377,(R u57 Z2067 57),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨(R u65 Z821 65),Z1492,Z2329,Z3386⟩,⟨Z995,Z1589,Z2680,Z3691⟩⟩,⟨⟨⟨Z450,Z4038,Z450,Z450⟩,Z1193,(R Z1850 u108 108),Z2850⟩,⟨⟨(R u6 Z651 6),(R (R Z4115 u48 48) u112 112),(R u6 Z651 6),(R u6 Z651 6)⟩,Z1395,(R Z2142 u58 58),Z3245⟩,⟨Z882,Z1517,(R Z2381 u112 112),Z3501⟩,⟨Z1039,Z1635,(R Z2721 u61 61),Z3783⟩⟩,⟨⟨⟨Z503,Z4057,Z503,Z503⟩,(R u57 Z1231 57),(R u6 Z1915 6),Z2900⟩,⟨⟨(R u7 Z695 7),Z4138,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1417,(R (R (R Z2220 u105 105) u108 108) u123 123),Z3303⟩,⟨Z925,Z1543,(R (R Z2433 u103 103) u112 112),Z3566⟩,⟨(R u6 Z1073 6),Z1693,(R u50 Z2759 50),Z3828⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3837,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u70 Z1089 70),(R u50 Z1710 50),Z2767⟩,⟨⟨Z513,Z4062,Z513,Z513⟩,Z1270,(R u6 Z1925 6),Z2907⟩,⟨⟨(R u7 Z706 7),(R (R Z4145 u48 48) u112 112),(R u7 Z706 7),(R u7 Z706 7)⟩,Z1423,(R u44 Z2227 44),(R Z3314 u112 112)⟩,⟨Z933,Z1552,(R u57 Z2499 57),Z3575⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3876,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1124 7),Z1774,Z2806⟩,⟨⟨(R Z576 u108 108),Z4080,(R Z576 u108 108),(R Z576 u108 108)⟩,(R Z1346 u59 59),(R u7 Z1971 7),Z3052⟩,⟨⟨Z777,Z4167,Z777,Z777⟩,(R Z1478 u125 125),(R Z2301 u61 61),Z3351⟩,⟨(R Z977 u52 52),Z1575,Z2626,Z3629⟩⟩,⟨⟨⟨(R u65 Z399 65),(R (R Z4024 u48 48) u112 112),(R u65 Z399 65),(R u65 Z399 65)⟩,Z1163,Z1829,Z2830⟩,⟨⟨Z625,Z4099,Z625,Z625⟩,Z1382,(R u57 Z2078 57),(R u122 Z3197 122)⟩,⟨Z847,Z1499,Z2348,Z3425⟩,⟨Z1002,Z1614,Z2691,Z3735⟩⟩,⟨⟨⟨Z460,Z4044,Z460,Z460⟩,Z1202,(R Z1874 u5 5),Z2859⟩,⟨⟨(R u70 Z668 70),Z4121,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1406,(R (R Z2165 u105 105) u108 108),(R (R Z3259 u123 123) u125 125)⟩,⟨(R (R Z897 u66 66) u114 114),Z1528,Z2396,Z3517⟩,⟨(R Z1051 u69 69),Z1640,Z2736,Z3801⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3858,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u70 Z1097 70),Z1724,Z2777⟩,⟨⟨(R Z522 u67 67),Z4067,(R Z522 u67 67),(R Z522 u67 67)⟩,(R Z1291 u58 58),(R u70 Z1941 70),Z2911⟩,⟨⟨(R u71 Z721 71),Z4155,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1428,(R u44 Z2238 44),Z3318⟩,⟨Z942,Z1561,(R u50 Z2548 50),Z3593⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3881,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u7 Z1130 7),(R (R Z1794 u67 67) u103 103),Z2812⟩,⟨⟨Z580,Z4086,Z580,Z580⟩,(R (R Z1370 u89 89) u123 123),(R u7 Z1978 7),(R u122 Z3093 122)⟩,⟨Z792,Z1482,Z2311,Z3375⟩,⟨Z983,Z1581,(R (R Z2641 u113 113) u123 123),Z3645⟩⟩,⟨⟨⟨Z424,Z4030,Z424,Z424⟩,Z1181,Z1837,Z2836⟩,⟨⟨Z633,Z4108,Z633,Z633⟩,Z1387,Z2117,(R Z3208 u125 125)⟩,⟨(R u50 Z858 50),Z1509,Z2361,Z3446⟩,⟨(R Z1027 u5 5),Z1623,(R Z2695 u114 114),Z3756⟩⟩,⟨⟨⟨(R Z473 u66 66),Z4048,(R Z473 u66 66),(R Z473 u66 66)⟩,(R Z1212 u72 72),Z1886,Z2890⟩,⟨⟨(R u70 Z676 70),Z4127,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1410,(R u44 Z2179 44),Z3291⟩,⟨Z905,Z1533,(R Z2404 u48 48),Z3524⟩,⟨(R Z1056 u69 69),(R u1 Z1653 1),(R Z2750 u125 125),Z3810⟩⟩⟩,⟨⟨⟨⟨Z187,Z3862,Z187,Z187⟩,(R u70 Z1103 70),(R (R Z1744 u66 66) u114 114),Z2787⟩,⟨⟨(R u44 Z543 44),Z4072,(R u44 Z543 44),(R u44 Z543 44)⟩,(R Z1295 u58 58),(R u70 Z1949 70),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u71 Z729 71),Z4159,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1451 u61 61),Z2278,Z3323⟩,⟨(R Z949 u67 67),Z1565,(R (R (R u50 Z2565 50) u52 52) u58 58),Z3610⟩⟩,⟨⟨⟨Z368,Z3886,Z368,Z368⟩,(R u71 Z1146 71),Z1800,Z2817⟩,⟨⟨(R Z602 u5 5),Z4090,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1374 u89 89) u123 123),(R (R (R Z2059 u72 72) u103 103) u112 112),Z3178⟩,⟨(R u1 Z806 1),Z1488,(R Z2326 u125 125),Z3382⟩,⟨Z990,Z1585,(R (R Z2646 u113 113) u123 123),Z3668⟩⟩,⟨⟨⟨Z440,Z4034,Z440,Z440⟩,(R Z1189 u8 8),(R Z1847 u108 108),Z2843⟩,⟨⟨(R u6 Z644 6),Z4112,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1391,(R u44 Z2128 44),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨Z872,Z1513,Z2372,Z3477⟩,⟨Z1034,Z1631,Z2700,Z3776⟩⟩,⟨⟨⟨Z493,Z4052,Z493,Z493⟩,(R u57 Z1225 57),(R (R Z1902 u69 69) u103 103),Z2896⟩,⟨⟨Z686,Z4131,Z686,Z686⟩,Z1414,Z2214,Z3297⟩,⟨Z916,Z1539,Z2427,Z3555⟩,⟨(R u6 Z1067 6),(R u65 Z1673 65),(R u50 Z2754 50),Z3824⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3868,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u7 Z1116 7),Z1760,(R Z2800 u114 114)⟩,⟨⟨Z558,Z4076,Z558,Z558⟩,(R Z1316 u89 89),(R u7 Z1962 7),(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨Z751,Z4163,Z751,Z751⟩,Z1462,Z2291,Z3333⟩,⟨Z953,Z1570,(R (R Z2615 u52 52) u59 59),Z3615⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4018,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1153 71),(R u44 Z1810 44),Z2821⟩,⟨⟨Z616,(R (R Z4094 u48 48) u112 112),Z616,Z616⟩,Z1378,(R u57 Z2070 57),(R (R Z3183 u58 58) u61 61)⟩,⟨(R u65 Z824 65),Z1493,Z2335,Z3388⟩,⟨Z998,(R Z1609 u64 64),Z2681,Z3696⟩⟩,⟨⟨⟨Z451,Z4039,Z451,Z451⟩,Z1194,(R Z1851 u108 108),(R Z2853 u103 103)⟩,⟨⟨(R u6 Z653 6),Z4117,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1402,(R u122 Z2160 122),Z3246⟩,⟨(R Z892 u66 66),Z1518,Z2382,Z3505⟩,⟨Z1041,Z1636,(R Z2722 u61 61),Z3784⟩⟩,⟨⟨⟨Z504,Z4058,Z504,Z504⟩,(R u57 Z1232 57),(R u6 Z1918 6),Z2902⟩,⟨⟨(R u7 Z700 7),(R (R Z4141 u48 48) u112 112),(R u7 Z700 7),(R u7 Z700 7)⟩,Z1418,(R (R Z2221 u108 108) u123 123),Z3305⟩,⟨Z926,Z1544,(R u57 (R u50 Z2490 50) 57),Z3568⟩,⟨(R u6 Z1074 6),(R u50 Z1696 50),(R u50 Z2760 50),Z3829⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
