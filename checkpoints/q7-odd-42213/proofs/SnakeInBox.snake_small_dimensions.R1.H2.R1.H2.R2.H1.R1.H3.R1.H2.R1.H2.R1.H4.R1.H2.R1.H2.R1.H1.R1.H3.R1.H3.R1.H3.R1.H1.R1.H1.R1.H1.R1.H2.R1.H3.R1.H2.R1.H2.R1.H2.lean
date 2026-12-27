import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit003456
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 20 z).toNat + (adjacent 36 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 20) +
      (l.filter w.contains).countP (adjacent 36) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 20 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 36 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 20, 36, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 20, 36, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 20 (by decide)
  have h2 := bound 36 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit003456
namespace Q7.Orbit003456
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
    (ports : Ports p a b c d e len = [0, 20, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit003456
namespace Cert003456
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
end Cert003456
namespace Cert003456
open Q7.Orbit003456
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 20, 36, 56]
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
end Cert003456
namespace Q7.Orbit003456
open Cert003456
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
end Q7.Orbit003456
namespace Q7.Orbit003456
open Cert003456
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
end Q7.Orbit003456
namespace Q7.Orbit003456
open Cert003456

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 20 36 56 = [0, 0, 3, 4, 5, 6] := by decide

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
end Q7.Orbit003456

namespace Q7.Orbit003456
open Cert003456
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 20, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit003456


open Q7.Orbit003456 Cert003456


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
private def s2550303 : Store4 := (node (node (node (node (node (lf 57349) (lf 6241787981) (lf 17181909224) (lf 15772221512)) (node (lf 29139004465171) (lf 1531274456545656852) (lf 3391797) (lf 29139004465171)) (node (lf 53328528777233) (lf 123709890978005) (lf 3506553) (lf 53328528777233)) (node (lf 565315) (lf 66527500738633) (lf 426014) (lf 565315))) (node (node (lf 10000375941) (lf 6375989319) (lf 140754468831452) (lf 14362173526)) (node (lf 116558702772373) (lf 14899929286) (lf 3260747) (lf 116558702772373)) (node (lf 127555161325704) (lf 53332690034719) (lf 3506559) (lf 127555161325704)) (node (lf 125907571875973) (lf 16175145161) (lf 13422362659) (lf 125907571875973))) (node (node (lf 40133852274697) (lf 53331750395977) (lf 17249018097) (lf 136354743648356)) (node (lf 10330320810210796666888) (lf 136903762026649) (lf 3178845) (lf 10330320810210796666888)) (node (lf 1450033) (lf 123160269373646) (lf 10200793112) (lf 1450033)) (node (lf 14430101703) (lf 110016824881924623630434348) (lf 15301640244) (lf 14430101703))) (node (node (lf 42333143965709) (lf 132505178546321) (lf 3514795) (lf 16912466044)) (node (lf 85837127663781805736280084) (lf 68725987057755) (lf 3506533) (lf 85837127663781805736280084)) (node (lf 4094124059) (lf 13134568226422340206660) (lf 10469228572) (lf 4094124059)) (node (lf 8560262142083443753096) (lf 1974385) (lf 15302418532) (lf 8560262142083443753096)))) (node (node (node (lf 1597573) (lf 7315628109) (lf 8523849851) (lf 13422805064)) (node (lf 29138736029701) (lf 120960574849172) (lf 3350935) (lf 29138736029701)) (node (lf 1351717) (lf 123709890928845) (lf 3375485) (lf 1351717)) (node (lf 1614019) (lf 16712081641) (lf 14227767326) (lf 1614019))) (node (node (lf 13221666949) (lf 100949364644900102929432590) (lf 1153060608667254972) (lf 138552827412566)) (node (lf 47830433718291) (lf 119311441764505) (lf 3178833) (lf 47830433718291)) (node (lf 4094009381) (lf 69825498701903) (lf 9663922192) (lf 4094009381)) (node (lf 7822338331541218279556) (lf 876643) (lf 15301640227) (lf 7822338331541218279556))) (node (node (lf 13490004103) (lf 53331750363153) (lf 3162371) (lf 16108052592)) (node (lf 118757524668552) (lf 136903761928345) (lf 3408225) (lf 118757524668552)) (node (lf 16174686381) (lf 1585320401457348688) (lf 13087473688) (lf 16174686381)) (node (lf 40136939708425) (lf 139104396091565) (lf 16643981364) (lf 40136939708425))) (node (node (lf 112710479093893) (lf 5839167571) (lf 3277079) (lf 112710479093893)) (node (lf 990878240020267148) (lf 68725718605853) (lf 3408241) (lf 990878240020267148)) (node (lf 68723570810925) (lf 129757943210180) (lf 13087506460) (lf 68723570810925)) (node (lf 1695949) (lf 13577312604388730732592) (lf 16107724912) (lf 1695949)))) (node (node (node (lf 1409359877) (lf 14832738501) (lf 8523833403) (lf 14227955796)) (node (lf 46732801187861) (lf 1540282755446358038) (lf 3227975) (lf 46732801187861)) (node (lf 11611185285) (lf 139103322218653) (lf 3473789) (lf 11611185285)) (node (lf 55530505183301) (lf 2040041) (lf 876574) (lf 55530505183301))) (node (node (lf 4764852231) (lf 14966972615) (lf 210015244632158) (lf 15772418144)) (node (lf 47830836371475) (lf 136903762043081) (lf 3473749) (lf 47830836371475)) (node (lf 12684992677) (lf 52232909938719) (lf 116557896908816) (lf 12684992677)) (node (lf 47833655336967) (lf 1941613) (lf 16912449571) (lf 47833655336967))) (node (node (lf 13490004101) (lf 123709085573321) (lf 3252619) (lf 16913358972)) (node (lf 50029859676187) (lf 9150593986187708924056) (lf 3514795) (lf 50029859676187)) (node (lf 1974449) (lf 141302345490649) (lf 123155503644696) (lf 1974449)) (node (lf 12101532530700077023300) (lf 130307497500845) (lf 13423370312) (lf 12101532530700077023300))) (node (node (lf 113809185431687) (lf 5839151123) (lf 3522845) (lf 113809185431687)) (node (lf 10551960966121102983190) (lf 68725987057741) (lf 3359091) (lf 10551960966121102983190)) (node (lf 16980091053) (lf 15973810374) (lf 125354795368476) (lf 16980091053)) (node (lf 1695939) (lf 9445818463007429755056) (lf 16913031292) (lf 1695939)))) (node (node (node (lf 9463472261) (lf 15906480269) (lf 1711436586065690684) (lf 138552693194836)) (node (lf 117108525703317) (lf 122060287959238) (lf 3424585) (lf 117108525703317)) (node (lf 11812503688) (lf 139103053652125) (lf 3383707) (lf 11812503688)) (node (lf 55531042086981) (lf 16712016101) (lf 16912449566) (lf 55531042086981))) (node (node (lf 13355835527) (lf 1712209) (lf 141304224686305) (lf 15033417824)) (node (lf 1677910037) (lf 136904298930389) (lf 3408215) (lf 1677910037)) (node (lf 15906349229) (lf 69825364418591) (lf 136349106503696) (lf 15906349229)) (node (lf 13893181639) (lf 68727060930637) (lf 13422362676) (lf 13893181639))) (node (node (lf 13490135177) (lf 132505178579145) (lf 3350935) (lf 138554572243056)) (node (lf 1286173) (lf 14832853147) (lf 3375461) (lf 1286173)) (node (lf 3557072917) (lf 1153045214564909264) (lf 131951596797976) (lf 3557072917)) (node (lf 119310502125705) (lf 1957999) (lf 14362894422) (lf 119310502125705))) (node (node (lf 936845489248256136) (lf 1531274456545771588) (lf 3195179) (lf 936845489248256136)) (node (lf 53328528793629) (lf 68725718556701) (lf 3408249) (lf 53328528793629)) (node (lf 2105533) (lf 1949894) (lf 136349911810076) (lf 2105533)) (node (lf 1925339) (lf 203417839222866) (lf 117661166649416) (lf 1925339))))) (node (node (node (node (lf 155655) (lf 7315529805) (lf 17181909208) (lf 131954818023496)) (node (lf 46732801122323) (lf 120960776315076) (lf 3424565) (lf 46732801122323)) (node (lf 53328528744465) (lf 139103053766869) (lf 3539321) (lf 53328528744465)) (node (lf 581699) (lf 66528037642313) (lf 548894) (lf 581699))) (node (node (lf 11074117765) (lf 7449731143) (lf 140754468831420) (lf 15772336214)) (node (lf 116558434312324) (lf 123709622509781) (lf 3293515) (lf 116558434312324)) (node (lf 10994736881380318609442) (lf 53332690001999) (lf 3539327) (lf 10994736881380318609442)) (node (lf 125908377247941) (lf 16712016073) (lf 14227767331) (lf 125908377247941))) (node (node (lf 9731907719) (lf 62127843418185) (lf 17249018081) (lf 138553766936676)) (node (lf 10268868744) (lf 136904298930377) (lf 3277149) (lf 10268868744)) (node (lf 1369121227842879504) (lf 1843297) (lf 10200834072) (lf 1369121227842879504)) (node (lf 14430036103) (lf 139104396091621) (lf 876596) (lf 14430036103))) (node (node (lf 86321394720901) (lf 132506252353681) (lf 3547567) (lf 86321394720901)) (node (lf 85837127663781805736230924) (lf 53332555816989) (lf 3178861) (lf 85837127663781805736230924)) (node (lf 1548349) (lf 13134568226422340206628) (lf 10469269532) (lf 1548349)) (node (lf 647245) (lf 62129856946257) (lf 1925187) (lf 647245)))) (node (node (node (lf 1597575) (lf 14027432133) (lf 8389615707) (lf 117661971955796)) (node (lf 46730922074117) (lf 990910679573102740) (lf 3547567) (lf 46730922074117)) (node (lf 55528894341157) (lf 139103322218709) (lf 3391869) (lf 55528894341157)) (node (lf 1630403) (lf 16175145161) (lf 14362001438) (lf 1630403))) (node (node (lf 1105927) (lf 14966989007) (lf 1720444884832075870) (lf 14362329174)) (node (lf 17044108140551) (lf 123709622509769) (lf 3375445) (lf 17044108140551)) (node (lf 7315234853) (lf 53332689936415) (lf 9664102416) (lf 7315234853)) (node (lf 8412634141899923931268) (lf 1007723) (lf 1925155) (lf 8412634141899923931268))) (node (node (lf 9731907717) (lf 62127843385361) (lf 3187075) (lf 16643981419)) (node (lf 14496768136) (lf 9150593986187843240136) (lf 3440993) (lf 14496768136)) (node (lf 11879686289) (lf 1585320401457348640) (lf 109961363914776) (lf 11879686289)) (node (lf 57729796874311) (lf 132507057627309) (lf 16912449588) (lf 57729796874311))) (node (node (lf 112711552966797) (lf 6107603027) (lf 3375385) (lf 112711552966797)) (node (lf 990895282651873428) (lf 53332555767885) (lf 3441009) (lf 990895282651873428)) (node (lf 68723570810909) (lf 129757943210148) (lf 109961632350236) (lf 68723570810909)) (node (lf 1679555) (lf 141303419314385) (lf 16643981379) (lf 1679555)))) (node (node (node (lf 4630585349) (lf 15906480325) (lf 2072701) (lf 15772319828)) (node (lf 46732801122309) (lf 1540278906820018198) (lf 3342663) (lf 46732801122309)) (node (lf 15369347237) (lf 139103053717709) (lf 3506557) (lf 15369347237)) (node (lf 55531042054213) (lf 1908937) (lf 1925150) (lf 55531042054213))) (node (node (lf 4764917767) (lf 16040714439) (lf 141304224751857) (lf 131956428636256)) (node (lf 47830836371463) (lf 119311441666201) (lf 3490133) (lf 47830836371463)) (node (lf 11611185293) (lf 69825364451359) (lf 117657408552976) (lf 11611185293)) (node (lf 12027628456416746422278) (lf 68727060930661) (lf 1032227) (lf 12027628456416746422278))) (node (node (lf 10268844169) (lf 114912858284177) (lf 3260675) (lf 1032299)) (node (lf 10404369013426366930962) (lf 1794139) (lf 3539297) (lf 10404369013426366930962)) (node (lf 16174686353) (lf 141302345441489) (lf 125354526933016) (lf 16174686353)) (node (lf 12101532526851584983048) (lf 9298240007368016167116) (lf 14227767363) (lf 12101532526851584983048))) (node (node (lf 13825597574) (lf 1744981) (lf 3522847) (lf 13825597574)) (node (lf 10551960966121102983182) (lf 53332555702301) (lf 3391859) (lf 10551960966121102983182)) (node (lf 16980091037) (lf 1949928) (lf 10469859356) (lf 16980091037)) (node (lf 1794255) (lf 1007715) (lf 1032259) (lf 1794255)))) (node (node (node (lf 10000343173) (lf 5436465223) (lf 1711436586065559612) (lf 14228111444)) (node (lf 117108257235077) (lf 14899937495) (lf 3490121) (lf 117108257235077)) (node (lf 15570698404) (lf 1826911) (lf 3408255) (lf 15570698404)) (node (lf 97926681079912863791333380) (lf 15638241481) (lf 1032222) (lf 97926681079912863791333380))) (node (node (lf 108861181722759) (lf 53331750412361) (lf 17249050865) (lf 15301697636)) (node (lf 2214797335) (lf 123709622493337) (lf 3424599) (lf 2214797335)) (node (lf 15906218125) (lf 69825364353055) (lf 138548129792016) (lf 15906218125)) (node (lf 14430052551) (lf 68727060930605) (lf 14227767348) (lf 14430052551))) (node (node (lf 7379382255801213173892) (lf 114912724066449) (lf 3391749) (lf 16107159664)) (node (lf 51129505521685) (lf 14967070875) (lf 3391845) (lf 51129505521685)) (node (lf 33538661720085) (lf 1153045214430691536) (lf 136349643374616) (lf 33538661720085)) (node (lf 8560262142083443769540) (lf 69826572574799) (lf 15033172035) (lf 8560262142083443769540))) (node (node (lf 936845489248239752) (lf 1531274456545771540) (lf 3309867) (lf 936845489248239752)) (node (lf 53328528793625) (lf 68725718491165) (lf 3424633) (lf 53328528793625)) (node (lf 2105521) (lf 1908841) (lf 138548935098396) (lf 2105521)) (node (lf 1053962173398220994) (lf 2039929) (lf 123158724870216) (lf 1053962173398220994))))) (node (node (node (node (lf 9518817198302440767492) (lf 6241755205) (lf 16712007896) (lf 136352864600136)) (node (lf 29139004497941) (lf 120960776315028) (lf 3506485) (lf 29139004497941)) (node (lf 303139) (lf 121510733455517) (lf 3187075) (lf 303139)) (node (lf 680003) (lf 16712016101) (lf 1597470) (lf 680003))) (node (node (lf 13221601413) (lf 5302181903) (lf 140754468700348) (lf 131955757547606)) (node (lf 116558702747780) (lf 119311441764553) (lf 3342667) (lf 116558702747780)) (node (lf 1917100) (lf 69825498701911) (lf 83572547584016) (lf 1917100)) (node (lf 117111747289221) (lf 893035) (lf 14362001443) (lf 117111747289221))) (node (node (lf 10268778631) (lf 62128917192781) (lf 17248952545) (lf 15301853284)) (node (lf 118757524668552) (lf 123709622395033) (lf 3318163) (lf 118757524668552)) (node (lf 1450157) (lf 53332690051153) (lf 10200973336) (lf 1450157)) (node (lf 7896134315035445444742) (lf 132507057823949) (lf 1925172) (lf 7896134315035445444742))) (node (node (lf 95118293082253) (lf 8855446076609906966728) (lf 3383707) (lf 95118293082253)) (node (lf 121506572181645) (lf 68725718605909) (lf 3309933) (lf 121506572181645)) (node (lf 68723570860085) (lf 13134550210374361710628) (lf 10469408796) (lf 68723570860085)) (node (lf 745551) (lf 13577312605488510992464) (lf 1925315) (lf 745551)))) (node (node (node (lf 13020217476) (lf 15906513101) (lf 8389615675) (lf 123159530176596)) (node (lf 46732801155093) (lf 1761367) (lf 3227973) (lf 46732801155093)) (node (lf 55528894275589) (lf 123709890928797) (lf 3416479) (lf 55528894275589)) (node (lf 1613893) (lf 1974505) (lf 15033171998) (lf 1613893))) (node (node (lf 1543577607) (lf 16040730831) (lf 210015244730478) (lf 125359358771296)) (node (lf 47830836387863) (lf 136904298930391) (lf 3391829) (lf 47830836387863)) (node (lf 11879686309) (lf 69825498701855) (lf 13087408144) (lf 11879686309)) (node (lf 1630279) (lf 1941739) (lf 16107044899) (lf 1630279))) (node (node (lf 10268778629) (lf 62128917192721) (lf 3195139) (lf 16644923512)) (node (lf 118757524668552) (lf 9150562459341049888920) (lf 3473761) (lf 118757524668552)) (node (lf 16174686381) (lf 1585320401457250336) (lf 116558433779736) (lf 16174686381)) (node (lf 44535120453641) (lf 139104127590605) (lf 1032244) (lf 44535120453641))) (node (node (lf 918828891648401540) (lf 5704933395) (lf 3522841) (lf 918828891648401540)) (node (lf 990895282651873420) (lf 68725987057749) (lf 3457393) (lf 990895282651873420)) (node (lf 68723570745373) (lf 1062977070777794724) (lf 116558702215196) (lf 68723570745373)) (node (lf 1794253) (lf 9445818464107210014896) (lf 16644595832) (lf 1794253)))) (node (node (node (lf 2483200005) (lf 13758931085) (lf 68726792364093) (lf 131955623329876)) (node (lf 83417800140907063963435012) (lf 1540282755446259734) (lf 3375433) (lf 83417800140907063963435012)) (node (lf 15369281669) (lf 121510330736797) (lf 3539325) (lf 15369281669)) (node (lf 46734143692805) (lf 16175145189) (lf 16107044894) (lf 46734143692805))) (node (node (lf 9597689991) (lf 16040845519) (lf 141304224751841) (lf 136354475212896)) (node (lf 10256524826167014998022) (lf 136903762043033) (lf 3539285) (lf 10256524826167014998022)) (node (lf 15906218149) (lf 69825364418639) (lf 15771762704) (lf 15906218149)) (node (lf 12027664488512300269574) (lf 62129722662989) (lf 548916) (lf 12027664488512300269574))) (node (node (lf 110511187435657) (lf 132506252353743) (lf 3293443) (lf 1925246)) (node (lf 10404369013426501148690) (lf 6376104027) (lf 3309923) (lf 10404369013426501148690)) (node (lf 16174686353) (lf 1153045214564942040) (lf 10201423896) (lf 16174686353)) (node (lf 12101532530700077023240) (lf 8855504637150434525356) (lf 14228676692) (lf 12101532530700077023240))) (node (node (lf 792713258540826760) (lf 51132995625029) (lf 3227941) (lf 792713258540826760)) (node (lf 10551960966121102950414) (lf 68725987057693) (lf 3252619) (lf 10551960966121102950414)) (node (lf 138551150084252) (lf 1900742) (lf 15771861020) (lf 138551150084252)) (node (lf 1925327) (lf 1007699) (lf 1597566) (lf 1925327)))) (node (node (node (lf 11074084997) (lf 6376005711) (lf 14020088513050138345532) (lf 123159664394326)) (node (lf 117108525670533) (lf 14497276102) (lf 3162443) (lf 117108525670533)) (node (lf 15570600072) (lf 53332690034775) (lf 3441023) (lf 15570600072)) (node (lf 125908377215173) (lf 136905372803273) (lf 426019) (lf 125908377215173))) (node (node (lf 1122313) (lf 62127843434569) (lf 17249050849) (lf 15772450916)) (node (lf 2214797333) (lf 136903762026697) (lf 3490135) (lf 2214797333)) (node (lf 8707709976289488437388) (lf 123710025195735) (lf 9664708624) (lf 8707709976289488437388)) (node (lf 118210990497927) (lf 68726792429645) (lf 14362001460) (lf 118210990497927))) (node (node (lf 1155085) (lf 132506252353741) (lf 3416479) (lf 138555109113976)) (node (lf 51131384602653) (lf 1810525) (lf 3424613) (lf 51131384602653)) (node (lf 1387141674136010772) (lf 13060772240729089523746) (lf 138548666662936) (lf 1387141674136010772)) (node (lf 8560262138234951729288) (lf 69826572574767) (lf 15033983072) (lf 8560262138234951729288))) (node (node (lf 1812127763) (lf 1531270608053633044) (lf 3326251) (lf 1812127763)) (node (lf 53328528793617) (lf 105181121531399715726917660) (lf 3449251) (lf 53328528793617)) (node (lf 17181409456) (lf 66528037642341) (lf 10470015004) (lf 17181409456)) (node (lf 1679437) (lf 25233924200) (lf 125357748158536) (lf 1679437))))) (node (node (node (node (lf 1106053) (lf 7315497029) (lf 140754200363224) (lf 138551887888456)) (node (lf 46731190542357) (lf 118761551593620) (lf 3522869) (lf 46731190542357)) (node (lf 811043) (lf 139103053766813) (lf 3219847) (lf 811043)) (node (lf 811075) (lf 1908965) (lf 13422362654) (lf 811075))) (node (node (lf 11074183301) (lf 7449731087) (lf 139104060407996) (lf 136353804124246)) (node (lf 17044108140563) (lf 136903762043093) (lf 3359055) (lf 17044108140563)) (node (lf 1417261) (lf 53332690001951) (lf 85771570872336) (lf 1417261)) (node (lf 125908377182341) (lf 909419) (lf 15033172003) (lf 125908377182341))) (node (node (lf 110511187370119) (lf 62128917192777) (lf 1157563659344281824) (lf 16107044971)) (node (lf 14496768148) (lf 136904298930329) (lf 3375457) (lf 14496768148)) (node (lf 11879686289) (lf 53332690051105) (lf 10201096216) (lf 11879686289)) (node (lf 1646665) (lf 132507057823917) (lf 16107044916) (lf 1646665))) (node (node (lf 112710479126669) (lf 8855378520966094717072) (lf 3178773) (lf 112710479126669)) (node (lf 846763051944411276) (lf 51133398294557) (lf 3285391) (lf 846763051944411276)) (node (lf 68723570860061) (lf 13134568226422339960868) (lf 10469531676) (lf 68723570860061)) (node (lf 12175328519692063703106) (lf 13577312605488510992432) (lf 16107044931) (lf 12175328519692063703106)))) (node (node (node (lf 1089541) (lf 14027432077) (lf 8523833435) (lf 125358553464916)) (node (lf 29139004465157) (lf 1540282755446358086) (lf 3211591) (lf 29139004465157)) (node (lf 10773132750418740527108) (lf 123709890863261) (lf 3441021) (lf 10773132750418740527108)) (node (lf 46734412161093) (lf 16712016073) (lf 15301640222) (lf 46734412161093))) (node (node (lf 4764803079) (lf 14027448463) (lf 210015244730462) (lf 15033262176)) (node (lf 47830433718279) (lf 123709622509721) (lf 3424597) (lf 47830433718279)) (node (lf 15906250925) (lf 69825364451415) (lf 109960827043856) (lf 15906250925)) (node (lf 47834058006599) (lf 1958123) (lf 16643981347) (lf 47834058006599))) (node (node (lf 110511187370117) (lf 101553901350691461298487312) (lf 3227907) (lf 16912449643)) (node (lf 32437673631771) (lf 9150593986187843141784) (lf 3490145) (lf 32437673631771)) (node (lf 1450129) (lf 1585320401323032608) (lf 117657945423896) (lf 1450129)) (node (lf 57729796874309) (lf 139104127590573) (lf 13422362691) (lf 57729796874309))) (node (node (lf 1171471) (lf 6107619411) (lf 3326235) (lf 1171471)) (node (lf 990895282651824268) (lf 53332555767837) (lf 3482023) (lf 990895282651824268)) (node (lf 12684992669) (lf 127558718357668) (lf 117658213859356) (lf 12684992669)) (node (lf 1925325) (lf 9445818464107209818288) (lf 16912449603) (lf 1925325)))) (node (node (node (lf 78582687194285503361908741) (lf 15906611405) (lf 1711436586065690716) (lf 136353669906516)) (node (lf 86321931657349) (lf 122610110881991) (lf 3408201) (lf 86321931657349)) (node (lf 125355869642884) (lf 139103053717661) (lf 3359103) (lf 125355869642884)) (node (lf 55530236715013) (lf 136904835899593) (lf 16643981342) (lf 55530236715013))) (node (node (lf 13355786375) (lf 16040714383) (lf 17249050873) (lf 138553498501216)) (node (lf 1253401) (lf 123709622493385) (lf 3359063) (lf 1253401)) (node (lf 12684992653) (lf 52232641437727) (lf 131951059927056) (lf 12684992653)) (node (lf 118211393167559) (lf 62129722662957) (lf 1597492) (lf 118211393167559))) (node (node (lf 13490069641) (lf 123709085556937) (lf 3326211) (lf 136355548954736)) (node (lf 1786011) (lf 14967087323) (lf 3342691) (lf 1786011)) (node (lf 4094074917) (lf 1153045214564942032) (lf 15771828248) (lf 4094074917)) (node (lf 12101532530700077006856) (lf 9298240007368015970476) (lf 14362001475) (lf 12101532530700077006856))) (node (node (lf 936845489248256140) (lf 51132995624981) (lf 3309861) (lf 936845489248256140)) (node (lf 18144022470673) (lf 68725718556749) (lf 3375481) (lf 18144022470673)) (node (lf 1548465) (lf 15973810374) (lf 131951865233436) (lf 1548465)) (node (lf 1794243) (lf 811091) (lf 116561655005256) (lf 1794243)))) (node (node (node (lf 13221568645) (lf 5436465167) (lf 1711436585126035516) (lf 125358687682646)) (node (lf 85772108734596) (lf 122060287959238) (lf 3244363) (lf 85772108734596)) (node (lf 15570698376) (lf 69825498701915) (lf 3473791) (lf 15570698376)) (node (lf 117111478853765) (lf 16712081641) (lf 1597475) (lf 117111478853765))) (node (node (lf 40133852209157) (lf 62128917192783) (lf 141303956250849) (lf 131956697071716)) (node (lf 1677893641) (lf 119311307448473) (lf 3539287) (lf 1677893641)) (node (lf 7449485359) (lf 123710025162959) (lf 85772107743256) (lf 7449485359)) (node (lf 13490512007) (lf 110016382146554406048989228) (lf 15033172020) (lf 13490512007))) (node (node (lf 24740957921293) (lf 132506252353737) (lf 3449251) (lf 16644030584)) (node (lf 85837127537679366701088780) (lf 53332555817045) (lf 3457381) (lf 85837127537679366701088780)) (node (lf 8120606745) (lf 1876069) (lf 10201579544) (lf 8120606745)) (node (lf 8560262142083443769480) (lf 131957436268750) (lf 15301640259) (lf 8560262142083443769480))) (node (node (lf 1220629) (lf 12544200348022960848916) (lf 3211569) (lf 1220629)) (node (lf 53328528777241) (lf 105181121517887267174711324) (lf 3473785) (lf 53328528777241)) (node (lf 1597507) (lf 62129454227529) (lf 286750) (lf 1597507)) (node (lf 5436448837) (lf 140754200363224) (lf 13422649416) (lf 5436448837))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa42331c409085d 0xfd413c466584d2 0xfd42174667882e 0x19ae28684da8cd3) (w 0x12da336c3270529 0x1434285466f8a32 0x105c339c4c90ce3 0x3a233bc34b0ceb)) (q (w 0x9a413d40e981ae 0x19ee28c85168cf3 0x106c217867d8a12 0xcfc0db829e8cff) (w 0x1a0e33884e88d03 0x18da336c0ad0cd9 0x17da342c4370886 0x185a343c2c10592))) (q (q (w 0x1a263438605057e 0x156c2a582bd0a99 0xb1c2fd468b8d12 0xb14302468d8592) (w 0x13da346c68d0c6a 0x12aa347c5170a32 0xfe2348c4b70a32 0x1982278c46509e2)) (q (w 0x14642634693886e 0xd3434bc5170d2b 0xa3c348827c8d33 0xafc306469b84d2) (w 0xaec2fb460d8bf6 0x197a306c60d058a 0xe8c20346938d26 0x1a7e1fb83648d3b)))) (q (q (q (w 0x1324350c50d0959 0x1a961e183688d47 0xd3a25bc695096d 0x1a56256845d0992) (w 0x131c23285170861 0x133e26884ce88cb 0x12ba28bc1bb0539 0xfd421544af89fa)) (q (w 0x18e2354c28f0d4f 0xa7a355c609058a 0x514092429f837a 0x1abe0a8817c8d5b) (w 0x128a358c3c30851 0x48c0f3847b098a 0x89411386a888f7 0x89e0de800c844b))) (q (q (w 0x11f6091845908f9 0x1ace2b280990b75 0x120235ac12d0249 0x17b400644818a1a) (w 0xacc16486268bdb 0x181415a85f88d6f 0x13bc25846b78d6e 0xdf42a944b189be)) (q (w 0x1a5414046b98ab2 0x1aee26884b28d2b 0x13ea113c18b044d 0x1a8427c46bd89fa) (w 0x1b06207842e8d7f 0x32361c393023d 0x8440fd46c5837e 0xd641ad823105ae))))) (q (q (q (q (w 0x1b2635f83fc8d8f 0x161400646cb84fa 0x1b360a8811e8b0b 0x5cc0be46cf8742) (w 0x1b4e27e850e8da3 0x106236ac2f50835 0x25c066467d8cfa 0x1b660ce836e8daf)) (q (w 0x12ea36dc2bd0809 0x1b7628e84bb89fa 0x132c24cc4fd0931 0x1b861a681d50dbf) (w 0xda41b7813507ad 0x4bc09a81208dc7 0x19d41a4412f87ae 0x1174285841a87af))) (q (q (w 0x1b96339841a8ceb 0xa3a373c4f5093d 0x1a5c21746e9864a 0x115e22c84568dd7) (w 0x9e422cc3f706c1 0x136e22e84ad09b6 0x105a25ec4d10979 0x24413d46ed8812)) (q (w 0x91c1a646ef85de 0x19ce339834e8de3 0xd3a379c6a30695 0x1b941a546f5848e) (w 0x126e268849a8dcb 0xd32236c46308d9 0x64c13c44d1849a 0x1be604385648def)))) (q (q (q (w 0x9ea37dc4af0a1d 0x143c259841b07ea 0x120c242845f08c2 0x1144227800488bf) (w 0x16e40c985c0889f 0x1186103841688a3 0x742231c463090d 0x1bec13d4483848e)) (q (w 0xd82259c417090f 0x127c0f346fd87e6 0x9e41fa841a893f 0x117622e84ad0a16) (w 0x1334256c4ef09d9 0x64c1bf81d0899b 0x142e219840089db 0x1be237fc4370801))) (q (q (w 0x93429746f9811a 0xf3c1b54701848e 0x1c1617582788e07 0x112622584490009) (w 0x1ba2225c2ef0695 0x69c1b7470784d2 0x1c2e03280768e13 0x12de14a84b70699)) (q (w 0x1012386c2a70809 0x83c132470f8582 0x572107c07900ea 0x3e4372445f88be) (w 0xecc20b46e582d6 0xeec0b484188e23 0x1c4e01e80c28777 0x106a38ac0590199)))))) (q (q (q (q (q (w 0xbe433c87178df6 0x19e238cc16b0122 0x75238dc08705f2 0xbe413d471d8496) (w 0x33c068847a8e3f 0x34636984dc819f 0x1c860c9869f04f9 0x1a46332869104f5)) (q (w 0x1012391c16f0249 0x106a392c2c3072e 0x121e20482f9090e 0x1012393c23307bd) (w 0x13f42754729871e 0x1cae0b5815c89d7 0x492396c72302f9 0x1cc6396872f829a))) (q (q (w 0xd8226ec4fd09b9 0xcfc1ac44b18962 0xecc20c425584aa 0x1cce0d6837889fb) (w 0x31a26fc4ef09bd 0x1012277c0cb0036 0xe242034735870a 0x1ce6397817c8e6f)) (q (w 0xff420d86d309f5 0x13da39dc4090da7 0x1a3c1fe473d8cde 0xff439e82908e7f) (w 0x1cfc331474184d2 0x1d0e151829a8e7f 0x1afe1fe86bf04f5 0x1cfa3a2c3c30845)))) (q (q (q (w 0xdc1ba47478672 0x105c34183e88e93 0x1d2e19c87408d07 0x123a6c24b03ad) (w 0x17c067445788ae 0x17e07b80e101c6 0x106a070c4090d05 0x13ac27d468385f2)) (q (w 0x13ee27c83fc89d7 0x4923a7c4430805 0x24438f475182e2 0x1a4613486908e3f) (w 0xa1a3a9c3d906f1 0x122c239401f803e 0x19f633e866288e7 0x66c0f386e70919))) (q (q (w 0x181c0c986428337 0x190e19c8662891b 0x6a20e2c18b0389 0x6240d541a98312) (w 0x1a0615586808357 0xf4a1efc3af07bd 0xeb41ea43d3875a 0x1b9e1d7872687ab)) (q (w 0xefa1e0c3a50781 0x60c0da43bf874a 0x6ce0c181b2836b 0xd72087c105021d) (w 0x124361435d8752 0x1b1e0c486c68e4f 0x1b12097c3ad025d 0xcd411246c58316))))) (q (q (q (q (w 0x1b9617a86e4844b 0x1222ac4550009 0x114c002444d889a 0x5e22d8016800b) (w 0x79a091c4790245 0x12840f34453893a 0x11e625181e688b7 0x8a20f3c4a503cd)) (q (w 0x135c1ae4229894e 0xd7626a835c893b 0x8a21fcc4f307f1 0x143400b42298a32) (w 0xfe628683f8802f 0x114a238c48b08e1 0x141c22644538a0a 0x48e2838122889b))) (q (q (w 0x124223ac4f508e9 0x139c002448b89ea 0x116e273845a800b 0x11e222ac4c508a9) (w 0x12242374479898a 0x12262f2800c88df 0x320f8c1f10019 0x167c00641898312)) (q (w 0x5fe0bf800c8923 0x320c5c18b0019 0x7dc00641eb83d6 0x12862f0800c83ef) (w 0x32251c5d10019 0x17c400644a58baa 0x13162fa800c894f 0x3226ac5e90019)))) (q (q (q (w 0x152400644d78bb2 0x13ce2ee800c89cf 0x3227ac5b70019 0x15a400645058a5a) (w 0x2600481fa801b 0x1272005c00b03f5 0x41c1ae41fb820e 0x2400585ec86bb)) (q (w 0x4e4212449d8c9a 0xc2c142450787aa 0x97c1d081de8a1b 0x9c40d8844e83bf) (w 0x1822138c291052a 0x170228cc6450326 0x17f2296c5c706fa 0x10822a4c37d0706))) (q (q (w 0xe042e045078a0e 0x13ac1f445698b72 0xfa61c1824b07fa 0x5f40a5c14b0249) (w 0xa222cfc75109d7 0x21c14045b7831a 0x17461538402810f 0x79a2eac31f0d81)) (q (w 0x14e2122c23f048a 0xd2a0a5c64d0296 0x1fc13e45d98d2e 0xb7c13c45dd8d42) (w 0xb7c18f834a8bc3 0x19ec334827a8bcb 0xd2c26484c70d42 0x17c603280748bd3))))))) (q (q (q (q (q (q (w 0x41408383630b51 0x17bc1d983608beb 0x1a5e0c081870bbe 0xe941d584190c9d) (w 0x1d5e223817c8eab 0xf0209fc13f0859 0xf061d2845309c6 0xd8a254c4530951)) (q (w 0x8241b344e38752 0xe9c2154759840a 0x10ec32d475b8756 0x8241b0475d8cc2) (w 0x138e1d284e28413 0x12823afc6fd0831 0x145a3b0c0090016 0xcb439f4763854a))) (q (q (w 0x1d9e24d85008ecb 0x7fe0ff820309b5 0x1da61d283a906c1 0xefe23c84e5077d) (w 0x188c004800b09ad 0xd3436f81d689cb 0x6f60de829c8dbf 0x19822ecc5d90cc5)) (q (w 0x127a3b5c599065a 0x178218fc329063e 0x19ec33145e184d6 0x1dbe0c686de8edb) (w 0x136a3b8c1ad0541 0x9ea26dc2ed0766 0x109a3b9c34b0d46 0x133c1a54775826a)))) (q (q (q (w 0x1de603380ee8eef 0x43a116c22d07bd 0x84c0d5447588ea 0xef40cc86668ef7) (w 0xd321dec6710d42 0xfd4369477d8656 0x1dfe35e83fc8da7 0x1e0e1a587818996)) (q (w 0x14023c2c2470691 0x11042034787899e 0x9441ac4789873a 0x10d621a840284a3) (w 0x108235fc2690d7d 0x1d4439c478b8786 0x9fc1fa841c8f1b 0x138426f86bb0a22))) (q (q (w 0x19ac27d427f86c2 0x137e3a98430883b 0x13861a684c70cf6 0x13ee263866f0521) (w 0xd2a372c4090dc9 0x10dc20144fb89f6 0x1e3e1d883608807 0x1e0a3c8c7810699)) (q (w 0xcb4372479385ea 0x102433a851a8dcb 0x19d617a816b0cc6 0x1e323cac38307f9) (w 0x91c3c847978876 0xbbc2f447918706 0x1a560c986948f33 0xa723cdc7810895))))) (q (q (q (q (w 0xdc065479d8386 0x1e8622087368f3f 0x107a3d1c781069d 0x19403d46738ce6) (w 0x1e9e1e784268f4b 0x1e423d4c7810691 0xd923d5c0f9065a 0x1a84335827d02b2)) (q (w 0x21e0c9808682b3 0xd2a3d6c0fb0f05 0xe141b946eb8dd6 0x2a40578456870b) (w 0x1ebe24f81e704e2 0xf6c0d782250451 0xe12112c67b0cde 0x19ec114c42b07b2))) (q (q (w 0xe3c36d47b1898e 0x1ed60dd81da8f67 0x1ede1cb82b10809 0xa0a3dcc2b10e51) (w 0x1ef615b87bb833a 0x1d2a3a6c0410e99 0x97c1f8474b815a 0xbe40b5867e8f7f)) (q (w 0xb0c34e467f8812 0x1f0615687348587 0x13ea3e1c1930501 0x1f16170831d04de) (w 0x177c1be841d0d2d 0x1f2622183548f8f 0x1f2e14180290509 0xa2a36bc04d0dad)))) (q (q (q (w 0x120a3e6c09d033e 0x1f3e0c081830706 0x74a034c06901d1 0x240bf40e98ece) (w 0x1f460b984288ecf 0x173a3e9c19d050d 0xc5c21347d58a2e 0x12ac33787068faf)) (q (w 0x60c15a82790bae 0x3123ecc181030a 0x31604b80ef0032 0x1f6e14d82310539) (w 0xa1a3eec0530185 0x120a143c2850422 0x9f2241c1810306 0x1f7e0c08185011a))) (q (q (w 0xe0c24d850107f9 0x11408f47cf8f9e 0x1f8e08184d08fc3 0xd523f2c1bf06e9) (w 0x5441f847e7887a 0x178c00587668fd3 0x60c07483fc8ecf 0x82c14140e98302)) (q (w 0x10fe21f87368fd7 0x10c2096c12d0e05 0x26c0bf46998d32 0x1fb618d829a8e6f) (w 0x5fe022804d02fd 0xff23f7c6c904f1 0x1fce27c87f18702 0x178c08e86b5023d)))))) (q (q (q (q (q (w 0x1fd612f81e08d6b 0x176a3fbc0470195 0x5fc35a47cf8f9e 0x17ca35ac38702ff) (w 0x12543fcc66f0dd2 0x6140c1837f0906 0x1ca42e744838bbe 0xdec20244958906)) (q (w 0x173c16484948e53 0xe4438744838906 0x120e35a8482892b 0xdf41fe87f909ed) (w 0x6140c184830bd6 0x17ca241c6b50bbe 0x1cbc08f47f9864a 0xdec1c085cf00b2))) (q (q (w 0xa3c33784f707fa 0x6142f181830ff2 0x1f642f945e38bce 0x1e8428585ef05da) (w 0x17ac1c4870f0ba6 0x177c24185e70bc6 0xaa406344838d6a 0x1cda3ecc4830bae)) (q (w 0xaa414e87d90f3e 0x1f523cfc4830bae 0x1fc06347d58702 0x6143ea86c904fa) (w 0x13e23ecc5d30302 0x16d41fe815982b2 0x174c0c38181030a 0x1f6415985cf0702)))) (q (q (q (w 0x177c24185d70f3e 0xe44202479f8d6a 0x17ac15ac2b50fb3 0x120e24185d70f3e) (w 0x176c163c2c70e9d 0x1640f0474f8906 0xe042f385cf04be 0x176c35a85df06fa)) (q (w 0x1e7e3a785eb0906 0x173a3fcc03d0195 0x32c01e805901d2 0x1e7e3a785eb0f3e) (w 0xf427c85dd0185 0x173c1c080e907fa 0x61415d82c50ba6 0x17ac24185db0302))) (q (q (w 0x120e35a85df0e9e 0x17ac074c7f901d1 0x120c3cf837b0e9e 0x1fe602c80ca8f3f) (w 0x1e7c2e744838906 0xdc14e479f8906 0x1ff60f683408ff7 0xdec1c1870f0bd5)) (q (w 0x1e7c0ce85cf01d2 0x17aa074c7350bd6 0x3a416082bb0f9e 0x3a63cf819d0b9e) (w 0x136427884090be5 0x17ac387837b0d2e 0x104c0c381850f8e 0xe7c38740e981d2))))) (q (q (q (q (w 0x32c02287368d2f 0x1e4a39ac2bb018e 0x2642b3858301f2 0xa6c3ea831b018e) (w 0x176c2f185d70552 0x179c34b85eb0e6a 0xe542ef456781d2 0x5fc07485e70ace)) (q (w 0x5fe1bd817e81d3 0xa1c11883030ecd 0xaa414d829d050a 0x160a118c0e90bde) (w 0x6140c1828f0672 0x160e3fd80ca8acf 0x175c15482310e6e 0xff427b866f0ace))) (q (q (w 0xb0420142318be6 0x3a42f782310bd6 0xe2428540e982fe 0x142e16487a08463) (w 0xff22b3c2c50ff1 0x5643a785eb02fe 0x61c0c081850b6a 0x17ac2e783810ba6)) (q (w 0x1ad424185df0e9e 0x2425240e981d2 0x12920acc6130016 0x3e4379417f812e) (w 0x19da241c2ef0dde 0x10a22e7c2ed0812 0x115a2edc1730876 0x11722efc0830126)))) (q (q (q (w 0x2c273445d85da 0x4622f1c5570012 0x46200cc0230032 0x1b52011c0270036) (w 0x106a2f3c40902d6 0x3f41a645ef82d2 0xe1c1ba46978492 0x1b5610d81b28d6b)) (q (w 0x105a379c32d0695 0x16a41d985f501a2 0x1cd60c9836481a3 0xa4239bc107020a) (w 0xa943e946a78d4e 0x109c16e83488e9f 0x1024192842a8ecf 0x13402284908f27))) (q (q (w 0x1f1e15780c68f3f 0x158a3e7c2f50691 0x1fc04c815d02d6 0x7123e9c59d020a) (w 0x30a3eac3730466 0x13424847ff808a 0x200e3ff80c31003 0x200a402c38d023d)) (q (w 0x201e2d184810fa6 0x34606887b10691 0xe1425683d907c9 0x10542fa82290a3e) (w 0x16b220ac32501a2 0x147e2d485f50766 0xe7e1bd8399073e 0x2f405f876f0511)))))))) (q (q (q (q (q (q (q (w 0x3440ae82dd00fe 0x19ac2408105082a 0x2fe19282470b3a 0x16a41c286e70d69) (w 0x11042d680bf06fe 0x19ac1cf84010b66 0x2fc15c85a6817f 0x2fe335839f080a)) (q (w 0xdec1ce83970a3d 0x19ac05f85a10db6 0x3463ea8374817f 0x2fc15cc15f0b5d) (w 0x201c2a1859d0b46 0xe160af8542817f 0x4821cbc4090b65 0xe5c05f439f8222))) (q (q (w 0x16cc321857e817f 0x2fe05f83978a36 0xe261c484410801 0xe5a20ac3250cc5) (w 0x41c2d9840907f2 0x117a05fc0bf04d2 0x4140b5809105f2 0xe4420041078b3a)) (q (w 0x12060d686b4872f 0x147e1c884430801 0x1b423b7c15f0b39 0x5f23eac5ab0d5a) (w 0x107439b48078d5a 0x2442b1441d8702 0x167416e831104f6 0x16ac3a884248e6f)))) (q (q (q (w 0x1cdc21e80bf0b62 0x1cde05f85b104d2 0x86610c813b07a9 0x16a21eac2c50e29) (w 0x16416548098d6a 0x150a405c0c70186 0x200e2d7876f1006 0x32c0bd87270595)) (q (w 0x12443ea880d808a 0x1bbc2b18803012e 0x1dbc2a187370b4e 0x9cc05f85b1051a) (w 0x1cde2d7859d04d2 0x20223b7c5ab100d 0x16b4383837d035a 0x10f421d85a70b66))) (q (q (w 0x58c048815c8e0f 0x1c1c3ea876f0ac6 0x118c33784f907fa 0x1cdc25a84ab0d42) (w 0x2fc2d881050b5e 0x10dc1cb84b58b3a 0x12d605f85b1096a 0xe4405f86ff0b61)) (q (w 0x99c3de85068e0f 0xd6c3c687eb0456 0xaec2d5859f0fce 0x26c248422b8616) (w 0x97c15b835a84cf 0x16a41be85f48b3f 0x1b6408a84908beb 0x1f8236cc387037e))))) (q (q (q (q (w 0x8cc36c81c50d5a 0x16ac35a838706e6 0x150c25a85a3051a 0x167438385af02be) (w 0x8ae21e822a8db3 0x10c43a883e30ecd 0x17d41d885b3064a 0x1404335867b099e)) (q (w 0xdf41fe84f909ee 0x169c2d586d90b52 0x16740af85430456 0x2fc2d884b50b46) (w 0x200205fc7070b5e 0x5441c6811f0fc2 0x57c2a180bf0b5a 0x2fe2ce87070b5e))) (q (q (w 0x8ae1ba86e706e5 0xdca25ac3910712 0xae22fac1c107be 0x46215cc59d096a) (w 0x1ab421181350f3e 0xae42a18751024a 0xacc28b42b98b56 0xae615c85b08db3)) (q (w 0x1cb40ba81310235 0xff41bd81510e72 0x16bc15c84130b56 0x1f1c2d34707896a) (w 0x158c0ae85e700fe 0x54439c872d02c6 0x4142d5815f0a86 0xae42ce80bf0b4a)))) (q (q (q (w 0x140c23184b50b5e 0x16cc38384f90ce2 0x6f413380c88e0f 0x2fc2d282a900b2) (w 0x12d42d7815f0a86 0x133c3e742678b3a 0x1f4c04c84850ac6 0x168412380c70572)) (q (w 0xaa414d831b04ce 0x57c2a187070b5a 0x16942ce84b50b5e 0x1ab43964267817e) (w 0x168c0838563090b 0x41e15c85ab04ce 0x1caa133c5ab0909 0x99c063856300fe))) (q (q (w 0x4141fe850308c6 0x16841c182b90b3a 0x16b425a85af0ff2 0x16bc2ce83850e0e) (w 0xabc1c24105896a 0x169408385a7020a 0x167425a85af017e 0x46c00e8490820b)) (q (w 0x169435a81c3023e 0xe1c2fa4107817e 0x10742d482678d6a 0xaa42d181050876) (w 0x57c2a182b30b42 0x16942ce84b50b5e 0xcb42bf42b9817e 0xff427b867b0cc6)))))) (q (q (q (q (q (w 0xae42d882af0b4e 0x57c2a180bf0b4a 0x12162ce84b50b5e 0x10741bd81070b51) (w 0x16cc223848502a2 0xacc2d185a10572 0x57c2a182a9055e 0x16bc05f85a50b3a)) (q (w 0x1242082c105096a 0x41427780cb0ff6 0x16bc1c280bf0b4a 0x151a05fc59d096a) (w 0x61c1ae40e981d2 0x41e0c381fa820b 0x1eea0c3c7df01d1 0x57c07441fb854a))) (q (q (w 0xd7617b83bc8573 0x7fa112c3350449 0x8f411241ff8402 0xe1602b8538844b) (w 0x3ba1dec0490bd9 0x84c21442198432 0x126c2db81d0883b 0x18f43b044858a02)) (q (w 0x89423c81048923 0x151e022811c8a87 0xfdc0c883b506c1 0xbdc23082788ac7) (w 0x332230c6710d42 0xc9c31540cd8576 0xc942cd457f865a 0x180a2bfc57f0b16)))) (q (q (q (w 0x15262a4863f0702 0x1e0a1f4c3b307d1 0x4042b0459d8afe 0x3f429345a18a52) (w 0x180a2d0c5a101f2 0x14122d1c24d0492 0x169629a800b0012 0xd8c10383b708f5)) (q (w 0x1a9a103c0bf06ca 0xa421b1c0ad0672 0xd2a1b2c0ad0662 0xffa1dbc34d0402) (w 0x2fc06743ff8866 0x17e05f805e819f 0x12219c0bf0891 0x2fc2264005817e))) (q (q (w 0x113605f84568893 0x1152227c0bf089d 0x2fc23e4455817e 0x48e05f812288af) (w 0x11ea138c0bf04e1 0x2fc3d7447b817e 0x2fe05f85de88fb 0x169e2ad82a90c4d)) (q (w 0x169c15382c10a9d 0x169e02981188583 0x130a2d4c0970bd9 0xe1c1b9445b88b6) (w 0x152c02b85248987 0x115622a84768b57 0x1dca21ac2ad0869 0x32a18ec31d05be))))) (q (q (q (q (w 0x11de36b85ed008a 0x18c4004800b09e5 0x16be22681e68b5b 0x139a108c2110839) (w 0xe4c393811f00a2 0x16c600e811a883b 0xe4c1b945b3823e 0x10ac10e83e48b6f)) (q (w 0x12b427b867b07b6 0x56c1b3421d89fe 0x13e4350866b04fa 0x177e0c9838107fa) (w 0x17d619a81af051d 0x41e0d880bf020d 0x16ba31ec1c306e9 0xafc14546d7831e))) (q (q (w 0x67e0cf809b0e0f 0x1c9e1d7839106e5 0x16da395c17b072d 0xdc0e2472d875e) (w 0x1cde1d78372838b 0xfa4248473986f6 0x19340a08737070e 0x7d40a785a50e56)) (q (w 0x1cb430081ef03f2 0x19420a0c1510c92 0x5dc1d681410846 0x190c2c9414182f6) (w 0x127c24581b282ef 0xbe41d9827e83df 0x26c066427f82d6 0xb0e22182c2819b)))) (q (q (q (w 0x1e8a1f4c0970185 0xebc1bc45a585ba 0x102c1728416875f 0x91c19283488817) (w 0x105c37d86f68c93 0x1cae0c9827c8df7 0x1062127c4a9049d 0xeba206c40d02ca)) (q (w 0xbac1a743af835a 0x155c0af85c48833 0x1182254c7270c9a 0xc443e8446184d2) (w 0xb742104557887a 0xa3c25c86a10cf2 0x24419c8269075a 0x10f42ab85750b26))) (q (q (w 0x12a415d8613075a 0x19ec0bb4557875e 0x155c32883fd09ee 0x5de393864d0b8a) (w 0x13bc06580450911 0x12220bbc4a902ee 0xabc27780cb0ff6 0x18c425481770c46)) (q (w 0x122601280ee82ef 0xfba0bbc1770ca9 0x1ce40bb43ef84c6 0x19a41d786e882ef) (w 0x19ec3378177064a 0x193432a83fd09ee 0x1341f443af8e4e 0x155e159871487d3))))))) (q (q (q (q (q (q (w 0x164c34b87dd0a69 0x5dc03f85570c02 0x1b6425445578952 0x1a5c2d385348aeb) (w 0x5042c985750c02 0x140426784a902ee 0x118c2ab815d0212 0x188c28084cf0a06)) (q (w 0x19320a0c5c5075e 0x50429ac72707fa 0x15d608481188283 0x7e40fa83410535) (w 0x12a415481770686 0x9ec16e842683eb 0x195439f86690ca2 0x1a8433d84cf0aae))) (q (q (w 0x14d427c84f70a02 0x58c1d78623075a 0x506393864d0282 0x188c0a081f50c25) (w 0x64c34f4141875e 0x1954196859283eb 0x50639c81770282 0x9e20bbc093089d)) (q (w 0xbf20ccc1990412 0xf9432341e583ca 0x6540d785ae83f3 0x86c11183e48413) (w 0xbf6208842e8437 0x10bc111840f03cd 0x103c27843ad8862 0x64c0c78209020e)))) (q (q (q (w 0xeb2083c08304d2 0x127a1d7c75b05d6 0x792207c2f705ca 0xc442b041e383c6) (w 0x6c410441e58b32 0x2cc05f4209831e 0x63c10481e70526 0xcdc198808304d2)) (q (w 0xcc621e86388623 0x88419b80b50525 0x2fc00281e708d2 0x20c04980e904d2) (w 0x2d60a08124800b 0x1b8a092c1410d8d 0x50439142218282 0x12a60a0875088d3))) (q (q (w 0x13aa004c1410011 0x50400544eb8282 0x14d60a0872e8017 0x1cc22abc1410f2d) (w 0x50435645938282 0x169e00484f48283 0x16be2e6815f0abd 0x1fd22e2c07f0d7d)) (q (w 0x169a300c0590742 0xf1c1b545a78016 0xdb2309c3950226 0x188e1ca8113078e) (w 0x166a318c28d0afd 0xf5430485cd0622 0x19bc13c86310c72 0xff427c84f70d42))))) (q (q (q (q (w 0x2dc074826900fe 0x482188c6bf0b5e 0x202a090c1a9009a 0xfec14682730b8a) (w 0x5f2326c3430b8b 0x195625486518282 0x2342c043318662 0x2342df46798a82)) (q (w 0x1204149469f8aa2 0xb1402c81de8d5b 0x1b1e0d8829283bf 0x1512300c2c50c01) (w 0x1b8e37c853f0122 0xd9a37cc3a10f7d 0x2c435647158766 0x1c8e0af85508d5b))) (q (q (w 0x1732363c0b30d8d 0x1fe4304472782be 0x1ab422746ab8d56 0x71c2f981950a32) (w 0x9f2356c2690d8e 0x19bc35686c7000a 0xff427c84f70d42 0x166c19b840f0d56)) (q (w 0xb5413487270abe 0xc4417682f70be6 0x5cc32842d58b9a 0x198431883308623) (w 0x1fc40542d585aa 0x17ce1d081dc866f 0x1ab6004800b0019 0x1b1e2c386f70b1d)))) (q (q (q (w 0x1c9e1fe873d051d 0x1232316c6b50c59 0x159c303448d8d6a 0x1cbe176864c8e5b) (w 0x1312398c2ef0af9 0x5cc04b8651101a 0x198435f82ef0afa 0x18e4405807f0e5e)) (q (w 0x9cc14683fb0b5e 0x143c335875e8e5f 0xecc3bf84f90bbe 0xdd41c6865b0f2a) (w 0x6b435a86450a32 0x9a439381c704d2 0xd0c16a85cd0d56 0x198216ac5af0e5e))) (q (q (w 0x1cbc1a182d50662 0xcc61c9837485ab 0xb5428cc3390b01 0x1aae39f82d48bbf) (w 0x1602188c43d0621 0x1c9e16a85450e96 0x202a326c2ef0c99 0x1cbe1fd828d04e6)) (q (w 0x195239bc5df0d55 0x1cf62e58739887a 0x1cbe393872f0e6e 0x6b406583310595) (w 0x19bc27a86e9008a 0xff42b284f7012e 0xa3413985bf0c9a 0xb5439383fb04d2)))))) (q (q (q (q (q (w 0x1aac2e587390e5e 0x65436b45df8bbe 0x1b5e19884a28c9b 0x10b2393c6b50aa5) (w 0x1c4c0eb472f87ba 0xa4c01681d28e27 0x126c27b866f0362 0x1b9c261402d8a02)) (q (w 0xf6426141b18d6a 0x1410087128527 0x19bc24d827d00fe 0x13dc280802d0d42) (w 0x177c13483fd09f2 0x1c4e05b82d5065e 0xbdc1aa843d0ab9 0x9f4046869f000a))) (q (q (w 0x13dc01686a10cde 0x177c13483fd09f2 0xb5419783250636 0xfec14682cd05ba) (w 0x1fbc3898273038e 0xf542c3400584d2 0xce413486cb00fe 0x30a016c2d5000a)) (q (w 0x16436582cd80fe 0xc94134802d0bf6 0x1b32002c00505aa 0xb61d0833103b2) (w 0x13e4350867904f9 0xb5419c826907fa 0x11142c94005800a 0x64c08283f883b3)))) (q (q (q (w 0xff427c840904d2 0x159c2c3467985aa 0x81423c83390cf2 0x60416a8335065e) (w 0xcd439c8598866b 0xcd600282d50672 0x161c2ca835f0a85 0x11841ea81d90d8e)) (q (w 0x13dc03f84f10d42 0xff435f856109f2 0x9a4204873b02d6 0x1652230c5df05aa) (w 0x8e412583570872 0xf402981d50a52 0xb3424d820903ca 0x1afc28080830122))) (q (q (w 0x16640c085df07fa 0x1afc03f83d50b0e 0xce418d833508c2 0x140c082d5065e) (w 0xc9419c858c800b 0x139a002c00505aa 0xf741f341d582be 0xce40af854083cb)) (q (w 0x162ef82d5000a 0x75c0d942098d56 0x30c01e83ad0402 0x113424784c103c6) (w 0x24c01984490866 0xa3c03f80830122 0x19bc33d849b04fa 0x13e427b85010d42))))) (q (q (q (q (w 0xb5413483fd0e82 0x3a410480050bbe 0xdd20d9c343016e 0x195439641e3871a) (w 0x1a8419b827c8403 0xa3413983fd09f2 0x6ce0d983fb04d2 0x23437183110ab9)) (q (w 0x13e4350827d059b 0x8242ef826907fa 0x11341d743358366 0xa3c04180930066) (w 0x1a84337867b04fa 0xae43a084f909ee 0x177c16a826907fa 0xcd43914093800a))) (q (q (w 0x24e2ef81b30126 0x6b40e387390919 0x1cb421e82008367 0x155c18885768403) (w 0x9a40d9828e8623 0x15ec0ec86588367 0x49c22b43118622 0xeb405a83dd0822)) (q (w 0xb541888431085e 0xa3c33d82050302 0x9a41fe84f70cde 0x7bc11184308623) (w 0x6cc18882e7066b 0x19bc33d828f0066 0x9a41fe874109ee 0x604104800505aa)))) (q (q (q (w 0xcc20d9c093040a 0xc462d982e78d8a 0x32c02286b50941 0x71c0c982cb09de) (w 0x24c1fd828d04e6 0x19bc14781ad0366 0x1413483fd09ee 0x32c02284a2866f)) (q (w 0x15ac0b980c506af 0x9cc19882cb0c0e 0x17ea062c1ad05ba 0x31437783ad8662) (w 0x19bc14781ad066e 0xff427c84f70d42 0x177c1fd8269051a 0x3160d98209000a))) (q (q (w 0x18b416f847d0e4d 0x9a414785f5035a 0x8140c081950326 0xcde2ab8558832b) (w 0x6041d682df0669 0xcc0d6867b040a 0x6543328269051e 0x3141fe84f70cde)) (q (w 0xb5400280930366 0xcc08382788127 0x9a413d866f051e 0x1d0427b8201018b) (w 0x82400282d507fa 0x24c364815f01d2 0x41e04985c50bbe 0xb342a886d50691))))))))) (q (q (q (q (q (q (q (q (w 0xcc05f8493018a 0x1a8433784cf051e 0x1afc27c84f70a02 0x1416a83fd0e82) (w 0x24c0af80e90412 0x1608382690bbe 0x9a41d583f909f1 0x1600283fd0752)) (q (w 0x16da049c4690ca1 0x24a05fc3310dce 0x10dc1cb40c58886 0x656326827c820f) (w 0xb40d9c1c5023d 0x1b9c11980b50292 0xe441b98375080a 0x17240a4c28d005b))) (q (q (w 0x44c38141c5800a 0x81602285ec8403 0x1812104c3850c09 0xe541b542cd8dea) (w 0x1bf438842d58786 0x13402284a6866b 0x1084106835a86d7 0x1a8c32443ad8a0e)) (q (w 0x4fe09f81e4875f 0x9e20f2c0fb09f5 0xc9c0f243d58962 0x81e1f9820683cb) (w 0x18040ef825f0249 0x77e0c983d4824b 0xdcc11985350365 0xe3414681b383c6)))) (q (q (q (w 0x4540d0836c8467 0x177428d43d58736 0x165c2f686430ffe 0xfa413486410326) (w 0x102430287190af2 0x159c0d88005038a 0x1431a84450cbe 0x190a1f3c28d005a)) (q (w 0xce433284bd0a42 0x156c32f8597015a 0xf9e1f38149000a 0x141f386850cb9) (w 0x9ec3b684aa87cf 0xa34139880b00fe 0xd0c32f832504d2 0xf9c2ad865d05da))) (q (q (w 0x105432f43f9800a 0x23413d84ab0cf6 0xfe4134865d05da 0x52400281c507ce) (w 0x1e4c1f184b287cf 0xd2417682690812 0x12ac350867b0992 0xc94176826904f6)) (q (w 0x244243865e87f3 0x19442bc8163080b 0xd22208c65d0126 0x104220ac27b0d46) (w 0x141f381c504d2 0x108612e835a8823 0x100212cc25907e1 0xf9c1cb43998732))))) (q (q (q (q (w 0x42c23d43978822 0xf9e084815c8217 0x141cb843d0c69 0xd0c16584768803) (w 0x120c2bc8273051a 0x10041348597064e 0x142ad8005038a 0x10ce21d80be8823)) (q (w 0x5ec3f04439872e 0x104621c84108893 0x1a4c21e83250c69 0x141cb84398826) (w 0xe1408180c0889b 0x50408f4103807a 0x40c22bc393070b 0x1a8413e81930c0a))) (q (q (w 0x12fc23682690972 0x234200844d0cca 0x40e0028411038a 0x40c230c0ad0b2d) (w 0x165a081c0050822 0x8fc0cd448781f6 0x3041a68013048e 0x1a84263827d090e)) (q (w 0x12fc25c866f08da 0x195c33282eb05be 0x2342f5843b0d22 0x40c230801384d2) (w 0x714208844d0802 0x6ca081c005072e 0x19541cb419b871a 0x61c0ca41038206)))) (q (q (q (w 0x132426386a1044a 0x9a418e8247069a 0xf94266834c830f 0x9a41d7827a832b) (w 0x19320e2c09105de 0x4b405a41818302 0x81a096c4a902fa 0x10c421783dd07b6)) (q (w 0x41c081420785fa 0xc7602c838484fb 0x156c13e860506f6 0x11dc2bc4397820e) (w 0x195c31a82cb038a 0x9cc32a843b087a 0x71c083855b051a 0x19041bf8656838b))) (q (q (w 0xe5c0e2865e875f 0x71608385c9020e 0x1072108c2110351 0x6c42a9439782a2) (w 0x152c1cb855906fa 0x6ca1cbc27d038a 0xa340d9c11f00b2 0x4b42a4440182a2)) (q (w 0xdec200838500b2 0x4b61cb81c504fa 0xf0c08a821106d1 0x6cc2a9421185aa) (w 0xa3413981510422 0x6c42a442d586f6 0x71c1c082d50803 0x71413e812d0952)))))) (q (q (q (q (q (w 0xdec18e8548825b 0x10460c586b485ab 0xb54100c2010169 0x16e216ac43b06f6) (w 0xb541cb444d817e 0xb5613e812d038a 0x15221cbc4c90691 0x10ec16a81c70402)) (q (w 0x9f41bd81c5025a 0x155418e85fe825b 0x4b4325800506f6 0x12a410841c5820e) (w 0x191c31d843b0423 0x7140e383830702 0x4b4325800506f6 0x17a096c10704e6))) (q (q (w 0x195202fc0e300c2 0x18608386050866 0x7160af86af0b8d 0x9f6004800b0945) (w 0x7141f0815f0899 0x716254812d00c2 0x140af81b10a59 0x71421d8061025a)) (q (w 0x15a410885c680c3 0x61a0e2c15f06f6 0x4c05780a9090e 0x18d4046810306fe) (w 0x192c2e484390cae 0x10ec030812d020e 0x12009c655087a 0x195421d80130802)))) (q (q (q (w 0x197a009c061038e 0x712054c013020e 0x2a400283830eba 0x1840e384130026) (w 0x109a009c12d04e6 0xb6c06b4061860e 0x2be04c817e8153 0xd92096c37f0ac5)) (q (w 0xb14092417f84de 0x61e0c181ee824b 0x7920e2c09104fd 0x115408741e5815a) (w 0x15ac04885b8821f 0x8460e3823283df 0x19bc37481ad06e9 0xb56173819a84ff))) (q (q (w 0x160216dc18b0dad 0x5cc2754365864e 0x3e407e853f0a4a 0xc2c2cf44018a82) (w 0x2740774433887a 0x4d408b444d80c6 0x1a9a08bc11b0b66 0xddc337867b07b2)) (q (w 0x12dc1a681ad098e 0x9341044455864a 0x195c22a811f048e 0x195421d86930282) (w 0x82608386350826 0xd9c1da817f08f9 0x14e40a781190212 0xf4020803f0392))))) (q (q (q (q (w 0x11b4335866f0182 0x134c26484c7035e 0x1904123834d096e 0xe4c1c386570c0a) (w 0x3ec104837b071a 0x18d42cb8327015a 0x5fe08385eb0c96 0x5fa0e4c4330335)) (q (w 0x454384417f8e72 0xc94334827e822b 0x62c1ba427f8cf6 0x9bc096849e876b) (w 0x1602096c29104e2 0xd943c8826f81f6 0x171c2dc87390b7e 0xd961c6839302be))) (q (q (w 0x14b42b481510621 0x9fc27b820107fa 0x1ce40af85bf0b9a 0xa420bfc17f06ca) (w 0x806337867b0cd2 0x19a41ec8733051d 0x19bc33d83118862 0x10ce1fe84f706cb)) (q (w 0x152c0cd85590706 0x150419c8141083a 0x11560bf828d0abe 0x5fc22a802d0ab5) (w 0xf64354402d851a 0x5fe35a84c3035a 0x69c0d1800b0311 0x60c0c2828e8347)))) (q (q (q (w 0x5cc18b84248307 0x57c30b8579030b 0x115601680850026 0xe4c26386f10c09) (w 0x165c05682090402 0x10e432b8635090e 0x115421e843b02be 0x53c02b86c28413)) (q (w 0x1344123852b0b72 0x131c39c85bf069a 0x2f428c80b90402 0x15e10485c7005a) (w 0xc5c0b9843d0849 0x41c2ab80568403 0x15c0af865e80af 0x15e02b85cd020e))) (q (q (w 0x2ce22780b304e1 0x127c0fe817f0a0d 0x19ec337855501d2 0x2cc3608559044a) (w 0x80429f808f0102 0x13dc337867b087a 0x3a4016838307fa 0x4c2a6830b0a8a)) (q (w 0x20602b85590672 0x2042a582b70a19 0x15c2a6802d00fe 0xa340e440818026) (w 0x150404080130a9a 0x156c2a880570abe 0xb74142408180ae 0xff428084cf0c92))))))) (q (q (q (q (q (q (w 0xa340e38383059e 0xd0c2ad854d00fe 0x7f61c9827e8393 0x15640e480bf0a95) (w 0x4c016855f0102 0x16cc16a402d80ae 0xb4146838d02a2 0xce4188402d8292)) (q (w 0x10f41d640818b1a 0xb415d830b0362 0x19bc33d80808393 0x17ec1c183fd09ee) (w 0x18d43198639017e 0x13410240818392 0xe340a881b2817f 0x72601681b3851a))) (q (q (w 0x20601684950102 0x1562100c3030505 0x104302420582be 0x12a421242098a72) (w 0xb5615f8284859f 0xafc0cf87f70b09 0x1f5a185c5870a82 0x86618b80990432)) (q (w 0x2c4059431182e6 0x116c17f40b184e2 0xbfe18885708167 0x194a1d6c3110af9) (w 0xcc0c344258eb6 0xb52019c28f0522 0x67438342918132 0x15f407c859a85ab)))) (q (q (q (w 0x10f6254817c8873 0xafc0654455829e 0x15dc07c859488b7 0x3e40fe858688c3) (w 0x161c148856083fb 0x11b615f87f88523 0x4b223bc7dd0a5d 0x10ec3f4412d835e)) (q (w 0x15dc3ae8184890f 0x15f2246c17f0826 0x19405a448f82fe 0xe541e184868927) (w 0x1641cd81e0892b 0x8e4258c19d057e 0xb7418b83490ad6 0x80412986ac8967))) (q (q (w 0x67415f84b104b6 0x2d2100c56b0a4e 0x14c0a781190226 0x12c424a85a30a5e) (w 0x2dc18542538472 0x8e4258858684b7 0x3e412d82dd0692 0x26416a847684b7)) (q (w 0x12cc14880fd0402 0x734147420184b6 0x23c02e8669002e 0x1ec3ae8197021a) (w 0x14c0a784550162 0x171c3238537093e 0x3a420981b30c7e 0x8e433d866f016e))))) (q (q (q (q (w 0x13e417182490476 0x15da00bc3fd09ee 0x1652047c1b30622 0xedc04780170366) (w 0x1404267834d0696 0x81a00bc3fd0f22 0xeb408c81090baa 0x15dc2938053029e)) (q (w 0x2dc07483110ae6 0xbfc07e80f90cf6 0x19ac00b80f90aae 0x23e1fe84f709f2) (w 0x53c058c3e70231 0x1604086c52900a6 0x23c1fe850308c6 0x5c06e80db0202))) (q (q (w 0x5c06c84610f0a 0x155c1fe8501099e 0x5c1888560802f 0x1e2a00bc08f0aae) (w 0x10ec24382390b4a 0x23e00b83c3072a 0x19bc33d817f0cb5 0x5c3c883fd09ee)) (q (w 0x1f74295408f811e 0x160407c80fd0d66 0x3e4246417f8026 0xff427b867b0cde) (w 0x6ce2ab8017011e 0x73604c84810909 0x6cc123848f062e 0xff427b866f0cf6)))) (q (q (q (w 0x6ce00b808f01f2 0x43212dc5570b29 0xd2408080dd01b6 0x73424740db848e) (w 0x91c1a482dd01b6 0x19bc33d84cf04b6 0x140c27b850108c6 0x6cc00b808f07fa)) (q (w 0xb3a00bc08f02fe 0x1fdc26a408f8876 0x36e30182bf033e 0xb8c30486690065) (w 0x19ec33785ff0ad6 0xc4406d823f08da 0xedc27b8017011e 0x133c1a582dd069a))) (q (q (w 0xd3412983fd0a02 0x5c1fe8501099e 0x18240fe856a8067 0x80206dc5570622) (w 0x13dc28080db099e 0x5c019846d07fa 0xe941d381f8802f 0xb431880168067)) (q (w 0x196c1c18608802f 0xdec18e86b881b7 0x2dc02b410d8a92 0x6c40e48017021a) (w 0x4b414a40178392 0x5e00b808080af 0x81a040c2dd0eed 0x64c26d410d8d82)))))) (q (q (q (q (q (w 0x6ec198412d86fe 0x191c123803282ff 0x67e0af85c28067 0x18f40a085b30769) (w 0x147435e83fd06f6 0x6ce1d383ab085a 0x1da20ddc2b50c96 0x72626e87290326)) (q (w 0x143c0e487b90bfd 0xab41d583a5082e 0x72416e87c88393 0x18ea0e4c64f055a) (w 0x1d0c30881c90f82 0x67e0cf864a8393 0x19ec21641c98392 0x7361d383ab0a12))) (q (q (w 0x194c0dd81c90aa9 0x10d40cf41c98c42 0x194c0dd855503f3 0x7120e4c1c90c42) (w 0xdec2ff863b0326 0x1a741cc85730c22 0x110c06285d1080e 0x170c21f86470752)) (q (w 0x67c2aa81f90c9e 0x58c35740c58aaa 0x7e41c187550c8e 0x73428e86bd07fa) (w 0xd4432585ff0eb6 0xc6c06282ad0556 0x194c0dd85550392 0x6cc32940c58c42)))) (q (q (q (w 0x1bfc327419f8c42 0xe4438686110b9e 0xe942c880fb065a 0x314317819f0c96) (w 0x188432981bb0aaa 0x67e1d985ce818b 0x6ce1e481710851 0x6ee2dd80130b79)) (q (w 0x7162a7815f0c4d 0x72600b80130949 0x736155833f04a1 0x7e6272801302b1) (w 0x7f619483db0861 0x1b82100c4410b25 0x1341da42078492 0x6ea08ec11d0a8e))) (q (q (w 0x5da0ddc5bd002e 0x9b413d41778106 0x5ac00640838106 0x946369827a847f) (w 0xe5a129c32b0691 0x50a096c2ed025a 0x4b2091c12308fe 0xee4333412d848e)) (q (w 0xc341454143831e 0xcf4180835484b7 0xa461c883b4851f 0x50a14ac18b09bd) (w 0x62c14e414385ee 0xb3e0c582a0856b 0x139c148815f0bd9 0xd0c1a082a085ab))))) (q (q (q (q (w 0xbfe0fb81f10316 0xbfc2d682ad0539 0x7ac0fb81f10316 0xbfe1518282855b) (w 0x62c185c37b06e9 0xcb407d87908623 0xff434782948657 0x17b418882a10636)) (q (w 0xa56262818b055a 0x1cac1b3815b0ebd 0x64c350866b0ce2 0xc4609f847a855b) (w 0xbec174816702da 0x5b616a84f482cf 0x1c4424883870441 0x13e4338818907c2))) (q (q (w 0x13940e484a70f2a 0x7dc0f581f1052a 0x88616d82910bda 0xbd435680af0511) (w 0x12940c4822105ba 0x7242538383000a 0x7ac0f8829509ca 0xb6c14885ed03ee)) (q (w 0xaec14140af82da 0x12940b680af0b5a 0x17b416d8383000a 0x7c414a84e50522) (w 0x8860c481f703d6 0xb74186823f0835 0x2bc2d684f50442 0x19c41c18005094a)))) (q (q (q (w 0x724253879509f2 0x7ac0f8829509ca 0xb6c14885ed03ee 0x88615d825a815f) (w 0x129c05784090989 0x139414885ed0392 0x7dc0f881eb052a 0xfd41f981de815f)) (q (w 0x8740b384fc8393 0x19c41d984090dda 0x12b427b867b09f2 0x13426b416789fe) (w 0x7d413c41df808a 0x1d20fac6a10cd6 0x12da117c07b045e 0x2211fc3230476))) (q (q (w 0x108212dc315060a 0xb6406b42798612 0xb5619e829a852b 0x88216cc1510235) (w 0x95c09742218132 0x4be0d083d503c2 0x686158839d07fd 0xfc20f0c3cb04b1)) (q (w 0x2212bc3c5072a 0x1a20dbc227036e 0x1bea034c1ed061e 0x33c07841c98392) (w 0x3c608385ca819f 0x16fc083c32d0b01 0x17020f6c5c90a3e 0xbb409683490f62)))))))) (q (q (q (q (q (q (q (w 0x96612380f10812 0x19ec38882290b81 0x192426484c70ce2 0x75a174c0f10812) (w 0x17040cb803f06fe 0x89424c822908fa 0x131c265866f0cf6 0x91c20485c30b6a)) (q (w 0x3c417482e105e2 0xfc137834c807f 0x1c3438785bd0a8a 0xe4412382590b76) (w 0x16fc1c485c703da 0xfe2e685c90a3e 0x32c277804705b5 0xc9434840478b72))) (q (q (w 0x16e4164804683db 0x8a63d985ba808f 0x9662e4803f0b72 0x9a40f680bd09f5) (w 0x1514078825905da 0x16e416185bf008e 0x1dca0f6c5c9007e 0x2e411482ed04d2)) (q (w 0x151407881ed0176 0x16e416185bf008e 0x1ed205cc5c9007e 0x12bc140818d071e) (w 0x2f41eb850f0472 0x10240cf83b30e22 0xbb43db85c10562 0x1e242e340bb81e2)))) (q (q (q (w 0xac43d985bb0176 0x11c2a280b90b7a 0xfc2dc82c30b7e 0x1ee42de40478b92) (w 0xb0c2df8047064a 0x17342e4803f0b72 0x9a417681e4807f 0x2e623484ea808f)) (q (w 0xdec31e811509e9 0x2ec28b85688177 0xa9405d8568817b 0x8dc03940bb817a) (w 0x16e41c185c680e7 0x16f400285ba817b 0xa020cfc2af0576 0x9420f2c07f031e))) (q (q (w 0x5fc0dd41ed8d92 0x8a620980f10b92 0x94619680fb0699 0x10ba0f4c1e90ff9) (w 0x63c38242598dfa 0xbbc2ed8564831f 0xca411d834905ba 0x16e41f085b50782)) (q (w 0xb6e1d884130452 0x74400a802f021d 0x7fc136828103ae 0x4ac16d819905d6) (w 0x19ac2da873506c2 0x178428084cf0936 0xe041fe84f90d42 0x3c42e482290b72))))) (q (q (q (q (w 0xd1421740158826 0x25400181b503a2 0x114c24f84670916 0x10ac11181d08007) (w 0x74a04ac3290476 0x122c0008011036a 0xbbc04a849f0006 0xfdc0c786f70e56)) (q (w 0x11442f0801507e6 0x6ec14685c30b6a 0x13dc33d84f90d42 0xe041fe85010936) (w 0x172411485b90b82 0x1e0a000c41301e2 0xbc0da40038702 0xd22008c1d103ae))) (q (q (w 0x1b3a00ac3290476 0xcb42e6402f8092 0x1cfc2e640498b02 0x1260248095807e) (w 0x16e42e381070f21 0xe12078c03f0452 0x11141f7410f8e92 0x26c00f412b82aa)) (q (w 0x7c3fd84f4803f 0x55403d401f8552 0xaa400f80ca82ab 0x63e04e84f4803f) (w 0x7c2a287ad0b01 0xc6c3ec85c90176 0xc242d341b585ba 0xb5c0da85bf067e)))) (q (q (q (w 0xd2a0dac29b050a 0xff428084cf0fda 0xc542df856501fe 0x7c2a282dd0612) (w 0x74e3ec85c90176 0xa0c06c8029013d 0xa60e981b5003e 0xa42b2879d031d)) (q (w 0x3ec0784029836a 0x2542c085cb0aae 0x7c2a280bb020e 0x169a04ac7d90b92) (w 0x16fc3a1833d067e 0x172a014c029012a 0x91c2e385570e7e 0x2543c08250812b))) (q (q (w 0xcb405d82a50b72 0xa9c2e482a30b7e 0x160400f85450052 0x2560d382888053) (w 0x6a205dc23b0ef9 0x1caa012c025042a 0x1a840c983b308b2 0x2ac22740f18cd6)) (q (w 0x2bc26a40a7814e 0x2be0cf85c88157 0x41e30b80130c4d 0x16ec2a2871b0ac9) (w 0xe4c18e418f8b96 0x4561c38114833f 0x2ba092c4450249 0x10ec3a240af858e)))))) (q (q (q (q (q (w 0x6a61be83fc834f 0x7d20d7c1af047d 0x60c13841b58326 0x75e18d82ce83a7) (w 0x59a097c051025d 0x3dc02f416786fa 0x15e0c1805680bf 0x1c5a07bc4e30219)) (q (w 0x102438f82f902d6 0x4360af855d0a7e 0x19ec0c1c3630b01 0x15140c784ab0cde) (w 0x4c1398093021a 0x6c20c7c5af04d2 0x130c1ec818f088a 0x54408b83f0831f))) (q (q (w 0x15a4296825f088a 0x76435c41f586f6 0x63c0fa815f021a 0x1413480130b5e) (w 0x44c0908622821b 0xdec08780d08243 0x14146810d0ace 0x161c1c1859481a3)) (q (w 0x43e00480aa821b 0x1c420c7c2410831 0x19407641ff8812 0x8fe30980b48447) (w 0x906350866b0e41 0xe7a138c3010f79 0x34432e428580a2 0x57c2e542a78a3e)))) (q (q (q (w 0x120c2e542c78cba 0x9a4049857b0b32 0xa9c31b8661064a 0xdec1b5811e859f) (w 0x111c0a8865d000a 0xb1c2ae82a7059e 0x91c3d141498292 0x9ac1368180854f)) (q (w 0x93a0c0c28104f6 0xdda127c2e505ee 0xa2a0dfc3d9037e 0xfec01f41a5834a) (w 0xc40e58186807f 0x2b407a866d043e 0x12ec267834d0b02 0x148c28e852108e6))) (q (q (w 0xb84178842f0e7e 0xb42e583250812 0x170c01f85c9016e 0x2dc01685cb0bb2) (w 0xc62e6826f064a 0x17241fe823f03e9 0xf640c14187807e 0x19ec337838d06e6)) (q (w 0x16fc2e3818709ee 0x17343218580830f 0x1e540fac4f70cf6 0x61c05b802d0b96) (w 0xfc2e485cd0062 0x4543f284f4843f 0x6fc0c141158726 0x13dc33d866f0726))))) (q (q (q (q (w 0x16e408a852d07fa 0x16fc06885bb043e 0x1734018818707c2 0x1f3427a803f0b92) (w 0xff40b38565061a 0xadc08a85c10a5a 0x61c1f0821f0b72 0xc42df80d10b76)) (q (w 0x16d42e1802d0b96 0x2dc01f85c90b9a 0x4560bf85bc8063 0x874207812908e9) (w 0x7fc27e87150116 0x170c20480f10766 0x13e4338866b0b6a 0x64c01f85c907fa))) (q (q (w 0x172419585bf0e7a 0x6c42e0408b807e 0x2f42dc85c70116 0x16f401485bb022a) (w 0xfc2e485cd0062 0x70c0f140298b02 0xe340a885b309ea 0xa601885bd0052)) (q (w 0x16ec2e6823f0001 0xfc2e481bb003e 0xf7a000c0290a8a 0x6b41bc82a1046a) (w 0x91c2e084ed0063 0x126c00085c70362 0x7c2dd83fd0a02 0x172c11481bb0b72)))) (q (q (q (w 0x151401f85c90092 0x8c06440018052 0x5040e184f5009a 0x42df80af053a) (w 0xff2000c0290a8a 0x6ec2e585bd03ea 0x601f85c90002 0x67c05e823f0ad1)) (q (w 0x172401485450002 0x80c20b4001807e 0x95a00fc2f10692 0x94105813d02f2) (w 0xf1c08986230242 0x1dc4276402582a2 0xa3a014c5010936 0xbbc30c403f8546))) (q (q (w 0x22e3ce80aa8093 0x1822057c3090349 0x1a1a05ec65b0a16 0x456164820103de) (w 0x144c00085e70179 0x15ac08a827b0d76 0xb2430182690402 0x1adc009814905da)) (q (w 0x2f634383fb0d1a 0x45605e87a10c05 0x1fdc28584ef0155 0x186205ec0bd022a) (w 0x180a08ac6290292 0x179c32d41218586 0x1aec28980930aee 0x52413482ed04f6))))))) (q (q (q (q (q (q (w 0x189430a808d0026 0x156434e82b1057a 0x27405541298c66 0x5fe196859482cf) (w 0x1854176808d0bd1 0x16520c1c3a30db6 0x196c0bf818301f6 0x18cc09484370cb2)) (q (w 0x2f430185590242 0x102433e40bd8002 0x2f61c480bc8243 0x4a617683250bb1) (w 0x195c000819f0409 0x205ec603017a 0xe6c097418382be 0x61e0288456825f))) (q (q (w 0x153a0ddc16b0a7d 0xd6a0dfc54d01a2 0x186a0fac35905ae 0x15b2100c62b01a2) (w 0x562101c56f01a2 0x178a0acc4e501a2 0x67413881db0372 0x40af8117056e)) (q (w 0x1be41d0812504be 0x6fa08bc44502a2 0x2f409281170306 0x2c0c481da822f) (w 0xaac34082d5036e 0x2f408b825f0742 0xe2c0f04117830e 0x45c22280b5029a)))) (q (q (q (w 0x60c2a54117817a 0xb6409880b4830f 0x61a0dbc38d0ca2 0x13bc1ab4187822e) (w 0x61c1a182730c1a 0x13bc15a41b9822e 0x78615781db8b06 0x17dc06885f9030e)) (q (w 0x47208bc1170372 0x5340be8131071a 0x1124026818a823b 0x4741c6838503c6) (w 0x5ac0f6411d816a 0x536206847a8263 0x61e17682f50ad9 0x1c2a05ec5570179))) (q (q (w 0x78e11683df046e 0x7261d9837f0391 0xcd2102c29501cd 0x82e1d9866b0ce2) (w 0x696004825b0349 0xab20a6c3bb0299 0xecc10580f104ee 0x2a407640f186fe)) (q (w 0xd841fb81c88417 0x43a0e4c50f09ba 0x7240ff410f8016 0x86c0e841c98766) (w 0x7462748497047a 0x127c10dc3db0d31 0xdfc0e4421f863e 0x168c29b41c98326))))) (q (q (q (q (w 0x8b6232834a8453 0x8de1838319021d 0x43e1818313021d 0x6ca0d1c1a30505) (w 0x66408541b38876 0x19ac350837d01ee 0x10bc1f9866909f2 0x19ec21883dd07b6)) (q (w 0x4fc0a640f789ee 0x10241d9821d0816 0x13dc33d84f90ce2 0x7b2085c4ff095a) (w 0x80c0b182f90122 0x189422281d90d5e 0xff427c835d0216 0x45430585d70c42))) (q (q (w 0x45a08ac2010e72 0x45608a838106fa 0x9609280250169 0x408a81b10c3d) (w 0xbe4098412587c2 0x18941ca80248263 0x71408a861f024a 0x42a012c3fb0002)) (q (w 0x77c065410b86ba 0x9630e80250576 0x9601284b50c4d 0x17b208ac2a30345) (w 0x4c0a441258f9a 0x5260b586828027 0x10540e781cb0d35 0x4c176800504d2)))) (q (q (q (w 0x8cc06385588333 0x11c193819900fe 0xa3406882cb0026 0x141c181c704e6) (w 0x11c0cd8632808f 0xe0c068828d038e 0x6c43204047800a 0x84432b812d018f)) (q (w 0x6c2096c3270026 0x666096863503b2 0x4c0b582690809 0x66600081990af2) (w 0x40a0cdc445036d 0x19040cd865706fe 0x4b431a864b0332 0x3e43794047808e))) (q (q (w 0x4b607c87988207 0x1ffa0ccc5a90185 0x66e13980d9014a 0x109c39583cf0c81) (w 0x1a8433d865d0cd2 0x132426382dd05da 0xcb407e86970bd2 0x14e40a585f08347)) (q (w 0xfac0f183788297 0x14e40a5807b0072 0x1fc08c81a30266 0x11a40a083850cbe) (w 0x2fc3ff8093016a 0xabc31a819b0af2 0x3ba05fc5ed0b06 0x17a2077c16f040a)))))) (q (q (q (q (w 0x3e4177865f065a 0x18d41f485790122 0x189c05f84ef055e 0x188c05a4047808e) (w 0x1441de40bf833a 0x52e0a7807a80a3 0x1de20cdc32d05f9 0x5cc226419d862a)) (q (w 0xac0c041a3862e 0x5de0bb8180836f 0x7161f9878f084d 0x3b20e5c33d0939) (w 0x1d3c2a540ed81ae 0x73e00b87ab0a9e 0x73c0efc4b50ab5 0x15620e7c7390aa2))) (q (q (w 0x69e25481cf034e 0xc5c03080d701d5 0x15042af81a70a7e 0x3ae05a83cf0952) (w 0x149407e82930459 0xcb406b80e700ca 0x15042af87390aa2 0x1e9c16e83cf00c2)) (q (w 0x4b20d3c0b50952 0x15340d3853f0dc6 0x157c39c8551065a 0x4f2075c0eb0a82) (w 0x5ec21380e50226 0x3ac05a83cf0952 0x2d41e784a90846 0x4b61e7842281cb)))) (q (q (q (w 0xa940fd87db021d 0x5c3d5854f0a96 0x10dc21d855b0ab2 0x39429f80a1025a) (w 0x15042af80b501d6 0x28639c85510952 0x1eac2a582a50fb5 0x156418b810f0a7e)) (q (w 0x712072c0170a9e 0x10bc1a480b30322 0x19ec26785d503fa 0x13e427b85010cd6) (w 0x152c12387ab0fe2 0x5c2a780e50ec6 0x104c2aa80e904e6 0x2072c559065a))) (q (q (w 0x19ec0cd85d501ee 0x1534075c1a909ee 0x156c2ac86b901ca 0x155407484370876) (w 0x1ce42a8832d0952 0x2842a985410abe 0x3a40758558825b 0x15442a9832d0aaa)) (q (w 0x100400140eb8e72 0xf840d980bd05ba 0x1ce42a8832d01d6 0x77c2a9854d0abe) (w 0x7 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,52),(1,633901773084875481894166454296),(2,66527433515093),(4,119860593524869),(5,119860593524871),(6,85770900635676),(8,812187197062818173496804843588),(9,8322211925),(10,12987079838376689000521),(11,139102516093015),(12,11812315269),(15,114860939934234693262360653),(17,11812380805),(18,117658012614742),(20,933473892936774253177178030153),(22,16979787863),(23,16174882951),(24,16107888711),(25,13577884560991651110985),(31,1153045214363574485),(35,74959046060272253382598687),(36,9298113844446847803421),(40,136352931848312),(43,59157582676319694354885823030704128004),(47,386578382959305066761281567924922548912145),(48,1139540462795194525),(52,1013422626637512837),(57,16040190086),(64,1932165742687141920),(65,1531274456545533971),(67,102762421323924269040902169),(69,131955892609156),(71,16980517084),(73,2097309),(74,1031445275242299525),(80,139103590088728),(83,14647012049144898576388),(84,1826971),(85,16107225220),(87,8302007727800557142149),(88,11363987057710318657556),(89,2515281262251981731506388558430236),(90,172),(92,17181155473),(93,12986944720490987782175),(94,16979460168),(95,132506520821961),(98,876630),(99,136355548954724),(102,1013427024415490181),(103,3189150858733464753756797465435141534170456086),(104,123703179010133),(109,1080973870188404841),(112,314474553079800153584981114928),(114,2821370974080876785480224633325581067631190040),(116,548888),(118,990911777406689420),(119,95118293106828),(120,1032479775865289177382445940789),(123,4203863353472283909924804678961923531072815157),(129,12987079838376688607261),(130,27112800355),(131,1139547059529613432),(133,567653630469602260047068508300723681247285),(134,1080973869852729374),(135,1139542661952872654),(138,69219305198682468769243342),(139,123703179214920),(142,1974425),(144,572025879401316412),(145,3910970979345934680080),(146,614084758375580238029186449528),(148,4686035998007800537120),(149,1085498367919530129),(150,141304223957016),(151,76171182104325042814394501),(152,37783396443444093468778516),(159,945897415875457571913424764975),(160,177),(161,114860497212371975625351241),(164,14020088513048594522141),(165,114358941221000),(166,4237311749177297981555786200275051154778791982),(170,1085481869137510536),(172,68010121097625910757654649),(179,1080981019094589574),(182,10201645188),(187,65969835572562788519445135619644628998),(191,1080933737074270303),(192,841831266642862133021270769670),(193,991257),(194,140754468642973),(195,954848891298914397),(196,13221544068),(197,13355761796),(199,12986944723789791436832),(202,279807698323500492044639010848),(204,9150292209823202197624),(205,1720444883153936415),(206,7859236316688510255249),(207,1646745),(208,1139547611097391305),(209,1139527814250373253),(210,65894427121817113412665477),(213,1026932878649892996),(215,3579060206902842753046),(216,1966309),(217,139104395952301),(218,126034354072506568654004260),(219,841840031871594702192673103892),(220,1013427022267809864),(221,5756068766864311230488),(222,118761685852295),(223,8301998720047989596184),(228,38388006967745193089605705),(229,74961702855361106359713912),(230,1153045214095073481),(232,125732454690528032190963780),(233,119998505593084561550655492),(234,684620819498737717),(235,118206493655135),(236,16175079581),(237,14497276057),(239,10201530392),(240,15101255833),(242,12544457057050213064777),(243,15053020595190753755202),(244,15034212557),(245,13758414980),(247,900805693085909013),(248,13892632708),(250,1153045214363582672),(251,14697939076),(252,9335034403677772824780),(254,1720444884227989583),(255,14020097521898996146268),(259,257520848090801439051752808456),(260,9150485859658302169097),(261,1004423675800428684),(263,594278926303840326245927731336),(268,76473413554718501531525273),(269,38387564173825980926386208),(271,65799361937179488462671738836804452384),(272,1013427027301343385),(273,8117414164280441520273),(274,15237582624165011775561),(275,118210990497924),(276,8855337954478413062225),(277,1966312),(279,932341889620869256),(280,16980582641),(283,1139542661952815261),(287,1974501),(288,126034354072502719557697556),(290,123314603042287727034376258),(295,20771459326487225480858085001590751248),(296,12987079838375883300889),(297,12986944727638283509791),(298,9445818456959042117839),(300,945893789097935672682845290564),(307,16108003543),(316,9445818456959042101453),(318,981897982156275784),(319,1860114197976457303),(322,1044945626281123973),(323,118761551667348),(328,16711204996),(335,999917878962102407),(339,36574175475930884628619296),(346,118761685303428),(348,8120721461),(352,977398225181523992),(358,871584748436961944105837625376),(362,123709756735703),(371,1646724),(383,1013430876867567812),(389,1622121),(392,285879952189649323800356369704677015495351146732011564),(399,119688342092277903713206338),(411,139098422378520),(434,227057674731607),(450,1900680),(471,9150666049822886010953),(479,2271899778577775274351287710793772),(489,1135039063399366860),(495,16108085454),(508,38388006967742993730805780),(512,9445872460014408704024),(513,16980582616),(519,119688268305299409180672066),(520,15369027716),(526,110512730996760),(530,25636462686),(537,572023680109625431),(540,85770363478049),(542,17181941936),(549,12986944728738130296861),(555,1646728),(557,117111478493320),(558,15385147560759206117436),(559,37782326446705681499455508),(561,3547445),(564,1548445),(567,3350811),(568,3547421),(569,3547423),(572,14942340130748496445506),(573,262470492037476332793191841836),(580,8117454704923425013893),(581,3252551),(585,10537279629),(588,3449161),(589,3514697),(590,1117012568181407864),(591,14610298737421724516418),(592,125353319235684),(593,109960156446792),(594,116557226213460),(595,138547458769020),(596,2072765),(598,3481969),(599,3449173),(602,249),(606,3514711),(610,8993669246),(615,3514721),(619,117656737841238),(624,7305482663674281328672),(627,83571877380120),(629,17181409425),(632,227057339220050),(633,123154295980128),(638,14020088513050473963580),(642,79173830869008),(666,1974449),(676,1080989268317249641),(683,2072817),(698,11812274213),(703,14362091615),(706,8993669150),(713,17181843613),(718,7895751456283714879520),(720,85771571437601),(725,684622464738852880),(728,127555161104517),(746,210015244525659),(748,4686035998008270356512),(749,1139543212715376797),(753,981897982155882520),(754,12987079838376621940768),(755,14020097521897922011165),(758,136348435513464),(759,14020088513049064284205),(761,8892303531561723658376),(777,16175112365),(798,15571017863),(801,1720444885033213983),(804,106390158108042179981795401),(817,210015244755038),(821,3416421),(824,3416445),(825,37782916796576829731733536),(826,4686035998008270037021),(827,37783433354953239219109920),(829,3383679),(831,4686035996358398615581),(832,123709488226505),(836,977365239832674376),(837,977347095474798616),(842,250093207781356229803358027796),(843,12986944728737324982289),(844,4685968444013859700768),(848,3416405),(850,1139543212447015108),(856,9445872508951536042172),(859,977365239832690760),(860,8855464059666629992472),(862,3449209),(870,16175136904),(872,140754468339869),(876,14430052505),(878,3137879),(879,257520848090832965900827885576),(880,257520848090832965900962103304),(882,4686035998005518393373),(885,4686022487209388245024),(886,1711437685778645084),(890,12987016787981905764384),(896,900799097895395409),(904,14020088513050473963612),(906,107599010140684363212816420),(910,99136086640974748803276808),(914,136904567431369),(919,1720444884832100399),(920,702630817612669013),(924,2072801),(927,572025880273813598),(929,123709958054101),(931,4686036011203080937503),(932,15570378887),(934,99136086640974748669124625),(937,1622127),(939,9298276037813631156400),(940,13134550210374026240036),(942,141295700902000),(945,14430150857),(946,4686036011203081019423),(949,138546787393631),(950,227057674985566),(954,1139531664621674661),(957,1067478469435760772),(962,12987016787982040137801),(963,3088737),(968,4464621025928227135520),(969,14093884498193632993367),(970,206716307120201),(973,36573843403010710727557149),(974,14497276039),(977,4464580493531446640672),(978,7674638263315883761800),(979,1139536614571606189),(980,4464580493531580956752),(981,38387859393790403114426397),(991,77380144848956865694474416),(993,12544240884268099248148),(994,4612122917624860639254),(997,120960776315013),(998,8117540287063193264261),(1005,14497276111),(1006,10268868753),(1009,12987016787982039588881),(1016,206716307021897),(1017,228706539577417),(1019,118760745934983),(1026,16174678152)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2550303,get4 s2550303 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2550303 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x39428080810365 0x12d42ad83810fe2 0x154c39c8551065a 0xf841be80e48103) (w 0x1ce42a8855f017a 0x156c345840281cb 0x157c200808101ca 0x9cc2a987390aa2)) (q (w 0x12a4050812d0006 0x27a001c541016a 0xc2404982870f96 0xa8c16a87db0bc6) (w 0x404981ba8103 0x1af43f881b909fa 0x190c28d851d0ce2 0x10242a080810a9e))) (q (q (w 0xc2ae855f0aa6 0xe0420e854a8103 0xcb40a0873f0aa6 0x15742a080810aa2) (w 0x12d42ad855f0006 0xdec14282e68103 0x156c3f8854b07fa 0x147435e84b50aa6)) (q (w 0x2862ae855f0c86 0x6405783d30279 0xa8c04581110046 0xe043b28551088a) (w 0x152a00cc55d0aa6 0x12d42ad80190ec6 0x5e40bd80a10a9e 0x15042af80b50102)))) (q (q (q (w 0x184c0d840198006 0x149200cc0b50032 0x3f4234813d00ca 0x19d4375853f0226) (w 0xcb42048535078e 0x40d8854d05da 0x1504001855d0032 0x178a011c0b50abe)) (q (w 0xdb410a808185aa 0x44c1cd813d0d02 0x202050c2ab0282 0x11a4050868107a2) (w 0x1574155867f0a7e 0xa7c09784e68103 0x20615580810636 0x6fc04083e1022d))) (q (q (w 0x15340e387250ab6 0x7640a4853e8103 0x1024216851b0ce2 0xf641ca83ec8143) (w 0x111429a83c70142 0x157c00180010aba 0x154400c854d016a 0x9d420d40a18046)) (q (w 0x122c0b2801109e2 0x127c23d83e3020a 0x1cbc216814d08f2 0x19c433d849b0286) (w 0x140419d83330d42 0x1e5439f84f909ee 0x34405085590706 0x49c2a0855501d2))))) (q (q (q (q (w 0xd7c2ae854d0812 0x8c2a880810a96 0x157c00180190002 0x2011c1df016a) (w 0x19c40ec853f0292 0x45c1c083fd09f2 0x13e2040c54d07c2 0x155407483fd0216)) (q (w 0x2042ac86b90002 0x153420484b50ab6 0x1db428440818aa6 0x39620487110143) (w 0x1bac07c85930a7d 0x3ae2ac832d0882 0xe0407e85ab0709 0x156c3b286eb06f6))) (q (q (w 0xcb417680e501d6 0x8c2a980810aa2 0x157420480190a9a 0xe2af85410006) (w 0x660c380490af5 0xd3a011c1010ce5 0x14ca024c24d0202 0x1c04114408181fa)) (q (w 0x161c3b2860881cb 0x416177810281d7 0x42e2fb82ef0ad5 0x17ca08bc79d0569) (w 0x4b605581890316 0x1a92097c19d0355 0xacc0964141872a 0xa4424e412d80b2)))) (q (q (q (w 0x7ac0f881f70306 0x135c15482b48287 0x178c25a85ed002e 0x7ac0fb81f10286) (w 0x4b40fc4143894e 0x7c40f581f70286 0x6842f681d5094e 0x7dc0fc80ab04fa)) (q (w 0x50c0f881eb094e 0xe040a084a0825b 0x320a0c1890156 0x5442c286d1020a) (w 0xff428084cf0876 0x5040a184a50156 0x41626284a7025a 0x129c082873909e5))) (q (q (w 0x414118849c820b 0x7ac25381f70156 0x2740d2410583e2 0x5061d283be825b) (w 0x4a0a1c2ed049d 0xabc15a41298252 0x41608280008293 0x536159805903b9)) (q (w 0xe840a6818309cd 0x62c05581890946 0x5e602c85f2829b 0x5e20bdc39506dd) (w 0x5d40be4179857e 0x8a0bac221088a 0x1612011c16b05ea 0x5f6082867301fa)))))) (q (q (q (q (q (w 0x5f40b180d701cd 0x3404c828905ba 0x5d427982490046 0x47c029850500da) (w 0xec41e281f702a2 0x5ec25183690226 0x62405580bf072a 0x135a006c1050826)) (q (w 0xf643c9842b03ae 0x414204818b06e2 0x13143f884f70cf6 0x3425080ab071a) (w 0x4143a384c48047 0xad426b406d8b0a 0x8c27982bb00da 0x62c0bc84a30702))) (q (q (w 0x624055800d0942 0x5240ac400d8002 0x56c3e1402389e6 0xbb435081b508ba) (w 0x12841c087f30326 0x1b6082814d0822 0x1b426b830b0009 0x62c000800d094a)) (q (w 0x7ac0fb81f10046 0x12d42f6400d801a 0x754006c00d0047 0x340b640238046) (w 0x2fa06bc01d017f 0x1c401d40e7809a 0x1c602280be8077 0xcfc0e54105809a)))) (q (q (q (w 0xa940de81248293 0x82438e4125862e 0x1da0a6c6050a72 0x33201ac07b006a) (w 0x1c406540cd809a 0xa038c2bb019a 0xdec11540cd82be 0x5661f083390866)) (q (w 0x10cc2bf80710b19 0x56408680050b12 0x16066828d07c2 0x47c19c837b0865) (w 0x18d405a81450b1a 0x43631c8105096a 0x2fa0acc1510da1 0x9e4004c0090016))) (q (q (w 0x2e1518255007e 0x7d41ad82170011 0x4f201fc2ab039a 0x44e0898065028e) (w 0x8e022804d0045 0x1160298147023d 0x17fa026c0430231 0x14c3d2411f8066)) (q (w 0x56e11d8252828f 0x44a098c0910261 0x4c42ae4113879e 0x834132416d8a7e) (w 0x19403d822f027a 0x18f40738384827b 0x64c0784175870e 0x10c02580aa81e3))))) (q (q (q (q (w 0xa840e180be8087 0x3604d800c8157 0x26e37685ef0281 0x50601187750231) (w 0x8dc0b980b5028a 0x163a0bcc1f30cc2 0x440c9817b82ea 0x1624175831f0916)) (q (w 0xcb41948247051a 0x126c256803302fb 0x1e443d1850109fe 0x91c0bc803387fa) (w 0x3cc03e80d282f3 0x83c037c06f01ea 0x3942378053029e 0x2ec0c7834d03ce))) (q (q (w 0x19ec267832d0336 0x13dc280859508e6 0x191c32d83fd0a06 0x7cc1a181790c2a) (w 0x1e8a03ec0d905a6 0x162205dc61b05da 0x1e443d1832d05da 0x165205dc2470176)) (q (w 0x1f405d865b0eca 0x2ee398861a80fb 0xce12380330f46 0x1a843e181750c7d) (w 0xff4177809109f2 0x1f401986150aee 0x1e4419685408067 0x3a4019855f0ab2)))) (q (q (q (w 0x1f604b84c48067 0x704150823506f1 0x196c05d82a681a7 0xcc06980088177) (w 0xce19685868013 0xff428084cf069a 0xcc30440f38c12 0x53c037807881eb)) (q (w 0x11bc07a85870336 0x3cc072824500a6 0x11cc2ff834304ca 0x180c27b867b0a06) (w 0xff428084cf0bca 0x1be06980d90c12 0x37c071816101a9 0x11bc0a7807b00ba))) (q (q (w 0x14bc11c824500a6 0x1243d180830206 0x1bc2b5810b03de 0x11c435084cf0bca) (w 0xff428184f90a02 0x17fc30486030a96 0x57c07480090bee 0x19141e684268013)) (q (w 0x198416e81730052 0xff4123834f05da 0x1e441fe87870636 0x1e42014c0090c36) (w 0xff4280849b02fa 0x12607482470f46 0xfec02482d10535 0x12b408f831b0686))))))) (q (q (q (q (q (q (w 0xa43c883fd09fe 0x1260bf865a8053 0x39402980670295 0x12402ec34d0472) (w 0x15641fe8501099e 0xa60af80090052 0x140426780f500b9 0xa40af854b07fa)) (q (w 0xbbc2b040098012 0x1e44123832d0f46 0xa63c8832d0b12 0x15dc17781030b29) (w 0x140426780290c2a 0xa600480bb07fa 0x18242b580330f35 0x2600480290bee))) (q (q (w 0x1984014c75d02b1 0xce1f087a305da 0x1261c680230d99 0x5dc015807d0185) (w 0x1763298321093e 0xd1429e80530b36 0x1a8401982490476 0x1404267818f09f2)) (q (w 0xf84014403387fa 0x8ec0a180298cc2 0xcc1a6834b0492 0x157c1fe8501099e) (w 0x241f086530c36 0x155c3b5403381d2 0x1be3d182ed00cf 0x9ec1fa809b00cd)))) (q (q (q (w 0x1a8407483e10f86 0xca41fe84f90ce2 0x1e601180c280cf 0x63c2f2806700fe) (w 0xd141fe8501099e 0x24196854100de 0x124c0aa40678066 0x155c29d805300df)) (q (w 0x133c1a682390107 0x96204dc3fd0a02 0x1ac41d885530326 0x157421d81730bb6) (w 0x8ec16e81430136 0x10941a6834b0492 0x3a400483e100ce 0x13dc33d84f90cd6))) (q (q (w 0xcc1fe8501099e 0x26e196858880cf 0x26c2ab86630c31 0xff427b867b00ce) (w 0xce0af80090066 0xd2c17685570c0d 0xff428084cf01ea 0xce00480330bee)) (q (w 0x1582033c11d0abd 0x19c42ab85990bce 0x19c1fe832d09f2 0x10f2033c0090066) (w 0x149c2bd81530876 0xd2c124823b0286 0x19c212834d0896 0x13dc280867b099e))))) (q (q (q (q (w 0x241f080e907fa 0x1862033c15f0066 0x13e433885e70aae 0x19c2b6861b07fa) (w 0x181a033c0330012 0x17dc2b58131017a 0x241f0803300ce 0x30c0f2805c8013)) (q (w 0xce27c86a10046 0x17603f81b700f9 0xff407480330b35 0x194c02e40338abe) (w 0xcc0ad859a80bb 0xd1c1fe8501099e 0x4d403080ec8067 0x53c05a804d00ca))) (q (q (w 0x14c061807d02e6 0x198416e80fd0a7a 0x91c3d4859b05da 0x1743ee404d8cb6) (w 0xd24124823b0a7a 0x13e428086a1099e 0x13401483fd05da 0x1b2014c55f0066)) (q (w 0x1fc04b81810056 0x5bc0a087568057 0xd0c1fd80b5028a 0xfac022403385ba) (w 0x164c041853b016a 0xbb42ab859901fa 0x1e2019c0330012 0x1a8414680c50056)))) (q (q (q (w 0x1404267801509f2 0x24019802907fa 0x44c2fe40158006 0x3f405e852f01ee) (w 0x5bc303832d0336 0x2d42ea80eb0b0e 0x13dc33d85ff01d2 0x54004860907fa)) (q (w 0x42409e401582be 0x2cc08285310eb2 0x1e9c0fe80fd0c1e 0x5cc30a8589028a) (w 0x198c30c8557016a 0x3641a182dd068e 0xa62ea85d30c22 0xd242988239028d))) (q (q (w 0x16240a2832d01fa 0x242a68029016a 0x13dc33d84f90cd6 0x186c1fe8501099e) (w 0x5ea00ac15f002a 0x15842a080910f86 0xcb41fe84f90d42 0x540048439068e)) (q (w 0x5421c832d0b0e 0x66c07b40298012 0x15dc0ba85610ae2 0xb7c177853f0aae) (w 0x13dc33d82b90032 0x84052401987fa 0x8602980c300f6 0x53c010833702d9)))))) (q (q (q (q (q (w 0x133c1a482390b42 0xd2412383fd0a02 0x133c14680c50032 0x10e401483fd0a02) (w 0x82015c009002a 0x152c080852f029e 0xd2411c802b0ad6 0xa3406280290032)) (q (w 0x10e41fe8501099e 0x158200cc009002a 0x2400c80fb01fe 0x3e42c44019802a) (w 0x2400a80190ada 0x1240ba85488013 0xe0af80090006 0x1b7a004c3290435))) (q (q (w 0x2fa00ac1930082 0x6c200cc167012a 0xa22010c1850876 0xa60b380bf0912) (w 0x109c09d820b0155 0x1e0b98007016a 0x1b7c10481a3025d 0x1c0b38289031a)) (q (w 0x91c1d7832d01f6 0x8409286050b2e 0x5cc0c2843b0cae 0x6c2010c63505ba) (w 0x33a015c2dd011e 0x87c09383dd014e 0x3c05a80090d32 0x134c239832d01fe)))) (q (q (q (w 0x1dec213400984a2 0x1d8c004809f0512 0x181412385970952 0x192c16e86570ec6) (w 0x18d417182f30bd6 0x156c01580210af2 0x197c16e808f096a 0xcb42cb4009896a)) (q (w 0x53c2ba8240801f 0x1b7c29c84c9007a 0x91c0c98015069a 0x563208657075e) (w 0x1814010c05108ad 0x5604680150057 0x6c4007859701f6 0x18d400486170ab6))) (q (q (w 0x197c16e808f096a 0x18f400c4009896a 0x6b43a94019870e 0x8241d786e1032a) (w 0x190401083b30c0a 0xcb407d824d0032 0xb7405c85970a72 0xbd42bc82ed0c2e)) (q (w 0x156c223865d0cae 0x6625a86350012 0x81a019c0370d99 0x10630285390412) (w 0x5441c685b11009 0x4cc03a8040808b 0xcc08c80b506f6 0xa840d68039006e))))) (q (q (q (q (w 0x165c07d8045017e 0x89c14c403382a2 0xce01982a50f9a 0x138201bc16f0445) (w 0xa5c01b85390492 0x6ac05a80a90506 0x165c07d8605008a 0xbc05f40378066)) (q (w 0x7a401b82a50f9a 0x185c11f86350066 0xbd42bc82dd001e 0x6431a865d05da) (w 0x197c25a80090ab6 0x1d0c30b4009896a 0x1ce432e857905f2 0xcfc08a400f8012))) (q (q (w 0x124c01a4019867a 0x8e40084033829e 0x46031804b00f6 0x3a019c033017d) (w 0xbe430b82dd0032 0x2439c865d0af2 0x6c0a281188033 0x2fc08480af016a)) (q (w 0x3c0a4815d0f3a 0x190427e851508c6 0x5ac30b82a30032 0x10242bc82f9010a) (w 0x1ce432e86570cbe 0xca00cc55b0012 0x2e4008829b06a6 0x103c29c848b029e)))) (q (q (q (w 0x3c424b81d10e9a 0x192c14683af0326 0xecc3a186170bd6 0x195c39c865d0c82) (w 0x14e2008c2670056 0x3c40a784970e9a 0x6c30b81190326 0x1974034809d004e)) (q (w 0x28c077401b8e72 0x22c05a82a300d6 0x156c32b83af0036 0x524133802b0c82) (w 0x242ad80190022 0x240ec800e8023 0x84c17f400f8022 0xbe430b838d07e2))) (q (q (w 0x1ce432e82dd0af2 0x52412e8151088a 0x7640048011001e 0x2625a80090022) (w 0x185c16087cb022d 0x165a007c0b7051a 0xb740078011808e 0x76c004828d0d6e)) (q (w 0x532004c4b50012 0x18141d786570062 0x58c3ba80b4801f 0x10c08c810902ba) (w 0x118c24c800f029e 0x181437a84d30996 0x195c00481b10042 0x15e4042863501fe)))))))) (q (q (q (q (q (q (w 0x133c16640198ab6 0x242f385130042 0x197432f865701fe 0x15e431a80190037) (w 0xec05f40198ab6 0x10c08c80b50222 0x132c24c800f029e 0x6c401086050dea)) (q (w 0x195c004810f0382 0x91c34a400f81fe 0x6c432080210c0a 0x195c004800f0c2e) (w 0x15e4042863501fe 0x15e400d80190ab6 0xa2007c6350ab6 0x1e0b98317000e))) (q (q (w 0x3ec19682670029 0x1c30b865f0b2e 0x1e00786350ab6 0xcb432083b30ced) (w 0x195c32f82670812 0x19742cb80fb0012 0x155c31a855b000e 0x3ec19685d8800f)) (q (w 0x1974004865f0b2e 0x1e31a855b000e 0xf941ee83db00bd 0x10c058400f8496) (w 0x192c0078539029e 0x144425686050bd6 0x156c04284630b2e 0xecc20f851508e2)))) (q (q (q (w 0x1ce432e816b0cae 0xebc32f8009000e 0x15e430282670c82 0x561338640801f) (w 0xcfc19e812d0115 0x3c00382a30e86 0x197c0e48014801f 0x1c39c865d0012)) (q (w 0x3c30b86050cae 0x1114005400f8042 0x46a005c007001e 0x117c3208109072a) (w 0x12bc0058617010e 0x544004841b0a1e 0x5ac2ad80850c0a 0x102400781d90af2))) (q (q (w 0x2600387390cba 0xd403b80730255 0x13ac05a81370272 0x197a005c44504c6) (w 0xfc3df40098012 0x544004825f0742 0x1e003800f088a 0x185a004c0230195)) (q (w 0x24003400f80e2 0xaa40088616802b 0x843028007002a 0x131c3f14007896a) (w 0x15e405c83650a72 0xb432e844705ea 0x197c32b8343064a 0x562ad80070c4e))))) (q (q (q (q (w 0x15c25e85210cc5 0x13f40ab8715032e 0xce41b2850909b2 0x189c3258597015a) (w 0x197c204855b000e 0x195c3208605075e 0x18d40d887390cba 0x197200ac0150033)) (q (w 0x6e0038627005a 0x6200ac0210029 0x106c28984cf0c92 0x5432f801b0812) (w 0x1c31386050cae 0x89425683108033 0x1c4428485110cf6 0x17ac063837f0766))) (q (q (w 0x195c00a86270c96 0x1c302865f0812 0x6c00c816902ca 0x4fc3a68122804f) (w 0x19041d7819101c2 0x19ec24c84ad0362 0x105c284850f0a22 0x192c01383b90486)) (q (w 0x197c2048657002a 0x5a40b2855b0c0a 0x66010801b0032 0x1c313832f0141) (w 0x840ff80c68043 0x197c00d8657002a 0x1b7421740158032 0x30424f808903a6)))) (q (q (q (w 0x142423584c7003e 0x102413f81af0f8a 0xe34402865f007a 0x5432585eb02a2) (w 0xc9c2ad80fb015a 0xb432e86050b2e 0x201200cc0070c4e 0x6e00a815100a2)) (q (w 0x1d2402d40198032 0x2014005811b003a 0x18d400a8151071a 0x197a005c01b0032) (w 0x2643ee4015864a 0x116c00540198a72 0x197c37285788037 0x1fdc02785ec803b))) (q (q (w 0x4d409e401f8196 0x109c01185390af2 0x165c16e80fd01f2 0x5c40a28785069a) (w 0x91c1b280b5098e 0x541a186050cae 0x189c005865f0cba 0x5632e8557000e)) (q (w 0x197c32083b30241 0xc9c02486570362 0x1c31380150b2e 0x6c08340158016) (w 0x2c02c80070cba 0x1fc1fc865e8043 0x189c00d86170186 0x840058059000e)))))) (q (q (q (q (q (w 0xbc0cc801c8037 0x8400d86570b2e 0x56005801500b2 0x24a00dc219020d) (w 0x15e400d801d888e 0x131c324834d01ba 0x195c12381b106ca 0xc941a1860502c6)) (q (w 0x197200dc6270cbe 0x1a5c00c40218aae 0x148402384cf0c2e 0x5ac2bc86630b2e) (w 0x54005801b0042 0x189c32f83250c0a 0x1a2400f4019800e 0x2c0e386270026))) (q (q (w 0x72009c0070032 0x5ac2bc84130686 0x7a00dc0150026 0x984037401f857e) (w 0x4a407e853900aa 0x197c2cb801f0c2e 0x6c00c80070c4e 0x54009816b0af2)) (q (w 0x3c31a40078016 0x2a007c00b000e 0x3e00786050022 0x1c31a82c50195) (w 0x12d4005800f00b2 0x15ba005c0cd000f 0x35a007c57b002e 0x544366811b0c7a)))) (q (q (q (w 0x2a008c62b071a 0x1240054013804a 0x4c0f0800a802b 0x6402486328033) (w 0x44405f40198016 0x5141bc81190386 0x34c05a83df0046 0xf84009801b8016)) (q (w 0x1c408640138032 0x12430a40198016 0x2c08680d10032 0x2a00cc0070026) (w 0x67c002401f80e2 0x4c00c800b000e 0x34400f861a800b 0x4c0868005000e))) (q (q (w 0x39c06440058016 0x36154879d001a 0xd0c1fd80150039 0x4e0038017000a) (w 0x5406d84390b39 0xa34009857d05ea 0x2c0cf8007000a 0x4e00380170cc2)) (q (w 0x4c008801b0c55 0x13dc2a483fc8023 0x1c00a83650362 0x67c0028011064a) (w 0x2e404040138016 0x5431284470f22 0x162c2bf86e50ade 0x141a183fb0bf2))))) (q (q (w 0x104c00980070022 0x14ca00bc00b001a 0x3c07e80990fba 0x5431287ab0f22) (w 0x142fc858b0afe 0x2c00980070022 0x67c005800d002e 0x67c005400d8016)) (q (w 0xb2c004800a801f 0x141a183fb001e 0xa004c007001a 0x1400680090db2) (w 0x800b000e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h28 h44 h58 h59 h64 h75 h80 h81 h84 h91 h96 h115 h123
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u83 := (R u115 (R u91 (R u84 Z971 84) 91) 115)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R (R (R u91 (R (R Z1391 u75 75) u83 83) 91) u92 92) u123 123)
  have u95 := (R (R (R u91 (R (R Z1392 u75 75) u83 83) 91) u92 92) u123 123)
  have u93 := (R u95 (R u89 (R u85 Z1484 85) 89) 95)
  have u31 := (R u95 Z1553 95)
  have u87 := (R u96 (R u95 (R u91 Z1584 91) 95) 96)
  have u79 := (R u96 (R u95 (R u91 Z1585 91) 95) 96)
  have u127 := (R u96 (R u95 (R u91 Z1586 91) 95) 96)
  have u122 := (R u121 (R u89 Z2934 89) 121)
  have u125 := (R u121 (R u89 Z2941 89) 121)
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u105 := (R u121 (R u89 Z2944 89) 121)
  have u25 := (R u89 Z1235 89)
  have u90 := (R u121 (R u91 (R u89 Z1265 89) 91) 121)
  have u73 := (R u121 (R u91 (R u89 Z1277 89) 91) 121)
  have good : Claims4 f s2550303 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u37 Z1907 37),(R (R (R Z3100 u92 92) u122 122) u123 123),Z4109⟩,⟨Z465,(R (R Z2143 u44 44) u58 58),Z3564,Z465⟩,⟨Z792,Z2356,Z3863,Z792⟩,⟨(R u37 (R u1 Z1666 1) 37),Z2661,(R (R Z3964 u79 79) u90 90),(R u37 (R u1 Z1666 1) 37)⟩⟩,⟨⟨(R u65 Z66 65),(R u37 Z1969 37),(R (R Z3205 u122 122) u125 125),Z4127⟩,⟨(R (R Z508 u73 73) u90 90),(R (R (R Z2222 u75 75) u105 105) u123 123),Z3666,(R (R Z508 u73 73) u90 90)⟩,⟨(R (R u84 Z1041 84) u92 92),Z2386,Z3885,(R (R u84 Z1041 84) u92 92)⟩,⟨Z1754,(R u84 Z2692 84),Z3993,Z1754⟩⟩,⟨⟨Z159,Z2022,(R u96 Z3308 96),Z4145⟩,⟨(R Z587 u44 44),Z2265,Z3742,(R Z587 u44 44)⟩,⟨Z1182,(R (R Z2432 u79 79) u127 127),(R Z3919 u79 79),Z1182⟩,⟨(R u115 Z1808 115),Z2777,(R Z4042 u90 90),(R u115 Z1808 115)⟩⟩,⟨⟨Z262,Z2056,Z3337,(R Z4167 u127 127)⟩,⟨Z694,Z2332,Z3782,Z694⟩,⟨(R u21 Z1455 21),(R Z2562 u58 58),(R Z3940 u79 79),(R u21 Z1455 21)⟩,⟨Z1870,Z2859,Z4088,Z1870⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u37 Z1913 37),(R u57 Z3106 57),(R Z4113 u127 127)⟩,⟨Z473,(R (R Z2168 u105 105) u122 122),Z3613,Z473⟩,⟨Z883,Z2366,Z3873,Z883⟩,⟨(R u101 (R u65 Z1692 65) 101),(R u115 Z2678 115),(R Z3970 u79 79),(R u101 (R u65 Z1692 65) 101)⟩⟩,⟨⟨(R u65 Z70 65),Z1983,(R Z3210 u122 122),Z4131⟩,⟨Z516,Z2253,Z3689,Z516⟩,⟨(R u21 Z1081 21),Z2390,(R Z3897 u79 79),(R u21 Z1081 21)⟩,⟨Z1760,(R u37 (R u21 Z2719 21) 37),Z4001,Z1760⟩⟩,⟨⟨(R u84 Z177 84),Z2029,Z3317,Z4155⟩,⟨(R (R Z615 u75 75) u92 92),Z2269,Z3759,(R (R Z615 u75 75) u92 92)⟩,⟨(R u84 Z1221 84),(R (R Z2456 u44 44) u64 64),Z3927,(R u84 Z1221 84)⟩,⟨Z1822,Z2794,(R Z4047 u90 90),Z1822⟩⟩,⟨⟨Z291,(R u57 Z2067 57),Z3427,Z291⟩,⟨(R Z719 u80 80),Z2339,Z3827,(R Z719 u80 80)⟩,⟨Z1518,(R (R Z2588 u113 113) u122 122),Z3948,Z1518⟩,⟨(R u101 Z1889 101),(R Z2885 u64 64),Z4096,(R u101 Z1889 101)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u101 Z1936 101),(R u57 Z3118 57),Z4118⟩,⟨Z478,(R (R Z2193 u44 44) u59 59),Z3645,Z478⟩,⟨(R u84 Z921 84),Z2371,Z3877,(R u84 Z921 84)⟩,⟨Z1724,(R u115 (R u84 Z2682 84) 115),(R Z3975 u79 79),Z1724⟩⟩,⟨⟨(R u1 Z101 1),(R u101 Z1995 101),(R (R (R Z3236 u31 31) u59 59) u64 64),Z4136⟩,⟨Z525,Z2257,Z3712,Z525⟩,⟨(R u85 Z1107 85),Z2395,Z3907,(R u85 Z1107 85)⟩,⟨Z1774,Z2753,Z4013,Z1774⟩⟩,⟨⟨(R u84 Z183 84),Z2042,Z3322,Z4159⟩,⟨Z622,Z2275,Z3763,Z622⟩,⟨(R u96 (R u84 Z1226 84) 96),Z2467,Z3931,(R u96 (R u84 Z1226 84) 96)⟩,⟨(R Z1839 u44 44),Z2798,Z4080,(R Z1839 u44 44)⟩⟩,⟨⟨Z333,(R u57 Z2080 57),Z3458,Z333⟩,⟨(R Z747 u31 31),Z2343,Z3833,(R Z747 u31 31)⟩,⟨(R u96 Z1541 96),(R (R u115 (R Z2641 u113 113) 115) u123 123),Z3953,(R u96 Z1541 96)⟩,⟨(R u101 Z1894 101),Z2911,Z4100,(R u101 Z1894 101)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u101 Z1941 101),(R (R Z3180 u58 58) u64 64),Z4122⟩,⟨Z498,(R (R Z2217 u105 105) u123 123),Z3654,Z498⟩,⟨(R (R u84 (R Z1036 u83 83) 84) u92 92),Z2375,Z3881,(R (R u84 (R Z1036 u83 83) 84) u92 92)⟩,⟨Z1729,(R u84 Z2688 84),(R Z3979 u79 79),Z1729⟩⟩,⟨⟨(R u65 Z127 65),Z2011,Z3304,(R Z4140 u127 127)⟩,⟨(R u28 Z568 28),Z2261,Z3718,(R u28 Z568 28)⟩,⟨(R u85 Z1111 85),Z2401,Z3915,(R u85 Z1111 85)⟩,⟨(R u115 Z1797 115),Z2767,(R Z4038 u90 90),(R u115 Z1797 115)⟩⟩,⟨⟨(R u84 Z187 84),Z2049,Z3328,Z4163⟩,⟨Z671,(R u101 Z2311 101),Z3775,Z671⟩,⟨(R u28 Z1302 28),(R Z2486 u80 80),Z3936,(R u28 Z1302 28)⟩,⟨Z1853,Z2806,Z4084,Z1853⟩⟩,⟨⟨(R Z404 u80 80),(R (R Z2138 u44 44) u58 58),Z3519,(R Z404 u80 80)⟩,⟨Z781,Z2348,Z3859,Z781⟩,⟨(R u96 (R u95 Z1636 95) 96),(R (R u115 (R (R Z2646 u83 83) u113 113) 115) u123 123),Z3958,(R u96 (R u95 Z1636 95) 96)⟩,⟨(R u101 Z1901 101),(R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59),Z4104,(R u101 Z1901 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u37 Z1908 37),(R (R (R Z3101 u92 92) u122 122) u123 123),Z4110⟩,⟨Z469,(R (R Z2164 u105 105) u122 122),Z3566,Z469⟩,⟨Z795,Z2361,Z3864,Z795⟩,⟨(R u37 (R u1 Z1672 1) 37),Z2664,(R Z3967 u79 79),(R u37 (R u1 Z1672 1) 37)⟩⟩,⟨⟨(R u65 Z67 65),(R u37 Z1970 37),(R (R Z3206 u122 122) u125 125),Z4128⟩,⟨(R (R Z509 u73 73) u90 90),Z2250,Z3668,(R (R Z509 u73 73) u90 90)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2387,Z3886,(R u21 (R Z1059 u5 5) 21)⟩,⟨Z1755,(R u84 Z2693 84),Z3995,Z1755⟩⟩,⟨⟨(R u84 Z173 84),Z2023,(R u96 Z3309 96),Z4146⟩,⟨(R (R (R Z612 u75 75) u80 80) u92 92),Z2266,Z3746,(R (R (R Z612 u75 75) u80 80) u92 92)⟩,⟨(R (R Z1203 u20 20) u32 32),Z2435,Z3920,(R (R Z1203 u20 20) u32 32)⟩,⟨(R u115 Z1811 115),Z2790,(R Z4044 u90 90),(R u115 Z1811 115)⟩⟩,⟨⟨Z284,Z2057,Z3339,Z284⟩,⟨Z697,Z2333,Z3810,Z697⟩,⟨Z1500,(R Z2563 u58 58),Z3941,Z1500⟩,⟨(R u37 Z1873 37),Z2862,Z4092,(R u37 Z1873 37)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u101 Z1932 101),(R u57 Z3111 57),Z4114⟩,⟨Z474,(R Z2169 u122 122),Z3620,Z474⟩,⟨Z901,Z2367,Z3874,Z901⟩,⟨(R u101 (R u65 Z1698 65) 101),(R u115 Z2679 115),(R Z3971 u79 79),(R u101 (R u65 Z1698 65) 101)⟩⟩,⟨⟨Z88,(R u101 Z1986 101),(R (R Z3232 u59 59) u64 64),(R Z4132 u127 127)⟩,⟨Z517,Z2254,Z3707,Z517⟩,⟨(R u21 Z1083 21),Z2391,(R Z3901 u90 90),(R u21 Z1083 21)⟩,⟨Z1761,(R u37 (R u21 Z2720 21) 37),Z4006,Z1761⟩⟩,⟨⟨(R u84 Z179 84),Z2030,Z3318,Z4156⟩,⟨(R (R (R Z616 u75 75) u80 80) u92 92),Z2270,Z3760,(R (R (R Z616 u75 75) u80 80) u92 92)⟩,⟨(R u96 Z1222 96),(R (R Z2458 u44 44) u64 64),Z3928,(R u96 Z1222 96)⟩,⟨Z1824,Z2795,(R Z4048 u90 90),Z1824⟩⟩,⟨⟨Z293,(R u57 Z2070 57),Z3432,Z293⟩,⟨(R Z720 u80 80),Z2340,Z3828,(R Z720 u80 80)⟩,⟨Z1519,(R (R Z2589 u113 113) u122 122),Z3949,Z1519⟩,⟨(R u101 Z1890 101),Z2902,Z4097,(R u101 Z1890 101)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u101 Z1937 101),Z3158,Z4119⟩,⟨Z479,(R (R Z2194 u44 44) u59 59),Z3651,Z479⟩,⟨(R u84 Z922 84),Z2372,Z3878,(R u84 Z922 84)⟩,⟨Z1726,(R u115 (R u84 Z2683 84) 115),(R Z3976 u79 79),Z1726⟩⟩,⟨⟨(R u1 Z103 1),(R u101 Z1996 101),Z3301,Z4137⟩,⟨Z530,Z2258,Z3713,Z530⟩,⟨(R u85 Z1108 85),Z2398,Z3908,(R u85 Z1108 85)⟩,⟨(R Z1788 u51 51),Z2764,(R Z4015 u127 127),(R Z1788 u51 51)⟩⟩,⟨⟨(R u84 Z184 84),Z2044,Z3323,(R Z4160 u127 127)⟩,⟨(R Z643 u5 5),Z2276,Z3764,(R Z643 u5 5)⟩,⟨(R u84 Z1227 84),Z2478,Z3932,(R u84 Z1227 84)⟩,⟨(R Z1842 u44 44),Z2800,Z4081,(R Z1842 u44 44)⟩⟩,⟨⟨(R (R (R Z352 u69 69) u79 79) u87 87),Z2117,Z3467,(R (R (R Z352 u69 69) u79 79) u87 87)⟩,⟨(R Z748 u31 31),Z2344,Z3835,(R Z748 u31 31)⟩,⟨(R u96 Z1542 96),(R (R u115 (R (R Z2642 u83 83) u113 113) 115) u123 123),Z3955,(R u96 Z1542 96)⟩,⟨(R u101 Z1895 101),(R u57 Z2923 57),(R Z4101 u127 127),(R u101 Z1895 101)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u37 Z1959 37),(R (R Z3181 u58 58) u64 64),(R Z4123 u127 127)⟩,⟨Z500,(R (R (R Z2219 u75 75) u105 105) u123 123),Z3658,Z500⟩,⟨(R (R u84 (R Z1037 u83 83) 84) u92 92),Z2382,Z3882,(R (R u84 (R Z1037 u83 83) 84) u92 92)⟩,⟨Z1735,(R u84 Z2689 84),(R (R Z3980 u79 79) u127 127),Z1735⟩⟩,⟨⟨(R (R Z139 u75 75) u83 83),Z2016,(R u96 Z3305 96),Z4142⟩,⟨(R u28 Z571 28),Z2262,Z3719,(R u28 Z571 28)⟩,⟨(R u85 Z1112 85),Z2402,Z3916,(R u85 Z1112 85)⟩,⟨(R u115 Z1799 115),Z2768,(R Z4039 u90 90),(R u115 Z1799 115)⟩⟩,⟨⟨Z189,Z2050,Z3330,(R Z4164 u127 127)⟩,⟨Z684,(R u101 Z2317 101),Z3776,Z684⟩,⟨Z1305,(R Z2487 u80 80),Z3937,Z1305⟩,⟨Z1865,Z2814,Z4085,Z1865⟩⟩,⟨⟨(R Z405 u80 80),(R (R Z2140 u44 44) u58 58),Z3524,(R Z405 u80 80)⟩,⟨Z784,Z2349,Z3860,Z784⟩,⟨(R u96 (R u95 Z1641 95) 96),Z2647,Z3959,(R u96 (R u95 Z1641 95) 96)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z3052,Z4105,(R u101 (R Z1904 u69 69) 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u37 Z1910 37),(R (R (R Z3102 u92 92) u122 122) u123 123),Z4111⟩,⟨Z471,(R (R Z2166 u105 105) u122 122),Z3569,Z471⟩,⟨(R u21 (R u1 Z836 1) 21),Z2362,Z3866,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R u115 Z2675 115),(R Z3968 u79 79),(R u37 (R u1 Z1677 1) 37)⟩⟩,⟨⟨(R u65 Z68 65),(R u37 Z1971 37),(R (R Z3207 u122 122) u125 125),Z4129⟩,⟨(R (R Z510 u73 73) u90 90),Z2251,Z3670,(R (R Z510 u73 73) u90 90)⟩,⟨(R (R (R u85 (R (R Z1075 u69 69) u81 81) 85) u87 87) u93 93),Z2388,Z3895,(R (R (R u85 (R (R Z1075 u69 69) u81 81) 85) u87 87) u93 93)⟩,⟨Z1756,(R u37 (R u21 Z2710 21) 37),Z3997,Z1756⟩⟩,⟨⟨(R u84 Z175 84),Z2025,(R u96 Z3310 96),(R Z4147 u127 127)⟩,⟨(R (R Z613 u75 75) u80 80),Z2267,Z3756,(R (R Z613 u75 75) u80 80)⟩,⟨(R u96 (R u84 Z1219 84) 96),Z2437,(R Z3923 u90 90),(R u96 (R u84 Z1219 84) 96)⟩,⟨Z1813,Z2791,(R Z4045 u90 90),Z1813⟩⟩,⟨⟨Z287,Z2058,Z3341,Z287⟩,⟨Z715,Z2335,Z3816,Z715⟩,⟨Z1507,(R Z2565 u58 58),(R Z3944 u90 90),Z1507⟩,⟨(R u37 Z1879 37),(R Z2880 u64 64),Z4094,(R u37 Z1879 37)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),(R u101 Z1934 101),(R u57 Z3112 57),Z4115⟩,⟨Z475,Z2170,Z3635,Z475⟩,⟨Z903,Z2368,Z3875,Z903⟩,⟨Z1712,(R u115 (R u84 Z2680 84) 115),(R Z3972 u79 79),Z1712⟩⟩,⟨⟨(R u1 Z90 1),(R u101 Z1987 101),(R (R (R Z3233 u31 31) u59 59) u64 64),Z4133⟩,⟨Z519,Z2255,Z3708,Z519⟩,⟨(R u85 Z1103 85),Z2392,Z3905,(R u85 Z1103 85)⟩,⟨Z1765,(R u101 (R u85 Z2736 85) 101),Z4009,Z1765⟩⟩,⟨⟨(R u84 Z181 84),Z2031,Z3319,Z4157⟩,⟨(R (R Z617 u80 80) u92 92),Z2273,Z3761,(R (R Z617 u80 80) u92 92)⟩,⟨(R u96 Z1223 96),(R (R Z2460 u44 44) u64 64),Z3929,(R u96 Z1223 96)⟩,⟨Z1825,Z2796,(R (R Z4049 u90 90) u127 127),Z1825⟩⟩,⟨⟨(R Z296 u69 69),(R u57 Z2074 57),Z3439,(R Z296 u69 69)⟩,⟨(R Z721 u80 80),Z2341,Z3829,(R Z721 u80 80)⟩,⟨Z1520,(R Z2590 u113 113),Z3950,Z1520⟩,⟨(R u101 Z1891 101),Z2907,Z4098,(R u101 Z1891 101)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u101 Z1938 101),Z3178,Z4120⟩,⟨Z480,(R (R Z2195 u44 44) u59 59),Z3652,Z480⟩,⟨(R u84 Z925 84),Z2373,Z3879,(R u84 Z925 84)⟩,⟨Z1727,(R u84 Z2686 84),(R Z3977 u79 79),Z1727⟩⟩,⟨⟨(R u65 Z115 65),(R u101 Z1998 101),Z3302,Z4138⟩,⟨(R Z533 u27 27),Z2259,Z3715,(R Z533 u27 27)⟩,⟨(R u85 Z1109 85),Z2399,Z3913,(R u85 Z1109 85)⟩,⟨(R Z1791 u51 51),Z2765,(R Z4036 u90 90),(R Z1791 u51 51)⟩⟩,⟨⟨Z185,Z2045,Z3325,(R Z4161 u127 127)⟩,⟨(R Z644 u5 5),(R u37 Z2278 37),Z3773,(R Z644 u5 5)⟩,⟨(R u96 Z1228 96),(R Z2484 u80 80),Z3934,(R u96 Z1228 96)⟩,⟨(R Z1843 u44 44),Z2802,Z4082,(R Z1843 u44 44)⟩⟩,⟨⟨(R Z400 u80 80),Z2122,Z3491,(R Z400 u80 80)⟩,⟨(R Z749 u31 31),Z2345,Z3854,(R Z749 u31 31)⟩,⟨(R (R Z1551 u90 90) u93 93),(R (R u115 (R (R Z2644 u83 83) u113 113) 115) u123 123),Z3956,(R (R Z1551 u90 90) u93 93)⟩,⟨(R u101 Z1896 101),(R u57 Z2924 57),(R Z4102 u127 127),(R u101 Z1896 101)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u37 Z1960 37),(R Z3183 u58 58),Z4124⟩,⟨Z503,(R (R (R Z2220 u75 75) u105 105) u123 123),Z3661,Z503⟩,⟨(R (R u84 (R Z1039 u83 83) 84) u92 92),Z2383,Z3883,(R (R u84 (R Z1039 u83 83) 84) u92 92)⟩,⟨Z1752,Z2690,(R Z3983 u90 90),Z1752⟩⟩,⟨⟨Z141,Z2017,(R u96 Z3306 96),Z4143⟩,⟨(R u28 Z577 28),Z2263,Z3722,(R u28 Z577 28)⟩,⟨Z1128,Z2409,(R Z3917 u127 127),Z1128⟩,⟨Z1800,Z2770,(R Z4040 u90 90),Z1800⟩⟩,⟨⟨Z247,Z2051,Z3331,Z4165⟩,⟨Z687,Z2329,Z3778,Z687⟩,⟨(R (R Z1313 u25 25) u58 58),(R Z2511 u51 51),Z3938,(R (R Z1313 u25 25) u58 58)⟩,⟨Z1868,Z2815,Z4086,Z1868⟩⟩,⟨⟨(R u1 Z417 1),(R (R Z2141 u44 44) u58 58),Z3525,(R u1 Z417 1)⟩,⟨Z786,Z2353,Z3861,Z786⟩,⟨(R u96 (R (R Z1658 u80 80) u92 92) 96),Z2658,(R Z3960 u127 127),(R u96 (R (R Z1658 u80 80) u92 92) 96)⟩,⟨Z1905,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z4106,Z1905⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u37 Z1911 37),(R (R Z3103 u92 92) u123 123),Z4112⟩,⟨Z472,(R (R Z2167 u105 105) u122 122),Z3570,Z472⟩,⟨(R u21 (R u1 Z849 1) 21),Z2365,Z3868,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R u115 (R u84 Z2677 84) 115),(R Z3969 u79 79),(R u37 (R u1 Z1678 1) 37)⟩⟩,⟨⟨(R u65 Z69 65),(R u37 Z1974 37),(R (R Z3209 u122 122) u125 125),Z4130⟩,⟨Z513,Z2252,Z3680,Z513⟩,⟨Z1076,Z2389,Z3896,Z1076⟩,⟨Z1758,(R u37 (R u21 Z2716 21) 37),Z3999,Z1758⟩⟩,⟨⟨Z176,Z2028,(R Z3311 u127 127),Z4154⟩,⟨(R (R (R Z614 u75 75) u80 80) u92 92),Z2268,Z3758,(R (R (R Z614 u75 75) u80 80) u92 92)⟩,⟨(R u84 Z1220 84),Z2439,Z3926,(R u84 Z1220 84)⟩,⟨Z1818,Z2792,(R Z4046 u90 90),Z1818⟩⟩,⟨⟨Z288,Z2060,Z3412,Z288⟩,⟨(R Z718 u80 80),Z2336,Z3823,(R Z718 u80 80)⟩,⟨Z1510,(R Z2567 u58 58),Z3947,Z1510⟩,⟨(R u37 (R Z1888 u5 5) 37),(R Z2881 u64 64),Z4095,(R u37 (R Z1888 u5 5) 37)⟩⟩⟩,⟨⟨⟨Z35,(R u101 Z1935 101),(R u57 Z3117 57),Z4116⟩,⟨Z476,(R (R Z2191 u44 44) u59 59),Z3644,Z476⟩,⟨(R Z904 u20 20),Z2370,Z3876,(R Z904 u20 20)⟩,⟨Z1723,(R u115 Z2681 115),(R Z3973 u79 79),Z1723⟩⟩,⟨⟨(R u1 Z92 1),(R u101 Z1988 101),(R (R (R Z3234 u31 31) u59 59) u64 64),Z4135⟩,⟨Z521,Z2256,Z3710,Z521⟩,⟨(R u85 Z1106 85),Z2394,Z3906,(R u85 Z1106 85)⟩,⟨Z1770,(R u101 (R u85 Z2742 85) 101),Z4011,Z1770⟩⟩,⟨⟨Z182,Z2035,Z3321,Z4158⟩,⟨Z621,Z2274,Z3762,Z621⟩,⟨(R u96 (R u84 Z1225 84) 96),(R (R Z2461 u44 44) u64 64),Z3930,(R u96 (R u84 Z1225 84) 96)⟩,⟨Z1830,Z2797,Z4079,Z1830⟩⟩,⟨⟨Z300,(R u57 Z2076 57),Z3449,Z300⟩,⟨(R Z723 u80 80),Z2342,Z3830,(R Z723 u80 80)⟩,⟨(R u96 Z1540 96),(R (R Z2591 u113 113) u122 122),Z3951,(R u96 Z1540 96)⟩,⟨(R u101 Z1892 101),Z2909,Z4099,(R u101 Z1892 101)⟩⟩⟩,⟨⟨⟨Z61,(R u101 Z1939 101),(R (R Z3179 u58 58) u64 64),Z4121⟩,⟨Z496,Z2201,Z3653,Z496⟩,⟨(R (R Z934 u81 81) u90 90),Z2374,Z3880,(R (R Z934 u81 81) u90 90)⟩,⟨Z1728,Z2687,(R Z3978 u79 79),Z1728⟩⟩,⟨⟨(R u65 Z118 65),(R u101 Z2000 101),(R u96 Z3303 96),Z4139⟩,⟨Z565,Z2260,Z3716,Z565⟩,⟨(R u85 Z1110 85),Z2400,Z3914,(R u85 Z1110 85)⟩,⟨Z1796,Z2766,(R Z4037 u90 90),Z1796⟩⟩,⟨⟨(R u84 Z186 84),Z2048,Z3327,Z4162⟩,⟨(R (R (R (R Z670 u69 69) u73 73) u79 79) u93 93),(R u101 Z2304 101),Z3774,(R (R (R (R Z670 u69 69) u73 73) u79 79) u93 93)⟩,⟨(R u28 Z1299 28),(R Z2485 u80 80),Z3935,(R u28 Z1299 28)⟩,⟨(R Z1844 u44 44),Z2803,Z4083,(R Z1844 u44 44)⟩⟩,⟨⟨(R Z403 u80 80),Z2124,Z3495,(R Z403 u80 80)⟩,⟨Z779,Z2346,Z3858,Z779⟩,⟨(R u96 (R u95 Z1634 95) 96),(R (R u115 (R Z2645 u83 83) 115) u123 123),Z3957,(R u96 (R u95 Z1634 95) 96)⟩,⟨(R u101 Z1898 101),(R u57 Z2926 57),Z4103,(R u101 Z1898 101)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u37 Z1962 37),(R (R Z3184 u58 58) u64 64),Z4125⟩,⟨(R (R Z506 u73 73) u90 90),(R (R Z2221 u75 75) u123 123),Z3665,(R (R Z506 u73 73) u90 90)⟩,⟨(R (R u84 (R Z1040 u83 83) 84) u92 92),Z2385,Z3884,(R (R u84 (R Z1040 u83 83) 84) u92 92)⟩,⟨Z1753,(R u84 Z2691 84),Z3990,Z1753⟩⟩,⟨⟨Z156,Z2019,Z3307,Z4144⟩,⟨(R u28 Z579 28),Z2264,Z3724,(R u28 Z579 28)⟩,⟨(R u21 Z1133 21),Z2413,Z3918,(R u21 Z1133 21)⟩,⟨(R u115 Z1801 115),Z2776,(R Z4041 u90 90),(R u115 Z1801 115)⟩⟩,⟨⟨Z261,Z2054,Z3333,(R Z4166 u127 127)⟩,⟨Z693,Z2330,Z3780,Z693⟩,⟨(R u28 Z1410 28),Z2541,(R Z3939 u127 127),(R u28 Z1410 28)⟩,⟨Z1869,(R (R Z2856 u87 87) u127 127),Z4087,Z1869⟩⟩,⟨⟨Z459,(R Z2142 u58 58),Z3546,Z459⟩,⟨Z790,Z2354,Z3862,Z790⟩,⟨Z1659,Z2659,(R Z3961 u79 79),Z1659⟩,⟨(R u37 Z1906 37),(R (R Z3099 u122 122) u123 123),Z4108,(R u37 Z1906 37)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
