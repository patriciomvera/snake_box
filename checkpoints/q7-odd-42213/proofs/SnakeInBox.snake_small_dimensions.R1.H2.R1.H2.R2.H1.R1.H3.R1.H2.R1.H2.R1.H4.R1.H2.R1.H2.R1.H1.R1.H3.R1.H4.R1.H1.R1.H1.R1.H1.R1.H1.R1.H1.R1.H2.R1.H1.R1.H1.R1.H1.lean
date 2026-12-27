import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2754677 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3424615) (lf 155653) (lf 155653)) (lf 8781505959783715618958) (lf 5436448837) (lf 68726792429613)) (node (node (lf 26940249612297) (lf 139650057355316) (lf 26940249612297) (lf 26940249612297)) (lf 1396149973036613654) (lf 14698586323) (lf 16577667257)) (node (lf 8117414157133615939732) (lf 139100905971885) (lf 68725987057749) (lf 3449251)) (node (lf 127005875364007) (lf 11953940561512800755716) (lf 1585320401457348640) (lf 3547567))) (node (node (node (lf 13221568645) (lf 3359091) (lf 13221568645) (lf 13221568645)) (lf 11879686313) (lf 1695823) (lf 1648378493358686254)) (node (lf 46731190509587) (lf 12953526453) (lf 990910679573217476) (lf 17114816731)) (node (lf 53328528777233) (lf 69823216672815) (lf 123709890928845) (lf 3244315)) (node (lf 101716705222821) (lf 56630687899719) (lf 6913040483) (lf 3195211))) (node (node (node (lf 11208351879) (lf 3383707) (lf 11208351879) (lf 11208351879)) (lf 12550840499) (lf 8781650092566125265038) (lf 130857723101360)) (node (lf 954848892909928580) (lf 16845856923) (lf 9076798002144061571222) (lf 139104127525053)) (node (lf 55528357437477) (lf 17114325175) (lf 1826911) (lf 3522857)) (node (lf 3288703013) (lf 1035941177416278150) (lf 130307497435301) (lf 3408215))) (node (node (node (lf 110510650499205) (lf 1867876) (lf 110510650499205) (lf 110510650499205)) (lf 103916265447589) (lf 114912724066449) (lf 2056403)) (node (lf 10537361555) (lf 68723570810909) (lf 104576584825608357357961242) (lf 1148555360443678910)) (node (lf 1026919682631049348) (lf 106115557171361) (lf 15101321423) (lf 3408183)) (node (lf 1433647) (lf 119311039013001) (lf 127008828350631) (lf 3473761)))) (node (node (node (node (lf 1204359) (lf 3211625) (lf 1204359) (lf 1204359)) (lf 35737416605737) (lf 7315497029) (lf 15906676941)) (node (node (lf 7674638256168252850312) (lf 139650191573046) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 105015777091751) (lf 981902380739747986) (lf 16510550200)) (node (lf 12819112087) (lf 9298023808194401697964) (lf 68725987057693) (lf 3178761)) (node (lf 1035927981531652230) (lf 125908377215173) (lf 123710025212065) (lf 3293509))) (node (node (node (lf 13221666949) (lf 3539315) (lf 13221666949) (lf 13221666949)) (lf 12953460905) (lf 6375989319) (lf 16040911023)) (node (lf 46732801187861) (lf 4228358203) (lf 990910679573102740) (lf 2072701)) (node (lf 1297089471455658000) (lf 140200686117051) (lf 123709890863261) (lf 3178789)) (node (lf 792726454291169416) (lf 56630687883271) (lf 1876069) (lf 3342667))) (node (node (node (lf 13356032135) (lf 3506559) (lf 13356032135) (lf 13356032135)) (lf 837769598330101906) (lf 53331750395977) (lf 1007715)) (node (lf 47832446984199) (lf 35738222026781) (lf 123709622509781) (lf 1139548160517701820)) (node (lf 55528894341157) (lf 35738356260913) (lf 69825498701911) (lf 3260715)) (node (lf 7315234853) (lf 44535120453641) (lf 1062975421309026468) (lf 3539287))) (node (node (node (lf 900812293645844612) (lf 92369446043676) (lf 900812293645844612) (lf 900812293645844612)) (lf 846777897163571364) (lf 15101206729) (lf 1728691)) (node (lf 1286173) (lf 106115557187741) (lf 14967070875) (lf 3162371)) (node (lf 30239321546759) (lf 869299194305052832) (lf 17114587355) (lf 3522871)) (node (lf 4228243495) (lf 972888033719779464) (lf 1071983720075411622) (lf 3195235)))) (node (node (node (node (lf 2483101701) (lf 3244397) (lf 2483101701) (lf 2483101701)) (lf 11215908654132681342992) (lf 15906513101) (lf 15906480301)) (node (node (lf 3422724115) (lf 139651399532616) (lf 3422724115) (lf 3422724115)) (lf 9076653869361651925142) (lf 1531274456545771540) (lf 8389615707)) (node (lf 855771900466610318) (lf 9298023808193998979228) (lf 68725718491165) (lf 3178773)) (node (lf 26940786663433) (lf 125907840311429) (lf 123709890961569) (lf 3342663))) (node (node (node (lf 2617319431) (lf 3219847) (lf 2617319431) (lf 2617319431)) (lf 1466419) (lf 14027448519) (lf 140203773452495)) (node (lf 99516339626131) (lf 8254906427) (lf 1540282755446358038) (lf 1711436586065690716)) (node (lf 12953329809) (lf 12953575599) (lf 139103053717661) (lf 3227943)) (node (lf 385069) (lf 113812943986823) (lf 59930162520101) (lf 3342673))) (node (node (node (lf 40134925950981) (lf 1376296) (lf 40134925950981) (lf 40134925950981)) (lf 33538661720085) (lf 12396576851988690042896) (lf 811059)) (node (lf 14429642899) (lf 35738221977645) (lf 14564384969) (lf 69826438225983)) (node (lf 125905692598437) (lf 1441187619047702576) (lf 12913288357932669026382) (lf 3309875)) (node (lf 15906250925) (lf 12101532526851584983048) (lf 57731273252903) (lf 3178845))) (node (node (node (lf 112710479126669) (lf 139648446742556) (lf 112710479126669) (lf 112710479126669)) (lf 846777897163456660) (lf 1728595) (lf 2023639)) (node (lf 33537319477269) (lf 139100906021021) (lf 1810525) (lf 3227907)) (node (lf 56628540137479) (lf 46734412161093) (lf 17114587343) (lf 3277117)) (node (lf 12819243183) (lf 745549) (lf 57731273498665) (lf 3375461)))) (node (node (node (node (lf 4630814725) (lf 3244399) (lf 4630814725) (lf 4630814725)) (lf 106114751783057) (lf 15906611405) (lf 1135037413527748780)) (node (node (lf 14161240211) (lf 126459138850916) (lf 14161240211) (lf 14161240211)) (lf 12416639157) (lf 121510599237829) (lf 8255135803)) (node (lf 999903581619536014) (lf 35738356211759) (lf 123709890977949) (lf 3277079)) (node (lf 10920940892388331929608) (lf 1026937276964839556) (lf 1013431976714698912) (lf 3457353))) (node (node (node (lf 4765048839) (lf 3441021) (lf 4765048839) (lf 4765048839)) (lf 3959873587) (lf 16040714439) (lf 16040960209)) (node (lf 117108525670533) (lf 16845873339) (lf 122610110881991) (lf 1711436585126035516)) (node (lf 123705863938193) (lf 140200551866551) (lf 9298167940976811344028) (lf 3408169)) (node (lf 1532077) (lf 127008023109831) (lf 13134568226422340206660) (lf 3473749))) (node (node (node (lf 92918464454791) (lf 1638472) (lf 92918464454791) (lf 92918464454791)) (lf 11363464594523139899412) (lf 15101206735) (lf 2023651)) (node (lf 118209782145159) (lf 68723839311917) (lf 15101272265) (lf 1720444884026638398)) (node (lf 125906229502117) (lf 106115691421881) (lf 123710025162959) (lf 3473717)) (node (lf 12684992653) (lf 114912455614601) (lf 13208364209916567371846) (lf 3318163))) (node (node (node (lf 9731956871) (lf 109963242962996) (lf 9731956871) (lf 9731956871)) (lf 34638307581975) (lf 6107619411) (lf 17114783927)) (node (lf 103914386186381) (lf 106115557073053) (lf 68725718605909) (lf 3318163)) (node (lf 100617059377319) (lf 55530236715013) (lf 53332689952801) (lf 3408193)) (node (lf 16040452263) (lf 1794253) (lf 1621353597059760168) (lf 3506533))))) (node (node (node (node (node (lf 141838207991812) (lf 3457383) (lf 141838207991812) (lf 141838207991812)) (lf 1450033) (lf 6241787981) (lf 1639370194458083372)) (node (node (lf 6493974569610265067656) (lf 109963377180726) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11437260579116744491030) (lf 14295916691) (lf 2015448)) (node (lf 8117414157133615939724) (lf 139100905971869) (lf 53332555767837) (lf 3514795)) (node (lf 127005875298439) (lf 117111747322053) (lf 1585320401457250336) (lf 3178821))) (node (node (node (lf 11074117765) (lf 3391859) (lf 11074117765) (lf 11074117765)) (lf 106114751766673) (lf 5436465223) (lf 1648386740299874350)) (node (lf 46732801122323) (lf 12416622761) (lf 990910679573217428) (lf 17114816699)) (node (lf 53330676293661) (lf 11732696719620923932718) (lf 139103322218709) (lf 3391773)) (node (lf 101716168319113) (lf 47833655336967) (lf 194620404039779) (lf 3244363))) (node (node (node (lf 13355835527) (lf 3408255) (lf 13355835527) (lf 13355835527)) (lf 12148170899) (lf 1712209) (lf 130857723101360)) (node (lf 954862087049461892) (lf 9224227824150620029082) (lf 9076770979996205891734) (lf 139105000063196)) (node (lf 29139809902597) (lf 17114325167) (lf 53332690034775) (lf 3162411)) (node (lf 4094042157) (lf 1035945575865442438) (lf 129757741859012) (lf 3424599))) (node (node (node (lf 110512261111941) (lf 1884262) (lf 110512261111941) (lf 110512261111941)) (lf 103916265447573) (lf 15101206733) (lf 2056371)) (node (lf 12550643867) (lf 95507501207548606221221916) (lf 14967087323) (lf 1148555360443547838)) (node (lf 1368103) (lf 106115288670369) (lf 17114603743) (lf 3424567)) (node (lf 3288719399) (lf 972891882211819716) (lf 131407143297191) (lf 3490145)))) (node (node (node (node (lf 9798992004) (lf 3228009) (lf 9798992004) (lf 9798992004)) (lf 26941055115281) (lf 7315628109) (lf 15906676909)) (node (node (lf 7674638256168252833928) (lf 109964048269376) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 101717107859607) (lf 1744981) (lf 1769656)) (node (lf 14966841505) (lf 9298023808194401697948) (lf 68725718556749) (lf 3211529)) (node (lf 1384489) (lf 117111478853765) (lf 123710025179345) (lf 3342661))) (node (node (node (lf 13221798021) (lf 3252619) (lf 13221798021) (lf 13221798021)) (lf 11879653521) (lf 7449731143) (lf 17114718415)) (node (lf 46732801122309) (lf 4094124083) (lf 1761367) (lf 68727732019293)) (node (lf 10805813393) (lf 106115691372719) (lf 139103322218653) (lf 3227941)) (node (lf 828755251310133384) (lf 12027736546106405347334) (lf 59930430972003) (lf 3440975))) (node (node (node (lf 1122313) (lf 3539327) (lf 1122313) (lf 1122313)) (lf 1482805) (lf 44535388905489) (lf 1007699)) (node (lf 1252030384766599174) (lf 68723839311931) (lf 14564384981) (lf 139104060407996)) (node (lf 55528894275589) (lf 35738356260897) (lf 69825498701903) (lf 3309867)) (node (lf 7315365933) (lf 44535120437257) (lf 129757741613220) (lf 3391835))) (node (node (node (lf 1155085) (lf 98966515908636) (lf 1155085) (lf 1155085)) (lf 846777897163571348) (lf 14027399313) (lf 1126035161941164210)) (node (lf 18143888236565) (lf 139101174472891) (lf 14698569883) (lf 3187075)) (node (lf 56628540153895) (lf 869299194036617376) (lf 140202699579599) (lf 3391803)) (node (lf 7449468967) (lf 972891882211819656) (lf 1108012517094375590) (lf 3228003)))) (node (node (node (node (lf 4630585349) (lf 3309933) (lf 4630585349) (lf 4630585349)) (lf 106114751783081) (lf 14832738501) (lf 139104127590605)) (node (node (lf 82814444134824463330082835) (lf 126458065109076) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 9076626847213796245654) (lf 1531270608053633044) (lf 8389615675)) (node (lf 999887088542466190) (lf 1564735) (lf 105181121531399715726917660) (lf 3227925)) (node (lf 10920688686960707141640) (lf 125908377182341) (lf 123709622460577) (lf 3375433))) (node (node (node (lf 4764803079) (lf 3375485) (lf 4764803079) (lf 4764803079)) (lf 3691421747) (lf 14966989007) (lf 140203773452463)) (node (lf 117108525670547) (lf 94905178124558541550665754) (lf 1540278906820018198) (lf 1711436586065690684)) (node (lf 15100813457) (lf 140200686117039) (lf 139103053652125) (lf 3309863)) (node (lf 483373) (lf 127008023060679) (lf 59930430971973) (lf 3375445))) (node (node (node (lf 40134926016521) (lf 1474612) (lf 40134926016521) (lf 40134926016521)) (lf 1387141674136125476) (lf 12396644407632502292496) (lf 679987)) (node (lf 12282159239) (lf 35738221977629) (lf 123709622493385) (lf 1720444884832075870)) (node (lf 99517145063557) (lf 1441187619047702560) (lf 123710025195735) (lf 3375413)) (node (lf 12684992677) (lf 12101532530700077023240) (lf 61029808365607) (lf 3277149))) (node (node (node (lf 918828891648401540) (lf 98967321215016) (lf 918828891648401540) (lf 918828891648401540)) (lf 1499191) (lf 5839167571) (lf 2023607)) (node (lf 51129505521685) (lf 106115557138605) (lf 53332555817045) (lf 3252619)) (node (lf 10846928735012546469894) (lf 55530505183301) (lf 9371954918371161194702) (lf 3277119)) (node (lf 16040468655) (lf 745551) (lf 57731273269289) (lf 3391845)))) (node (node (node (node (lf 9463472261) (lf 3285391) (lf 9463472261) (lf 9463472261)) (lf 12953460911) (lf 14832738445) (lf 1957999)) (node (node (lf 7748434236364146507923) (lf 139653278580836) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12953526455) (lf 121510599237781) (lf 17114833147)) (node (lf 999903581216882830) (lf 69823350956087) (lf 139103053766869) (lf 3293463)) (node (lf 10920940892388331913224) (lf 1630279) (lf 1013431976446263456) (lf 3490121))) (node (node (node (lf 9597689991) (lf 3506557) (lf 9597689991) (lf 9597689991)) (lf 3691405331) (lf 13893165199) (lf 16040960177)) (node (lf 117110136348821) (lf 12819325083) (lf 119311441649815) (lf 139105067180253)) (node (lf 123708011454621) (lf 17114325179) (lf 9298167940976811278492) (lf 3424553)) (node (lf 1532079) (lf 118211393151111) (lf 13134568226422340206628) (lf 3490133))) (node (node (node (lf 110510650499207) (lf 1736788) (lf 110510650499207) (lf 110510650499207)) (lf 1387141674136010772) (lf 14027448465) (lf 2023635)) (node (lf 1269787) (lf 68723839311901) (lf 1008925627905638600) (lf 14093884496544365527102)) (node (lf 125906229436549) (lf 106115691389105) (lf 140202833862871) (lf 3506485)) (node (lf 15906349229) (lf 119310502125705) (lf 13208364209916567371814) (lf 3375457))) (node (node (node (lf 11745239183) (lf 123157382692916) (lf 11745239183) (lf 11745239183)) (lf 1396149973036711974) (lf 5839151123) (lf 16577781975)) (node (lf 103914654638229) (lf 139101174472877) (lf 51133398294557) (lf 3326211)) (node (lf 96218610196615) (lf 55531042086981) (lf 53332555735073) (lf 3440961)) (node (lf 12819226767) (lf 1794255) (lf 1621353597059530792) (lf 3539301))))) (node (node (node (node (node (lf 1106053) (lf 3506535) (lf 1106053) (lf 1106053)) (lf 35737416622121) (lf 7315529805) (lf 1639378441399271468)) (node (node (lf 7674566190327676371080) (lf 125356540198966) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 105015777091763) (lf 14698602707) (lf 2015416)) (node (lf 8117414157133615890572) (lf 139100905906333) (lf 68725987057741) (lf 3547567)) (node (lf 819750800968704134) (lf 125907840344261) (lf 1585320401323032608) (lf 3227973))) (node (node (node (lf 13221601413) (lf 3424627) (lf 13221601413) (lf 13221601413)) (lf 12953460909) (lf 6376005711) (lf 17114718439)) (node (lf 29139004465157) (lf 12953526441) (lf 972894631594852500) (lf 16846119099)) (node (lf 53330676293649) (lf 106115691405495) (lf 123709890928797) (lf 3244321)) (node (lf 101716705222793) (lf 56629748359175) (lf 15504023779) (lf 3260747))) (node (node (node (lf 11208417415) (lf 3441023) (lf 11208417415) (lf 11208417415)) (lf 12550856883) (lf 53331750412361) (lf 15973613744)) (node (lf 1237015) (lf 1548349) (lf 9076798002144061472918) (lf 139105000063164)) (node (lf 55528894308389) (lf 9371810785588751548590) (lf 69825498701915) (lf 3195179)) (node (lf 7315267629) (lf 1646665) (lf 129757741858980) (lf 3473751))) (node (node (node (lf 110512261177481) (lf 2064508) (lf 110512261177481) (lf 110512261177481)) (lf 101716973625493) (lf 123709085556881) (lf 1859795)) (node (lf 14698127515) (lf 95509714830349899919622172) (lf 14832853203) (lf 1148555359906676926)) (node (lf 30239724216359) (lf 869299194305118384) (lf 140202699612375) (lf 3473719)) (node (lf 4228259887) (lf 7969930299079227113608) (lf 1108016365720846534) (lf 3514795)))) (node (node (node (node (lf 1089541) (lf 3342697) (lf 1089541) (lf 1089541)) (lf 35737416605713) (lf 14027432133) (lf 16980484301)) (node (node (lf 1543675923) (lf 116561118134336) (lf 1543675923) (lf 1543675923)) (lf 7010591510958326464662) (lf 51132995510293) (lf 2056315)) (node (lf 12819062935) (lf 9298023808194401632412) (lf 51132995575837) (lf 3391763)) (node (lf 26940786663461) (lf 125907571875973) (lf 123710025179297) (lf 3211591))) (node (node (node (lf 1105927) (lf 3449251) (lf 1105927) (lf 1105927)) (lf 12953460881) (lf 7449862223) (lf 17114718383)) (node (lf 10182836931262867980292) (lf 4094124059) (lf 52232641372183) (lf 68727732019261)) (node (lf 12953329821) (lf 12953575607) (lf 139103053717709) (lf 3309861)) (node (lf 828759099802173576) (lf 12027736550504854511622) (lf 57731139264549) (lf 3178833))) (node (node (node (lf 40134925950983) (lf 1179664) (lf 40134925950983) (lf 40134925950983)) (lf 33538661834773) (lf 53331750395921) (lf 1007667)) (node (lf 1252047976952643590) (lf 33539064504349) (lf 123709622509769) (lf 2089087)) (node (lf 10773348923201055662084) (lf 35738221944865) (lf 69825364451415) (lf 3326251)) (node (lf 11879686309) (lf 12101532530700077023300) (lf 1892455) (lf 3440987))) (node (node (node (lf 86321394720901) (lf 105563585773596) (lf 86321394720901) (lf 86321394720901)) (lf 828761849185206420) (lf 15101206673) (lf 2089207)) (node (lf 33537319477275) (lf 103916399665309) (lf 16846119067) (lf 3195139)) (node (lf 56627600613383) (lf 869298094524989600) (lf 14967038159) (lf 3473723)) (node (lf 7449600047) (lf 972891882211803272) (lf 1108016365720617126) (lf 3309923)))) (node (node (node (node (lf 2483200005) (lf 3342701) (lf 2483200005) (lf 2483200005)) (lf 97318524493969) (lf 15906480325) (lf 139104127590573)) (node (node (lf 10134659219) (lf 125359358771296) (lf 10134659219) (lf 10134659219)) (lf 9076653869361651826838) (lf 1531274456545656852) (lf 8523833435)) (node (lf 999903581619568790) (lf 35738356244535) (lf 123709890978005) (lf 3211543)) (node (lf 10920940892388331929636) (lf 954875284611965060) (lf 1013431976714764496) (lf 3408201))) (node (node (node (lf 2617434119) (lf 3391869) (lf 2617434119) (lf 2617434119)) (lf 3959857203) (lf 16040730831) (lf 131407143362735)) (node (lf 117110136283283) (lf 12819341499) (lf 1540282755446259734) (lf 1711436586065559612)) (node (lf 15101075617) (lf 17114341567) (lf 9298167940976811344076) (lf 3326247)) (node (lf 163831125229612) (lf 118210990497927) (lf 57731139018789) (lf 3391829))) (node (node (node (lf 9740061023700435124228) (lf 1490998) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 1387141674136125460) (lf 123709085573321) (lf 1666398938913718322)) (node (lf 14429642887) (lf 68723839311925) (lf 15101272277) (lf 1720444884832075838)) (node (lf 125906229469349) (lf 1441187619047604256) (lf 140202833862875) (lf 3391797)) (node (lf 11611185293) (lf 12101532530700077006856) (lf 56631493189671) (lf 3342685))) (node (node (node (lf 918828892453707908) (lf 125355600674856) (lf 918828892453707908) (lf 918828892453707908)) (lf 34638307680279) (lf 6107603027) (lf 17114783975)) (node (lf 51131384569877) (lf 106115557138589) (lf 68725987057755) (lf 3260675)) (node (lf 10847144907794660253702) (lf 55531042054213) (lf 1843297) (lf 3350935)) (node (lf 12819226791) (lf 181425459019852) (lf 57731139051561) (lf 3424613)))) (node (node (node (node (lf 10000343173) (lf 3342703) (lf 10000343173) (lf 10000343173)) (lf 11879702673) (lf 15906480269) (lf 69826438291535)) (node (node (lf 1220629) (lf 139653412798566) (lf 1220629) (lf 1220629)) (lf 12416639145) (lf 119311307415701) (lf 16980599003)) (node (lf 1318945) (lf 69823350956079) (lf 121510733455517) (lf 3326231)) (node (lf 101716168335525) (lf 47834058006599) (lf 1013430876934635680) (lf 3539273))) (node (node (node (lf 11208302727) (lf 3539325) (lf 11208302727) (lf 11208302727)) (lf 11289668611578937106450) (lf 16040845519) (lf 15973843152)) (node (lf 117110136283269) (lf 16845889723) (lf 9076798002144061571270) (lf 139105067180221)) (node (lf 1351717) (lf 12819292335) (lf 9298154428528259072156) (lf 3457321)) (node (lf 12483674284) (lf 127008023044231) (lf 13134550210374361710628) (lf 3539285))) (node (node (node (lf 110512261111943) (lf 1753174) (lf 110512261111943) (lf 110512261111943)) (lf 103916265447603) (lf 123709085556937) (lf 2023603)) (node (lf 1270064574820999186) (lf 33538661785629) (lf 1794139) (lf 140203773386943)) (node (lf 810742502202318980) (lf 106115691389089) (lf 15101321431) (lf 3522869)) (node (lf 15906218125) (lf 119311039013061) (lf 13208337187768711561254) (lf 3408225))) (node (node (node (lf 13892722831) (lf 125356405981236) (lf 13892722831) (lf 13892722831)) (lf 1396149973036711958) (lf 6107586579) (lf 16577781943)) (node (lf 6936696433977169445004) (lf 139101174472861) (lf 68725718605853) (lf 3350935)) (node (lf 127005338443943) (lf 55531042021381) (lf 1585320401457348688) (lf 3506497)) (node (lf 16040583343) (lf 14631420108) (lf 1941613) (lf 3359079))))) (node (node (node (node (node (lf 1204357) (lf 3539303) (lf 1204357) (lf 1204357)) (lf 26941189333009) (lf 6241755205) (lf 16980484325)) (node (node (lf 7674638256168252850316) (lf 126456051843126) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 101717107957927) (lf 14430134419) (lf 16510550200)) (node (lf 12819112091) (lf 7084401006900703232156) (lf 53332555702301) (lf 3383707)) (node (lf 1035923583082487942) (lf 112713432342661) (lf 123710025212121) (lf 3260741))) (node (node (node (lf 11074183301) (lf 3506547) (lf 11074183301) (lf 11074183301)) (lf 11879686289) (lf 7449747535) (lf 16040911055)) (node (lf 46731190509573) (lf 864792845495992488) (lf 990909030104334484) (lf 1144052860663316666)) (node (lf 1297071879269613584) (lf 12953575611) (lf 139103322218701) (lf 3326241)) (node (lf 828759099802173604) (lf 56630687948871) (lf 15436906723) (lf 3293515))) (node (node (node (lf 13355901063) (lf 3473791) (lf 13355901063) (lf 13355901063)) (lf 12282388627) (lf 53331750412305) (lf 15839396016)) (node (lf 47832446984211) (lf 35738222026805) (lf 9076798001593970114710) (lf 139104999932092)) (node (lf 55528088969221) (lf 1581121) (lf 53332690001999) (lf 3244331)) (node (lf 4094009381) (lf 40136939708425) (lf 125909249589412) (lf 3490135))) (node (node (node (lf 756683911430455428) (lf 2080894) (lf 756683911430455428) (lf 756683911430455428)) (lf 103915996881045) (lf 14027432081) (lf 1859763)) (node (lf 14698111123) (lf 106115557187765) (lf 14832853147) (lf 1148553160883421374)) (node (lf 56628003282983) (lf 869299194305118368) (lf 14967070935) (lf 3506487)) (node (lf 7449485359) (lf 936859236700815496) (lf 1108016365720846502) (lf 3539297)))) (node (node (node (node (lf 1409359877) (lf 3178861) (lf 1409359877) (lf 1409359877)) (lf 35737416572945) (lf 14832771277) (lf 16980484269)) (node (node (lf 1812111379) (lf 117660629778496) (lf 1812111379) (lf 1812111379)) (lf 9076653869361651925158) (lf 1531274456545771588) (lf 8523849851)) (node (lf 14966841499) (lf 9298010295745849426076) (lf 68725718556701) (lf 3522835)) (node (lf 22542605918217) (lf 125908377247941) (lf 123709890961617) (lf 3227975))) (node (node (node (lf 1543577607) (lf 3187075) (lf 1543577607) (lf 1543577607)) (lf 7084346957107568115856) (lf 100949364644900102929432590) (lf 16040714415)) (node (lf 10182981046450943836164) (lf 8254890043) (lf 1540282755446358086) (lf 68726792364093)) (node (lf 15100813469) (lf 140200686117047) (lf 121510330736797) (lf 3211559)) (node (lf 828759099802157192) (lf 127007486189767) (lf 59930162520133) (lf 3244369))) (node (node (node (lf 22541129293829) (lf 1277980) (lf 22541129293829) (lf 22541129293829)) (lf 29140480991253) (lf 53331750363153) (lf 811091)) (node (lf 12282159251) (lf 68723570860085) (lf 15101272279) (lf 69827243532351)) (node (lf 99517413531813) (lf 11806208975238779502624) (lf 69825364418639) (lf 3178801)) (node (lf 12685025453) (lf 12101424440460528091144) (lf 61029942616135) (lf 3490139))) (node (node (node (lf 95118293082253) (lf 125354795368476) (lf 95118293082253) (lf 95118293082253)) (lf 846776247694688404) (lf 8265082710607389065360) (lf 2023655)) (node (lf 33537051025429) (lf 139100906021045) (lf 9224371956933029675162) (lf 3219847)) (node (lf 56628540203047) (lf 1613893) (lf 17114587351) (lf 3178813)) (node (lf 11879702695) (lf 647245) (lf 57731273498697) (lf 3342691)))) (node (node (node (node (lf 4630683653) (lf 3211631) (lf 4630683653) (lf 4630683653)) (lf 11879702697) (lf 13758931085) (lf 139104127393965)) (node (node (lf 12013756563) (lf 139653010145376) (lf 12013756563) (lf 12013756563)) (lf 9076653868811560468630) (lf 119311307530437) (lf 8523833403)) (node (lf 999903581619568782) (lf 69823350956091) (lf 139103322218715) (lf 3227927)) (node (lf 10920940888539839889416) (lf 1026932878649892996) (lf 1013431976714764448) (lf 3424585))) (node (node (node (lf 4764917767) (lf 3416479) (lf 4764917767) (lf 4764917767)) (lf 3557187603) (lf 14966972615) (lf 1144045712428351662)) (node (lf 99516339626117) (lf 12685107355) (lf 119311441748167) (lf 14020088513050138345532)) (node (lf 106113677893777) (lf 12819325111) (lf 8265136760400524181660) (lf 3375401)) (node (lf 1433773) (lf 127007083520135) (lf 59930162274341) (lf 3424597))) (node (node (node (lf 9740205138888510980100) (lf 1572928) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 1387137825643986964) (lf 14027448521) (lf 2056439)) (node (lf 14429905047) (lf 35738221912093) (lf 14564368585) (lf 1720444884831944766)) (node (lf 125905424130181) (lf 1441187618913386528) (lf 15101321435) (lf 3424565)) (node (lf 15906218149) (lf 119311039013063) (lf 61029808136231) (lf 3211615))) (node (node (node (lf 43433863536647) (lf 100067638165556) (lf 43433863536647) (lf 43433863536647)) (lf 30239992635415) (lf 5704933395) (lf 17114783959)) (node (lf 85837127663781805736280076) (lf 139101174472885) (lf 53332555816989) (lf 3293443)) (node (lf 10847144912193109417990) (lf 46734143692805) (lf 53332690051105) (lf 3375425)) (node (lf 11745419407) (lf 1695949) (lf 1621353597059760200) (lf 3457381)))) (node (node (node (node (lf 11074084997) (lf 3482023) (lf 11074084997) (lf 11074084997)) (lf 106114751766697) (lf 8707854109071898083468) (lf 69826438291503)) (node (lf 29139004465171) (lf 106115288703145) (lf 121510330671253) (lf 16980598971)) (node (lf 35736342732817) (lf 69823216705591) (lf 139103053766813) (lf 3162395)) (node (lf 101716705222823) (lf 56630151028807) (lf 1859683) (lf 3162443))) (node (node (node (lf 13355786375) (lf 3359103) (lf 13355786375) (lf 13355786375)) (lf 12282405043) (lf 16040714383) (lf 15973843120)) (node (lf 810733704834072708) (lf 12550824091) (lf 8191327264458147414166) (lf 139105067049149)) (node (lf 29140078370853) (lf 140200551833775) (lf 9298167940976408625308) (lf 3506473)) (node (lf 1417261) (lf 963883583378350214) (lf 13134568226422339960868) (lf 3359063))) (node (node (node (lf 92918464454789) (lf 1835104) (lf 92918464454789) (lf 92918464454789)) (lf 101716973740197) (lf 14027432137) (lf 2056419)) (node (lf 1270064576834273307) (lf 68723570810925) (lf 6376104027) (lf 1148555360443678942)) (node (lf 1026915284316102788) (lf 106115557171377) (lf 140202833862863) (lf 3359031)) (node (lf 8707709976289488437388) (lf 119310502109321) (lf 13208364209916567142438) (lf 3440993))) (node (node (node (lf 927837190414786694) (lf 126455917625396) (lf 927837190414786694) (lf 927837190414786694)) (lf 1396146124410372118) (lf 14430150867) (lf 16577650871)) (node (lf 8117288054694580748428) (lf 103915996946589) (lf 53332555767885) (lf 3416479)) (node (lf 100616656707719) (lf 11953868503918762827780) (lf 12986944728738600452128) (lf 3522881)) (node (lf 16040452239) (lf 1679437) (lf 68726792429645) (lf 3408231))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x12ba44fc3a1095d 0xa52450c3a70a8e 0x1f7a146c28d0cba 0x8fc1484295905a) (w 0x2dc0a982709147 0x229e34786d6914b 0x3f2454c4730961 0x123a455c1d303aa)) (q (w 0x6f2456c6b10c96 0x1b5a194c3290666 0x20dc3f943338c96 0x22c642087be915f) (w 0xf4425a88b38f26 0x1d7a45ac3a10be6 0x20dc41a48b79082 0x1ac445dc7dd1173))) (q (q (w 0x141445fc581117b 0x59413d48c18bfe 0x1d1c0a681b50642 0x1bc437586f30e52) (w 0x179a461c0030dd2 0xe5a462c65d0cce 0x128425186070052 0x231e240869d0d86)) (q (w 0x1d9c36b864d04f9 0x1f1c3808703108a 0x194c25848c98f86 0x1b0c33084a29197) (w 0x233e34d86c2919b 0x20fa468c4730921 0x235641988d39082 0x235e07080b101f9)))) (q (q (q (w 0x12fe25f865b0989 0x2f4262c38b0949 0x236e32b86c291b3 0xc9e19383310379) (w 0x216a46ec5a10bb1 0x217a46fc85909ae 0x1b1a470c85909b2 0x21043d948e38d36)) (q (w 0x1de2473c7bf11cb 0x1c8e39188e9906e 0x238a475c8310f41 0x21043ed48ed85ee) (w 0x160c478c83f11df 0x23d6473849291e7 0x208638388210ca9 0x1d5a47bc66f0d05))) (q (q (w 0xa8c34548f9905a 0x200c40f87c491f7 0x23fe45b875291fb 0x16f2480c3410519) (w 0xd0414849038c9e 0x20dc3da49058cf2 0x1efa484c7dd120f 0x242e25788ef91de)) (q (w 0x1df4486c7e50fc5 0x1d52488c583121f 0xecc261491391d2 0x21441528856922b) (w 0x246641687b6922f 0x212248dc64b0da5 0xa7c42b491d8e06 0xe0c250491f90a2))))) (q (q (q (q (w 0x248e34d86c49243 0x1b5a492c3b5097d 0x21043bb49278636 0x24ae23483ea9253) (w 0x1dda496c7150195 0x1974135492f916e 0x24ce38a80cc9263 0x1a1249ac21f0379)) (q (w 0xe0c25449378cda 0x24e6114836c8707 0x167249dc75f04f5 0x19cc344493d88d2) (w 0x250630386ca927f 0x1e9a37cc6f90e35 0x6d41fa874b0fb2 0x250e33886868e37))) (q (q (w 0x1b1a4a2c22906c9 0x1bf43a64947858a 0xccc257474d836a 0x252e32885bc9293) (w 0x6f24a6c3030d8d 0x20ac38b494f8d3e 0x254629884a28e2f 0x254e1f4840d07d5)) (q (w 0x1d5238ec6fd0e39 0x18343654955906e 0x1f943ad49578a66 0x256e12b89598f76) (w 0x257e119895d8926 0x25863fb881f0f71 0x16124b1c5bd0926 0xed426149659212)))) (q (q (q (w 0xce619c81bc876b 0x1252494c929107d 0x1f943dd496592ca 0x25a6280886492cf) (w 0x6ba4b5c2a30d09 0x17f4365496d8452 0x25c642087fc92df 0x1a5436b49738fe2)) (q (w 0x25de303863c92eb 0x1b1a4bcc9730bb9 0x147c1fe497b89e2 0x1d2e3a581b492fb) (w 0x25324bfc66d0d0d 0x10e431b49818a56 0x261620a863c9307 0x10dc271841307f9))) (q (q (w 0x213a4c3c59b0b3a 0x53c0d749898a56 0x884323421f843e 0x1a0c32b86c69317) (w 0xccc258498d8a56 0x264633f8292931f 0x264e0d781d70c7d 0xd4a4cac2290359)) (q (w 0x23e441c4997925e 0x266e41688389333 0x1ad24cec9990d69 0x14bc1c1499f8a12) (w 0x80c08e83568707 0x268e46a86b29343 0x1ad413d88b71065 0x21524d2c68f0636)))))) (q (q (q (q (q (w 0x9ea4d3c8530532 0x1ddc1a949a98636 0xc6c4cb827a9357 0x23a64748834935b) (w 0x20dc39c49af86a6 0x20b43bd47558eaa 0x13a42b949b18e76 0x26d61c485c69367)) (q (w 0x94a4dbc6a50cd5 0xb84284899d933a 0x26ee26b86829373 0x26ea4dec65304a9) (w 0x47408c49bf8cde 0xb0408d49c1818a 0xfd447588169387 0x271618e88eb8c42))) (q (q (w 0x25224e3c13d0329 0x1c0438188450f8e 0x152413d87630ece 0x20b43e149498636) (w 0x12bc4e5c8451393 0x19343298927139b 0xd5a4a4c5491292 0x4ac08e884f05a6)) (q (w 0x270c33549cf8232 0x1c1c3df84af08e2 0x6f411789cf0eee 0x191431e820303a2) (w 0x1e5a4e1c549068e 0x1f7e3ef8797905a 0x27462c189cf87a6 0x60414482871385)))) (q (q (q (w 0x269c42a828b053a 0x270e0b1866f1292 0x7d40c2819f0c89 0x270c43386e70512) (w 0x1a6c36f49c38cde 0x2114416876293a7 0x275e36b827b13ab 0xa6c0c281ef0c89)) (q (w 0x270c48b88570316 0x2766029884c9387 0x1d1c4edc82b0de1 0xc040de49dd8006) (w 0x2786416873a93bf 0x277a4f1c4f1094d 0x276c3d149df85de 0x1aca4edc3f50006))) (q (q (w 0x640cb49e58bfa 0x22f645e857c93cf 0x27a637f88350d69 0x94a4f5c8bb0d69) (w 0x20ac3d149ed8466 0x27c632485ba93df 0x1a124f9c23f04d9 0x10ec21884371386)) (q (w 0x23dc265885d077e 0x124337839b137e 0x12ba4e1c5e10bc6 0x20dc3ca49f58a92) (w 0x147c27749f78f6a 0x184c2e149f981ca 0x27ee1b7837510c2 0x9ea4fec6130b89))))) (q (q (q (q (w 0xc140de49ff8466 0x14cc4be4a0185e2 0x280e0a285bc92fb 0xd12502c8f10dad) (w 0xd1608c81130576 0x1bea503c8b70f25 0x193c2dc46fb8dfa 0x1bfc3da87f3091e)) (q (w 0x1fce0e981bc8dfb 0x228c136826b066e 0x9143354a09847e 0xa044e085849417) (w 0x1b524e0c7610fba 0x1d8c38088450c42 0x1d8e4eb827b0a96 0x1f1a506c90d0af9))) (q (q (w 0x28463b38a0f8fca 0x229a509c1450329 0x21142c086b50696 0x1c1c38087db1066) (w 0x11cc25787bf0f86 0x27fa1a5c5010d1e 0x171c4304a158636 0x140c0548490942f)) (q (w 0xff430b81bc9433 0x1b2c363869d0d3e 0xda230bc97d1402 0x60415382fd025a) (w 0x185c0fa81ef02fa 0x17f431e4a1b8496 0x2194280868f0d62 0x136c1d783d71436)))) (q (q (q (w 0x15d433786830d0a 0x213c41984ab0bc6 0x1efc38387b31432 0x11cc1cd8549095e) (w 0x215a50ec9c310b6 0x1a1415089a71292 0x19bc1cd8a1d10a6 0x17f431f4a1d82c6)) (q (w 0x27042218644943f 0x287c35888350dfe 0xc6c42d85010d1e 0x1b1c273811a9383) (w 0x97634e866b04ba 0x1e8437788170ec5 0x275c2a2854b07ea 0x152c47546ef8636))) (q (q (w 0x20fc36b86d50a8a 0x194c24787b30e0e 0xff41ff89fb0dde 0x285a12ec31b04ba) (w 0x1bbe247836f06ea 0x1d7c12f87070f66 0x1934346827b0cd6 0x97618d825d0c96)) (q (w 0x1a7412fc60d07f9 0x213c181894d0d96 0x219412e84f10a06 0x7dc0fa81ef1382) (w 0xa8c42b818503c2 0x214c4d382a10532 0x178c02481630b9a 0xee44e1885b0bc2))))))) (q (q (q (q (q (q (w 0x12ec25b83b310b2 0x287442e86830972 0x213a12ec66f0d0a 0xb5416988650c2e) (w 0x219428089a48ec7 0x26b4091884f0c2e 0xd1c153817d0ec6 0x8cc139824b02c6)) (q (w 0x27ee34786b49383 0x191431f841108dd 0x7bc2ba81190262 0xa940c281f703ea) (w 0x12413989c110ae 0x12ec1d983b90bc6 0x287442e86830972 0x219c12e866f0d0a))) (q (q (w 0x16124e0c9c310b6 0x140435888bb9176 0x17f41fe869d10ca 0x191431f84430822) (w 0x286c4324a178d1a 0x16142818501109e 0x6f434f88649437 0x18f42fe81d10d66)) (q (w 0x20d43f18a1b0886 0x1de43be86ff0e06 0x178c50b820306ae 0x215c3b189c310b6) (w 0xee412e81810536 0x1a14143866b0d1a 0x21743378683096e 0x1a9a12ec5e1143a)))) (q (q (q (w 0x45430b80e501c6 0x97408e8123109e 0xa2414388570cd6 0x270442a81810536) (w 0x1a1425b84bb0972 0xee42f0866f0d06 0x9764338a1d10ba 0xa1e0a285f50b79)) (q (w 0x213a25bc32506cd 0x20cc35a44bb825a 0x245c429870705aa 0x9ec0c582a30ebe) (w 0x7d41448855030a 0x1a1425c86e70626 0x194c239885d0d06 0x140402481630c96))) (q (q (w 0x1c043db86ee8ebf 0x1b7c34686b51072 0x1bbe1d984b910b2 0x136c3b1c3d70c89) (w 0x245c42982d50dde 0x62c151819d033e 0x1d7c28085e10aea 0x178c4e1885b04ba)) (q (w 0x67633786850d06 0x20cc38387bf095d 0x12e4346885d0d6a 0xa2437386e10a82) (w 0xe6c1a382d5054e 0x1d8c1df45e18496 0x1b9c21b84b90ddf 0x1240c281f503de))))) (q (q (q (q (w 0x269c2f088568fc7 0x6743f182730536 0x216c12e875f0a02 0x1a1434185e31386) (w 0x1d9c4ff419d8cde 0xc4c25787c70e06 0x1d7e48783528bc3 0xa8c42947e38b02)) (q (w 0x61423985e11383 0x15040fa885d10aa 0x1b7c37084b90512 0xe6c34d86830d0a) (w 0x21922f0c04902c6 0x216c12e85e1033a 0x6762f1866f1386 0x123a12ec90b0b01))) (q (q (w 0x18242e145e18ca6 0x270e23984ae9217 0xd4a50bc9af0d69 0x287612a8a1b9226) (w 0x18fc218861107f9 0x27ac2c04a1f8c8a 0x19140e8863c93d7 0x288e47785809443)) (q (w 0x289637384b90d05 0x1862513c4cb0d05 0x1a0a514c63d1442 0x67c0c24a2b8ec6) (w 0xf5c31e4a2d83de 0x6f43418a2b03a2 0x1b8421b86a3077e 0x1a8c0de4a2b8dce)))) (q (q (q (w 0x28c647486b2945f 0x1e6a519ca1104fd 0xf4c39f879b8fca 0x159c260473f8332) (w 0xdac17c8326946b 0x123a51bc12d06da 0x246441c4a3986ea 0xdbc35884951477)) (q (w 0x28f62e285c70bfa 0x1eec35a864b0921 0x1d6c38087031072 0x1bc400147038eae) (w 0x1c1c49d46f18de6 0x1c043db84908de7 0x1ad412a88390ca6 0xa6c34547018e06))) (q (q (w 0x124447389f48e0f 0x7bc1b4475788e6 0xa6c34247b783ea 0x28fe221863c9277) (w 0x18fc32284110c31 0x290e07181149483 0x21f24dbc485136d 0x207243cc87906ea)) (q (w 0x10243584a458e9a 0x29262218640948f 0x1cea525c09d0929 0x1c143a04295852a) (w 0x1d0638287688e77 0x5f40de476984f6 0x1c16382875c949b 0x27ca3aec9dd0369)))))) (q (q (q (q (q (w 0x1c0c12a49dd8532 0x6d2527c64d13e7 0x194413d47478e8e 0x294e51d849094a3) (w 0x19242dc4a558d62 0x1e8e3d183f494af 0x6f252cc2e70379 0x1ad2176c2ff05da)) (q (w 0x20d42478a5b8c96 0xf3241ac6ff0f6a 0x13ba52ec5850fbe 0x1a842b48a5f81ca) (w 0x298e30385c494c3 0x1ce2532c8af0f29 0x7c0344a67915e 0x29a60e9826a80d3))) (q (q (w 0x9223ccc81f0f31 0x1bc0ef4097812e 0x29ae4fb84928493 0x1bfe37f87b50929) (w 0x1712536c2991145 0xdbc2494a6f8c2a 0x29ce337868494e3 0x123a53ac64d0dad)) (q (w 0x1ba40014a7789fe 0x19bc49d46e98dd6 0x29e614c86848dd7 0x1cf253dc8b10ea5) (w 0x140c2c0473d903e 0x29fe51984b294fb 0x12d21a5c5490695 0x288c4fa4a81818a)))) (q (q (q (w 0x1a6c3704a238a92 0x2a1623989f49507 0x2912543c4d7077d 0x1b5c0f68621062e) (w 0x8cc13f4a898da6 0x27427884a29517 0x2a3e26b8688951b 0x12ca548c3930b8d)) (q (w 0xc6c50b4a938ca6 0x17d40cb4a958d1e 0x265c4ff4a97828a 0x2a660378086932f) (w 0x1c7a54dc64d0d69 0x23bc2c1471f905e 0x89c0434a9d896a 0x2a861c984a8953f))) (q (q (w 0x2a1a551c0e10135 0x1612543c683144e 0x140c3ab4aa5921e 0x1fe42df47578152) (w 0x210439b4aa78fca 0x2aae07281009553 0x27ce17080a913e5 0x94a556c04b07a5)) (q (w 0x29143104a1b9436 0xb3c21381ed148b 0x15f436988a70396 0x1f6c42286b10d6a) (w 0x1f0c420882d1066 0x14043478a850f7e 0x2abe23f84c08f87 0xb0616082bf0cd5))))) (q (q (q (q (w 0xc223e1c5490f85 0x7dc03f42b7856e 0xc26107835683ef 0xa0e1418a110965) (w 0xc4252cc2f314b1 0x1a0a185c30b0372 0x289437384370dde 0x124516818503ea)) (q (w 0x1a8450f8a2e8623 0x2ac62b186de8ddf 0x28b4188817d0dde 0x217c02485e30cde) (w 0x28945154311833a 0x19bc18881810512 0x19bc34285e30092 0x178e26c86828623))) (q (q (w 0xc4443346ef8cde 0x289639d81948623 0x27ca515c47f0949 0x21043f849f38a1e) (w 0x95c32885ba9083 0x234451d86b49567 0x2ad617080a90a1e 0x2ade32284110c7d)) (q (w 0x136a55cc4cb0d11 0x1b6a55dc3b9075e 0x176255ec5d90c92 0x296255fc4b30c9e) (w 0x2b061b583670432 0xdaa4a1c4cf1285 0x1ec0444ac38436 0x2b1e2878490958b)))) (q (q (q (w 0x229a564c82d1089 0x16942f5491d923a 0x27dc1ea4acb8cde 0x266e4cd87f493ef) (w 0x154c25e4acd8d66 0x239c2484acf890a 0xbe40de4ad19152 0x158c37142e985d2)) (q (w 0x2b5611281bc95a7 0x1ad256bc22506d9 0x23f42594a5394a6 0x9040af826895b3) (w 0x20dc3ff41b98372 0x11c024829295b7 0x187430f871a95bb 0x2b8632785dc95bf))) (q (q (w 0x1a2a571c46907d9 0x22cc1e84ae589b2 0x1f9440285dc95cf 0xba2574c7c70ca2) (w 0x2bae1b5836d0656 0x86c0de82e9096d 0xa0a25bcaeb044a 0x2b5a141c4b315d2)) (q (w 0x11742ce4ad785e6 0x28ec35b445d8a4e 0x1fd641687f495d3 0x1b124b0c9610b71) (w 0x2b244004aed8bfa 0x20fe472883e9593 0xd9c1b68225064d 0x200e40f880291cb)))))))) (q (q (q (q (q (q (q (w 0x124a3dacadb0f69 0x2b6e1e2847310f2 0x166a577c4590b35 0x15642cd4af18aba) (w 0x2aa43fe4af388b2 0x1eee55387ba8ffb 0x2a9e2df899b0d6d 0x2aa60b180c50525)) (q (w 0xdaa3fbc81f0fed 0xbcc52c832703de 0xdb41118326903f 0x1ec1004af586ce) (w 0x207c193821915ef 0xbce57a82f314b2 0xdb4192832b15a9 0xe6c2f5432586ce))) (q (q (w 0x2b84259432b82c6 0x2b5607182c2903f 0x16f2557c4c9155d 0x7c1384af986de) (w 0x181c3624afb803a 0x16f442087be95fb 0x16841d083750966 0x210601f85ea8f7f)) (q (w 0x1b8257fc8430da9 0xca45614b018cbe 0x2c0e33382689587 0x9b2582c6250dbd) (w 0x11a43224b078cce 0x1bee37d80029613 0x462585c05307a9 0x1e40444b0d80f6)))) (q (q (q (w 0xce619f8338961f 0x9b2186c1bb0619 0x7d4149433f82b6 0x176a149c23f1146) (w 0x29a413648a38b42 0x29ae53583d094d3 0x17723bfc7810efd 0x2822588c3a10b42)) (q (w 0x28bc3704a098526 0x1f1e48e87c69627 0x247609a832706d5 0x2c5600480050181) (w 0x128a400c82d1001 0xe142e14b178a46 0xbac0de4b198c12 0x2a45634b1b85f6))) (q (q (w 0x6dc0dd830e963b 0x2c7e2d285e4861f 0x229a568c47315a1 0x1eec24749a39346) (w 0x2c8634786d48f77 0x1b9c371862d145d 0x9f418986e29647 0x1e12592c64d0d1a)) (q (w 0x27be1c083f513de 0x28bc0de833b0dc5 0x1b9432b86e6964f 0x8c0ea815e8dcb) (w 0x7de02081f68dcf 0x289a536c67314d9 0xafc04b4a278ce2 0xafe3398a78812f))))) (q (q (q (q (w 0x87a53cc6711571 0x17bc588421f853e 0x2c4614e893e9573 0x2bd24c9c2211325) (w 0x4c41794b298262 0x1bde37b800285e7 0xa376c6ed0005 0x1c3404940038dea)) (q (w 0x24e38780928deb 0x6d2386c7430369 0x1d240da470f8e8a 0x8f63a8823c836b) (w 0xaca3a1c76b0565 0x1e7c1fa42b38eda 0x1d263d083f48e8b 0xfd23a8c7a507e9))) (q (q (w 0x1ea41fa476b8f4e 0x10be3d5842e87eb 0x13823b6c7cb09c1 0x1f34270479f8f9e) (w 0x1e863f585a289c3 0x168a3d2c7ef0b45 0x1fb42d147a78fd2 0x1ea641186548b47)) (q (w 0x19523d5c8250ca9 0x209c32a47cb9052 0x1bd641b86f48cab 0x1db23a1c8370e85) (w 0x20dc3d4476d906e 0x1eae41687aa8f53 0x24a3cfc7e50f3d 0x20bc38640938f02)))) (q (q (q (w 0x1d1641787448e1b 0x1c3a376c8310dd9 0x20c43a4470f9062 0x1e0641887a68e93) (w 0x1caa389c82b0e25 0x20ac398472b9056 0x1e1641587848e63 0x202a3c7c82b0f1d)) (q (w 0x20ac3d047a79056 0x1e1e40d87868f43 0x6d2001c81b0005 0x206c3a841b59036) (w 0x1e263ec87888ea3 0x1daa37bc7d90ded 0x1dd439a476b8fb2 0x1c9e3ba87268e6b))) (q (q (w 0x1efa3bac3f9118d 0x51455947bf8bde 0x5144a582528f9b 0x8dc11a875c8f9f) (w 0x11a41c483ec8fb3 0x255445787ce8fcb 0x1fa645785ba8f9f 0x212c3f5c74104f9)) (q (w 0x554121826c8fdb 0x714204871a8fdf 0x1bc2405c5bb0b7a 0x12c425a847b0746) (w 0x226c1ba88909037 0x209622c85949047 0x232445448278abe 0x20ae29886ca9053)))))) (q (q (q (q (q (w 0x904416c02704d1 0x1e0c1bf41b98372 0x11dc23a89da905f 0x9c409e85bc9063) (w 0x1254247809d0c9e 0x253a41bc907115e 0x74636586c703a2 0x1d72380ca4f0e01)) (q (w 0x1b8a0b3c16702da 0x75c0af48c78d36 0x198c134826b004e 0x9aa4a5c6cb0d8e) (w 0x6f20dcc2410372 0x25d210cc2230432 0x5ac45142238a8a 0x30601480c0929f))) (q (q (w 0x27e24bac24115a9 0x27e634e8567090a 0x90c24380d10135 0xfd204dc0b101c2) (w 0x23c42c04a4f89e6 0x2ace27985450446 0x123a595c23b04f9 0x15142c04b2d89e6)) (q (w 0x231a598c4f3165f 0xccc2484b338cee 0x1f743ed890711a6 0x1a7c3634b358b02) (w 0x2cbe27b8b2e966f 0x128a59cc16b0bb9 0x2cf62988b3b8176 0x9fa59fc64d04f5)))) (q (q (q (w 0x1840454b4182d2 0xcd41b44b4380da 0x278e04e89e2968b 0xb8a492c0d51249) (w 0x6d43b942e38ede 0xe5a191c2a90646 0x4142538417004a 0x3541da47738176)) (q (w 0x2d1e34986b4876b 0x2d260f281e70da9 0x2d2e3a2880f0c09 0x1c343a74b4d838a) (w 0x5c2df42118422 0x1eb63a287ac8e9f 0x18125a7c31f04f5 0x8e45a74b51838a))) (q (q (w 0x2bde19e8af6969f 0x17725a9c1f913bd 0x79413d4b558ca2 0x2d660e186b896af) (w 0x2d125adc2cb168d 0xdc2ee4b458262 0x79c0f188a296bb 0x2d7601a8b5c83cf)) (q (w 0x16e25afc65104f9 0x51c3a74b618b42 0x2d8e22287a28e9f 0xfc42284b658892) (w 0x198c36343f187e6 0x1a5c36b4b6784de 0x102c2dc4b69862e 0x2db62d08b5c96d7))))) (q (q (q (q (w 0x16ea5b7c46b07cd 0x17f43614b718b3e 0x160c21386d296e7 0xc5c1a94b758a96) (w 0x295e52b86b296ef 0x2a5bcc44507a5 0x183c0af4b7b8056 0x2dfe00a819696fb)) (q (w 0x2d625c0c6030d61 0x4f42df4b59838a 0x2e1640c86209707 0x248a5c3c54b0dad) (w 0x21a5c4c3010c1e 0x11025c5c07d08b6 0x1f422d86270772 0x8941b44b8d8ada))) (q (q (w 0x2e3e19a812d1646 0x2e463b588130c05 0x2dda5c9c2d90eb9 0x8243a54b778596) (w 0x6042f34b95840a 0x1f7c1ea4b978c52 0x1ddc46986d68fbf 0xd544d881989733)) (q (w 0x273e4e785849363 0x1c6a5cccb9906a5 0x11d42474b6996d2 0x253c56486d89737) (w 0x2e7e1948b22973b 0x2c4a5d0c7fd0331 0x2c4e112821b0652 0x65a5d1c37907a1)))) (q (q (q (w 0x5ac2de8a6794ce 0x4c41b44ba58b42 0x10ac2ee4ba7845a 0x5ac2d085f1129e) (w 0x2c4c3128ab69753 0xc843a54bab8c4a 0x2ebe30d86d2975b 0x17ac2f281f90379)) (q (w 0x1b1c307865f0d3e 0xc4c1b24bb18d96 0x104c1cb4bb3858a 0x2d45dac4a3094a) (w 0x4ac0424bb7800e 0xfec03e845b0a76 0x26be4d789fa9773 0x1ac25ddc69f0d89))) (q (q (w 0x2c9a2d9c48f0b66 0x2e2459989d303fa 0x2ef631485ec9667 0x6f44ef860f0d89) (w 0xb643008aa6977f 0x1a3c4f54aa78282 0x1b7c32f85e69783 0x197c2f24bc38c4a)) (q (w 0x2f0c312819d0dbe 0x2f163a088069787 0xd0c5914bc784f6 0x2f2e17f82ed1793) (w 0x285e28482db142d 0x1daa518ca3106a5 0x1e8a5e6c54b0a8a 0x275a5e7c54b0a8a))))))) (q (q (q (q (q (q (w 0x2cb25e8c6970472 0x1bcc39b4b2d88ea 0x11fc26584a297a7 0x2f5e42586d897ab) (w 0x16025ecc61b0db1 0xc0c4ab4bdb921e 0x5ac5d085dc97bb 0x24125d0c5f10b42)) (q (w 0x13c437e4bdf81ae 0x1a6c49186c70bfa 0x2b040fe8a5897c3 0xbce0988b2905e6) (w 0x1602560c5010b01 0x86c0de4be38a12 0x2e241944be5844a 0x3141cd84c697cf))) (q (q (w 0x2fae34686e097d3 0x1a123efc7df0af9 0x1b9c07e4bed8542 0x22dc13e4bef84de) (w 0x23a41ab4bf18eee 0x2fd602d83ea97e7 0x17ac2f281f90309 0x16c23583ea97ef)) (q (w 0xfac01083e297f3 0x2ff61cc83e297f7 0x129214ac2950331 0x5ac4d84bff816a) (w 0x300e48484909803 0x20b41354c058b02 0x29de4838a76905b 0x1344603c6710d05)))) (q (q (q (w 0x121e243800a9813 0x1604605c8f10da5 0x303e34786d2981b 0x28bc0de833b0dc1) (w 0x28a2608c227043a 0x14b44674c138c56 0x1ec0434c158c1a 0xd0c3704c17843a)) (q (w 0xbb41354c198c5a 0x1e40414c1b8176 0x30466088644983b 0x307e373866904dd) (w 0x9a2610c66d0d05 0x1974362882d16fa 0x10a42c1482d8cae 0x16e25bec445079a))) (q (q (w 0xe5a611c3730bfe 0xeb41e64c25882a 0xe043c48812984f 0x259c2474c298c06) (w 0xdec4564c2b8ff2 0x22b645c89070bfe 0x9ea616c1890351 0x9fa617c31902de)) (q (w 0x108c2ec4c3182e2 0x205c3114c33884e 0x22400d8086986b 0x30e62b284bc986f) (w 0x1b342f283110bcd 0xb5435943118cda 0x30f621c83c09877 0x14e629f83f90a71))))) (q (q (q (q (w 0x14fe386880f0c05 0x160a61fc4d70d15 0x6c03a4c41889e 0x29f200dc0870112) (w 0x11542cd40758246 0x1fa53ec561010f 0x155c08a811303f6 0x10dc1e1407f87f6)) (q (w 0x310e33c8a8283f7 0x1b0a622c4890cd5 0x312634e8c478c0e 0x2c4a625c4f10b2d) (w 0x2102589c6750c4a 0x18243234841807a 0x160447784b0989b 0x1a3c4f4884291df))) (q (q (w 0x142417088a713d3 0x2b5c1948366989f 0x1ba43c1838098a3 0x22ee45d86b88f07) (w 0x227a629c06f0115 0x5642e24ae195c2 0xdd43dd4c558c16 0x17940ce85e68f77)) (q (w 0x227c4738a3898af 0x316e2d285c498b3 0x17f462ec5a50b85 0x33c069800a98bf) (w 0x318e23f84c298c3 0x61a524c5fd1491 0x28142c04c65808a 0x19bc2d28c56940b)))) (q (q (q (w 0x31a60e48b4a98cf 0x31ae25a88fd0bb1 0x236e30388db0d09 0x1a22636c8fd0bb9) (w 0x19b44634c6f89a2 0x31ce1ba896298e3 0x2afa63ac6730d09 0xf4a55fc8b112e2)) (q (w 0x148c3654c778f26 0x31ee234864698f3 0x124a564cac90da9 0x3646314c7d92c2) (w 0x31fe1ba849481b3 0x13d42a1847911dd 0xb645ac83569903 0x320e234859a96b3))) (q (q (w 0xa7c49c4c85899a 0x321e2d2866a9273 0x128a644c23304a9 0x2dea645c4a10052) (w 0x129c138826b0486 0x152418d88c896f7 0x1d62a48074991b 0x1b92647c95904a9)) (q (w 0x7fc08c4c918c5a 0x22c44fa41ff8dca 0x11a426685949927 0x2e41c584a8992b) (w 0x32662368598992f 0x2c1264dc3af0bc9 0x157c3724b058cea 0xb6c4fd455f8c56)))))) (q (q (q (q (q (w 0x327e0548254993b 0x572650c67b0985 0xbf43654ca383ae 0x245633d8914994b) (w 0x1292653c5c1094d 0x15c43724ca98712 0x2fec5fe4cab8c56 0x1fae3f587c897fb)) (q (w 0x1fea656c4f111c5 0x1a6c60c4a25944a 0x1a6c1a18ad2995f 0x1c143fd4ad38cda) (w 0x130421b84c29963 0x19c426584c09967 0x20843a98254996b 0x32e6150826a996f))) (q (q (w 0xd5a65dc7a90ec1 0x135458b4cbd8efe 0x128c20984a4962f 0x2fc65f88352997f) (w 0x249a660c20f06a9 0x8cc3d44cc38d1e 0x331e2678682998b 0x332625e80470981)) (q (w 0x332e06a83bb097d 0x19c423f84cb1991 0x333e35685b8999b 0x12fc219848507f9) (w 0x13441f589530986 0xfae01e80450ce2 0x130a4a9c671198d 0x118c2ce44c3808a)))) (q (q (q (w 0x2f0e3378bc2998f 0xc42668c12f0b2d 0x9842e24cd38c4a 0x196466bc6c519ab) (w 0x181c341868b0cae 0x201c3a089a899b3 0x25260b5894899b7 0xfb266ec5491985)) (q (w 0x19846644cdf88ae 0x156c2ca4ce18cae 0x339624184a299c7 0x190a5ddc6071775) (w 0x16942e34ce783e2 0x33ae647849299d3 0x2872676ca7b04a9 0xc6c13e4cef85a6))) (q (q (w 0x33ce2428cc899e3 0x31ba67ac7970ef5 0x1d045eb4c6f8ce2 0x2fdc1f585ea97af) (w 0x1b621f5c3b30ce2 0x16941f548f391e6 0x1974340826a99ef 0x33ee34d8afc99f3)) (q (w 0x33f623380710115 0x18fa67fc4570c89 0x402680c647086a 0x4f42e54d03825a) (w 0x341e317863e9a0b 0x12f2684c12306a5 0x48c4d54d0b8782 0x121451a49ab85a6))))) (q (q (q (q (w 0x343633285c2946b 0x328e2e38ca30b85 0x182c2e54d0f8cca 0x344e34d8c469a23) (w 0x2dce2dc84f116e5 0x128268ac24f0f51 0x7540ae4d178a46 0x19e41a082969a33)) (q (w 0x347624e85c69a37 0x304a1f2c06107c9 0x9fa609c3f708b2 0xcec4ba4d1f9196) (w 0x25d60de8a2f05da 0x121a517c227043a 0x19ec25f84c1077a 0xc54046875c890f))) (q (q (w 0x12fe13d8c2f04fe 0x26b44d2857713ad 0x9a22bbc31b0d1e 0x24d2690c1550482) (w 0x85c31f49358426 0x348e3658a010c52 0x127e014849f0731 0xf42692c6750bc9)) (q (w 0x2ae41d08d27831e 0x102c26f83f49a53 0x282e33e8a0a9a57 0x34b631286750bd9) (w 0x34be18f83210e35 0x22fa698c4d50d05 0x57245fc5010d1e 0x170c0e98d338056)))) (q (q (q (w 0x197c69bc5c51a6b 0x34e630389410d86 0x17642ee81eb02e5 0x14043478c0c82e7) (w 0x28c05586fa9a77 0x34fe28088349a7b 0x6f2621c3391885 0x1b1c36181db056a)) (q (w 0x1f663ec82549a83 0x30e633b84851871 0x267e34782e1133d 0x1b126a1c2df0d69) (w 0x24826a2c65f05fa 0x2d040a649218a42 0x1d1c37b872b0192 0x72435c472b8e96))) (q (q (w 0x22e44aa82df04a6 0x352621183aa9a8f 0x12d23dfc4730f7d 0x352e1d08ab911fa) (w 0x353628482db13d5 0x16f256ccad90bb9 0x17f42dd4d4f86ea 0x246e48d84b09aa3)) (q (w 0x316a6a9c60d1245 0x195c57e4d558c0e 0x28ce51984b09aaf 0x2a0a6acc15914dd) (w 0x1b926adc6250cea 0x1b526aec61b0a82 0x10541ca4d5f93aa 0x358e4b885da9ac3))))))))) (q (q (q (q (q (q (q (q (w 0x1b4a51ec09d1479 0x23426b2c68f0a92 0x113c2c24d678a02 0x2ef60be8bbc9ad3) (w 0xa7e14f82e71a41 0x314456b8ac314b1 0x2b0e21c83be94b3 0x33fa628c2a50d15)) (q (w 0x135c6104cff8c56 0x35b62d28cd29ad7 0x24ea4b7c2c512dd 0xa74342493b8ce6) (w 0x14ac3634d6f8ce6 0x35ce24c8c5c9ae3 0x1b1a6bac661094d 0x18b458d4d778a62))) (q (q (w 0x35ee219859c9af3 0x16726bec6950f51 0x27d26bfc46909a6 0x36065ba84230c96) (w 0x12426c1c24515a9 0x26842ce4d8592b2 0x10d431b49a198f6 0xe526c3c63f0c8e)) (q (w 0x118c3234d898056 0xbf457e4d8b8c1a 0x3d407885809b1b 0x363e17e895681eb) (w 0x364630d82030c7d 0x25c07286a70cd5 0x104c24f46a78582 0x32d623f8cb4893f)))) (q (q (q (w 0x1a126c9c66d17d9 0x134c3f24d958cea 0x2d161168b448fcb 0x1b8a62bc66f18ad) (w 0x19bc6434d978cda 0x36633f80d8990f 0x22b23bac51b0ee9 0x48c50b48ad8a16)) (q (w 0x2eae33a8baa942f 0x2e925cec5f11739 0xfdc5dc4ba58be2 0x17a432c85ec9773) (w 0x17b62f8894e8bd3 0x2cca4a7c483176d 0x293c2474b338cee 0x111402688311a7a))) (q (q (w 0x2ac1e683d10892 0x13cc27f83f4949f 0x280e2d08a02976f 0x1b2c5b38661194d) (w 0x2ec18185310d8e 0x191431783fc994f 0x57c1cb81a107ba 0x9ac0de802b082a)) (q (w 0x1a740eb84a3094e 0x1b2c33086630d3e 0x2ec181894d16ce 0x276442c4d998a62) (w 0x366e68a849293b3 0xaa40468b5d0eb9 0x65412b825303ca 0x1cec38289ff04fe))))) (q (q (q (q (w 0x36760b582330e82 0x36740ca81c304a5 0x5ac119873b0e0a 0x7b45e981949b3b) (w 0x17b40b585f103ce 0x2d7404686f683cf 0x95c2de827f002e 0x1cdc4aa88af116e)) (q (w 0x5142d082330e72 0x95a5e9c16b0be2 0x8cc3828d9d001e 0x1a4423b87ca9b3b) (w 0x10245a886f706fe 0x16ec4058013078e 0xcc6ce87fb0b7a 0x203c5e98197032a))) (q (q (w 0x2ea43a5870d0f12 0x16840b585f10bba 0x79e0a2823303ce 0x11f634c847d0f95) (w 0x1a4c1bf88310f95 0x10243d18b4b0f0a 0x1ba423a882e86ff 0xdfc34c847d0f96)) (q (w 0xf1c20481c503ce 0x36743fd85bd0b76 0x65c01981951752 0x16840b585f10bba) (w 0x1d1c56f87a086ff 0x1b4c0e581ed0552 0x1db442486b1114e 0x1f0450788b90f52)))) (q (q (q (w 0x8ec063808f1152 0xaa43a3447d88e6 0x229c36981cb03da 0x283c45c88490d62) (w 0xe8c06484b30f82 0x1e1638887130dd2 0x229c0e582a91759 0x283c45c88490d62)) (q (w 0x72c3a347898f82 0xc8441088330d62 0x1e7a405c2750552 0x9341fa80ad01de) (w 0x1b5c42188490f52 0xe741d087a51016 0x1bdc37d8789095e 0x3be3c280c90de2))) (q (q (w 0x72c15483210a7d 0x22e442486b1114e 0x3bc45487c1141e 0xddc1ba847308fa) (w 0x1e9441040ef86e2 0x31c13a86fb08fb 0x12c445383a30742 0x9d645888d3095e)) (q (w 0x1ecc35a80ef0921 0xdd41bb82751066 0x72c52240ef88e6 0xe741d082a90642) (w 0x229c36986b10d6a 0x22c4469883b095e 0x3bc24787b312ce 0x52c12b40ef88e6)))))) (q (q (q (q (q (w 0x1e164fb848e84eb 0x12443c4c95904b5 0x1b0c36284f1058a 0x1b9c09781048f3f) (w 0x20be3138c569017 0x27de34e851f1299 0x2ae25a8c3dd0c79 0x34a42de47b58f6a)) (q (w 0x25c43cc87f71753 0x11cc51c87b30f72 0x10543654bad8b42 0xa6614c893e97a7) (w 0x24fe45b88b11a3d 0x171468fc4131b11 0x181c46d85c31b3f 0x368e69e8bb69b43))) (q (q (w 0x16f26d2ca390926 0x2b1a6d3c2571962 0x193432986b51476 0xaa4155827a958f) (w 0x294652885da9b53 0x16846d5c3a10bb1 0x183c18086ca9b5b 0x36be29383fc8603)) (q (w 0x15463a487d70aa1 0x9fa3ebc3a10965 0x131a6d8cab9178a 0x123a6d9c677090a) (w 0x1bec3c183f509f2 0x31c11d827e9b6b 0x142c523848e9b6f 0x2e4a6dcc8b9120e)))) (q (q (q (w 0x124424786b5002e 0x2b25c9c8b9120e 0x352a6ddc6e90e22 0x186c1004dbd818a) (w 0x8cc16a85768403 0x35ee6bd85968aef 0x36fe06380c91b75 0x370623185290b31)) (q (w 0x3326e1c2d90d69 0x371613e827b006a 0xeaa1c5c38b07c9 0x153c38d43e58f22) (w 0x19942534dc78a9a 0x160c20185809b93 0x373622186469b97 0x21726e7c4450e35))) (q (q (w 0x1ccc0ba4dd18996 0x1bc440c4dd38dee 0x27d421583a30c42 0x31d442a4819913e) (w 0x37566e8885a98eb 0x1c226ebc6370c81 0x1bdc3964dd98dd2 0x19b44e94ddb829a)) (q (w 0x31ce2d08c729bbb 0x377e336866f1139 0x3786306845f0c79 0xdc3d4824d1b75) (w 0x5c07885af011a 0x1ad435884af1152 0x22e44e48491091e 0x35944218845120e))))) (q (q (q (q (w 0x1524239868f1a76 0xdc21189da8b5f 0x15f400b837b011a 0x124424784af1152) (w 0x212448389c9121a 0x15242398843108a 0xd5c18a8b948847 0xe741e64de386a6)) (q (w 0x2f8a6f3c4451bcb 0x90c0054be38246 0x251257dc26915f6 0x247e1a38851123e) (w 0x2a0c271843d07f9 0x248c4768419173e 0x19b45c48be705ee 0xc846af89fe91db))) (q (q (w 0x2f4a4a2c16f0c3e 0x1a7429b4b9f8826 0x95a5e9c6c50d96 0x21541198be7828a) (w 0x357e42b829b122e 0x4126bccd791505 0x376a6f4c1dd03b6 0x376e1298255002a)) (q (w 0x24b26f5c2510b7d 0x6ec183492d8dda 0x150c3d141bb836e 0xb4c64f43078a8e) (w 0x37b61b889da993f 0xefa6f7c1630bcd 0x15240774df1807e 0x5ac4ff4df38d1e)))) (q (q (q (w 0x333423f8d0a9beb 0x72c0f34d0b8ce2 0x8cc6fa8253063e 0x1cdc4b888b712aa) (w 0x51439c88af0b76 0xa420f3c5f10b42 0x16ea632c28f18ca 0x23f444f4a25944a)) (q (w 0x37e60f381949bef 0x8cc0cd875504a5 0x19d43704755828a 0xf9637d83e49bf7) (w 0x2a0614b839b1501 0x170a6fec0290729 0x1ea26ffc5c51a66 0x31c2584e0188f6))) (q (q (w 0x381602281849c07 0x36fa703c46d0c79 0xd12704c48f002e 0x12d2023c0470086) (w 0x1e8a705c549191a 0x1bc46dd84fb0a1a 0x133c26c83be9c1b 0x71c0e585ba9c1f)) (q (w 0xb1c168874c9c23 0x234c199889e9c27 0x385e3bb8e159162 0x34aa489c91306a1) (w 0x27ec0b8861d1a7a 0x1b5449382550d66 0x234c4aa88b913fe 0xd443bb8779116e))))))) (q (q (q (q (q (q (w 0xb54347831b0466 0x5ac0a28df89a57 0x8dc0b34df98be2 0x19cc3414e19846a) (w 0x387637d87909c37 0x24ca70fc3751405 0xe8457049338dda 0x37666ec805695c3)) (q (w 0x207e1d480c9103d 0x25c45aacb5504f5 0x148c6234e218e82 0x389632e82689c47) (w 0x130a713c0a31259 0x25c457044c38092 0x134c4954ae19162 0x38ae02483c09c53))) (q (q (w 0x2eb2716c25106ad 0x25c42f64e2f8be6 0x38ce27a8ade9c63 0x38d644f864f1b55) (w 0x359442289c91002 0x15242be4e378a92 0x38ee239848e9c73 0x29962dc8a650799)) (q (w 0x1fb25edcbdb06ad 0x28e23f6c8c91196 0x232e35888c99476 0x300271ec14504a5) (w 0x10c1e04c018636 0x38fe1ba84928087 0x9ea720c23504a5 0x18743694e438472)))) (q (q (q (w 0x13e45cd4e458a96 0x12ba724c3751c8f 0x392e1d084790a9a 0x66a726c1670bb9) (w 0x114a727c1410412 0xdf42de47ad8f5a 0x5a43784e51828e 0x11ec3784e538e8e)) (q (w 0x1a4c16786b29cab 0x39661b983cc9caf 0x1d2a72dc4ff0b09 0x36e272ec31d062e) (w 0x180438d4e5f88e6 0x398e2958ca49cc3 0x2d2a550c0b91541 0x19242ed4b319662))) (q (q (w 0x399602983d29697 0x1bc2733c16b15c1 0x6344ff4e698192 0x5c440f418d86a2) (w 0x7a40f685da903f 0x3714001871883d3 0x176e01083948007 0x1c6637888110c09)) (q (w 0x293c24683cb0af9 0x16846ce81969cd7 0xdd44814d9d828a 0x3302736ca391207) (w 0x2ac3784cc1824a 0x39c60a0874a9cdf 0x123a739c0c90df5 0x303a5b5c37b16d6))))) (q (q (q (q (w 0x39d62a784af0856 0x1d463a887d30a25 0x22421d80790785 0xfcc2894e7787ce) (w 0x39ee6a484ae9cf3 0x1b4a73ec6010d65 0x78c0bb4e7f91a6 0xff2740c1970336)) (q (w 0x3a1628c8e838a52 0x1aca743c039032d 0xc6c36a4e898d26 0x3a3628583f49d17) (w 0xf1e00983c70f05 0x3a3e0a282d304b5 0x6d617281b50ee1 0x8f23b8c5d70db1))) (q (q (w 0xbe4591423d8dee 0x397c1fa4b8f971e 0x3a462a6854f0d1e 0x3a4e168814904b5) (w 0x39f274ac6071cc5 0xd0c5414e7d85b2 0x3a2274bc6750c66 0x279c3c14e898596)) (q (w 0xf1e1e383a102d6 0x279e1bb839d13b5 0x219a74cc2af1041 0x23b6429886511da) (w 0x17aa74dc6fb176d 0x17f45c141838306 0x276a5c1c6cb16ce 0x143605384fb0a1a)))) (q (q (q (w 0x66a5bfc00f16fd 0x3a0274ec00f002a 0x81c3a34e818e5e 0x4fc168825a840f) (w 0x389e0558e269d3f 0x10ac750c69507e9 0x66a751c6d90dae 0x4fc4614ea5838a)) (q (w 0x1b5a753c1450466 0x652754c6970552 0xc6c13c82e50386 0x18942d28d249d57) (w 0x1e1c1ce83809d5b 0x144c3e887d30e8a 0x13e43d14787880e 0x82c10347d38a16))) (q (q (w 0x2254295886e840f 0x78c6ec81968417 0x22563788747040e 0x39e2720c2cf1c81) (w 0x22540ca4e7987de 0x234496416782ce 0x3ac625780371d5f 0x1a663a386991041)) (q (w 0xe841fa873502ed 0x101c3c14177873a 0x225239ac4910926 0x20820e1c1c31b52) (w 0x1ca158c27b0562 0x35242be4073800a 0x22562218e648f07 0x279e1b883a313cd)))))) (q (q (q (q (q (w 0x65a6d4c0331d0d 0x36a42598035005e 0x34660118d189b53 0x399609f82dd04b5) (w 0x177a743c0c70965 0x3ace0b58df50da2 0x9f40b586cf08f9 0x70c509447d84fe)) (q (w 0x102430141c3828a 0x169431285e68d9f 0x1341e84eb58cea 0x5ac2ef4eb78746) (w 0x3ae632f85c28bbf 0x274a286c0a10a19 0x2caa75dc6750c66 0x8e44104b2b818e))) (q (q (w 0x6445a782069d7b 0xac20c8c6f11bb2 0x8e474c42078472 0x2d3e3498ebc8563) (w 0x1d2a6ecc13510bd 0x1c341714e998632 0x8743148af685c7 0x1bdc7384ebd8302)) (q (w 0x3b061cd84b29d7f 0x109621484250799 0x376a761c8e70fad 0x5446884ec59a8e) (w 0x3b1e01783d29a23 0x3242764cc19164d 0x3b2e4ef8c918686 0x6f2766c5a10b75)))) (q (q (q (w 0x2d740b94ecf8686 0x3b4616a86b882e7 0x1ad2769c64d04a5 0x3b56432885305aa) (w 0x94c6ed81c106a1 0xc642ea81749daf 0x1756256827d04fe 0x3b6616382d10e95)) (q (w 0x3502769ced30d69 0x231c31986311b5e 0x36be34d867513a6 0x16f276dc3a30965) (w 0xd0c0ff4edd8b42 0x2ab62218aac83ff 0x3b7e42780a910a5 0x3b6a770c61b0dc9))) (q (q (w 0x3b2c4714edb8192 0x3b8e06289049d97 0x238a772c12f1dbd 0x8840de4ee79402) (w 0x38c0de4ee9842e 0x2804082810100de 0x3bb6394814c9dd7 0xcde19e83370379)) (q (w 0x277a476c8ed10ad 0x3784362864703e6 0x28026f0c60d08be 0x1c40458105042a) (w 0xe6473b421588c2 0x2dc00544619686 0x1db2777c84f0162 0x1741f3476d8d22))))) (q (q (q (q (w 0x3bce50784ae9de3 0x94a765c5631d95 0x114a77ac2d10292 0x88431f44538806) (w 0xb144f24ef78c4a 0x24d40d749e58b8a 0x247214fc155053e 0x3be617d82eb126a)) (q (w 0x37b277dc1eb02e9 0x2c1c4f24ded86ee 0x7b431049e584e2 0x3bfe3d28d7c9dfb) (w 0x22bc48385a116d5 0x3c0e0e482529e03 0x6f2782c4590b31 0xd42783c3371486))) (q (q (w 0x8a451b4b499692 0x3c2e097886c9e13 0x28c05586f10fa5 0x3ae2786c493091e) (w 0x2184787cc470c0e 0x1cc43d14f1190ca 0x3c4e22b86368e63 0x3bee4ff8efb0db1)) (q (w 0xdd46f686fb1dfd 0x155c1fe4eff86ee 0x3c5e2d08d7c9e2b 0x2ba278ccbe506d1) (w 0x2ba658e850f05c2 0x3c6e3eb88fd1571 0x2a78ec8fd0fad 0x72c1714f1f819e)))) (q (q (q (w 0x1ad435882a903da 0x1a3c28088a7181e 0x1d42818c028553 0x1ed456d42e388e6) (w 0x8e46e34c0390fa 0x330c07882a89e43 0x283c45c88490d6a 0x2b4445488ef0f82)) (q (w 0x1a3c23985490a02 0x3c8e31485e68553 0x35a2760c8b11d81 0x5ec0d64d69824a) (w 0xdec3a841ad842e 0x3c162b08f049e4b 0x3a8a793c62f0c85 0x1bec48388af16d6))) (q (q (w 0x1b5c05387dd0c92 0x2acc2a484231446 0x11cc18d82e300ea 0x22a25b5c1230a06) (w 0x28e2794c549191a 0x302761c4731d86 0x2c0c13485c90486 0x1ad42fe82c504e2)) (q (w 0x6f2060c48b14aa 0x29bc0de42698c2a 0x7bc4ef8d211606 0x1ad20d5c1ab035e) (w 0x14046f948c99192 0x9b432e868494df 0x37ce3148c569a43 0x1bea795cddf0d09)))))))) (q (q (q (q (q (q (q (w 0x3cb645083f5103e 0x3482797c0151b7d 0x3c7064f3182aa 0x270c1e88a39084a) (w 0x1fe4458879b12ce 0x16f406380c90fe2 0x16841d08c730f7e 0x16f2639c37508e6)) (q (w 0x186c2f34c2b9856 0x242451c4e0d8daa 0x6ae0aa81aa9e67 0x36b279ac7ab1071) (w 0x186c51f4f3791fa 0x28fe1d08dad079a 0x19bc52b85fd10c6 0x20ec4328375058a))) (q (q (w 0x259c4b887990fee 0xdd424987b30f72 0x274712885908e6 0x2184342865d04da) (w 0x3ce663988629c4b 0x9f279dc03907c9 0x3ce442a4f3d8ec2 0x35bc42c866f027a)) (q (w 0x389643086851c4a 0x218a79cc4db0d15 0x2746904f3f94e6 0x4420287189a43) (w 0x1f5c1e883cd018e 0x72445887991db6 0x124c63e87b30f72 0x11cc639813d1a42)))) (q (q (q (w 0xe842d083750d52 0x38946b788551e7e 0x358238cc86110b2 0xa62e385c50052) (w 0x3cc401486590d09 0x35862458d2182aa 0x196432e802904d9 0x1c666b087189c4b)) (q (w 0x35861d481710505 0x2e4a7a0cae50e31 0x330c42188b916b6 0xf8410f4b938d1e) (w 0x8a447d8a410c8a 0x3cfc30f8b9310ae 0x16bc06380c90c36 0x1c6423982a90a92))) (q (q (w 0x14044308d6f10aa 0x87e7a0885f10ca 0x87c154c93710cd 0x2dac06488ee843f) (w 0x11cc28180a10246 0x24c43424b938a92 0x2745c9884f0606 0xec422b8ef09e87)) (q (w 0x24c41cc83fd1dde 0x22943428bdd13ee 0xb8c452c84f0606 0x21842458f431de3) (w 0xc4c08e8b349e8b 0x27448f893909e2 0x2fb432b89310d8e 0x15247a2885705ee))))) (q (q (q (q (w 0x19b44b5491f8316 0x247c49cc8671263 0x35bc42a885f043e 0x2a7210fcf410e32) (w 0x2744f2491f874e 0x210c48388b90922 0xc6c3478549114e 0x217c154850108e6)) (q (w 0x2b940aa885510ca 0x20ec05880c092d7 0x219c4b3800b0d1e 0x364c248805d00c6) (w 0x217c42b8501053e 0x274572815510ca 0x35bc239896b1e62 0x1f8a060c21f0e32))) (q (q (w 0x47c42f85490a06 0xbdc77788570636 0x2bec42687ef058a 0x55442a88670016) (w 0x18c0328ae5023f 0x3040d5893100ba 0x3066b78719043e 0x4d448e81d306d9)) (q (w 0xa7e4b0848e843f 0x365a060c0c110a5 0x2dcc2474719866a 0x28e44738eda8fdf) (w 0x2d7c14f48e788e6 0x20ec35849618ec2 0x123c14f89670c92 0x124a4b5c5ff06f6)))) (q (q (q (w 0xa8c06049e58026 0x3b6c1d18ae68183 0x2bee09c8c9895cf 0x31c44e981fd1a81) (w 0x2d7e3368b358d36 0x171420681570729 0x55e361865f0b86 0x2c9a5b9c52b19a1)) (q (w 0x32bc5004bc99792 0x306060885299a3 0x283c40188491579 0x153c30e84af0f8a) (w 0x17f414f4d97874e 0x25c41ba85a1147e 0x28e43dc87990f66 0xe142e54f3188e6))) (q (q (w 0xa8c6904f418c12 0x3d161ba829e9a43 0xd94362860f064d 0x8a432b82f71e8f) (w 0x3d26151868510ae 0xe6c221859f14c9 0x18a45de86451e46 0xbc45008ee9149a)) (q (w 0x15047644f4b8cde 0x191c1ee85c29e9b 0xd9c30a83269e9f 0x3be609a8ef90d8a) (w 0x1efc3e089071b35 0x16841ba84730fae 0x124c12785bc8f7f 0x93e48388af0f52)))))) (q (q (q (q (q (w 0x241c5078edb1e19 0x20a43b087670a9e 0x366e119831b04fa 0x34f47a8c14b12bd) (w 0x142c3e983f50de2 0x272c4e14f5389f2 0x153c1ce8cc31eab 0x31c0648f531eaf)) (q (w 0x366e2398d9a9ea7 0x3d4e1ba84731ea5 0x3b425a4c31d1691 0xf0a7acc9671076) (w 0x3d6e1f483ed0862 0x1e827aec61b0bd1 0x1ea450787a30fae 0x1d9c1b8854f0a9a))) (q (q (w 0x9f46cd88290ec2 0xc6c347823308e6 0x3d7e4aa8ec49b37 0x12cc454839d0aa1) (w 0xc64395455188e6 0x351c13e825316b6 0x1f043a087051172 0x3d8611982d50f92)) (q (w 0x3b5e3bf87051dad 0x3c344fd84f91bd9 0x3d5c76b87bd107a 0xc6c6cd80c9018e) (w 0x366e11982d508e6 0x1f243e087051d89 0x168c40f8d3c9d8b 0x200c507876b04aa)))) (q (q (q (w 0x255474887a91cbe 0x1d943b3854f0a9a 0xc6c13e88290ec2 0x8cc16a84730d1e) (w 0x3a4632c85c68b47 0x34f43ca8de707e9 0x23244738d3f0d22 0x11cc280896b06ea)) (q (w 0x94c2db8ed09e1b 0xb544aa88b91a7e 0x11427b1c2330a02 0x15f43d88451824a) (w 0x22842a18d3d0b02 0x28c2398f2d103e 0x10a479d4f2d8156 0x11cc25988a904fe))) (q (q (w 0xc1c3c189c29e77 0x10147ac848e8f07 0x8cc79d4f598802 0x94c2d886b29e77) (w 0x3d964aa88b90f52 0xd5a7a9cf531191 0x228a487c585121e 0x3cdc44f4f679592)) (q (w 0x2b7656e800a9e6f 0x31627b4c0a905c5 0xc453f4c5988e6 0x327a018c3a315ce) (w 0x8cc50c8f6b92b2 0x3dbe76b884a9edb 0x3ca418d8cdd006a 0x1c0405182330aee))))) (q (q (q (q (w 0x123a7b8c50105aa 0x88c3a68ded176e 0x212416882c7185e 0x283c76b8741120e) (w 0x31c06487c90f82 0xc6c7058a851b2e 0x304119818b08e6 0xdbc62f4e0b8742)) (q (w 0x9f47b2876098bf 0x1a3c16a84730b46 0x366a2d1c31b0466 0x1a3c16a84731ea6) (w 0x3b0c35585b89b37 0x22bc2d083750f7e 0x1efe23987d70f82 0x2c7276bc4630729))) (q (q (w 0x290a7a9c2331ed6 0xe6c7564a438676 0x27ec46a8cdc9ecb 0x1bc43c6878291ab) (w 0x3cb479d80c90dda 0x1d843e087dd0ffe 0x28c2398f6312d6 0xb5428087010156)) (q (w 0x25ae73d857c8f07 0x242624889090af9 0x1ac42be861b1491 0x292634785491aca) (w 0x215442b8d9b0b45 0x3a0a2d1c0c10316 0x366e2cd859d0aae 0x2384427846914fa)))) (q (q (q (w 0x215c2d18f5310b2 0x15d4060847310aa 0x24f626c893c8b47 0x168e4338d6f0b45) (w 0x27408081d901fd 0x1a840728ceb1d92 0x21841fe83750a32 0x7662b18dc11826)) (q (w 0x34f43cc8de507e9 0x154401884430f8a 0x142c27c848d0b32 0x8cc2ba847309e2) (w 0x12cc7b288628063 0x72439545518fae 0x94c35b83150632 0x1c1445c827d164a))) (q (q (w 0x15443e487c10e82 0x8cc36684730062 0x2ac05185a905aa 0x140108c2c8063) (w 0x54430583951dee 0x290c5938ee91a22 0xc46764c2d83fe 0x76461680c50aa2)) (q (w 0x8cc336848b078a 0x3d4c4278dc105aa 0x11cc0608d6f10aa 0x238464140318ac6) (w 0x15d442b803110b2 0x320a018c5a30ac6 0x167c66941d989b2 0x3d4c097884e8aa3))))))) (q (q (q (q (q (q (w 0x11cc42b8d6f10aa 0x3082018c0310182 0xc443245a389b2 0x30b607280fe8063) (w 0x150c0b98c230e61 0x3c3438041738a8e 0x220a398c50105aa 0x1e0c42a4c838f06)) (q (w 0x21523c1c3c510be 0x217c64180c10e62 0x1cc606087830182 0x136c3c1cc2110cd) (w 0x12ac676c48b1907 0x1cc442f88551ee2 0x3b52688c18b0182 0x1d842ea8b251e6a))) (q (q (w 0x15043768f5f0e5e 0x3d8425988a90752 0x28c119824b08e6 0x175616a87010156) (w 0x11ac115860b0c8d 0x15040ff884d164e 0x16142be811d024a 0x1f743ff8f2d1eb2)) (q (w 0x3140648ec51ebe 0x218c433866d0baa 0x28c68883c510c2 0x21541198f710e02) (w 0x62c239885f0a02 0x7fe39880c105aa 0x17564308d6d10cd 0x7fc42f88551ee2)))) (q (q (q (w 0xc4060818b0e62 0x52c37840319ade 0x308c61580c7060e 0xdd42d087bf18b2) (w 0x28e43dc87f711ce 0x215a0ffc4730a02 0x1a2a018c8650062 0xa94539473191c2)) (q (w 0x213a688c863164b 0x3cc47848de58a1e 0xc2688cd11054a 0xc468888e118a2) (w 0x34462fe8dcc98a3 0xa941148a491e55 0x241c3ee89671076 0x140451c87b311a6))) (q (q (w 0x2926628803108e6 0xe843df817318b1 0x3040c585a103fe 0x1ee43fb87b312e2) (w 0x292428084731472 0x14042d7417398a2 0x29041f0899283ff 0x7fc15445af8c8a)) (q (w 0x16a411485af0c36 0x5cc62888590d16 0x9620b9c031054a 0x17f438285c5027a) (w 0x2c741708ae90f7a 0x8cc7848edf109e 0x35bc125847310aa 0x7fe15286850cb2))))) (q (q (q (q (w 0x24dc0ff868f10cd 0xc406082a510c2 0x3ce2018c86502e6 0xa9449b4173878a) (w 0xea41d389da83ff 0x4bc2b181d88b5f 0x264e1cd8f5c8f7f 0x230c008c01107a1)) (q (w 0xb4416387410f32 0x124c67587bd0f72 0x124a461c23312be 0x241c12b87350032) (w 0x1c7c3944a4992aa 0xb1c0a684f301be 0x406386f505a2 0x292412a82570922))) (q (q (w 0x3db41198955120e 0x13cc4f3400188e6 0x124c792849081bf 0x1bd64aa8907193e) (w 0x124425980190f0d 0x283c64f82570926 0x1d843b38955120e 0x1c7e119847304fa)) (q (w 0x324a394c37d1ea1 0x1b6477d87b30bae 0x1e1e2398423091e 0x22bc3028deb06a1) (w 0x210c0d881e30efe 0x365c77d8dd31096 0x28543c384ff176e 0xc4354818b08e6)))) (q (q (q (w 0x1cbc69e88150636 0x2ac79480c90dda 0x3a8a0f1c0c10146 0x212c2478a8509fe) (w 0x1d9c3a08907141e 0x2cb2302c4730ec2 0x18140f18223107e 0x3ca40648d3d0636)) (q (w 0x28444fa41e38182 0x108c6cb8ea31df6 0x3040c5847307ea 0x1e1e3f588a88c0b) (w 0x25ac2d0816f0d31 0x22c43ee827b1dea 0x1ecc48387410e0a 0x3bea34cc2330f7a))) (q (q (w 0x234c54286d90bae 0x1bb450a872f1162 0x1ef43d9814b0e82 0xc6c239849312be) (w 0x1fae79480c70192 0x1d7234cc6990921 0x4941ab483f8296 0xc6c37a8f3c92bf)) (q (w 0x8cc239854f0a9a 0x2846625849092d7 0x312e0b883a914fd 0x6f2628c23319e1) (w 0x33c63658c938c1e 0x49442483f11419 0x12343028ab30446 0xc6c0f1837506f6)))))) (q (q (q (q (q (w 0x1bdc3998d3d0f62 0x78e06080a30156 0x3a6210ac5330429 0xc6c38f43f1862a) (w 0x14ac77346058a9a 0x28361b78cea8e3f 0x248a6e6cd85193d 0x3dbc4934deb8c2a)) (q (w 0x311c4a0868d058a 0x341a73dc31b0466 0xbc61788a011dd2 0xbc45dd8ee91a01) (w 0x3c8c0de42f18c0e 0xcdc14b8667048a 0x3ae43614d018cfa 0x6d2683c613070a))) (q (q (w 0x25ac30241b5838e 0x319c4218bd88c0b 0x2ec24b5c8611492 0x19bc5decbbd1402) (w 0x13c41cd884f10c6 0x283c24784b30fae 0x31443b08767120e 0x35bc42a80a908e6)) (q (w 0x3fc182807297b3 0x1a7407286c700fe 0x4bc7828c9907fa 0xffc42f884f0a56) (w 0x3140648d3d07ea 0x1504054809d17b2 0x35bc42a854d0a9e 0x1ce06085490062)))) (q (q (q (w 0x3243e4874118a1 0x11cc0398ded1db6 0x21542a6854f0146 0x213a039c0c11ade) (w 0x1cc470885f16e6 0x150406080a90062 0x1a746b840738a92 0x183443083fd1e96)) (q (w 0x348c2fe8de90c0e 0x35f43a84bd98a56 0xf3455e84030ba6 0x200c4248a15091e) (w 0x283c3a089070f32 0x270c3e487c10f8a 0x2f6443183a11b2e 0x3c1404e86a908e6))) (q (q (w 0x213c42f812f0a56 0x215411980730636 0x30405480311ade 0xdbc1ba8f108807) (w 0x213c29586a90806 0x304018885f0152 0x100c49e88588807 0x217c427852b025e)) (q (w 0x100e06080a90062 0xbc6178897d1cf5 0x3ca406481e310c2 0x62c4278d6f10aa) (w 0x30405480a30062 0x152039c40300e6 0xfd41e883cd0896 0x1ba437d87950e12))))) (q (q (q (q (w 0x37b446187290dea 0x31c25681e38466 0x153c2a686050192 0x1aa4060818b08e6) (w 0x2852201c0730062 0x21243d486db0ba6 0x1f0450786950e82 0x365c4e181e30f92)) (q (w 0x100c42a45d38742 0x26245d844039ade 0xe6c67582c505a6 0x217c35481e31bda) (w 0x1bec3d241e38466 0x32dc1bb83750c0b 0x3c141fe470999d6 0x213c295812f12ae))) (q (q (w 0x1a5438482c505a6 0x1ba43e8475189ba 0x124c24885130032 0x1c144838c9f04ae) (w 0xe744e187c90f82 0x19bc3a881e307de 0x1aa40c5847310c6 0x32442f80730062)) (q (w 0xc6c1198787018e 0x32406385d30182 0x2154119831b0f0e 0x3040c584731ade) (w 0x100c01880730d52 0x13c46e6884e83c7 0x15040ec8595025e 0xe62201c46908e6)))) (q (q (q (w 0x68c0d28a631b16 0x11a44958bfb07c6 0x292478b86f48a27 0x144c1cd89c30f82) (w 0x100c3c380c9018e 0x196433788631b2e 0x1a2c34182330636 0x217c470885910aa)) (q (w 0x304239848b1ade 0x78c01880730d52 0x174e6b7885483c7 0x1bd62a483750fd5) (w 0x19bc3a8c4db0d05 0x174c37a8e0b10c6 0x62c255848b078a 0x78c2ba80730182))) (q (q (w 0xfcc27884228fa3 0xe6c1f28ea3177a 0x3bea461c6fb0a92 0x1f2450787411092) (w 0xdec39988c313ea 0x25ac39487eb0dee 0x11cc431866f109e 0x15241198f690316)) (q (w 0x3ca406380c90636 0x2edc34c83f48e67 0x1bec378837b0f1a 0x11cc39487eb0dda) (w 0x31c064831b0a92 0x1dc44e146999e52 0x1d843e08843142a 0x11cc6cb86990002)))))))))) (q (q (q (q (q (w 0x1f442a480730316 0x78c79480c90636 0x174c39985d30182 0xc406081e30fa2) (w 0x108c75141e380e6 0x241c45787ee8e67 0x93c34687ee8ee3 0xff2127c907115e)) (q (w 0x1b1a3c6c5690ae2 0x1c7c76f47d19402 0x230e42f8ad310be 0x36bc75d85171a81) (w 0x217c2b1869b118e 0x24f66ef886710c6 0x36b42a0861b13a5 0x93c3e087ff1386))) (q (q (w 0x19b423985a106ea 0x92c46149898742 0x2af647086829187 0x213c2e582d31419) (w 0x2c9c38f861502a2 0x217c4308ad30ac6 0x19b455e89891186 0x8cc239893d10ce)) (q (w 0x230e1e287508e3f 0x1e543ff85fd147d 0x16841ba824f18fa 0x78c433498988e6) (w 0x28fe2b88b26941b 0x1b1c362897d0c1e 0x2b4e34d8c191402 0x3846224bd98cda)))) (q (q (q (w 0x185451f4097812e 0x280436386c512fa 0x25f46834a3f8d36 0x31c42b4857107fa) (w 0x28fe3368a3f0686 0x28345eccbd9109d 0xc4239871f1eda 0xc606085d303c6)) (q (w 0x78e2d08375049d 0xdac32281fd1635 0x15f408e844306da 0x241c3ee8229180a) (w 0x213c76f85031432 0x1524060824b08e6 0x215c49b88671e12 0x1cc2127c18b122e))) (q (q (w 0x28360c5871f922e 0x218434286571df1 0x3041258edf1312 0x24d24c4ca7310c6) (w 0x4ec6b8836d0d3e 0x215c42f898905fa 0x93c506818b122e 0x24d65d78c56849f)) (q (w 0xdfa4c4c0050729 0x1d4c1be8a0d92e2 0x16840f382571b4e 0x12425d7c233028a) (w 0x1d6c1e3896709fe 0x8cc239825519d6 0x32660a18ea6878f 0xb141b28203032a))))) (q (q (q (q (w 0x27d4189831f078e 0x1d8439c87c11bea 0x11cc06380c91492 0xf1e5d7816b0466) (w 0x65c1bf8bc50321 0x8cc0a28df903ce 0x195c6c64d0782d6 0x3b7c4308d7d8d0a)) (q (w 0x3241e380ab1a0e 0x21440b58a33018e 0x8cc12584730a92 0x312e0648c4a878f) (w 0xf1e12783c70e61 0x21a64348d7d10e9 0x326412b8e6b032d 0x37d46db8c4b063e))) (q (q (w 0x1e643ed886902d6 0x1cec382890703c6 0x1f043e288b10e82 0x15243ab89f50f92) (w 0x1d5e1d0823308e6 0x22c44b88eb3095d 0x7c40e84869916e 0x13c41b6887586ce)) (q (w 0x35f612a8491058a 0xbf42958875146d 0x35f4054885f109e 0x376443487530f66) (w 0xf1c1d0875710a2 0xf1e119824f08e6 0x1d5e0a2837512b9 0x1a5445889e713e9)))) (q (q (w 0x95467587090ea6 0x37c249470988e6 0x22c44b389f50922 0x37e23987530eb6) (w 0x1ecc3a082b11931 0x3bcc32a42b18f7a 0xb94279869713ce 0xac450c84910926)) (w 0x1bec37487a50ede 0x37c12b81c70286 0x152406380c90e12 0x37e23982330eae)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,4649841502959057529394775005567866857528131590),(1,767548818549701475573201682436),(8,99135754459968184181366789),(13,515044718053547161499015979150),(20,8449626715836416032917),(24,761165517469425729),(33,1035941177416278159),(35,628940642682630724100044357767),(52,900812295524917382),(57,51081801820135000564572181),(58,106390158035979087915786269),(63,68010157747887788702957702),(67,8302034751047723458720),(73,130869245464505973024653331),(75,41543364900655911449490469938332410011),(77,118209647976595),(96,761165517469425716),(108,7969961830873688367239),(111,11602052031367675169848416161865679625379953958932),(119,2576175541549289389421073097367607),(122,12986944728736519659541),(143,190088477479989806417400161246913757502417717269553237),(171,626468994951359376459520606377),(179,402911604487602814719810315675136176472068),(185,1008923978503749705),(187,1825632288867770111421064421892102),(193,9076838540037124972679),(198,6491138615640223706682639711019045),(200,51510160880965144032246402327869702148),(206,127006949040225),(213,9335083926778918805640),(214,828758550046113927),(218,37479061866046405432614940),(220,8412562077158187901096),(221,864795044384989340),(225,28319894875149874175463063056240228878268994994180),(232,1139531664621707438),(236,123709957939360),(241,8458391233818496763374942565244981),(243,89767428043307229095829545),(244,13208337187768711503919),(251,113260906021007),(253,1035950524204638342),(255,17114341545),(256,7010555477762455486575),(259,124833028297934009629335590),(261,9335079443514820132892),(264,2361444477154332344336),(266,5131957245894737778965655049085064),(268,106115355779217),(271,1013416031379914917),(273,1720444883154198590),(286,17531416866987303042596868),(292,71333560125763489279221905),(295,9334813666814502543424),(302,29319919527919614859722784),(303,139104127500494),(308,1139541013222080686),(314,11363649242107861958661),(321,2109625640725028670359478737354774),(323,107598124629397786098835497),(326,855785096552431766),(329,9076626847213997645974),(330,13023869716791220813832),(332,14497013941),(335,267426484283635825972804730948),(340,1507454),(344,464166251962472331465979946070453560426502),(345,128150638163960843855085594),(347,9298023808193998979227),(351,1499317),(352,1108009767241474203),(369,38386973832974677137661972),(372,106115557081245),(374,103915996954781),(376,23112548305677102864530788616089720619903014289414),(377,106115221594257),(384,139102986346669),(387,1783478785128718412),(388,11806208974137992675345),(389,1135012671898681500),(390,9298023808193663434908),(391,1135011022027219100),(392,140203706343650),(401,4648867771589669011500),(402,869298094525046944),(403,12953575596),(404,140200686117036),(405,1108012517093335079),(409,1720444882952806462),(411,12819292332),(412,140200551833772),(415,8449437547608159715461),(418,628940642424331266672850813070),(421,38388006895679902000398401),(447,59488956659663841706005026728650768388),(449,7969952819276588228756),(453,65289853509024612403519621),(474,9076770979996205916295),(483,344397826681665871398126482781841138311221),(498,30830486416546749686530052),(501,8523413693780588937384),(504,1819489987813892140),(506,224306412503116),(513,37388918879605758677286174660483235860),(529,948300457214053257685785829461),(530,12101532538946816909380),(535,126941269766614630185615374),(552,831925025839625061987854589985),(553,12396644414229773402128),(558,9335065929974206242976),(560,2564896070910802830282478929205634608638599304),(574,562214267069036816479660004715971211501590),(579,8523395679932774531204),(591,125359158239381),(603,869295895434494109),(605,12953329692),(607,51509674085803495879067913687473897476),(609,9076770979996205637767),(610,7969952822025367224453),(624,126941712488478997090025498),(646,3431477246561202905094),(649,5132009246631676910779277793239209),(668,1135030266232471708),(671,4021840609816753848364),(680,17114652771),(687,140202833731774),(699,38388006895667805359087654),(721,17114603721),(727,31133160660864922755940356),(729,7708157486397782161131526119137362),(745,1384502),(746,15503179876),(749,954875284611965065),(751,108202919607636518030991401),(752,1531274456545656883),(753,16510623945),(756,130857387475110),(758,13208364209366676987945),(770,3763586205426519162884),(779,139102046765213),(844,1416234810301584857627763356561160238587510804),(851,5152356035464600899818151333830811),(871,1639370194458026028),(882,140203706269886),(883,125355601207437),(884,213856219611140),(885,15503728823),(886,216055242866692),(887,15503990985),(888,218254266122244),(889,1860020734655873062),(890,172880225866892682815704582640037576114196),(891,222652312633348),(892,3318039),(893,224851335888900),(894,126034501659974905484714052),(895,1878051627853185044),(896,4612100396326377136148),(897,11400650838089163833364),(898,3547445),(899,14497095863),(902,213858904293420),(903,216057927548972),(905,3252501),(907,3252503),(908,140204511576257),(909,3320765255823988736044),(910,3350807),(911,52781390495784),(913,2629917),(915,3350817),(916,30528513261087326856183813),(917,421966752096624259329823143097241952206852),(920,12348817480),(921,4549524900726114030889379029670949426584674366),(922,6896266878942124277306173086023684),(925,3547433),(926,3481897),(927,257515709381291302889053274120),(928,3547447),(929,126035017979635242799349786),(930,213861052039244),(931,217707194990636),(932,216060075294796),(933,222105241501740),(934,224854020571180),(935,107598382910851807147368453),(936,1108008667998486728),(938,257522055762161382530610438152),(939,250089580634908446401164025876),(942,2140029502323630850052),(943,1589806406750928928),(945,1071976021816303792),(948,1950092727203282982),(949,222657145061452),(950,126035128804232467466305562),(952,8458391277944326072804201888104516),(953,4624934147632914851794182187778205),(954,1139531116745236680),(959,3547457),(960,216060880781411),(961,1769598),(962,257519336601526065335468851208),(963,28412966877252667945926678),(964,1535760461839237140),(966,17114587340),(967,3252551),(971,3449161),(972,3481929),(973,3514697),(975,626473226449374387265144651796),(976,218259904036963),(977,217709342736460),(978,224307217989731),(979,3252585),(980,1878068121400131634),(981,1896082519909613618),(982,3542180230654153293840),(986,12581143384562709635110),(987,869298093920936096),(989,267426484283608800526548410404),(991,140202833682589),(993,314474552673922235021151223861),(995,1544804499565822014),(997,1945622115810689074),(998,881506399244266231986032812052),(999,126034354072493372836585513),(1000,1139548159443583133),(1001,1783494178157273166),(1003,12618036865013211799574),(1004,762589200042650530362150666244),(1007,257520848090887012944982867976),(1009,29319919527907518889558048),(1010,1031448024021803144),(1012,15385071003414905503780),(1013,1416234810301726839448864548006021980322332692),(1014,115759333124481663594061846),(1015,59157542458167219491669574446014414916),(1017,103916332499109),(1018,3449189),(1019,3481957),(1022,2941225),(1024,3449191),(1025,3481959),(1029,564568668108900889777277214868),(1036,465527381693864558343302455483131960115204),(1037,119998505593084561550655492),(1039,108211478896886720403791879),(1040,1860053722890649650),(1041,9371972920119111884869),(1042,1013431976714764495),(1043,1148541614803321039),(1044,38386863152510234679238678),(1045,1139540462392541341),(1046,76473671809121789301661864),(1047,127008761307233),(1048,3136320334185749331972),(1050,15385147558010427047996),(1051,8458230325794783761826883509592132),(1055,250081419315593289240466833414),(1056,1108012517093875847),(1076,68623971405938606922119857149657391145),(1084,8412616116498780954676),(1098,99139628415836901037383697),(1103,12618036868861838114889),(1104,12618036870511105556559),(1105,13208364209916567396390),(1106,626466576472445264907084308508),(1107,1720444885033271358),(1108,1540282755446382614),(1109,6383316631413488566420),(1110,1878069770868924493),(1111,3416421),(1112,3383639),(1113,2810185),(1114,255044061059611549399232200712),(1115,3383607),(1116,3416445),(1117,37782916796576829731733536),(1118,37783433354953239219109968),(1119,38388006945224996063715360),(1120,37783433323428041827393568),(1121,1108008667998486601),(1122,130857387319462),(1123,1148557009710989502),(1124,309521885785499995704404811836),(1125,309521886043794948981476966473),(1126,9335115471769868869780),(1127,140204713017564),(1128,1531274456680013844),(1129,3383679),(1130,314474552489432276284576596023),(1131,6936791011218812985484),(1132,7969952822025367494789),(1133,139103590645944),(1134,13208364209916567396422),(1135,14563311688),(1136,14563409992),(1137,140204712886460),(1138,106115490054304),(1139,30528771538038850943639559),(1140,3121473),(1141,4095636601008770613294),(1142,69277554573364),(1143,29319919527919614859411478),(1144,3137889),(1145,38387453493361538668937248),(1146,1544781406935744532),(1147,1892568),(1148,3449141),(1149,14496997545),(1150,2941271),(1151,2548021),(1152,1148519072331514006),(1153,107598235323379625314820132),(1154,1148519072331612310),(1155,3416405),(1156,29319919527918515348176916),(1157,125909249663172),(1158,3514721),(1159,29319845686888028388589600),(1160,1445708813008764960),(1161,1391648023146627120),(1162,8523368657784919367830),(1163,12415664168),(1164,3449173),(1165,115465033918161135642271766),(1166,1013416031379914924),(1167,255044968012293734397450125334),(1168,8302007727800893153481),(1169,140204713017532),(1170,999917878962102407),(1171,14093884496543291547703),(1172,3137857),(1173,1013428676904665224),(1174,243207025469734916),(1175,2629943),(1176,17114243241),(1177,387322213545590788),(1178,115460939186842482959458398),(1179,2089144),(1180,12148088958),(1181,1581239),(1182,139096677466208),(1183,15237433991081509568534),(1184,139103590645948),(1185,15101255864),(1186,4686022490505305563183),(1187,139104999931965),(1188,314467903397401868480129982505),(1189,76472970796818191319736488),(1190,1139548159443640477),(1191,8412688192242479177875),(1192,9335025395928627650708),(1193,1843415),(1194,3416373),(1195,139101979771037),(1196,2793781),(1197,1535756613347213332),(1198,25692699239112873404039188),(1199,11806353092076122800145),(1200,566247805244005390043479086029378488295446),(1201,257522057164249056065618214932),(1202,29319845709414273399390228),(1203,3514709),(1204,138544975421525),(1205,172866323434816169088749093816990907573496866674982918),(1206,869295894495002760),(1207,139102985756733),(1208,3383655),(1209,2941285),(1210,1148517422460141725),(1211,139104194699472),(1212,13171443699621292458022),(1213,139104999669853),(1214,139103053660317),(1215,17114529976),(1216,1139548159779184797),(1217,1144045712428294318),(1218,130855844028613),(1219,8302007725051375820960),(1220,954875284611965063),(1221,129756332138665),(1222,1139534415279915165),(1223,115465033918152339079282710),(1224,7932928714643804045462),(1225,127004733988935),(1226,869295894495019144),(1227,19647332235249081842450464),(1228,3121461),(1229,3121509),(1230,37783433282875301464260644),(1231,14020097521897922011165),(1232,6490955448877272128760078288822332),(1233,38388007008281438160666684),(1234,314474552304843223513463930918),(1235,12415582260),(1236,11437553318590417354790),(1237,15200554001638814556189),(1238,38385793119740276106379296),(1239,38388006873149807692054560),(1240,257511175503540295367743766536),(1241,9371954918370892693659),(1242,1031448573777617060),(1243,9076816018191838306482),(1244,37783433305389451108974621),(1245,16510525641),(1246,1387154318989631508),(1247,15503892681),(1248,12416524340),(1249,1540282755446382662),(1250,314470321433522053673241813055),(1251,10921215642752396894246),(1252,3449175),(1253,3137879),(1254,1724930340168548422),(1255,257520848017045989606123896840),(1256,257520848090832965900962103304),(1257,1148557009711120606),(1258,3137847),(1259,38387896201690914952200230),(1260,109960826789897),(1261,3320765255821304053764),(1262,100617461989524),(1263,139100905971886),(1264,3449129),(1265,959382182504931349),(1266,12544168821172140580869),(1268,1724948484660625468),(1269,37783433305411993916112928),(1270,1387141674270367780),(1271,30226466255621554296102916),(1272,13134635782615975370788),(1273,562996686222671901),(1274,12618144956902162448454),(1275,139102919237789),(1276,139102919516317),(1277,1711437685778513980),(1278,1139536614974398628),(1279,1396149973036736550),(1280,139100905914525),(1281,107598235332395619655786537),(1282,38387896215219308503482400),(1283,2695479),(1284,9076626847213997441172),(1285,9224412492627606724791),(1286,68627399130685138332218700268078137348),(1287,3514711),(1288,841867236982739144035669786644),(1289,89464348029142593159110694),(1290,11437553318590417379366),(1291,4612235510912603635741),(1292,12544222866021097578525),(1293,19647332235247982129479712),(1294,19647332235247982129446932),(1295,1071976571437711533),(1296,15973613741),(1297,38386973855493775927328800),(1298,267426484283635801780595769380),(1299,1761493),(1300,1135037963283595468),(1301,972895731307806868),(1302,833265998501306502),(1303,1148517422661345425),(1304,37783433354935644885319712),(1305,28412966863738020437475350),(1306,1108005919353659542),(1307,106115221553309),(1308,12544240884268099321929),(1309,3121493),(1310,567044848352715553701045698645),(1311,1148557008569966749),(1312,1135037963283333292),(1313,9408839379524223475862),(1314,4095636594410358423596),(1315,14020088513049064480837),(1316,69288037731723697356539949256733245446),(1317,1531305793096949828),(1318,1040433780048076967),(1319,462838519469914276700740816795513250979861),(1320,886458763938104537795170590758),(1321,37783433282889047305846804),(1322,37783433354950489835978772),(1323,940942028867007175288410374204),(1324,1148524020201070752),(1325,1711436584052219964),(1326,257520848017045989606124191776),(1327,9224371956933029675165),(1328,1148538865957093533),(1329,139103590695076),(1330,267426484283635819374929559620),(1331,13171443665532405186568),(1332,828761849185280148),(1333,257517220870620737397615394824),(1334,104465887043734),(1335,38388006895679902000422967),(1336,1531332180906229780),(1337,1892536),(1338,1720444882952634419),(1339,15385021453372368724036),(1340,14430150840),(1341,2810165),(1342,1013428677307343008),(1343,26297162157928486757777430),(1344,6937193211099269804917620864696407),(1345,1148557009711120574),(1346,12618144956902162473030),(1347,1108002620147556486),(1348,945824577910268267328631742508),(1349,1396146124611698710),(1350,972894631594008597),(1351,135254226051256),(1352,1031448573777313925),(1353,1540278906014556182),(1354,38388006873149807557795872),(1355,89464237222577360865640456),(1356,62870636653085369849487502),(1357,1711436584052031539),(1358,29319919505397767626555414),(1359,7674624745369370738828),(1360,8449599696438547423365),(1361,7748434238013413949587),(1362,1445708812874547232),(1363,2535603289261842402432283144724521),(1364,9076626847213795205143),(1365,8117553784115428565140),(1366,12102005439999112716358),(1367,9076811516241478590614),(1368,1148555360443678945),(1369,4685909893919564873760),(1370,4612235505416387600413),(1371,15973589168),(1372,13208332683068834390054),(1373,8523404687681584226503),(1374,16509567048),(1375,124825649627337670324174870),(1376,12987070831177568526368),(1377,1076477972109123718),(1378,7674638264415596716168),(1379,37782326446705681365180436),(1380,1616862093402554430),(1381,127008962560166),(1382,1607853794636169276),(1383,9076811514592278274246),(1384,3468402264857574031380),(1385,140204713099421),(1386,9224227824150620029085),(1387,869295895300382880),(1388,257522661627167870579594543126),(1389,841868142126996347231526092820),(1390,74356280539203979342659716),(1391,38387490413869084560539692),(1392,124825428261900238379884582),(1393,1013428676904648840),(1394,15101141176),(1395,257517825333530543611818606599),(1396,37783433354946641343717405),(1397,7121271975400449507485),(1398,139104999669869),(1399,1013431976446255264),(1400,1013428677844271264),(1401,1013428677844263072),(1402,869298094524858513),(1403,8781474434586324025489),(1404,13134969046789176180772),(1405,1013431976714281105),(1406,139105000005820),(1407,1873567272162672702),(1408,1148553160883462334),(1409,1022420481855627428),(1410,140204511650014),(1411,1022418282630906004),(1412,130856984846512),(1413,99135754491495030840434705),(1414,8191210148874247389329),(1415,7674638256168252801159),(1416,14497013929),(1417,140203236270257),(1418,116558702747783),(1419,1139534415078768788),(1420,125909249663177),(1421,139101174472878),(1422,12544348966810663952413),(1423,1108016365720871110),(1424,1720444885033402430),(1425,1148553159809417388),(1426,15503728809),(1427,1148553159809286316),(1428,106115490054289),(1429,1396163717401862163),(1430,1531277205727518788),(1431,12987079838376621506589),(1432,58488607987598038720321357927275659296),(1433,1148557008100319413),(1434,1148557009710989532),(1435,139102986404027),(1436,108202698242201285109932073),(1437,8117540287063797440669),(1438,9335025395928627847325),(1439,1396183508611162150),(1440,11437229051169969717255),(1441,62871559003799854209179781),(1442,140200686092433),(1443,1711436584052031547),(1444,115464222261428487545389103),(1445,13208422760010325221414),(1446,4575283472122610548785),(1447,15237573608719084118071),(1448,1071986468250525893),(1449,1139542110049312935),(1450,886458763716739087169086742566),(1451,11437229051170506792998),(1452,114859759342597481028755488),(1453,1711436584052072507),(1454,13208337187768711176199),(1455,140204712902876),(1456,13134568226422474448964),(1457,14610258205025279508553),(1458,1783478784793124937),(1459,9335043396581295685780),(1460,7748194933777994114737284432904236),(1461,172880724408545499979454942534054174670854),(1462,13208337187768912502791),(1463,905332389907144840),(1464,13135104156977221902372),(1465,1139534415682797725),(1466,115465402853049207104331808),(1467,11806488233050628382752),(1468,99135754568059523376398344),(1469,544758000333941088814342766726),(1470,871608923411475773052359835680),(1471,10920940888539839766533),(1472,940944446718709452741915803692),(1473,7221164283057729943153543209590852),(1474,1783486482179801134),(1475,14093884496543492988990),(1476,140204712566957),(1477,932341890627543180),(1478,127008023109777),(1479,9408947485158948716701),(1480,4021840617514677665836),(1481,21103604053777526852960808414801534997),(1482,1819489987478298665),(1483,1108012517094252719),(1484,38387896201692564689485856),(1485,1531274456948449348),(1486,314470019239010186554421731369),(1487,139101979844796),(1488,31133566412661804285370376),(1489,99135754586070623149162501),(1490,31133566403654604560826376),(1491,106115624304785),(1492,487343506729484181095382454188539709521961),(1493,140203236368577),(1494,2109625644956638050465994297081897),(1495,2576123542325499983154278962634772),(1496,9335160513813724840124),(1497,869295894963937341),(1498,68916741670855888258367620),(1499,1837521980522930254),(1500,76170591772475986719899784),(1501,139103590383803),(1502,76473634929162033890140317),(1503,1139548157161939118),(1504,38388006895683750760775712),(1505,140203236507745),(1506,2941239),(1507,1616826354777866278),(1508,140204243140780),(1509,9408947485158680207517),(1510,1824027674583752780),(1511,1783495277937418316),(1512,4685896367176019271718),(1513,76473265962750964663812252),(1514,120960709206164),(1515,1400689310483333182),(1516,17114832924),(1517,29319919527907518755242016),(1518,139101979713693),(1519,1148536114828992690),(1520,1032519071119906817084119228484),(1521,12987070831177568362525),(1522,12953534641),(1523,11363649242107862130708),(1524,9076798001593969074199),(1525,1148553160883159163),(1526,16510361781),(1527,4624854909797813294788254985568404),(1528,19647332235249081641074710),(1529,1715907196182986784),(1530,7969930299079226695815),(1531,74357461319984127709347974),(1532,972888033719361671),(1533,972891882211819653),(1534,68916741666351189388239046),(1535,7969952822025031950483),(1536,2576123542324171682469133957726216),(1537,4624835079179773564950567679475732),(1538,29319919527918515347783700),(1539,1769687),(1540,1761481),(1541,1589840495638331486),(1542,38387896273767753061204000),(1543,1720444885033402462),(1544,1148553160883306641),(1545,1148556458747240655),(1546,140204712829133),(1547,936844940499099788),(1548,140204511772847),(1549,7859141737249454276765),(1550,6493974569610130817159),(1551,68916557090809215412502669),(1552,2089176),(1553,107599010100150317097787465),(1554,1067478469435760772),(1555,54504960150234700186573878032471719942),(1556,32946918275626545650696196),(1557,257522057164280582913217036324),(1558,8117553768722064375948),(1559,11437445232199360462895),(1560,11437445226701466550279),(1561,13208337187768711651407),(1562,1765480330611507246),(1563,7674638256168252850309),(1564,1148538315999994054),(1565,14020088513050138124341),(1566,1076486768202145926),(1567,14295834808),(1568,12986944728737324990481),(1569,1148557009173799084),(1570,619044376919506660841263349906),(1571,139105000005852),(1572,139103590645979),(1573,3800421137435417001991),(1574,125908041703600),(1575,38388006895683748747452445),(1576,11437553318590417379350),(1577,62870636653085369849487496),(1578,125909249466541),(1579,130857387704417),(1580,31133566520768538924982345),(1581,129757876101284),(1582,129757876101316),(1583,127008961830981),(1584,12282159236),(1585,9076770979996407218326),(1586,609136019573626447386241253544),(1587,130857387728993),(1588,4575283472122610548773),(1589,272378244514564324466885181462),(1590,12654934865557425012774),(1591,14430052536),(1592,140204712902846),(1593,2109625644956453574011459668967460),(1594,1507382),(1595,15200585535083281694728),(1596,1139540463198052540),(1597,129757473218736),(1598,267426484283635822124312592404),(1599,12544240884268099248148),(1600,4612122917624860639254),(1601,1008923978503880830),(1602,1013431976379097248),(1603,1126026915805282482),(1604,1387141674270367764),(1605,990910679573217413),(1606,103670074941846170930438166),(1607,1535760461839351828),(1608,17114579119),(1609,139104127238318),(1610,1013431976714756297),(1611,8117540287063193264261),(1612,6287861431433450082987026082316294),(1613,9076870067985174880457),(1614,14020097521897586565149),(1615,11363577191111095369757),(1616,8523368657784919343254),(1617,8449626707038980866180),(1618,1139540462862344349),(1619,1139536614101786781),(1620,8449581680390569533588),(1621,17114456254),(1622,140204712624221),(1623,140204713099439),(1624,2924853),(1625,9076770979996205965462),(1626,122060220833942),(1627,36875853429412795251048468),(1628,869298094323679380),(1629,1400686560898859058),(1630,1950094376806252576),(1631,972894631594926228),(1632,11806353092076256960529),(1633,14093884498192558989367),(1634,15385134050509878386741),(1635,1013430876934611104),(1636,9076798002144061571207),(1637,999917878962151559),(1638,122060220833927),(1639,881451091441421184915596673085),(1640,1148557009710719133),(1641,17114652898),(1642,8707894651363075236021),(1643,76473782525637571384910005),(1644,139103590613173),(1645,13245334237813953413158),(1646,115457101809195093984813111),(1647,972891332455989384),(1648,1130525566757953671),(1649,9408852908468806017232),(1650,990910679572709523),(1651,1071986467646464175),(1652,127008962543780),(1653,25692699239116721896177684),(1654,1008923977697968213),(1655,19647332203721134262427668),(1656,1139531664621781166),(1657,9076798003793396162695),(1658,2695489),(1659,8523427204579471048872),(1660,1112508417590075540),(1661,140204712960188),(1662,7563957791726800871560),(1663,140201625723056),(1664,1040432130780610710),(1665,8117436690524915581076),(1666,129757741613093),(1667,172880724449120218172493884173973043855364),(1668,11806353092076257116189),(1669,69521425955105635894411464),(1670,129757741736132),(1671,8449559153044570308740),(1672,11812053073),(1673,140204712960220),(1674,126035018141776923609833493),(1675,9335065929974743187652),(1676,98967322140813),(1677,1148518522240155798),(1678,8449626718586067517589),(1679,995412079304810661),(1680,1031440876323643561),(1681,9335115477817450897565),(1682,1148548762367180998),(1683,812120100536059364814025449509),(1684,59489605699247644798192750719882567717),(1685,314474552710761667876400570416),(1686,140203236311206),(1687,38386715538020300621275180),(1688,16510623957),(1689,887308094182588581),(1690,71335072983966311997833381),(1691,8707894651363075195048),(1692,1139536614571540648),(1693,38388006954232195318456352),(1694,1842018980395655174),(1695,15385147560759206117436),(1696,1139548159443722414),(1697,14020088513049064284205),(1698,1139540463332106397),(1699,15385147558008279416877),(1700,12027736547755672788998),(1701,31133566520765789206003734),(1702,37783433305411992103944221),(1703,107598235323386772274618404),(1704,13135149190774271000612),(1705,140204712763580),(1706,139103724937380),(1707,139104798679228),(1708,1139536614974202029),(1709,140204712976574),(1710,140200484135007),(1711,11364027570865779941396),(1712,257522661221316971963724513287),(1713,15237506058024618049574),(1714,14093884498193632993367),(1715,12544348973408069525524),(1716,12986944727637813633041),(1717,17114505417),(1718,17114652901),(1719,1499305),(1720,1139548159779242141),(1721,8707903660213745164501),(1722,1130524467044843668),(1723,1139548158973935773),(1724,9408979023550479843517),(1725,1013430876934627488),(1727,1013430876733251744),(1728,7748752081750438496603893685411872),(1729,9224227824150620070045),(1730,1391662868097286164),(1731,1144044063160664238),(1732,954875284611965093),(1735,139101979811997),(1736,15838601265),(1737,17114341557),(1738,17114652856),(1739,38387232159450403762200638),(1740,1139536064345972893),(1741,8302007725051845279901),(1742,71951727107388618047669606339116867622),(1743,71335072983983906331623621),(1744,9335083949870743617720),(1745,29319882602901320300142598),(1746,56494238584414953737772551930726752262),(1747,257522057164172478927826354196),(1748,846840451219166216171825692679),(1749,108202919607636519910301769),(1750,108202919607636520111628361),(1752,255046176679795867854066466838),(1753,9408839397120100843670),(1754,462804790228361884578406481622531705978884),(1755,1396163716931960851),(1756,15385147574503101579341),(1757,1918587496001439842308),(1758,45640750174646680762785830),(1759,26296165952668867930267652),(1760,1013431975707672733),(1761,14020088513049064382509),(1762,93702007797182400056147986),(1763,38386900045993434027507756),(1764,1022438075987951764),(1765,1585320401457225760),(1767,240187571441019956135555612716),(1768,14564368470),(1769,30829305680793252013326340),(1770,14563328084),(1771,76775497444674020832575662),(1772,12953329760),(1773,6247229764068414440926157362839558),(1774,140204713033950),(1776,1139548158437171381),(1777,122113313990051685577596960),(1778,85770296336469),(1779,99135754568063921825587268),(1780,8744747577974843482260),(1781,1148557008569860269),(1782,27203967239142594794635270),(1783,1108016365720846375),(1784,963883583378350217),(1785,127008761045089),(1786,11437445230550093045801),(1787,13245226167367962869833),(1788,38387195256937462955900969),(1789,1148555359906750654),(1790,954875284611965077),(1791,8707894651362471149736),(1792,15385134050510213890067),(1793,12617996332616565317651),(1794,819750800968704151),(1795,130857723240593),(1796,56494056017969720086927536568496480277),(1798,945860547475350496554762846270),(1799,1013429226996031622),(1800,13134550210374361653293),(1801,1842007985816510510),(1802,124826276812127629019258942),(1803,97020982960991158001016894),(1804,31131795439656287464644612),(1805,1769655),(1806,179771359150084),(1807,881444743842984925567394422825),(1808,1072180899449401205105204060198),(1809,1139548160047980757),(1810,74659618924862195027583140),(1811,3136189716049103593478),(1812,1013427027637223560),(1813,1035941177416278183),(1814,96716463884617087231197205),(1815,255046176864326375480163336233),(1816,15237506057474727665705),(1817,2576175538225075449395465706487852),(1818,886468435344661454830715985993),(1819,314474552969101674194794111049),(1820,12987079838376689066064),(1821,1531274456680013892),(1822,11363649245956354228265),(1823,12544240880419607224340),(1824,1387177408666705956),(1825,1396149973305188390),(1826,14093884496543895789647),(1827,1531292598890307652),(1828,12544348975607361216585),(1829,12618144960200965808201),(1830,59485062437019034444343754795411193860),(1831,89464348029149190027550728),(1832,107598235323386772274356229),(1833,143617668984422448746939432964),(1834,1787976886391980036),(1835,1711436585125765173),(1836,99135754586074471910154310),(1837,12986944723789992796192),(1838,1819524072808636460),(1839,15385147574503235821645),(1840,309517956776577237111638802478),(1841,1139540463197888669),(1842,11363433064927097757716),(1843,1022569908321486752808014635049),(1844,14647106637931078631428),(1846,881516070503235680685217357860),(1847,14647097629632178044934),(1848,14905424107008606674981),(1849,15089828495700107870212),(1850,115465033918169381509677135),(1851,4665484110048257434146167671890056),(1852,12839492374438441771036),(1854,14020088513049668362285),(1855,1860056473280561246),(1856,7951437456570546440298380358909958),(1858,123709890871453),(1859,12617964804669589348371),(1860,1711436585125814331),(1861,14093884496544365289527),(1862,15053106165233746616398),(1863,93091014645392451370721300),(1864,135805055565988),(1865,11363649248705133256724),(1866,1139536614907191453),(1867,140204712976559),(1869,29319882602901317951209476),(1870,10920940892388331790341),(1871,11363487112520941248532),(1872,1837538475210555468),(1873,123324527485173324740878398),(1874,89464532510089730620424200),(1876,1720444882952626235),(1877,28867958020458762706045726030857752341798705135639),(1878,140203236565190),(1879,243207025671061508),(1880,846779399838063845499870552068),(1882,140203236565158),(1883,99135754523020228232028167),(1886,127005875363985),(1887,250081419057316350360830394372),(1888,1860096053350121494),(1889,31133566511758590756855830),(1891,99135754491495030974504967),(1892,1148555360443547820),(1893,1148557008301686965),(1894,13134568226422474448932),(1895,140200551858348),(1896,14020088505352482988085),(1897,114859316620739711664037924),(1899,8301989711202689261700),(1900,1819489987679658030),(1901,12617964804669790674951),(1902,13134550211474074664996),(1903,98966516178965),(1904,140202632265839),(1905,1148519072331612183),(1906,1013408883010084885),(1908,12483698857),(1909,76472675441732034132869265),(1910,14315123785353289572356),(1911,99515802632220),(1912,23112537213840382619895366965388136691660994650132),(1914,11363649248705133297709),(1918,1648378493358686271),(1919,567612091587574696761397413998729885794310),(1920,126034354081518715711144013),(1921,11363685274753373192237),(1922,123709823770784),(1923,67102135280663800793243798),(1924,106115221495965),(1925,1013415480079679516),(1927,139103590645956),(1929,9372022476213258363054),(1930,123710025089228),(1932,869299194305134752),(1933,31133566489237843035340822),(1934,13245226163519336554518),(1935,100615448477828),(1936,314465485176778209904411656236),(1937,1108012517094187174),(1939,1062963875161702575),(1940,38386973832974677137874966),(1943,26296165952673816068153365),(1944,31435871794173688448458825),(1945,13023856230184547663945),(1947,272378244514577835265767391305),(1951,1507430),(1952,125907840344228),(1953,2821294745512537166288819919158140318186397717),(1954,267426484283635825972804730953),(1955,9335178507319365796016),(1956,139100369002560),(1958,1148555360443138143),(1959,8707894651364954415280),(1961,37782068178780599597047837),(1962,1724930340168572998),(1963,314474552120465865215484370999),(1965,69521204585161854402232454),(1971,314473646274736963223181312038),(1972,38386973832974677137858589),(1974,29319587441478195374104605)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2754677,get4 s2754677 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2754677 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c1412a81b504ad 0x140c18f83210f92 0x37c56887871152 0xf5206fc5490466) (w 0x59431041b58892 0x210c34a827b0db6 0x123c77f8ded0ec2 0x3cfa0e3c81d176e)) (q (w 0x256c24842e5878e 0x50c30282b0878f 0x1ef4382825504ae 0xbf45d842b18466) (w 0x12441cd884f09e2 0x22c44b389f51432 0x218c23987530eb6 0xac40a187348c0b))) (q (q (w 0x3243028d5f04ae 0x245c1198473018e 0x218c337868311c2 0x197c2e3460585ca) (w 0x1b1c430813d06de 0xbf46af82570926 0x1f044278705120e 0x22a427885030f92)) (q (w 0x8cc239860515a2 0x19bc34188e10a92 0x2ec2302c2e510c6 0xe6c1f2842112fa) (w 0x2aec1fe462190c6 0x1b1c6c78bb109da 0x3512276c2fd0202 0xebc2f5859f1aa2)))) (q (q (q (w 0x70c0b184ed12fa 0x1cec38288af04a6 0x12bc3e487c10e82 0x218c11981450c42) (w 0x4b406482fd10b2 0x25c19381148387 0x25f428f8615087a 0x4b417e86c70d8a)) (q (w 0x7464be81d0822b 0x2b2c210836903f2 0x1b6c1cd83e50626 0x1ea43e0884313ea) (w 0x169430d81150d1a 0x70c43087a518ce 0x3140648d3d025a 0x9cc23984ab0916))) (q (q (w 0x23842a484d90466 0x218c33788590d06 0xbf405180ab013a 0x17aa08ac24b1dbe) (w 0x13b42cf897d075e 0x2aec0e846218b76 0x21846338acb03e6 0xda412981cb0c42)) (q (w 0x1bc40968c990e8e 0x5a43a08705115e 0xc843e487c102c6 0x22a45198313063e) (w 0x3b7c17e81150f0e 0x181404e80ab0146 0x1a0c47084d90a92 0x92c239848b10b2))))) (q (q (q (q (w 0x218c33789170466 0x15d43a8411585ca 0xf1433784ab0916 0x1edc31a85e683a3) (w 0x1074302c1bd07fa 0x41432f869d0d3e 0x398c2958d711bd2 0xbf40e8885f0276)) (q (w 0x19bc125809d1dbe 0x18120e8c11510c6 0x1854309869d0d3e 0x19bc09d8e631ae2) (w 0x10841fe46058b4a 0x37b434e86130c43 0x13c427d86c70d96 0x218415884910926))) (q (q (w 0x5a41d18a7e89f7 0xab4190874c8cab 0x9f423e82551cca 0x1ecc3a087050126) (w 0x11cc2488ad10f7a 0xe6c53f40938466 0xab62f385e502c6 0x11f60de863507f9)) (q (w 0x1a7434f86150c26 0x24c27886c70d96 0x1954302884f09f6 0x1d5c43085a5055a) (w 0x11cc11988630cde 0x1d4c7608aca8127 0xb1458d825503f2 0x169433782ad0126)))) (q (q (q (w 0x11cc119875710c2 0x10c42cc409390c6 0x2fdc70782ad886e 0x171c30a815d000a) (w 0x124c278836f0b86 0x3241588dd90922 0x16943418093018e 0x1d5c06f886110be)) (q (w 0x218c337811503a2 0x92c12786a908e6 0xb9448b823304e6 0x25c01180fc8127) (w 0x171c35d861502ba 0x2bf2011c51f0b86 0xbf41b780230cbe 0x94a011c12d10c2))) (q (q (w 0x37d418f8c991d56 0x8cc3a0873b0e0a 0x123c6ab8022812f 0x11cc255848b09e2) (w 0x34e443082fd0496 0x152451980970f7a 0x2740b582730d52 0x21841258edf0152)) (q (w 0x2ac374876f1a0e 0x28c23982331896 0x23844c6885e8047 0x92c76f82fd0046) (w 0x6444b389e48047 0x95c0ca81970eb6 0x1ce46fa831f1932 0x5ac1198a490ec2)))))) (q (q (q (q (q (w 0x376450840df975e 0x152448388e110be 0x36dc51987610a82 0x312c01180df018e) (w 0x8e0b584730466 0x1f244fa8e9510bd 0x3b7c374876f012e 0x92c35480a90156)) (q (w 0x8cc53f80c71896 0x1fc470f886102d6 0x25e23983a110d2 0x25c24884f11a71) (w 0x1ecc3f88e1f10c2 0x24c01183a110d2 0x93c23982e5122e 0x10fc1a240238496))) (q (q (w 0x215a049c635087a 0x24ec42a40238046 0x29cc3398886812f 0x3ccc2be40df8d0a) (w 0x6462278b0a822b 0x8e42b8023012d 0xc4c2a081c30f0d 0x1b844e9868310c2)) (q (w 0x122c431863118ce 0x2ac04e866d08e6 0x217c471897d0146 0x92c76f82fd1ae2) (w 0xa6c42a82330d36 0x1fc439d8a0c8387 0x16840a285bb0ff6 0x28fc43041d18466)))) (q (q (q (w 0x74442a42e590b2 0x17f4055829b0386 0x3b7c17282fd1246 0x35c446189370496) (w 0x12ac2458edf05fa 0x19b434d88510496 0x21841628afc8387 0x1a6c3828d5f04aa)) (q (w 0xd646bc43458466 0x1ef424884f111c6 0x11cc14d8855068a 0x70c1a2c9370cda) (w 0x8e011824f10ce 0x274a0e1c8b7040d 0x81e336862b0ae2 0x20b2011c02310ad))) (q (q (w 0xbdc5f6865715fa 0x8c12788530542 0x1e644018ba88047 0x16843e087c5115e) (w 0x21ec43e887913ea 0xe841e2847310e6 0x21f443c8bac849f 0x37dc2ef4359878a)) (q (w 0x1b84463861b0a82 0x215a27dc3a10d36 0x256c50c40238046 0x2b0c5fb46058152) (w 0x34cc11286468c2b 0x16942e185c507ba 0x19444b146358c0e 0x3622384c7570d77))))) (q (q (q (q (w 0x34e462e85c50a4e 0x1c2239ac5a50c0e 0x34ca384c14506ea 0x2bf42e185c505f6) (w 0x1fdc3e647578c0e 0x1dbe3de87b90e0a 0x1c1445785fd0f99 0x13c43e487c10d96)) (q (w 0x1ea62398ad10962 0xb143e4870504b5 0x1ea60a287a91152 0x1f3612d896f0f99) (w 0xd0c4ef8deb164d 0xdd463e482d918e 0x21ce31385e890d3 0x21d6276897d1576))) (q (q (w 0x58c0b58863025a 0x122c34184731466 0xa9442885490aea 0x3b7c04e829b10aa) (w 0xf9a43dcbed0d0a 0x115c002803d0732 0x14cc0ce87b7030a 0x15d4276887512fa)) (q (w 0x1a14152829b0d06 0x16a42fb44ed85fa 0x136c1e2886309da 0x203409685750d06) (w 0x2f941ee864689db 0x181c5dd8d450b86 0x34f427685f110c2 0x3b7c17e887b0192)))) (q (q (q (w 0x1a0c26d8bed013a 0x21442ba84ab0916 0xa6c42a8233054a 0x13c45d844ed8d0a) (w 0x27d424882fd0736 0x18144588967109e 0x357c0a287530eb6 0x8cc152885108e6)) (q (w 0x13b4342829b10aa 0x18d443045338046 0x136c5f688630a66 0x15d4255848b0d06) (w 0x95a299c685054a 0x1ef418f87051932 0x13c43b084911bea 0x28cc0638d391492))) (q (q (w 0x17c40b58c4b10c2 0x215411984ed0a66 0xa945f6847310a2 0x1a0c26d83c50536) (w 0x1a142ba84ab0916 0x2fb442985490046 0x218c5898cfe89db 0xb9447185f112fa)) (q (w 0x219c1a28edf05fa 0x8c354885111da 0x183c19442e5878a 0x136c27682e4868b) (w 0x2fb43428683054a 0x215c2ba84ab0916 0x13b632f86c685cb 0x6f2299c69d0d8d))))))) (q (q (q (q (q (q (w 0x16d424945f795aa 0x356c30783388c0b 0x17d439a88608c6b 0x217c48b8863078a) (w 0x2fb4341848b11c2 0x8c1728685054a 0x23842f989168e6b 0xb9434286830e6a)) (q (w 0x218a172c8570046 0x3c2442747358cde 0x20fa3dbc4731432 0x2c6c12c81e10292) (w 0x28dc76f8f47058a 0x12c434b83a9018e 0x1c14458882113ea 0x8a43db87bd0f66))) (q (q (w 0x92c11988670a92 0x1684336865708e6 0x17c448b885110aa 0xb9433980230e6a) (w 0x1edc7a488528f6f 0x8c39a85f110a2 0x17c438f473585ca 0x8c39a88630bde)) (q (w 0x2182011c2e50cde 0x195c15082a50eae 0xbdc699471f8cb2 0x2bf42e185c505f6) (w 0x196432b88610c0e 0x8a47a747358316 0x122c26d88610c0e 0x1a2c2ba86590956)))) (q (q (q (w 0xb9438f873510a2 0xf146d047358046 0x218438f868b11c2 0x196424580230e6a) (w 0x1912011c85705ca 0x22cc4e142e58c4e 0x2b545f2471f87a2 0x2ac6c282748e6b)) (q (w 0x3240b48a328eaf 0xdf435d87568f6f 0xfcc39948218156 0x2ac69e83e507de) (w 0x356c1a2863e87e7 0x171a1a2cb130c4a 0xc9a1c6c38d02b6 0x115c323473385f6))) (q (q (w 0x1a745f2838507fa 0x2bf45dd865f0b86 0x18cc2f3483f8c0e 0x21ee3ee857c90eb) (w 0x1cf44018e5106fd 0x16843b08765115e 0x17da459c233028a 0x17de33e82970302)) (q (w 0x1c22461c3271e31 0x13c45c148c78bea 0xdd448388af1472 0x25be5dd8be492b7) (w 0x21d2439c3af10e5 0x19d633a81bd149a 0x191a172c45705c9 0xa9c53948758c1a))))) (q (q (q (q (w 0x279675189f4931b 0x189c0de897d166d 0x197c41749e78c52 0x20be36586c512fa) (w 0x263443386351245 0xa2c14485f68c6b 0x199c363897d10e6 0x29cc4f38c570cbe)) (q (w 0x217c0118f69109e 0x20ba2fbc66f0bc6 0x3da442785f70c1e 0x178c4c6885310be) (w 0x18d401183470cde 0x6f22fbc023068e 0x197c34f8c570c52 0x189c1fe46358c1e))) (q (q (w 0x2c142c388e2905f 0x2e5c67849e78d36 0x2836363865f0d3e 0x183c508c33b0379) (w 0x29364918d5b1d2e 0x3bd40b28ea90e95 0x1c144248a1504a6 0x27d43e48a0f0e82)) (q (w 0x1d5c37b83c707e6 0x15243db831b028a 0x3ca406384730466 0x1d5e31a86c687e7) (w 0x2b562788ac38d96 0x34b22fbc5f710b1 0x310c510828907ae 0x21325d4c6251ab6)))) (q (q (q (w 0x80c10e877f12be 0xf5c4fa86450f92 0x18a40c085e90736 0x219c7b4884f1402) (w 0x263447088531752 0xd1c2398a7311ee 0x18fa4afc2c50046 0x2b125d4c60f039e)) (q (w 0x257c2fb4ac5843a 0x340406983be8bef 0x4bc0c08f050bd2 0x17dc42c495f9402) (w 0x22c446989e48bef 0x1ca412b86fb0ea6 0x20a4063823308e6 0x326a4f2c5490636))) (q (q (w 0x7bc31f4bad8c4e 0x32663148f2318fb 0xd046578d830379 0x248c30786730d36) (w 0x31c4142866a9937 0x354c29b84e309ca 0x219c34d86c71936 0x169c24586730d0a)) (q (w 0xa9c49b42858aea 0xa14335c8670b4f 0x2af2142c023068e 0xa9c5724c9b8ce6) (w 0x169c1a38891112e 0x8c1a382851936 0x3abc24842858bee 0x22c44b38da91152)))))) (q (q (q (q (q (w 0x1fec3f887f90e76 0x2132448c4730a92 0x30340de8125044e 0x1a3434f861b0c5e) (w 0x17f4362863d0c8e 0x115c41088910b76 0x25f42f885a1028a 0x13c44318861109e)) (q (w 0x8c7b4854908e6 0x27d42eb86d29043 0x80c45888d3144a 0x18bc2dd86450fe2) (w 0x17c42d081bd08ae 0x11cc0a2886307fa 0x1a7434f88610a92 0x17f4307860d0d1a))) (q (q (w 0x136c41086cb0d8e 0x9cc255848b0aea 0x1a0c47086730d06 0x208614285f70ce6) (w 0x17c444bc8b31be9 0x215443188b38636 0x8cc2f88886981b 0x51424883c70ede)) (q (w 0xfce1f988868edf 0x16840e888910b75 0x1dbc05583f30be2 0x13c44308473028a) (w 0x8c36286c70bfa 0x1dbe153868487e7 0x8c1a383f30cae 0x327c47f8df487e7)))) (q (q (q (w 0x221410582330636 0x195c3638c0d1132 0xd1c41083f30ede 0x82e14285f70046) (w 0x9cc33989a70d09 0x82e1058852850b 0x1e7c76f8ad310cd 0x310a1f9c4730d82)) (q (w 0x219c50088218c5a 0x1fec382825b1dbe 0x218c2f885a10b76 0x51416285fd0c1e) (w 0xfce1f986c291ff 0x23fc1f9869b10cd 0xfce3398861028a 0x208650083051041))) (q (q (w 0x1fdc47fc5f11d99 0x96c3cf87590bfa 0x17dc1f94c9b828a 0x16bc4fa43f38416) (w 0x224445884ff09e6 0x28c05584730fe2 0x33c6317863c9123 0x17f4361897d08ae)) (q (w 0x11cc64d889111fe 0x8c7b4884f028a 0x36a44964c9b8be2 0xdf411b88b10e7a) (w 0x258c65b87530eb2 0x1524239825b0f52 0x7e463e47a9828a 0x11ac10e8b4283f3))))) (q (q (q (q (w 0x2c08e8125109a 0x31406980cf11de 0x280c24681f9052e 0x1a3435e87a91122) (w 0xc1419b8c9b0cc6 0x213c2f885a11402 0x9cc239885910c6 0x5147b485490ce6)) (q (w 0x2af44308023058a 0x82c2fb867307e6 0x8c1a3866a819f 0x218460680228417) (w 0x33e2fb80cf0416 0x26b41a9892914e9 0x33c42943f38636 0x17de0e68646819f))) (q (q (w 0x19ae6ff85c507ba 0x23dc6cf85a518ba 0x2bf23d4c5a518ba 0x181c32b86591a6e) (w 0x73c19c8c709123 0xf7429b864709c6 0x1e7c09e85cb1e82 0x219c34d89231042)) (q (w 0x136c69c860708e6 0x1a0c255848b0aea 0x89c78348219122 0x191c426862f087a) (w 0x474092897d0c7a 0x160442780c50886 0x15247b488a90afa 0x22c430380231042)))) (q (q (q (w 0x124448387dd0f66 0x208669c84f108e6 0x2382335c66b0b85 0x33c44886831042) (w 0x2bf43178a009043 0x19ac22b865f0c7a 0x208476f885912fa 0x22443418d390c0e)) (q (w 0xc543954821819e 0x1d046fa8c2f1b6e 0xf1c3de813f0286 0x5ac11984730922) (w 0xd1c410876e878f 0x214c06788910046 0x37fc2fb85c4819f 0x37fc0e685c48bef))) (q (q (w 0x1a7428f86c88e57 0x186c73f87b28edf 0x33e06788509043 0x39325a1c6730ea1) (w 0x31f63288237046a 0x1fe43ca8967149d 0x208c70f81e30742 0xf14239889b113a)) (q (w 0x1eee0a287ba83c7 0xf14255848b1685 0x2262411c575019e 0x1b1c52684f1078e) (w 0x3db44378c191402 0x226c442869b0cda 0xf1e0118473118e 0x226a3ddc5f50f75)))))))) (q (q (q (q (q (q (q (w 0x25ec3dd489d949a 0x315a463c5fd0c6a 0x1a744ab882f905e 0x248c36288710cbe) (w 0x2a4239889d118e 0x32b40f1489d878e 0x25ee23985f50f76 0x13ec527c33b1d9d)) (q (w 0x221444c866d0be6 0x17f4307897b1136 0x78a4bdc3c708e6 0x25ec491889b0bea) (w 0x21ba0f1c3c7113a 0x94a44ec89b19a2 0x2edc3828c2b0ca2 0x3adc6d286fb0f7a))) (q (q (w 0xdd43e787951bce 0x2ac23985f5028a 0x19b444e497b8146 0x2a4162897b1136) (w 0x315a0f1c1e3078e 0x197c3468a391042 0x231c36586c509e2 0x227c6f38a88878f)) (q (w 0x22c4469879b0d1a 0x13c43f887f90d8e 0x152423987bb0b7e 0xdd40a285f50046) (w 0x1ecc46989268f77 0x1a3462c8a39110e 0x17f436586c509e2 0x25ec16883c70f76)))) (q (q (q (w 0x152423985f50e12 0xac446843c78046 0x59440c42b188e6 0x22c446989a90db2) (w 0x71c3de87b30e82 0x108415880ab1a7a 0x1b1c278851f07fa 0x1edc18d85cd0c6a)) (q (w 0x255c23985490466 0x3ca40638f6910de 0xe844a441c78046 0x147e32f882e8563) (w 0x22640e386c50ede 0x221443789570562 0x8c0f18f69078e 0x17d44bd8708838f))) (q (q (w 0x71c162886108e6 0xa7c2a8887e838f 0x1f042788f4d113e 0x2f8436385fd0c1e) (w 0x11cc34d866d1246 0x186c0b185e883c7 0x29d436c839b1352 0x1d0445888d313ea)) (q (w 0xc6c2a487bd0f66 0xf1c56a8a38878f 0x78c440824f10fe 0x21f42ba802308e6) (w 0x29920f1c3c510f2 0x34b422185fd0736 0x7c40fa86450c7e 0x167c5d482b5037a))))) (q (q (q (q (w 0x93e66986251ab6 0x140c6018f2f1e35 0x21fc1ac816b18e6 0x21f42fa887708e6) (w 0x58c53387ee86b3 0x315c2f4865f0b3e 0x280438f86290736 0x36fc435800f028e)) (q (w 0x3240638adb16d6 0x22042a48f29078e 0x17d40f18359049e 0x71c43e887910ee) (w 0xf1401184731046 0x27641e841c7819e 0x218c3cd821d0742 0x2e5c31787f90c8a))) (q (q (w 0xff40de85bf08b2 0x1a7434f85fd0c1e 0x35c44ab86cb0cbe 0x122c5a18edf0a56) (w 0x17d433983c50956 0x17d4384814506ea 0x257a0f1c86108e6 0x280429584ab0c52)) (q (w 0x14c2294359860a 0x3cc41e883cd1cf2 0x3b7c1ac88630742 0x1aa4255848b1686) (w 0x1f541ba85f5078a 0x1e5475b8d3d0f62 0x1c241ba87cf0152 0x218416284730bea)))) (q (q (q (w 0x29cc60641e383c6 0x82a1acc347054e 0x82e06781c703c6 0x78c10583590045) (w 0x214c43080cf038e 0x17145cf8d88838f 0x181c57e865f0b86 0xff421f808483c7)) (q (w 0x172c1ca80250042 0x1e7c0e7822f027a 0x3b7c0dd863d0c8e 0x145c295858f0b22) (w 0x11cc2558b430a4e 0x1a0c3038023068e 0x122c0f186bf1122 0x8c1a382a71a72))) (q (q (w 0x82e1e288910d0a 0x269a117c3370231 0xa9c342835984e6 0x71c44886850416) (w 0x21440678023068e 0x197c3468934819f 0x82e2f88bae838f 0x115421fc5610b29)) (q (w 0x1ce43e08da888a7 0x9a634f826888ab 0x3a6a2a8c56907f9 0x228440f84911ca2) (w 0x25c448388af1656 0x1ddc3bc88b71162 0x1afe2d0847306a2 0x280436382690d95)))))) (q (q (q (q (q (w 0x1c26346894684d3 0x1dc23b7c233193d 0x22a43c387c10ca2 0x9a23b8c37508e6) (w 0x4fc12942698a56 0x26427584888f3f 0x91450582c30133 0xc6c489825489d7)) (q (w 0x32432a47b18466 0x1eee2b28db28cab 0x2e5a3eac5f11405 0x15bc59947ef8cfa) (w 0x20862658d0a9033 0x2b1a411c5f51c3d 0x18c4049482f8a1e 0x21ae0648d608127))) (q (q (w 0x2e3a077c68f01dd 0x17c40e8486f866a 0x856032821483a3 0xdfa43bc5ef1a51) (w 0xe8c0bb437f828a 0x21e64188db482ef 0x10541cb83df0359 0x57c12081bd0946)) (q (w 0x17045bd800503ae 0x198c3648669094e 0x2ec138853104d6 0x135434541ad8606) (w 0x17066538d9884d7 0x38ba364c5ef1b59 0xafc067487d86ea 0x7c43b18d2c90ff)))) (q (q (q (w 0x136c52689df03ea 0x122c61086251ab6 0x1bbc42c47638956 0x1d423b1c8670ec6) (w 0x1d4633784ab0916 0x17d4610824f13cd 0xf143a8886106ea 0x21443b188671ada)) (q (w 0x19646d0424f819e 0x1e3476447518d0a 0x1a6c3368b891bc2 0x277c6a947639106) (w 0x15c42b4834307fa 0x186c4e98a830f1b 0x19b43d989710bda 0x140c4a6884e9103))) (q (q (w 0x2204248488389e2 0x220634d888308e6 0x15c42b48de107f9 0x2204430882d0d36) (w 0x3082443c8590cda 0x218c443889991c2 0x21fc43388510ec6 0x24da3b1c0cf049e)) (q (w 0x20b2443c24b134e 0x19b444088610f1a 0x11cc3da8e3e8f1b 0x11cc3c684fa8f6b) (w 0x13ee43185f30cda 0x217c3c6c5631059 0x5ac3da84fb10c2 0x219c336888710c6))))) (q (q (q (q (w 0x33c127876310a2 0x13ee3038cd6849f 0x178c57286570cb2 0x1a741c283fc8ec7) (w 0x181c27d8bad18ba 0x20b62d2866f0d0a 0x191c31e81f30379 0x2f744fb83fc9103)) (q (w 0xdf437d8bb70842 0xb8c2488493109e 0x2182443c02308e6 0x3240638887105a) (w 0x1bbc42f8f29078e 0x275a1e3c02308e6 0x1bdc3a58239055e 0x1afc51281470282))) (q (q (w 0x191431e82030bfa 0x31c5ce861b0c3e 0xc6c2a48f290192 0x17c42d0816b0046) (w 0x21841fe845710be 0x5065ee89f710c6 0x13644c086570d05 0x145c2ca41418282)) (q (w 0x187c3ae42af8aae 0xd3c4518e511c22 0x1dfc4b881c30fee 0x1ef43d987b9041e) (w 0x4740998491109a 0xff42298a7d09e2 0x16840b580c7055e 0xc6c23985f110d6)))) (q (q (q (w 0x29c41f141c38046 0xa0c3b0839b120e 0x195c6f081c30502 0x238442f868308d2) (w 0x17c40a0884f05c6 0x8c18d847310c2 0x21541e3886302d6 0x506067824f10fe)) (q (w 0x197c22b8d591101 0x27dc3628bbb07fa 0x70e303830317ba 0x213c17188e119b1) (w 0x93c01181410386 0x5064288859019e 0x181c0f1826118b5 0xb8e4b88daa8507))) (q (q (w 0xafc42a434f8f26 0x1afe47b8862878f 0x12ac26d885f0562 0x8c2458881878a) (w 0x59475f4887878e 0x1a5c4d48e5112c6 0x276244dc64d0c92 0x21a40cc85fd1c0e)) (q (w 0x17942f4859f02c6 0x270c36d839b0c36 0x1ef439d85f5078a 0x38fc3d988d31162) (w 0x63c4d4489d88e6 0x101443485bf0ca2 0xf3402886fb07ea 0x1d042fa837514d6))))))) (q (q (q (q (q (q (w 0x1ee43fb87990f7a 0x277c362418f9c7e 0x21a4314865f0bfa 0x58c32885e90bd6) (w 0xe6c256828104fa 0x17d42a6854f031e 0xc6c3de87411656 0x1ecc4588edb0046)) (q (w 0x21320c7c4731c7e 0x80c107864508da 0x63c36d889d0c36 0x1fdc5958edb1136) (w 0x1ee43a088b111a6 0x17d471f87bd0f66 0x8c18d847306ea 0xa0c430418f8cde))) (q (q (w 0xf142458a73031e 0x21840b587b4831f 0xf1c443818f10c6 0x13c437f87fe8507) (w 0x167c1b78c470bba 0x5ac1d085f30cbe 0x98443185c50b96 0xa0c3a8860703c6)) (q (w 0xf1c1e2848b031e 0x3a8c4e1418f910e 0x31c45888d30df6 0xd4441487770192) (w 0x63c42842838636 0x506067824f0282 0x5020c7c29d10a9 0x3db45ec424f8ba6)))) (q (q (q (w 0x11cc429886710be 0x219a1e3c24f0046 0xf1e1e385751132 0x1b1c365869f1925) (w 0x18bc32245bf9402 0xe542e546db88ae 0x16d41f789e48dff 0x3242a486990fd6)) (q (w 0x62c17845b59e52 0x174443142f190c2 0x1f044b589ff13ea 0xc42da80010ec2) (w 0x8cc18d818b08e6 0x3ca406380c90a92 0x181412b40018046 0x1f0438289071492))) (q (q (w 0xe6c28945b58f92 0x1e1c06385b51386 0x312c01888590916 0x100c23980230466) (w 0x1bbc4318abd0cb2 0x8cc18d885910be 0x238434580010046 0x5041e3824f0002)) (q (w 0x50449c800190a6 0xa8c2458ef0878f 0x174031811e8807 0x24c420181ab00ca) (w 0x216401185750546 0x93c13983c70e62 0x60a080010546 0x17bc26d85751279))))) (q (q (q (q (w 0x219c33680310d06 0xf1401184ab0916 0x262a08fc1410002 0x181c2b18ec90b1e) (w 0x1a6c3418c831a26 0x122c43388610cda 0x50400083c50956 0x85c323411f823e)) (q (w 0x1d44442415782ae 0x17bc06f41ab9ade 0xf1424581aa81bf 0x8c018818f01be) (w 0x214c37a885e81bf 0x6ae011818b01be 0x213c06480c705e1 0x217c7b685491e52))) (q (q (w 0x37c011847310a6 0x504000811f0356 0x78429585be8357 0x31c64f8dd3109e) (w 0x285476d82330e52 0x1c14458885318a2 0x17bc3de87b30e82 0x8c0c584731c7e)) (q (w 0x13c4468424f81be 0x1d6c1b789671e1e 0x78c162825519d6 0x122c42988610466) (w 0xc412783c508e6 0x408f80df0356 0x218a06fc0230282 0x218401180310bde)))) (q (q (q (w 0xa8c6908a73023f 0x50400083c501be 0x117478a40018916 0x14ac0978b731af6) (w 0x25c439e837e81bf 0x18bc360863c8283 0x11a415783fd08a6 0x93e2d785dc8357)) (q (w 0xf1e32b8663052d 0x100e19b8b0d1e0d 0x114e3de8e210f65 0x301222ecbc50bb9) (w 0x13c476545af88e6 0x18160a182568b6b 0x21cc17281ef0309 0xb96091884e83df))) (q (q (w 0x1a6600281ef07f9 0x21cc0f7803d07cd 0x115c34c83991576 0x7bc5d2886283df) (w 0xff41be8147001e 0x3a45ee89f71b76 0x2184428824b0916 0xf941f78ea283df)) (q (w 0x17c43ed8a2311a6 0x1d409185030df6 0x7bc42780a71726 0x21441e2847310c2) (w 0x324046831b0a92 0x2f4a03ac0231e52 0x2acc16283f507fe 0x48c1f983a70df6)))))) (q (q (q (q (q (w 0x213c0b58949014e 0x20b430381c310c6 0xc6c04680c900ea 0x214443385491e52) (w 0x92c011848b134e 0x48c1f9407590be 0x3cfc427854902d6 0x215442f885110ce)) (q (w 0x1a1467c82c50606 0x21fc03a8023013a 0x2e9203ac001019e 0x36ec1be8147001e) (w 0x13ec43085f11726 0x1a0c43186570cb2 0x234125868b11ee 0x21540118f290192))) (q (q (w 0x21fc42f885110ce 0x1d60008075019e 0x2144433888110a9 0x136c14c802310b2) (w 0x1d406784ab0916 0x70e26d8c2080eb 0x2e243368caf12e9 0x15a429b88e283df)) (q (w 0x1a6c6f08ec913be 0x7bc3368caf1712 0x21f443141ef8916 0x23dc441886110b2) (w 0x122c25581ef09b6 0x18b45a841ef8d36 0x1a0c5df85cb09b6 0x2bf449b82ef04c2)))) (q (q (q (w 0x19b434d848b0c0e 0x1d406784ab03de 0x7be17781b880eb 0x1d642f807510a1) (w 0xc462d286310621 0x14ac181880b16cd 0x14de43f885487df 0x256c27885fd12c1)) (q (w 0x1a661ba86c70d8a 0x9ea35ec6bd1931 0xa7c328859f1bde 0x16442fe83fd0126) (w 0x1b1427885170a4e 0xa7e33782730d8e 0x16442f3809307f9 0x9ec5c181630a4e))) (q (q (w 0x30ac3dc86510fee 0x1d841ba82731472 0x108412f409392b6 0x24c278850d0d96) (w 0x198c34e826f027a 0x256c3b0829f0cbe 0xdd442788f70cde 0xfbc377885910c2)) (q (w 0x39c46154093813a 0x30aa11cc6510472 0x17a42cf839b1a4e 0x8e413d81631e46) (w 0x1ef43dc87410f32 0x7841ba85f51472 0x4cc56242398c52 0x1c7c02589d908da))))) (q (q (q (q (w 0x8e4286839d0a9e 0x32437b809313be 0xc6c1a38473018a 0xdd42fa866f0046) (w 0x213c05080a710c2 0x2741f786ef10b2 0xa0419584b28127 0x1a643b087c10cbe)) (q (w 0x8e214fc47312b6 0x8e623988e70dee 0x1af2195c04d15cd 0x14342a787710cbe) (w 0xa7c4ef82390656 0xdd405380a10126 0x11cc430884f0bea 0x216433780230636))) (q (q (w 0x214404e83ef0dde 0x4f42fe8a248127 0x197432b826f0d8a 0x2840d589de8143) (w 0x29f4099884d041e 0x378423482af07fa 0x216447086830cae 0x21ac6cb850d10fa)) (q (w 0x218c2f885a102d6 0x21440498861109e 0xfbc29b88670636 0x15d4000809d08e6) (w 0x24e067802300ea 0xff2050c76310b1 0x145c293858f19e2 0x196432f8683188e)))) (q (q (q (w 0x1d444ef82610b8a 0x2841e2860703c6 0x24c06780750916 0x35040f886448127) (w 0x189447b85870b16 0x28634d8b051ab6 0x218443185b510f9 0x21442d188590142)) (q (w 0x33c049866d0f1a 0x200c5aa407580ea 0x24e3e487c50e82 0x19b40008ad31dbd) (w 0xdec53b40a190ce 0x11cc1a882830ef2 0x30ba067c31b0a92 0x6ae18d861f17ae))) (q (q (w 0x3743bc86970e85 0x83455983530e8e 0x118206ec721024a 0x11ac0958065042a) (w 0x33c10180dd109a 0x17ec2e681ab1db2 0x62c04e848b0956 0x15244308edf01d2)) (q (w 0x8cc03a80730636 0x1bdc3788d3d101a 0x23406488530156 0x442a80231e52) (w 0x217c05080751ade 0x17bc35f407390b2 0x1cc1e284db0062 0x1d424584ab10c2))))))))) (q (q (q (q (q (q (q (q (w 0x6fc3a340738046 0x3ca406482f08143 0x28c76f8075019f 0x3762a488530002) (w 0x174a106c3a91259 0x3b7c51f886701ba 0x1d42d480230002 0x28c2a480ce81bb)) (q (w 0x2154610885310ce 0x16a406e84db1622 0x1d424584ab00e6 0x442f80231dbe) (w 0x3b7c26c80de80e7 0x162c52f83fc819f 0x4bc782865f0cca 0x5f43148f230c8a))) (q (q (w 0x183410b866f11ee 0x17bc43185bf1a46 0x33c42c8edf0a56 0x1cc03a80230062) (w 0x181c0ab40dd8002 0x33c06e886104d2 0x1d424580730a56 0x1d2039c0011dbe)) (q (w 0x108c36c40cf8ba6 0x48c51184dd0b9e 0x220c4318f4307fa 0x1b6c2a4831b114a) (w 0x3ba442f886710c2 0x9b417789df02aa 0x195c32e8cf91bc2 0x122c345868514e6)))) (q (q (q (w 0x404e82a308e6 0x1d403980231262 0x12ac0b98859019e 0x1d403982a30916) (w 0xa8c2ba87308003 0x8e03a800100e6 0x2b942458d21023d 0x1cc151800114e6)) (q (w 0x1b12000c02300ea 0x189419c860f1752 0x316a011c69b1ab6 0x19d2039c5a51a6a) (w 0x1b6203acee9143e 0x199c30d82970626 0xe6c06285eb0bd2 0x22c446989f50962))) (q (q (w 0x6f2067c5490cfa 0x1a0a06ec9df166e 0x19f41e280df91be 0x33c3a9411f8002) (w 0x16fc162818104b6 0x55e33e8531141a 0xccc3698b751389 0x192c3f3884b1b96)) (q (w 0x14c475e85be82e7 0x255445787cc842b 0xf2454b4239828a 0x24344fa81630b06) (w 0x1d6c45880cf0e7a 0xb4c12d87530eb2 0x442d8157109e 0x5ca0abc549028a))))) (q (q (q (q (w 0x194c23c82570e0a 0x15240a285cd02ae 0x213c10a884c82af 0x219c0ab8123024a) (w 0x216c698802310be 0x214c428886110b2 0x2634000867d023e 0x210c0e3411f868e)) (q (w 0x2a8a0abc2390d8e 0x52c3ec42158906 0x19aa134ce9304b6 0xa0e2d288f70c0e) (w 0x181c69c8d7309b5 0x34c43d4429f91ee 0x19bc3038d39053e 0x181c0398940853f))) (q (q (w 0x146c29683fc855f 0x19bc4dd829e85df 0x4255811f10b6 0x2cc2418950823f) (w 0xcae2988ca485e3 0x47c42a86eb10ad 0x2a4401384a8823f 0x35dc42743ef8726)) (q (w 0x46421980888847 0x7c40de446180fa 0x13c46a08d5a83e3 0x19bc69844dd8b02) (w 0x17a44628a808a1b 0xccc36983130c36 0x19f42a480cf0c96 0x1d2a067c8d31162)))) (q (q (q (w 0x138228bc2c905ae 0x13862a684790d2a 0xb3616682dd0e95 0x2f9208fc5d3023d) (w 0x152449342dd85d6 0x149e346869b10ce 0x4295cd3110b5 0x29ec4fa45378cde)) (q (w 0x17a46e9839b04ea 0x2cac064816303d6 0x8cc2e68c51142a 0x108a13ac61b0636) (w 0x954211c2c505a6 0x218413a876112aa 0xccc36c861b18ce 0xc6c2a482330a4e))) (q (q (w 0x9d60c5800110b6 0x1c1412a82c51585 0x215c13a884b0466 0x14c417285808a4f) (w 0x2124486852709e2 0x216c42b854904ea 0x217c139898d0002 0x9d608f88530a6e)) (q (w 0x4f436384990b8d 0x71c12a8257058a 0x2f9c43085a511ee 0x16ec2cf8c5684af) (w 0x1b0c58d85fd0c52 0x19120abc14502ae 0x110c313884d045a 0x15f442783fd0242)))))) (q (q (q (q (q (w 0x14c428d852d0b02 0x17d40e3815709e2 0x1d643fb89bf10b2 0x214412b875b121a) (w 0x216c1198549164a 0xa7c43041578002 0x2c944df84ab04af 0x55c000885b04ea)) (q (w 0x214c08f853710be 0x2f9c12b415784ea 0x26fc0ab884b0e0a 0x12ac13a8b2510a2) (w 0x442d88530466 0xbbc6a04157823e 0x31c46ee83430c62 0x1a6c000885b0a82))) (q (q (w 0x9d629887d084af 0x9d4427812309b9 0x216c3ad890d1d2e 0x108c12a869b0002) (w 0x1a6c429823310ae 0x219c12b800110b6 0x47c29b885f02ae 0x47e0ab8867068a)) (q (w 0x195c32f868d1c19 0x1376107819a82af 0x16fa293c38f07f9 0x10ac5c241818302) (w 0x14de25a891b1036 0xcca2dac6ed1d01 0x14dc48d84b103da 0xe5c0028a868a6f)))) (q (q (q (w 0x181c3228dc90862 0x171e10b8f230c1a 0x64a2e7ce2d0335 0x27544c74193827e) (w 0x152418d8c51191a 0x22c446985368ba7 0x2ef40be85c68a6f 0x23dc26b866f1a46)) (q (w 0x171e29885bf0c52 0x14c417e87570655 0xd4c18b8b948657 0x1cec2e745fb86ae) (w 0x171c15345cf8efe 0x14da195ca730656 0x22c42a684791d62 0x1ba438880ae8b8f))) (q (q (w 0x19ae23d8e028c63 0x2d8a33ac12b1dd5 0x1a666e58583165e 0x18c4757847b0961) (w 0x58c4c989f48d7b 0x234c4d483330db2 0xc6c2a488b71162 0x37243f88af88667)) (q (w 0x6043f780cf0b3e 0x5ca0c0c5310b7e 0x1344fa81970e76 0x171c0b1892d0746) (w 0x173445880cf0a6e 0x373a067c2730a92 0x372c18e83170412 0xd4c1ab8b2f0b06))))) (q (q (q (q (w 0x48c06787770fb6 0x213c052809f05a6 0x21842fa81450302 0xa6c428829f10ae) (w 0x152442984ab1ade 0x47c04e850d10be 0x23dc26b88df10ce 0x33e539800110b6)) (q (w 0x8cc18d83331355 0x13845b2857c8303 0x38f43ad88f9121a 0x152407980eb01e2) (w 0xc840b289fe81d7 0x1c1471e82cd01e7 0x1bc407586990fce 0x22dc29b80c90dee))) (q (q (w 0x27c05282330a92 0x1f6c07a8e3c81d7 0xa7c43080eb0ea6 0x60442b8917164a) (w 0x21541958233109e 0x29cc46f84d7019e 0x214c2e684ab11ee 0x216c286885f0a92)) (q (w 0x219c08f809d0002 0x3ae283871a819f 0x350207acd09109d 0x1f8c27886c70376) (w 0x213c42b82d30246 0x356c19583450626 0x217c12b80230d36 0x33c08f809d0a1a)))) (q (q (q (w 0x8e429800110b6 0x2d02042c0790109 0x183c46140cf8192 0x47e36386cb0d3e) (w 0x38f20c0c9131c79 0x343465442578466 0xdfa14fc6070712 0x1cf44018be7014a)) (q (w 0x8cc3b0876512aa 0xcae2248e58859b 0x118408889b30231 0x73c321434580f6) (w 0x1542219c4330c1e 0x1a6c6a08c711956 0x11863368caf182a 0x146c103c20707f9))) (q (q (w 0x1282230cc1508c2 0x13863618c8b184a 0x1cec3828b7f17cd 0x5140e888ff0ff6) (w 0x7460b582330be2 0x22c471e865313e9 0x14de3fd87f10e0a 0xa3c14881631b79)) (q (w 0x84402786f0851f 0x3cc0e2831f0e8e 0x27fc0cb8db7019e 0x37e42f882cd03a2) (w 0x514119816b03ce 0x1fdc2fe8b70859b 0x18a43ac863f18ae 0xb1458d835f04a6))))))) (q (q (q (q (q (q (w 0x1fa43ee455194e6 0x113c62b857f0b3e 0xff442686270242 0xc9c278851b174e) (w 0x18d4306860f0d8e 0x14b428f45c78bfa 0x171c36586c50a36 0x19bc06f85f50aa2)) (q (w 0x15240a282cd10c6 0x4433884f10c2 0x37e4288233068e 0x47e09682fd023d) (w 0x25c06f82cd8a62 0x18fc21a83fc81bf 0x197c57e835f0c8e 0x14b434184990b86))) (q (q (w 0x181c44886850a36 0x2a5a06fc0df1a72 0x170a21acab90ffa 0x181c46d851f8932) (w 0x196c34084e08aa3 0x312429344e18cae 0x319c62e86270932 0x11722e3c8f70c0e)) (q (w 0x117653f827f0c9e 0x219a31ac51b07f9 0xc0419b464388c2 0x1a66150868a8d03) (w 0x126c65c86631e8d 0x1a640f7894b17ca 0x15420f7c2f70542 0x1a640f786850cb2)))) (q (q (q (w 0x96a0f7c8570542 0x10cc4e9449b9962 0x10ce31586791886 0x2ae2331c5551609) (w 0x15c4648469982d6 0x51c1bc85bc8d7f 0x2ae2365c5f50d83 0x22c44b884b51552)) (q (w 0xcd465546db8742 0x1dd412f88cc8dd3 0x2afc1898ee08dd7 0x34e432f8cd48deb) (w 0x181c62388db1282 0x30943308d168e3f 0x98c05e8c790d8e 0x148c27086828e43))) (q (q (w 0x10fa394c26b09aa 0x10fe29186eb08b2 0x34c2375c5230e41 0x1c862918c470cae) (w 0x3672398c30101b9 0xce23a1c73b02d6 0x1afc50847579442 0x87400d46bf9956)) (q (w 0x78428b401b836e 0x1dac18080dd1bc6 0x372c22284f109ee 0x37609185830b02) (w 0x1612180c5171bc5 0xd52283c4490a0e 0x1dc618c8763840a 0x14c26e43018602))))) (q (q (q (q (w 0x1b0c04e8d7489bb 0x2ec42742398472 0x1d8e18e87628eeb 0x21323c3c21d0379) (w 0x18c23c6c84f0242 0x13c5d247a98cd6 0x307c082404f828e 0x19ac73947738ee6)) (q (w 0x22c46c085828f6b 0x1ec00d47cd91a6 0xb5c10483568037 0x1f6677e86d28fa3) (w 0xdaa3f4c21d0689 0x5431847eb823a 0x202e0638e688ffb 0x2ae43a481eb1869))) (q (q (w 0x11ec743480d8d92 0x4c02a870b0dda 0xe8440f83cd07a6 0x160c1e484b480ab) (w 0xf9a40dc507060e 0x8c431481f8712 0x7060e08dda905b 0x1046208840d0b85)) (q (w 0x22c449f85d10969 0x21fe23d892c90d3 0xf8a440c48114c1 0x2a441c3ed007e) (w 0x117c1fe4885817a 0x3c742ee488788ae 0x227621d81169137 0x286a451c917126d)))) (q (q (q (w 0x21fa452c2d30246 0x1ffc44f84b516da 0xe842f882390f82 0x2db4028887e8473) (w 0xd240cd889f096a 0x1cec45889711c2a 0x5143fd87f10a6e 0x66e2a483a10be2)) (q (w 0x1f2430e8b4d1979 0x288c4fa8f3709ee 0xd2609185490742 0x10845ed84791699) (w 0x215a1a4c1230692 0x214c42f846101be 0xd1c13985a681bf 0xac4433442181be))) (q (q (w 0x216442f885110c6 0xd22210c0df0842 0x14b442783fd05a6 0x8e427885310a36) (w 0x1b042fe836f06e6 0x15240cd88ff0b7a 0x218443385a1028a 0x23320cdc5f30d52)) (q (w 0x66c43142398a62 0x37c230885f10a2 0x1ca442988590842 0x1604278868081bf) (w 0x19cc14786db0fb6 0x25244d38855047e 0x213c09186430a92 0x21440f7885f10c2)))))) (q (q (q (q (q (w 0x37c2e083a10496 0x10fa0cdc85910c6 0x37c26a826b0dd6 0x1c2449340df8336) (w 0x1f6c3bf88d306a6 0x393a0cdc31b0fce 0x27844fa8b690792 0x5cc22288b111a6)) (q (w 0x372c3bb877b0efe 0x66c06e8b2f0b06 0x48c2fa873103c2 0x3af433a40dd8a92) (w 0x234c53a833282e7 0x37427885810fb6 0x213c4d381230636 0x92c53985cd10c2))) (q (q (w 0x214442c85490046 0x217c06f80230b82 0x7bc01140dd8c86 0x37a06ec0df01ba) (w 0x94a06ec0dd0a1a 0x1cbc0a5870f058e 0x32477a81751ba6 0x1c144ff8b2b04fa)) (q (w 0x14d206fc2330e82 0x103c2c7817589ce 0x22e045810501fa 0x1fbc2f28a1f0379) (w 0x37ec32f86a10d46 0x66e19786251626 0xdd46d3865312c5 0x30820f7c1450bea)))) (q (q (q (w 0x2f419f4333899e 0xd262688c20867f 0x12421b9c627163d 0xb844f543c9937a) (w 0x59472944218a12 0x1f4c27e8630887f 0x160a273c6f10f46 0x5bc7b344fd824a)) (q (w 0x1240c2452d8642 0x1ada0c2c5e70bca 0x2a428782551332 0xb9c5f2453785c2) (w 0x2b5c472891d05cf 0x2a46478b1c8b4f 0x50c1bb895c8b83 0x19d61ba8b608c87))) (q (q (w 0x7562e281d51bfd 0x21e2668559010d 0x371a266c51d1101 0x2c7a340c2d90596) (w 0x12475a46b78cde 0xb7c3cf46c19d5a 0x1af63d486bc8db7 0x1bae0ad8b071521)) (q (w 0x1f8a384c4f507e9 0x9145f247298a12 0xa3a397cc6506d6 0x10346eb479f865a) (w 0x2f1434c47a987ee 0xe7c1e6487f9bea 0xa461cc331103 0xe11980a30156))))) (q (q (q (q (w 0x39ba214c4290e35 0x48462048c58146 0x18ac1e084c68243 0x19dc37186e50cc2) (w 0x10c621883c0918f 0x8cc3a981410eb1 0x23361528ae48283 0x165a46dc55b155d)) (q (w 0x14542cb48e3881e 0xab615683be8a2b 0x1ad2473c0d70805 0x132c25248f989f2) (w 0x246e03780fc9227 0x3492498c5531991 0x197c35086a300ea 0x3d1203acb050c4a))) (q (q (w 0x1ac4351c64b0c92 0x1de445c86b8926b 0xebe1d78bfc9273 0x294a49ec8b91da5) (w 0x1c0c12c864d0ca6 0x22e454d8e3c84b3 0x494184470392aa 0x24f64aa893c8613)) (q (w 0x123a2e0c2e10b81 0x240e48388af1206 0x161249fc66f151d 0xdca4a0c4490a0a) (w 0x75c6c349478772 0x2a2a0e6c1b7039a 0xe24687494982d6 0xb5450d494b9952)))) (q (q (q (w 0x113c5528308929b 0xfb644383ec92a3 0x256e0b583a108b9 0x244a4afc47f1225) (w 0x244e23f802b004e 0x2586297851d07f9 0x331a4b5c5a11b4d 0x120c5ff497b8a42)) (q (w 0x262e167843e9303 0x3fe07f82b70209 0x25aa0dcc1b917c9 0x159c29342b7828a) (w 0x263e28e84a292d7 0x16843ea816b12f1 0xde40a049798be2 0x25e61198e3d12f2))) (q (q (w 0x2ba24c9c649199d 0x1b524d5c64d0ca6 0x234c2738cc3085a 0x1ddc00a809f006a) (w 0x253450e8bf10a22 0x8cc4d68a9506a6 0x144616d831b0d1e 0x25361fb83fb0a75)) (q (w 0x2f02076c0ed0d69 0x2b242f649b38a92 0x36dc23d8cba938b 0x7f40de49d58476) (w 0x279e48687f893cb 0x1d040b58b3f1389 0x26ea4e2c5ed100e 0x119c60b4a038ce6)))))))) (q (q (q (q (q (q (w 0x21d62338874941b 0x354068c0d10015 0x1405f4487890e 0x1d044008a509423) (w 0x287e09b8af49437 0x34c2512c20f0331 0x2792135c26b09c2 0xad4323864503b6)) (q (w 0x18f410d863683b7 0x2796098836a89c3 0x315a2d7c5010b5d 0xb0251fc66d1602) (w 0x1a8c46542c18132 0x138627086469493 0x1b544258a1b1089 0xbe43148a409437))) (q (q (w 0x1fb445342f985d2 0x239410d82e88fdb 0x294651b812d149b 0xab2529c2c5174d) (w 0x169435b85e70092 0x28b235bc66f0bc6 0x1262f285e70092 0x197c2f2c6670e69)) (q (w 0x26604c86a68e6b 0x25ba52fc45f1899 0x3f210dc21b1636 0x19ec4a3496f81c6) (w 0x251e3048c5c8cf7 0x33cc1e04a618a4e 0x19fc2634a659872 0x1b041df467f81ae)))) (q (q (q (w 0x2d7461843bf9d5a 0x15ac33b89d28d83 0x1f6436b456b8c56 0x1f6609588e68daf) (w 0x239e2a584450af9 0x32824e9cded091d 0xec440f4a67877a 0x39543d1481f80ba)) (q (w 0x29ae2a4861d113e 0x2a538c20f1741 0x2566668cb5012a 0x1d2a533c0d514cd) (w 0x2450841eb83d6 0x29d628e8c2c9423 0x132c645809517a9 0xc6c660409588fe))) (q (q (w 0x1086347842094ef 0x1c1405489bd1431 0x26f63ee89070fce 0x128a15dc2bb03e1) (w 0x22e452b4a7b9ba2 0x105c1ca4a57915e 0x15243e64a7f804a 0xad40e781f08f9b)) (q (w 0x7c60918d4c839f 0xde423c8b6d14d5 0x308c2de889f096a 0x211445789c91002) (w 0xe842d085491086 0x42540c5ef1c6e 0xd423c8a6b06f2 0x227c36484b51846))))) (q (q (q (q (w 0xe8454085ef1572 0x272442188af0a92 0x168442288010f2e 0x29ae54288de8023) (w 0x8f22ebc9c90bae 0x5404682ab04ee 0x12443d586b504a2 0x11cc45485010752)) (q (w 0x152434788df0bb2 0x272442188b9120e 0x2a0642285d71002 0x8f22e8c5d114d5) (w 0x2341558277049a 0x12443d586b506fa 0x22a428083a90b7a 0x237c2ec8a8108e6))) (q (q (w 0x152434785d70ba2 0x210c45c88af120e 0x168442288011392 0xdf40788dba847b) (w 0x123c35a808d049a 0x14041d484910f56 0x17742398ac11152 0x210c45c890711be)) (q (w 0x243442288011392 0x16ca046c5a11092 0x23446f84730a02 0x241c2a4868f047a) (w 0x4600888431172 0x236293890b07f9 0x3c633e83bd0305 0x60e42d800110b9)))) (q (q (q (w 0x8f64f980a9105d 0x2842126c4730b81 0x120425284a10a3a 0x107420b8c5c84ef) (w 0x270c4e589268557 0x105e05a8884877b 0x1ae40f284050e35 0x2d645ad835706a6)) (q (w 0xfdc1fc857283cb 0x317468f8d5487f3 0x19dc46d45738c0e 0x160c27a8dce8b67) (w 0x1aca2decdcb0b02 0x71616c8351038a 0x109c30183790799 0x3b1c37845d18ed6))) (q (q (w 0x11ec38d85d1084e 0x303c25a84af08f2 0x1d343a38dc7102a 0x109e46988b10e96) (w 0x174645381ed181d 0x27ea2ebc7890925 0xc6c16d835111d2 0x19f607181168bb3)) (q (w 0x2482375c0bd0dd5 0xa944b644d389a6 0x1eae24289308f13 0x76a0cdc6790335) (w 0xb8411e41db839e 0xdfe119837e847b 0x1ea2201c12b0805 0xfdc1d747a9882a)))))) (q (q (q (q (w 0x20be1ba8902875f 0x256a15bc5f1056d 0x17c43a148858be6 0x1dce05d87728e87) (w 0x2542321c0ab0c85 0x17f468248db824a 0xdbc2468ed1127a 0x412474c2d51172)) (q (w 0x74e68c80ff03a6 0x1702331c6a10cc5 0xce459149039356 0x219c67f83fc8673) (w 0xce633c83389243 0x28a203ac56300e9 0x153436b4931930a 0x1b5e750881d07ea))) (q (q (w 0x2e02186c1b70619 0x1dfc280868f038a 0x254642188b91096 0x1f8a4adc4491cb5) (w 0xb541198d4707e2 0x123c00b8dbf0dee 0x1f7406480c7120e 0x11cc5608c0511de)) (q (w 0x2d5c0ca496d8a02 0x4c0078da6832b 0x79c4f681970282 0x5142d0823302d6) (w 0x26160598ce48027 0x29ca25bc29b096d 0x238c57849c38542 0x156441248e38aba)))) (q (q (w 0x14562ab85148ab3 0x165e2cb840f0b35 0x166e23988f50fad 0xefa412c4731c7d) (w 0x104c5fe43118622 0x1aec4ae43bf87c6 0x39428c84ee8d77 0x1d043bf818c91eb)) (q (w 0x272e20089ee831b 0xdf445887b51151 0x34f45f3895d0ea6 0x51411984730f6e) (w 0x27be1be81409153 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16979255381),(1,767548819398283230912360652806),(8,948327659004351385512732008535),(9,314468205850280745918492221481),(13,7674764365205163180177),(17,139103724535895),(20,8449626715836416032917),(24,761165517469425729),(33,1035941177416278159),(35,628940642682630724100044357767),(36,74357719596934551144153265),(39,31133566403654604560670725),(42,487341180580491557492088282619629269221392),(52,900812295524917382),(57,8707903660211597377704),(58,140203236532393),(63,68010157747887788702957702),(66,7674566190327542120583),(67,1013428127551529120),(69,343040685466027991641699281211697637982344),(70,1031448574113259726),(73,103669226418631032005124134),(74,122060556394709),(75,1581110),(76,42208100642526010719019357406294679707),(77,118209647976595),(80,217714912608302),(96,761165517469425716),(103,11437373169107428777991),(104,118207634522244),(108,7969961830873688367239),(110,9335079439123485098071),(111,71946534327728328561881216470743367720),(117,240188478467435059386320781341),(118,114852565098897933273899035),(119,314474552378751811843661570103),(120,1040455773166428295),(121,11437553313092724973609),(122,11806618822046659362876),(127,5111711971772587458231506138464396),(138,250093207855174734044971270217),(143,139102986444957),(144,12986944728737324965905),(160,93393320049403090404974596),(171,14094443002825301549118),(179,402911604487602814719810315675136176472068),(185,76473081477279882985767057),(186,9298167940976408625307),(187,222855504012178968679329153063),(192,250083535267882063511752671273),(193,16980295892),(194,74357719596934550942761128),(198,1072075721353374567144484053029),(199,12416524342),(200,99135754568056224505733137),(201,89462466222551896017911816),(202,6288279869069375453580677416796196),(205,140203236270263),(206,127006949040225),(213,38387195225417763256680495),(214,1139527816062607517),(218,99135754568058423864754184),(220,68915893008024212008738984),(221,864795044384989340),(224,51177306227248451100089599115793678342),(225,1148541064644821192),(226,114859759342613973703311405),(227,14094443002822684057694),(230,139653413183653),(231,12819341489),(232,3984960646211910934569),(233,5111711971772587440219856609452180),(234,8707894651362471116941),(236,123709957939360),(237,13960208573),(241,1139536614034833596),(242,63144820480369490933441471402379542560),(243,89767428043307229095829545),(244,13208337187768711503919),(245,1819515276245696551),(247,30528992889953937791459348),(248,4612235510914549817373),(251,113260906021007),(252,15839125671),(253,1035950524204638342),(255,17114341545),(256,7010555477762455486575),(259,140204712870092),(261,314467903544966805623409025044),(262,31133049908330788611571716),(264,2361444477154332344336),(266,7859114702455671259283),(268,106115355779217),(269,139103590424753),(271,1013416031379914917),(273,1720444883154198590),(279,8191178622027588354190),(284,9335115469570643828884),(286,68725181423645),(292,71333560125763489279221905),(294,4612077878327770497053),(295,59485062437019035182344139724971720708),(299,11363649245956488470569),(300,37782326446705681499455508),(302,29319919527919614859722784),(303,139104127500494),(308,762601591975086493424551100422),(309,9335079445721897410760),(314,1139548158973821085),(315,8080646798915438805127),(321,9335092958718527439016),(322,1499188),(323,107598124629397786098835497),(326,855785096552431766),(327,40877614983828106289944744062851145801),(329,9076626847213997645974),(330,13023869716791220813832),(332,14497013941),(335,9335083944373252595860),(340,1507454),(341,127008962617485),(342,68010194884595608055971974),(343,9335092958719802507432),(344,314467903397401870129397424169),(345,128150638163960843855085594),(347,31133566403653505653219348),(349,105015240130715),(351,1499317),(352,9076816015442857910427),(358,139102516682909),(366,139101174472881),(369,124825649627337671062511689),(370,85768417058849),(371,106115557138609),(372,106115557081245),(374,103915996954781),(375,139103053717710),(376,1139529467276009619),(377,106115221594257),(380,76170850058410522416906397),(384,122113313990048935858929693),(387,1783478785128718412),(388,11806353092076122742801),(389,1135012671898681500),(390,1135012671898640540),(391,1135011022027219100),(392,1148544913942167752),(401,4648867771589669011500),(402,869298094525046944),(403,12953575596),(404,140200686117036),(405,99135754586083817758990406),(409,17114603735),(411,12819292332),(412,140202632208556),(415,8449568153646822473861),(418,42207532655818064223487422742362464392),(420,17114521801),(421,38388006895679902000398401),(423,99438207415430458393681993),(428,12416639028),(441,1108012517295775942),(447,886454532439467932373360123908),(449,7969952819276588228756),(453,65289853509024612403519621),(454,1031448572972146821),(471,69823878770936528099729609),(474,9076770979996205916295),(478,314473645684364581773125361719),(479,68916926151808524284928198),(483,1130507972356915350),(484,102770058275970783923052564),(498,30830486416546749686530052),(501,8523413693780588937384),(502,981903479513055368),(503,8449626720235536687237),(504,1819489987813892140),(505,38386863053417298511839264),(506,224306412503116),(508,1144037465621446861),(513,8191178622027387027601),(520,125909249695949),(523,117110136283270),(528,38388006895683748143300637),(529,9335178518306226675765),(530,12101532538946816909380),(531,37728668508700704392638869975338438162888278786092),(532,28715308972093318854197292),(535,126941269766614630185615374),(536,1035942826683719814),(537,1148557007093473463),(538,255046176679795866753950859272),(543,17531453724441157293981700),(552,831925025839625061987854589985),(553,103064763508823717417771046),(554,125732122554547016065908743),(558,257522661221262924919569956886),(560,17114833109),(574,8818584118607547416748),(579,1040453574210543748),(589,1607818055877165076),(591,125359158239381),(603,106115154313373),(605,12953329692),(607,51509674085803495879067913687473897476),(609,9076770979996205637767),(610,7969952822025367224453),(614,140202431127709),(617,1013427028241260745),(622,89464347903048400192700433),(624,9372008965414309183681),(627,309513120224685469469543284740),(629,5071174397523272421231499501068471),(630,139103456428220),(637,9335178527113125241013),(638,12986944728737795022865),(643,12986944719391476154397),(646,15503990997),(648,38388006751547119590703133),(649,5132009246631676910779277793239209),(650,1013430327178862752),(651,1819489987679600669),(655,8707894651365222981845),(659,1031444175731146949),(661,16510623828),(662,314473646274736963223181254703),(665,139102986657980),(667,37783433354946639397535773),(668,1135030266232471708),(671,4021840609816753848364),(680,9335083949871079268536),(684,1013430876934693071),(687,140202833731774),(693,140204712845519),(697,9335092958719869878472),(699,38388006895667805359087654),(715,1013431976446238880),(717,31133049971391631775154196),(721,17114603721),(723,1013416031379955872),(727,37782510954693660795731988),(729,1148541614467752086),(730,49183545467196757096742478844696510468),(734,7139717694815128776633433838682144),(735,139102986289309),(736,4612068869479248314397),(739,1139537714687418465),(743,8782540869556344792471200375939080),(744,1720444885033271343),(745,38386973832963681350492182),(746,15503179876),(747,25692699239116721896062996),(748,38388006873149807222194205),(749,954875284611965065),(751,108202919607636518030991401),(752,1531274456545656883),(753,16510623945),(754,75566239417022981860630685),(756,130857387475110),(758,13208364209366676987945),(763,8707894651364350263464),(765,122113314269277611589181472),(770,11363433067675876753413),(778,4990064567660894311008860789604486),(779,139102046765213),(784,14631403599),(792,3099179116718851145732),(794,1139532216055480524),(801,25692699261630871540932613),(810,26297162171439285639913479),(817,140203236532443),(821,1540282755446136851),(826,107598382910852910686052425),(829,127008962699471),(830,8191210155471317213326),(831,999917328870719671),(832,314474552415622775944287592494),(844,108202661339699891323461673),(849,37178453918299661143810121),(851,5152356035464600899818151333830811),(859,71939609694280514199535776),(861,257522056684620191652699734036),(862,846779399838072838405339791364),(863,17114456236),(864,886458763716739102561779728391),(868,13208364209366677250121),(869,13134536697924534214661),(871,1639370194458026028),(875,123324527485177723525644364),(877,11363757328498919055401),(882,140203706269886),(883,125355601207437),(884,17114456257),(885,1031441425005715589),(886,216055242866692),(887,15503990985),(888,218254266122244),(889,1860020734655873062),(890,8377266582827395804328259190513686),(891,222652312633348),(892,3318039),(893,224851335888900),(894,126034501659974905484714052),(895,71335072920924164893999236),(896,4612100396326377136148),(897,126035128835757662777286697),(898,3547445),(899,14497095863),(900,15053106167432971141196),(902,213858904293420),(903,216057927548972),(905,3252501),(907,3252503),(908,140204511576257),(909,3320765255823988736044),(910,3350807),(911,139103590645928),(912,139103590686933),(913,2629917),(915,3350817),(916,309514329740751377404329721885),(917,8707894651362471190696),(919,4990042273254063587134293151121568),(920,139102986346670),(921,139101174489277),(922,8375691108658441494685),(925,3547433),(926,3481897),(927,257515709381291302889053274120),(928,3547447),(929,130879428305966674848686121),(930,213861052039244),(931,217707194990636),(932,216060075294796),(933,222105241501740),(934,224854020571180),(935,107598382910851807147368453),(936,1139536614034833592),(938,257522055762161382530610438152),(939,1148548760823390391),(942,2140029502323630850052),(943,1589806406750928928),(945,11806488200064071442464),(948,1950092727203282982),(949,222657145061452),(950,126035128804232467466305562),(951,11363577191111229612061),(952,11806208971389616332832),(953,4624934147632545862865663305187485),(954,117110136283164),(959,3547457),(960,216060880781411),(961,1769598),(962,257519336601526065335468851208),(963,102266461061265),(964,106114214822024),(966,85771571437601),(967,3252551),(971,3449161),(972,3481929),(973,3514697),(975,40877675831056917244956015904605003849),(976,218259904036963),(977,217709342736460),(978,224307217989731),(979,3252585),(980,9371981930071911170222),(981,9076811514592278274183),(982,3542180230654153293840),(984,38385793119740276307787796),(986,123625283051928447866822660),(987,28412966863738020437499911),(989,1148538315932745878),(991,140202833682589),(993,314474552673922235021151223861),(995,1544804499565822014),(997,1945622115810689074),(998,124834577955048838641868832),(999,126034354072493372836585513),(1000,11806208965891655467037),(1001,1783494178157273166),(1002,13134545706772720951337),(1003,12618036865013211799574),(1004,8191322743263783526545),(1007,257520848090887012944982867976),(1009,29319919527907518889558048),(1010,1031448024021803144),(1012,5152286701149666038394332898271368),(1013,869299194036617249),(1014,38388006882169101574660118),(1015,127008761110703),(1017,103916332499109),(1018,3449189),(1019,3481957),(1022,3099219652963989602310),(1024,3449191),(1025,3481959),(1029,1787976884513071108),(1030,7261414630130764430353781572075593),(1036,140204712845493),(1037,65803926046314127629115690897209737225),(1039,69218862422775455957721223),(1040,8486502191235465855176),(1041,107598198429891477224464425),(1042,12544240881519320178708),(1043,1148541614803321039),(1044,38386863152510234679238678),(1045,1139540462392541341),(1046,139100301344855),(1047,126034354072506568654004260),(1048,3136320334185749331972),(1050,15385147558010427047996),(1051,8458230325794783761826883509592132),(1055,1139536613296578748),(1056,1108012517093875847),(1076,124825465155388385798840342),(1077,31435871731117794429165575),(1079,1148553159809441949),(1081,127007486189734),(1082,139101979672721),(1083,7261914757906635710466344683380773),(1084,56494725369673081465992047972109565956),(1085,1873550777609060432),(1086,31133566511758590756855849),(1087,255046176679795871702692831273),(1088,99135754595081671299113028),(1089,972891882211803271),(1090,31133049917338539434254358),(1091,14631444681),(1096,1139546510780170408),(1098,99139628415836901037383697),(1099,257522661737839316826474324009),(1100,17113546824),(1101,2109625644049759195789689912344598),(1102,8191286723264065568922),(1103,12618036868861838114889),(1104,12618036870511105556559),(1105,17113284648),(1106,29318849481636657039179805),(1107,1720444885033271358),(1108,1012665480980766080012057485353),(1109,6383316631413488566420),(1110,1878069770868924493),(1111,3416421),(1112,3383639),(1113,314467903544966811121101479977),(1114,255044061059611549399232200712),(1115,3383607),(1116,3416445),(1117,37782916796576829731733536),(1118,37783433354953239219109968),(1119,38388006945224996063715360),(1120,37783433323428041827393568),(1121,886464203882927368394676707396),(1122,1787975784867209222),(1123,631418941461494533986939224198),(1124,309521885785499995704404811836),(1125,309521886043794948981476966473),(1126,123708548587689),(1127,140204713017564),(1128,1531274456680013844),(1129,3383679),(1130,314474552489432276284576596023),(1131,6936791011218812985484),(1132,7969952822025367494789),(1133,29319845655362830996938769),(1134,13208364209916567396422),(1135,14563311688),(1136,14563409992),(1137,1013428677844246688),(1138,106115490054304),(1139,12987079838376689000521),(1140,1032511208379248949119349596181),(1141,4095636601008770613294),(1142,69277554573364),(1143,29319919527919614859411478),(1144,3137889),(1145,38387453493361538668937248),(1146,9224385468831423414429),(1147,1892568),(1148,14020088513048997437500),(1149,14496997545),(1150,2941271),(1151,13134568225872583925796),(1152,1148519072331514006),(1153,4612172453921891459101),(1154,1148519072331612310),(1155,3416405),(1156,29319919527918515348176916),(1157,125909249663172),(1158,3514721),(1159,29319845686888028388589600),(1160,1445708813008764960),(1161,118211795525765),(1162,8523368657784919367830),(1163,12415664168),(1164,3449173),(1165,56825896815999337094086801),(1166,1013416031379914924),(1167,255044968012293734397450125334),(1168,981896882443124862),(1169,140204713017532),(1170,999917878962102407),(1171,14093884496543291547703),(1172,3137857),(1173,1013428676904665224),(1174,243207025469734916),(1175,2629943),(1176,1135037963283595461),(1177,387322213545590788),(1178,940872212773717115899065573449),(1179,2089144),(1180,1445724207111176252),(1181,1581239),(1182,15385147558008749203492),(1183,127007888842936),(1184,12987070831176427577376),(1185,15101255864),(1186,4686022490505305563183),(1187,127008962617540),(1188,11437445226701668032534),(1189,567041827846181653771925487748),(1190,1135030266232430748),(1191,8412688192242479177875),(1192,63644173409773129223439337436586975294),(1193,1843415),(1194,3416373),(1195,139101979771037),(1196,2793781),(1197,12986944723789791436832),(1198,25692699239112873404039188),(1199,118211795779732),(1200,121510330744989),(1201,257522057164249056065618214932),(1202,29319845709414273399390228),(1203,3514709),(1204,138544975421525),(1205,8449613206687674122437),(1206,2535541389237047044021054054072348),(1207,6936818032816577216652),(1208,3383655),(1209,2941285),(1210,1148517422460141725),(1211,139104194699472),(1212,255046176163273525740431646761),(1213,1013428677710028960),(1214,139103053660317),(1215,17114529976),(1216,972894630655205523),(1217,1144045712428294318),(1218,990910679572783251),(1219,8302007725051375820960),(1220,954875284611965063),(1221,2535452245765937192140834678652932),(1222,1040437079254139048),(1223,8080646798916378140820),(1224,7932928714643804045462),(1225,107599010185720359486521405),(1226,869295894495019144),(1227,19647332235249081842450464),(1228,3121461),(1229,3121509),(1230,37783433282875301464260644),(1231,14020097521897922011165),(1232,6490955448877272128760078288822332),(1233,38388007008281438160666684),(1234,314474552304843223513463930918),(1235,12415582260),(1236,11437553318590417354790),(1237,4612172453919945285661),(1238,38385793119740276106379296),(1239,38388006873149807692054560),(1240,257511175503540295367743766536),(1241,38388006895682650913603616),(1242,1031448573777617060),(1243,9076816018191838306482),(1244,37783433305389451108974621),(1245,16510525641),(1246,13023838211936069525533),(1247,15503892681),(1248,12416524340),(1249,15503728821),(1250,38387453520386983515840553),(1251,10921215642752396894246),(1252,3449175),(1253,30226466269133452689842180),(1254,1724930340168548422),(1255,257520848017045989606123896840),(1256,257520848090832965900962103304),(1257,6896247073412763711272389227724806),(1258,4501446954581060010003),(1259,38387896201690914952200230),(1260,109960826789897),(1261,3320765255821304053764),(1262,100617461989524),(1263,139100905971886),(1264,3449129),(1265,959382182504931349),(1266,869299194036617361),(1267,2924897),(1268,1724948484660625468),(1269,37783433305411993916112928),(1270,1387141674270367780),(1271,765078077844845233383405953065),(1272,13134635782615975370788),(1274,12618144956902162448454),(1275,139102919237789),(1276,139102919516317),(1277,1711437685778513980),(1278,1139536614974398628),(1279,1396149973036736550),(1280,139100905914525),(1281,14295834807),(1282,38387896215219308503482400),(1283,2695479),(1284,9076626847213997441172),(1285,9224412492627606724791),(1286,923334141616988300),(1287,3514711),(1288,98966516703367),(1289,89464348029142593159110694),(1290,11437553318590417379366),(1291,4612235510912603635741),(1292,12544222866021097578525),(1293,314473646274736963220564008998),(1294,19647332235247982129446932),(1295,869298094524833937),(1296,15973613741),(1297,38386973855493775927328800),(1298,89464347867006408832720904),(1299,1761493),(1300,1135037963283595468),(1301,972895731307806868),(1302,833265998501306502),(1303,1148517422661345425),(1304,37783433354935644885319712),(1305,28412966863738020437475350),(1306,1108005919353659542),(1307,106115221553309),(1308,12544240884268099321929),(1309,3121493),(1310,567044848352715553701045698645),(1311,1148548762366885985),(1312,1135037963283333292),(1313,9408839379524223475862),(1314,4095636594410358423596),(1315,14020088513049064480837),(1316,309517654655852345189689081929),(1317,1531305793096949828),(1318,869295895031840925),(1319,17114325164),(1320,12953518237),(1321,106115623952445),(1322,37783433354950489835978772),(1323,126035128867289459990233148),(1324,1148524020201070752),(1325,1711436584052219964),(1326,257520848017045989606124191776),(1327,125907840344240),(1328,8523427206229543993549),(1329,139103590695076),(1330,5172623584951930333818784113606856),(1331,1040450275608510599),(1332,828761849185280148),(1334,104465887043734),(1335,38388006895679902000422967),(1336,255046176052570540550318596104),(1337,1892536),(1338,8080633258976881049740),(1339,96718751479049957876768785),(1340,14430150840),(1341,990909030103941206),(1342,1013428677307343008),(1343,116561655931021),(1345,1148557009711120574),(1346,12618144956902162473030),(1348,945824577910268267328631742508),(1350,972894631594008597),(1351,135254226051256),(1353,1540278906014556182),(1354,38388006873149807557795872),(1356,62870636653085369849487502),(1358,29319919505397767626555414),(1359,7674624745369370738828),(1360,8449599696438547423365),(1363,2535603289261842402432283144724521),(1365,8117553784115428565140),(1366,12102005439999112716358),(1368,1148555360443678945),(1369,4685909893919564873760),(1370,4612235505416387600413),(1371,15973589168),(1372,13208332683068834390054),(1378,936844940499099784),(1381,127008962560166),(1382,1607853794636169276),(1383,9076811514592278274246),(1384,3468402264857574031380),(1387,869295895300382880),(1388,257522661627167870579594543126),(1390,74356280539203979342659716),(1391,38387490413869084560539692),(1392,124825428261900238379884582),(1393,1013428676904648840),(1394,15101141176),(1397,7121271975400449507485),(1398,139104999669869),(1399,1013431976446255264),(1401,1013428677844263072),(1403,8781474434586324025489),(1405,1013431976714281105),(1407,1873567272162672702),(1409,1022420481855627428),(1412,130856984846512),(1413,99135754491495030840434705),(1415,7674638256168252801159),(1417,140203236270257),(1418,116558702747783),(1419,1139534415078768788),(1420,125909249663177),(1421,139101174472878),(1424,1720444885033402430),(1425,1148553159809417388),(1426,15503728809),(1427,1148553159809286316),(1428,106115490054289),(1429,1396163717401862163),(1430,1531277205727518788),(1431,12987079838376621506589),(1432,58488607987598038720321357927275659296),(1434,1148557009710989532),(1436,108202698242201285109932073),(1437,8117540287063797440669),(1438,9335025395928627847325),(1442,140200686092433),(1443,1711436584052031547),(1444,115464222261428487545389103),(1445,13208422760010325221414),(1447,15237573608719084118071),(1449,1139542110049312935),(1453,1711436584052072507),(1454,13208337187768711176199),(1455,140204712902876),(1456,13134568226422474448964),(1460,7748194933777994114737284432904236),(1462,13208337187768912502791),(1463,905332389907144840),(1467,11806488233050628382752),(1468,99135754568059523376398344),(1470,871608923411475773052359835680),(1471,10920940888539839766533),(1475,14093884496543492988990),(1477,932341890627543180),(1478,127008023109777),(1480,4021840617514677665836),(1482,1819489987478298665),(1484,38387896201692564689485856),(1485,1531274456948449348),(1487,139101979844796),(1489,99135754586070623149162501),(1490,31133566403654604560826376),(1491,106115624304785),(1493,140203236368577),(1494,1108012517094449353),(1496,9335160513813724840124),(1497,869295894963937341),(1498,68916741670855888258367620),(1500,76170591772475986719899784),(1505,140203236507745),(1506,2941239),(1507,1616826354777866278),(1508,140204243140780),(1509,9408947485158680207517),(1510,1824027674583752780),(1511,1783495277937418316),(1512,4685896367176019271718),(1514,120960709206164),(1517,29319919527907518755242016),(1518,139101979713693),(1519,1148536114828992690),(1521,12987070831177568362525),(1523,11363649242107862130708),(1524,9076798001593969074199),(1525,1148553160883159163),(1526,16510361781),(1527,4624854909797813294788254985568404),(1528,19647332235249081641074710),(1529,1715907196182986784),(1530,7969930299079226695815),(1531,74357461319984127709347974),(1532,972888033719361671),(1533,972891882211819653),(1534,68916741666351189388239046),(1536,2576123542324171682469133957726216),(1539,1769687),(1540,1761481),(1541,1589840495638331486),(1543,1720444885033402462),(1544,1148553160883306641),(1545,1148556458747240655),(1546,140204712829133),(1547,936844940499099788),(1548,140204511772847),(1549,7859141737249454276765),(1550,6493974569610130817159),(1552,2089176),(1553,107599010100150317097787465),(1555,54504960150234700186573878032471719942),(1556,32946918275626545650696196),(1559,11437445232199360462895),(1563,7674638256168252850309),(1565,14020088513050138124341),(1566,1076486768202145926),(1567,14295834808),(1570,619044376919506660841263349906),(1571,139105000005852),(1573,3800421137435417001991),(1575,38388006895683748747452445),(1576,11437553318590417379350),(1577,62870636653085369849487496),(1578,125909249466541),(1579,130857387704417),(1582,129757876101316),(1583,127008961830981),(1584,12282159236),(1585,9076770979996407218326),(1587,130857387728993),(1588,4575283472122610548773),(1589,272378244514564324466885181462),(1590,12654934865557425012774),(1591,14430052536),(1594,1507382),(1595,15200585535083281694728),(1597,129757473218736),(1598,7261360160767892008836136314413060),(1599,12544240884268099248148),(1600,4612122917624860639254),(1602,1013431976379097248),(1603,1126026915805282482),(1604,1387141674270367764),(1605,990910679573217413),(1608,17114579119),(1610,1013431976714756297),(1611,8117540287063193264261),(1614,14020097521897586565149),(1617,8449626707038980866180),(1618,1139540462862344349),(1620,8449581680390569533588),(1621,17114456254),(1625,9076770979996205965462),(1626,122060220833942),(1627,36875853429412795251048468),(1628,869298094323679380),(1631,972894631594926228),(1632,11806353092076256960529),(1633,14093884498192558989367),(1634,15385134050509878386741),(1637,999917878962151559),(1641,17114652898),(1645,13245334237813953413158),(1646,115457101809195093984813111),(1647,972891332455989384),(1648,1130525566757953671),(1649,9408852908468806017232),(1651,1071986467646464175),(1652,127008962543780),(1654,1008923977697968213),(1655,19647332203721134262427668),(1658,2695489),(1659,8523427204579471048872),(1661,140204712960188),(1662,7563957791726800871560),(1665,8117436690524915581076),(1668,11806353092076257116189),(1671,8449559153044570308740),(1672,11812053073),(1673,140204712960220),(1674,126035018141776923609833493),(1676,98967322140813),(1677,1148518522240155798),(1678,8449626718586067517589),(1681,9335115477817450897565),(1685,314474552710761667876400570416),(1687,38386715538020300621275180),(1688,16510623957),(1693,38388006954232195318456352),(1694,1842018980395655174),(1695,15385147560759206117436),(1697,14020088513049064284205),(1699,15385147558008279416877),(1700,12027736547755672788998),(1701,31133566520765789206003734),(1703,107598235323386772274618404),(1705,140204712763580),(1708,1139536614974202029),(1710,140200484135007),(1711,11364027570865779941396),(1713,15237506058024618049574),(1714,14093884498193632993367),(1715,12544348973408069525524),(1716,12986944727637813633041),(1717,17114505417),(1719,1499305),(1727,1013430876733251744),(1731,1144044063160664238),(1736,15838601265),(1737,17114341557),(1738,17114652856),(1741,8302007725051845279901),(1745,29319882602901320300142598),(1747,257522057164172478927826354196),(1749,108202919607636519910301769),(1752,255046176679795867854066466838),(1755,1396163716931960851),(1756,15385147574503101579341),(1757,1918587496001439842308),(1759,26296165952668867930267652),(1760,1013431975707672733),(1761,14020088513049064382509),(1762,93702007797182400056147986),(1764,1022438075987951764),(1768,14564368470),(1770,14563328084),(1774,140204713033950),(1778,85770296336469),(1780,8744747577974843482260),(1782,27203967239142594794635270),(1784,963883583378350217),(1785,127008761045089),(1786,11437445230550093045801),(1788,38387195256937462955900969),(1789,1148555359906750654),(1790,954875284611965077),(1791,8707894651362471149736),(1792,15385134050510213890067),(1794,819750800968704151),(1796,56494056017969720086927536568496480277),(1799,1013429226996031622),(1801,1842007985816510510),(1802,124826276812127629019258942),(1803,97020982960991158001016894),(1804,31131795439656287464644612),(1805,1769655),(1806,179771359150084),(1809,1139548160047980757),(1810,74659618924862195027583140),(1811,3136189716049103593478),(1812,1013427027637223560),(1813,1035941177416278183),(1816,15237506057474727665705),(1817,2576175538225075449395465706487852),(1818,886468435344661454830715985993),(1819,314474552969101674194794111049),(1820,12987079838376689066064),(1821,1531274456680013892),(1822,11363649245956354228265),(1823,12544240880419607224340),(1824,1387177408666705956),(1825,1396149973305188390),(1826,14093884496543895789647),(1827,1531292598890307652),(1828,12544348975607361216585),(1829,12618144960200965808201),(1832,107598235323386772274356229),(1835,1711436585125765173),(1838,1819524072808636460),(1839,15385147574503235821645),(1840,309517956776577237111638802478),(1843,1022569908321486752808014635049),(1846,881516070503235680685217357860),(1850,115465033918169381509677135),(1851,4665484110048257434146167671890056),(1854,14020088513049668362285),(1858,123709890871453),(1860,1711436585125814331),(1861,14093884496544365289527),(1862,15053106165233746616398),(1863,93091014645392451370721300),(1864,135805055565988),(1870,10920940892388331790341),(1871,11363487112520941248532),(1874,89464532510089730620424200),(1879,243207025671061508),(1883,99135754523020228232028167),(1889,31133566511758590756855830),(1896,14020088505352482988085),(1897,114859316620739711664037924),(1899,8301989711202689261700),(1900,1819489987679658030),(1901,12617964804669790674951),(1902,13134550211474074664996),(1903,98966516178965),(1905,1148519072331612183),(1906,1013408883010084885),(1908,12483698857),(1910,14315123785353289572356),(1911,99515802632220),(1920,126034354081518715711144013),(1921,11363685274753373192237),(1925,1013415480079679516),(1929,9372022476213258363054),(1930,123710025089228),(1935,100615448477828),(1936,314465485176778209904411656236),(1937,1108012517094187174),(1939,1062963875161702575),(1940,38386973832974677137874966),(1952,125907840344228),(1961,37782068178780599597047837),(1962,1724930340168572998),(1963,314474552120465865215484370999),(1965,69521204585161854402232454)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2754677 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b624f9c6251821 0x26c2535c3a90192 0x189451f49b1841e 0x1a842b486e2947f) (w 0x11d423b8dec9503 0x2642543c4950922 0x193c51c4991847e 0x3712545cc230a16)) (q (w 0x11dc1fa8d2f0e3a 0xd5a38ec65308ea 0x82416c86011272 0x77420e86189273) (w 0x10762a485d083bb 0x232a1dbc3b717e9 0x2de22e8c5ff0a16 0xaec08148cb873a))) (q (q (w 0x22c4549827c8577 0x89c3c34a91916e 0x15762ae85948f0f 0x29da2ecc50f0bb1) (w 0x26d2549c84b0efe 0x7e3328d0f003e 0xb641048bf31cf9 0x1d8c494841c952f)) (q (w 0x1df448687cc9253 0x1424487477d8eee 0x2fda487c12305b6 0x38ea420cdf11082) (w 0x2a4c66e4a9b8a02 0x2a8e305863e9527 0x256a552c31b1a11 0x370c72e4aa98fba)))) (q (q (q (w 0x1a3c42189511172 0x15bc5e149519026 0x2aa64568aa8955f 0x2976222839f14b9) (w 0x2f0a4cdc99b16c1 0x1bc54f4abb8a82 0x2af60288ba2953f 0x161255fc4450b05)) (q (w 0x79628482db03ca 0x14142be84050d61 0x1c7638e8a389583 0x193c13f8be90bb9) (w 0x1c3213fc65308e2 0x14143a44ac38632 0x2b1e27a88ea8e93 0x6220f2c12303c9))) (q (q (w 0x10ec0214ac9807a 0xd9c173836a8087 0xbdc10d81b885cf 0x1a3c4dc41b98452) (w 0x1d0439d81948437 0x2a4644419582ca 0xbde17b88529373 0x16e2203c407148d)) (q (w 0x169462a4a4786f2 0x2c0c68e827095a7 0x129c26b839695ab 0x147455544a78946) (w 0x77e09e81de9557 0x636382818d13d9 0xb9a51bca4d146d 0x214c1508ad7064e))))) (q (q (q (q (w 0x2f9c4f782b685cf 0xa9463742b78466 0x2936280849093df 0x1f5205cc0b90989) (w 0x7d43f944c586de 0x76c1f089950f12 0x1a2c1b5836d056a 0x268a0edc2a50452)) (q (w 0x9c65141f58d1e 0x135c1c48ca9136a 0x191c0fe8f12856b 0x1c620fec35b0c7e) (w 0x182c6c3436d8ade 0xcc61ad83270662 0x1caa17cc35f05f1 0x7f41b4435b8c76))) (q (q (w 0x4c2fe8203058a 0x219c2f881d11bf2 0x21444df8d6b10c6 0x1c1c42a868b03b6) (w 0x1b6c4cc8d4283fb 0xdbc0a1895c87c3 0x202c00680ab1946 0x28cc18f83e10e8e)) (q (w 0x11cc28089d7128a 0x21940b5868f0a92 0x2244431886710ba 0x23dc61086590ce2) (w 0x8cc428824b0d06 0x1812006c93b10aa 0x2b443de880b0e0a 0x1edc28088c51ace)))) (q (q (q (w 0x180a302c23308e6 0x14044848a55080a 0x397c202887a8c77 0x21e2395c5010c06) (w 0x20e4223844d1232 0x22fc35888bd024e 0x18ec05180ab0e56 0x1edc30287251022)) (q (w 0x1704347854907c2 0x1136280823308e6 0x297c485835f0e69 0x2a0437483fd070a) (w 0x219c49b866d066a 0x21942e0884f089a 0x134442e818308e6 0x21441a3848b001a))) (q (q (w 0x218449d88550466 0x3642c81db05ce 0x1a0c32c865b0569 0x218400688df10b6) (w 0x21640ed82e70496 0x237c0fe885a801b 0x1ffc1bf435f90b2 0x79c3478cc50156)) (q (w 0x11cc43285a1056e 0x21740c1886310ce 0x122c338866f0cda 0x2ac18f81668c0b) (w 0xadc0f389d713aa 0x5140b585a10be2 0x181434141678466 0x76c428870710aa)))))) (q (q (q (q (q (w 0x1f2a302c35f10b2 0x38f419186ad032a 0x225c30080ab0282 0x16842f881d1056e) (w 0x5061198473028a 0x138c27481dd0205 0x2f0c17c89210c7e 0x18945d58b131b2a)) (q (w 0x1704427814110c6 0x76c42883470466 0x50643384730b52 0x66c197830f0e5d) (w 0x19b414d84b7064a 0x66c0a088548337 0x5060ed824b10ce 0x35242158c0b1c71))) (q (q (w 0x1e440b387c30756 0x8cc45483e10f6e 0x1524347850108e6 0x3b7c162825882cf) (w 0x215414d84b7064a 0x2194280814102ce 0x1814268885d0306 0x340a2835f0916)) (q (w 0x92c42c81db10a2 0x16ac3aa400d85ce 0xb8429b8203196e 0x12c4278edf0c8e) (w 0xff457185290832 0x16a41df8437130e 0x11a42ce84e30496 0xff20a0c85b0466)))) (q (q (q (w 0x17dc304819b94fa 0x50443085e30cb2 0x60c23988650d1e 0x138c428824b10b6) (w 0x21740ec84690b3a 0x196c15a88608283 0x92c4dd81fd0cb2 0xff420c84e083b7)) (q (w 0x1b340a080870dde 0x1674271870710aa 0x23340ed81d908d2 0x217c42c88e10f06) (w 0x7ec01f8ae2810f 0x21a0a0c469130e 0x14da006c2e7001a 0x15242d740878bfa))) (q (q (w 0x26cc5d98a0483b7 0x7fc43385490d1e 0x21740c188650a02 0x30fc4f7885f10b6) (w 0x47446682a50452 0x7b401b875c83fb 0x2ac50282df059e 0x26cc69d88ef0146)) (q (w 0x15240ed8a230d1e 0xaa40f6c50108e6 0x238442e818310ca 0x30fc345885b09a2) (w 0x170425d41ff90b2 0x35ac42d84730466 0xa961a4886684b3 0x21740c1825910c9))))) (q (q (q (q (w 0x9664338d6b054a 0x213a152c44d10bd 0x21e09d8c7b010e 0x21c42f81670549) (w 0x1a3c1198851068e 0xd8c14d885504b2 0x216408e81fd03fe 0xb8425d4087801a)) (q (w 0xad443085f10026 0x26ec43186590cb6 0x92c043885b137e 0xa6c42a825910a2) (w 0x216408e81fd03fe 0x2bb40e84087801a 0x20fc4dd88610cae 0x21c4328183105a))) (q (q (w 0xd84428824b0956 0x7f40ff829b10aa 0x21e006811d10b2 0x21640438c0910b9) (w 0x2741628cb8810f 0x219428081db1366 0x60c47088670cba 0x364c5f6885d10b6)) (q (w 0x21646378c3f0d16 0x47404388530542 0x155c47a400d801a 0x59e00a86bc810f) (w 0xf8a0edc4091851 0x202c25941fd8762 0x96611b8e0083ff 0x1862152c4190c31)))) (q (q (q (w 0x154c64a42b5836e 0xb862828e32856f 0xb9e61d899904b5 0x1c7a157c573055d) (w 0x124322430f8ae6 0xc960158ed68647 0xc3a197c18f14e5 0x17ea187c5c70506)) (q (w 0x74a1afc7631db2 0x4ac2e185c5093a 0x1ad442685fd09e2 0x22e442783091876) (w 0x212c42181f10efe 0x219c3478d650a92 0x214c16a834710a2 0x35920e9cdd510b6))) (q (q (w 0x315c30d886713d2 0x214c16a85a519a6 0x22a1b0c501057e 0x171403981d500d2) (w 0x159c1fe40698b4a 0x182c30487d900e7 0x236c426812b00d2 0x217426880f110b2)) (q (w 0xd6c3138851109e 0x1c0404e823d0916 0xd8442982d50a02 0xafc30d8cd303a6) (w 0x21942d28c571ade 0x35bc187406991ee 0x1a642a82bf00d2 0x22e15f8d6f055d))))))) (q (q (q (q (q (q (w 0x2154034893b10ad 0x3c61c883fc80d3 0x1c7c141851f0115 0xafc2d2860711ee) (w 0x74e26a885e8117 0xb9a0eac9991875 0x22741b942838d1e 0x38c07f8e850b0e)) (q (w 0x11cc481886d1e16 0x38e429888d111e 0x19f41fe843b06e5 0x1a9427542af8a32) (w 0xabc185853d05cf 0xafc2d285910b0e 0x21c476f8282855f 0x3fa141c85305aa))) (q (q (w 0x26ac29b430f825e 0x1a3442d88530506 0xabc187830b09d6 0x217c267833701c6) (w 0x4f468c8027037a 0x328c48585fd0c16 0xafc3378c5d19d2 0x16943f78cd31276)) (q (w 0x38e0e9808b10ca 0xa0e2e283250bed 0x163c2c986390d6d 0xa2417342af899e) (w 0xc2c21e85eb07fa 0x3fc2cc86b7055a 0x1415f85a50cde 0xab6097830a81ff)))) (q (q (q (w 0x10ec2f3828b0235 0xaf407883730c4e 0x19bc2d282c10d4a 0xfec7078aca81e3) (w 0x321c16184890512 0x3fc2c682ad01e2 0x37f453f8a730116 0xe540028007048a)) (q (w 0x6f416082af0c12 0x1fbc15f82830c16 0x19bc2d284cf09b2 0x1a942728c8681e3) (w 0x282c15c80fc81ff 0x164407f84890a7a 0x91400382c101e2 0x18240de8dfd072a))) (q (q (w 0x133c53f82830c16 0x1fbc15f866f09b2 0x74c42f808b0b4a 0x215447b80e31276) (w 0x1e42a8d6f00d2 0x215a034c4650b39 0xb643a6408b8536 0x1fdc2808e6c81c7)) (q (w 0x3c63ad89670eb2 0x3fe0f7864f0d75 0x37ea08dc6651229 0x74e66986250cbe) (w 0x334c312865f1561 0x13c42fe89a08507 0x1de441e89fb1876 0x1a3c23489550e0a))))) (q (q (q (q (w 0x254c0c1428985aa 0x39d469e86d68517 0x11cc75b85d10bae 0x1734347895310ba) (w 0x210c3e08795028a 0xa2c43282d50f9e 0x216c1ba85f50116 0x2144003886110a6)) (q (w 0x217c15f866f1a62 0x1d5a156ca73053a 0x197c36f86e10b16 0x19bc6108cd30c4a) (w 0x3b7c7728d9a855f 0x11a41d7828904b6 0x219c15688e110b2 0xa2c43282d5055e))) (q (q (w 0x218442d808b028a 0x19bc698800710a2 0xa7442f82bf10a6 0xa1a156c85514e6) (w 0x452157c8390fea 0x309a15cc4730a92 0x2f3c02687990f1e 0x4543c287b90a96)) (q (w 0xdd42fa85d1091e 0x45628082b90d1e 0x1f342c088c1158d 0x1a3c2a48d65083a) (w 0x20ec486883311a6 0xad615a86408573 0xb0e2f4819f156d 0x21340b98b8d12f9)))) (q (q (q (w 0x3b7c3fc879b0322 0x167c0f78287013a 0x5ce1ba85f510a6 0xdd42fa814501fd) (w 0x3fc30b8ede81ff 0x5cc62b87ef0c4e 0xcbc156885110c2 0x1c42a82bf10a6)) (q (w 0x23dc265886510b6 0x8c42e417390b2 0x29020f7c855057e 0x219216cc1b7043a) (w 0x28fa0b9c17303de 0x60c43241ef8682 0x5cc4dd84d105cf 0x1ad20b9c8f70cde))) (q (q (w 0x38f43268651055e 0x21642fa837501e2 0x51428084d105aa 0x21846ea885d0116) (w 0xcbc156800710a2 0x214c0b98a7311ee 0x206a157c855057e 0x1bc42da8eaf0246)) (q (w 0x20e43fa86cb0c62 0x1ce43e087dd08aa 0x96c2fa893d0d6a 0x194c328864d028a) (w 0xc2e16a8e3d046e 0x1dc30d8797085d 0xc1c62b84451196 0x1c4c6e487450e1a)))))) (q (q (q (q (q (w 0x180402683a30e22 0x16ec31880af06de 0x39042fa86cb050e 0x19440a2825b013a) (w 0x13c416a8e3d046e 0xc2c27a85090a0a 0x15d41e284db0916 0x1c430808b0956)) (q (w 0x29cc157832f10a2 0x215415f885311ee 0x1de15681730b9a 0x2dfc55e820502ed) (w 0x1e6c22a86311d3a 0x1fec3fc88af0e76 0x141428484f500ee 0x38f432982370616))) (q (q (w 0xb540a285cd04b6 0x5cc15f88530116 0x214400388610bea 0xf1426d848b065e) (w 0xabc25582ad0aea 0x1de47b885514e6 0x5c1ea82031a21 0x17d40078e9d0e9e)) (q (w 0x21540f782ac815f 0x2a241ce842682ef 0x2b0418b8b491cfa 0x1a3c2a488a70d66) (w 0x1de441e817710ce 0x1c144698799121a 0x1d4c3ac875b12aa 0xabc2e685f500ee)))) (q (q (q (w 0x1c430832f10a2 0x29cc04582d5055a 0x5cc42a82bf10a6 0x12c401b83e480ef) (w 0x219c2a487c31cea 0x2ac3e0884302ee 0x11cc380893d0146 0xb5403b88df0a02)) (q (w 0x2144430808b028a 0x214c15680070b9a 0x29cc47b832f057e 0x1e157817310aa) (w 0x17a201bc9611915 0x258203bc6270772 0x2e464b8665175a 0x5ce1518a728173))) (q (q (w 0x5de0008d6710c9 0x328a0bac17501f9 0xaac07e41ef872a 0x2d3c36d874a850f) (w 0x1fec3f88705032a 0x5142fa82331a9e 0x90c05a826e832b 0x11fc26584a08557)) (q (w 0xabe01b8bb4855b 0x2ada15fc2d51911 0x15c419d83fd1dd2 0x18945e18a3f0ad2) (w 0x213c17287288617 0x3241d184b4861f 0x9540648166864b 0x1c144e48c5104a6))))) (q (q (q (q (w 0x313c42588450e82 0x219c2a4831b19ba 0xb5400382330616 0x62c48b82a310a6) (w 0x261429783fc82cf 0xdc243800b0ace 0x58c4278a6700ee 0x1a3c18d8577142e)) (q (w 0x375423f8c2110ce 0x216c003816710ba 0xa8c429818b122e 0x23dc0118dd0806f) (w 0xa8c42d803710ca 0x179c30d8e8a806f 0x2694419816311a6 0x217a0b3c68f13f6))) (q (q (w 0x29cc42d80370a1a 0x11c2a083bc806f 0x9cc2f58f230736 0x210c5a480de808f) (w 0x8cc66287cb0ef2 0xc6c34782d508e6 0x16ac0ea89ec81bf 0xb5434780df0b5a)) (q (w 0x153c4218cc281bf 0x59c3c087d3198a 0x17e42d288090f4e 0x219c34780df10c2) (w 0x215c01882d500ea 0x8cc0c5866f0b9a 0x11cc003817310a6 0x217c592885d006e)))) (q (q (q (w 0xc601b848b05ce 0x235403ac30b10cd 0xe01a800281bf 0x241c7948e091acd) (w 0x337446a884305aa 0x1d40b3c50108e6 0x2c9442b800701d2 0x122c0c1886510ba)) (q (w 0x37a03ac031006e 0x140403a884f05b6 0x215c0c1885d10ca 0x122c0038b250062) (w 0x27e41fe4031806e 0x16fc306817d00ee 0x213c03ac0311a46 0xdc280850310ca))) (q (q (w 0x254c01840df89e2 0x37e06f885f01d3 0x20f43a0800318a1 0xb5418d857713f6) (w 0x9f4001827a82fb 0x2abc43340038466 0x3a442f817d03ab 0x214c06f82d50e02)) (q (w 0xdc01884ab02e6 0x1d0400140e9800e 0xb9e26788f68547 0x116c4868d691099) (w 0x67c50a86450ece 0x1c03b862702c6 0x1a1406f817310a6 0x217c60488590cde)))))))) (q (q (q (q (q (q (q (w 0x1d206fc03105ce 0x3b7c677407592fa 0x37c03a884f05ca 0x214c01b82330636) (w 0xb9c42f800702e6 0xde01880e910ca 0x12e42b282c307f9 0x219c3128bc30ad6)) (q (w 0x217c34288f7006e 0x19bc074886505ce 0x245c53940318062 0x217a018c18b0062) (w 0xc8a01bc8f7099e 0x14a42c783fd0c4e 0xbe404c81010a32 0x6542cf8cd3146e))) (q (q (w 0x28c76f86f70276 0x3fc3218655013a 0x19bc5f688530466 0x16a424586a904e6) (w 0x11cc003803110a2 0xdc47b88e110ba 0x1f4c543407590be 0x33143d287a11a7a)) (q (w 0x163c35b40df920e 0x1c139866f0646 0x3a647b8a730b4a 0xba4061828703dd) (w 0x18543148009000a 0x213c09d809901d2 0x1aa413984730b82 0x19bc2d280310916)))) (q (q (q (w 0x214c11983c50622 0x218442e8bed000e 0xdc42f8075001a 0x14ac42f40378cde) (w 0xde337803700eb 0x217c03a848b0515 0xde337803710ca 0x22e441a8c5f0d71)) (q (w 0x23ac0d88b9080eb 0x39d474586b309f2 0x234c45c80751cbe 0x17343bb87791162) (w 0x1a3c23980070b52 0x18544208b0e8133 0x2134074846d0c4e 0xd4c101820f023a))) (q (q (w 0x9cc337809906a2 0x2174377803110a2 0x219c003831b12a6 0x311204cc5a519a6) (w 0x44c0888557057a 0x9041608e050082 0x18540de8009008e 0x213c09780e90c52)) (q (w 0x1a3c569809905b6 0x1bbc42e8867054e 0x16944a98cd314e6 0x215c00382730cde) (w 0x217c286885b0062 0x36ea004c865006e 0x209476d86af0e9e 0x22bc4e48b2b1472))))) (q (q (q (q (w 0x210c4228741120e 0x1062fa84731096 0x197c332808707f9 0x784514818508b2) (w 0x186c2a086811b82 0x4bc0208e8b114e 0x9cc18d868f0ba2 0x213c16a886110a2)) (q (w 0x106239886505b6 0x18f451081dd0575 0x118c55b85290b1a 0x197c1fe86e10dbe) (w 0x334c3128c130cc6 0x10443340478cde 0x23dc42e88e1008e 0xb1416d884f12a6))) (q (q (w 0x215c01880070cde 0x219401b850d10b6 0xd42020c85f0012 0x21341078b0b19ea) (w 0x2092023c44308da 0x27243cb87b5015e 0xfd439d8907115e 0xe744258843108a)) (q (w 0x15041de8cc31052 0x213c09780470b32 0x2324278850f09f2 0x17d41ba84730ba2) (w 0x217c26788e110ba 0x219a023c68f0636 0x10447b80470506 0xc442880070cde)))) (q (q (q (w 0x217c286885b10ae 0x244308865006e 0x24286828a8013 0x604301400990be) (w 0x23ac40981b1040a 0x137c205842d0ed6 0x27ec3598cc30daa 0x1a3c0c6883d1096)) (q (w 0x290201bc2d50466 0x1060248185036e 0x1e52023c2df1315 0x8a024c191105e) (w 0x340a011c66f17da 0x267c42786a705d2 0x125c6b288431172 0x214c4338499093a))) (q (q (w 0x2fb41888ca30c52 0x1854002802310ca 0x19bc2d28c670c36 0x215c018800704e6) (w 0x23dc00484ab078a 0x357c05786bc8047 0x1c1445789c90f2e 0x212c42188450e76)) (q (w 0x1042f283688133 0x71c453861b0626 0xc4139866f1aca 0x242a48865000e) (w 0x10642b812d05f2 0x212c04c8741019d 0x152410d884f0082 0xf1406e88650012)))))) (q (q (q (q (q (w 0x214c0a280070466 0xc4428802310c2 0x28fa011c85b14e6 0x240118867066a) (w 0x8e42b89c310ae 0x136c4328a6f0f05 0x12ac011848b0002 0xf140048575000e)) (q (w 0x14243ba8a7a8047 0x10642e847f09e2 0x4040818d190051 0x11c401a80de8053) (w 0x1a9c13e89ff11ce 0x21240148741121a 0xc4c36a884b1086 0x213c174812d06d2))) (q (q (w 0x219c3478501047a 0x334c30d862910ca 0x1694633835b0e3e 0xc413985cd0b52) (w 0x19bc5f688530466 0x215c513885b000e 0x241e2802310ba 0x6441088a128053)) (q (w 0x1ce43ca804701e6 0x20bc12b8e410ec2 0x1a3c28080f107c2 0xdd40a285f50466) (w 0x26607f80ab0146 0x16fc276819d1e45 0x2be33782fd1762 0xd741948de90c7d)))) (q (q (q (w 0x74c6ca86251626 0x2bc432809910ce 0x218407f809d1dbe 0x2fb442988510052) (w 0x216c00380310cde 0x8c42e8857144e 0x159429a40298012 0x18945898bc3156e)) (q (w 0x11a057ca270aea 0x2a1a023c0a30156 0x27fc02388e702d2 0x1d044838075121a) (w 0x1b5442588431092 0x4b417483690626 0x319c1ad861b0c52 0x26434788610b4a))) (q (q (w 0x219429c80af10ce 0x1c01888510aea 0x2174513885b0012 0x215c5f688530046) (w 0x11e01484f10cde 0x8b403ac45b0c89 0x25f40c88627109a 0xdd44178edf0f2a)) (q (w 0x21842fa814501fe 0xa427880470ae6 0x2fb44298a2710b6 0x19bc1e2802310ba) (w 0x215c01888510012 0x263a011c857001a 0x372462b40298902 0x295c31984f106de))))) (q (q (q (q (w 0x2416282ed0d72 0xb62023c8b90176 0x16a435482ed0c52 0x189c22d8a288133) (w 0x1dcc555852f07fa 0x213417280310176 0x2be0118009024a 0x30e28084731491)) (q (w 0xb6415382ed015d 0x1c1398d950c4a 0x213417283470062 0x33e0118009024a) (w 0xdc16280af10a5 0x219c18d854903ea 0x17d4061885b019e 0x2435485cd078a))) (q (q (w 0x1c01888510046 0x1b9c46b40c38b52 0xedc04c800b0556 0x24fc26b82a70172) (w 0xc400382730cde 0x11ac2d48023068e 0x59c4f988668133 0x2164235809910b6)) (q (w 0xb94092884d0186 0x24003866f0246 0x2aec43340b98046 0x8c004816712da) (w 0x288452740c3800e 0x219c2218625147e 0x30c16d8a951176 0x1c01180090a02)))) (q (q (q (w 0x213404c884e819f 0xc6c3478a93142e 0x216446f8c2110ce 0x1c01188510012) (w 0x16f204cc85b0062 0x2a5c4248e89121a 0x33742a489290572 0x43c5f740df8d1e)) (q (w 0x1dca078c2c501d3 0xd4c2788779008e 0x16a405d80f10fc6 0x2401185410626) (w 0xb6c18740478062 0x15041898047109e 0x2f0c51f82a70cce 0x37c4338d9519a6))) (q (q (w 0x216c04c83c50bea 0xd1c2e680b9019e 0x9cc01188510012 0x2132023c031000e) (w 0x28fa04cca930256 0x2e60048bc30216 0x1a3c04c8a17109d 0x2e443380998636)) (q (w 0x214400480470173 0x217401880070046 0x214405c8008808f 0x2e601880070046) (w 0x1a3c1a986af1409 0x28b432040cf8a92 0xedc1fe862710e6 0x24fc26b846b0706))))))) (q (q (q (q (q (q (w 0x1c13980af1556 0x1b453a40af8176 0x11ac233839707fa 0x315c3208dc908b6) (w 0x2354314821d09e2 0x33c05782c505da 0x213c549884d0176 0x212c3bf868f142e)) (q (w 0xc6c01b885319ba 0x2e42e686a910a2 0xc400480230bfa 0x59c42d40af800e) (w 0x1a3c50b80af019f 0x1c01180090636 0x494235884c815f 0x15d424580c309b6))) (q (q (w 0x110c31f8203121e 0x30842fe86250c7a 0x16a402380af10ce 0x30e011800910ba) (w 0x30c42d80bb01d1 0x80c0e7890f109e 0xa9c333863f0886 0x18945e18a3f0c7a)) (q (w 0x2bc4338d9519a6 0x16a402385fd0172 0x9cc01183470012 0x11e42e8031000e) (w 0x2645558a6107f9 0xbb431388510176 0xc6c3478a17109e 0x1c2d28cd310ce)))) (q (q (q (w 0x319c31480230062 0x2450b80cf0012 0x1a3c01180070636 0x214c2d28cd310ce) (w 0x334c433831b006e 0x217402388610b4a 0xc400385cd10a2 0x28fc43340478046)) (q (w 0x2400383130636 0x27c461d40998046 0x1404020885a815f 0x134408d83ea8083) (w 0x34fa05cc00704e6 0x30e2808837058a 0x33e5bb87631489 0x1441d684771c39))) (q (q (w 0xf541e68115009a 0x2e1c55380cf0af2 0x17d434788a70daa 0x754421879506ea) (w 0x214404c80230b9a 0x11c25580410062 0x239c43340cf8012 0x1d9c6698745121a)) (q (w 0x2b413d86670e22 0x194c23b843f04de 0x5416282db013a 0x264c5ad8e7d027a) (w 0x22b463f8a391c92 0x22bc45c882f1a7e 0x17d41ba80cf120e 0x92c04c8023000e))))) (q (q (q (q (w 0x12ac020803110a2 0x34200ac009008e 0xecc05c83b717f6 0x5442c846b09a2) (w 0x8c0048cc1109a 0xc402388510132 0x21642fa8198802b 0x31406680b9005e)) (q (w 0x9ec14087170476 0x17fc1028165179e 0x2e1c3588e7d148a 0x173434788a70daa) (w 0xc44288099000e 0x27843bb88d3116e 0x1de445c8b5b0ef6 0x11c25580410046))) (q (q (w 0x540ea80ad8012 0x381200ac009008e 0x32cc2618a2d056a 0xff4313807708b6) (w 0x213405d8cbf0052 0x2b450b8cc1109e 0x1a2423f88670d1e 0x546ea885b1842)) (q (w 0xc4139866f10a2 0x8c00486a9000e 0x16a404c80470956 0x173401b8850802b) (w 0x8c04c801510a6 0x3652014c0070062 0xc40038273054e 0x219a056c023068e)))) (q (q (q (w 0x5600a80ad0052 0x25444738b9b0ed5 0x251c530836f10b6 0xff4483890d07fe) (w 0x9044db88431092 0x216402081bd0daa 0x214c62a861b0c52 0x1694633867b19ee)) (q (w 0x1a3c4288861006e 0xc4139866f0b9a 0x12ac0118009000e 0x175400a8099008e) (w 0x13ec4324015802a 0x29cc15385a5002a 0xd1c018800704e6 0x1a7c23e40298046))) (q (q (w 0x2463380290d3a 0x9cc53982a71ab2 0x8c1a38031000e 0xa62d2801510ca) (w 0x27f462e8261173d 0x29cc15380290c26 0xd1c018800704e6 0x169400a88650046)) (q (w 0x29dc426402990c2 0x13c437e8779171a 0xee42b58bb110ce 0x17d401180070cde) (w 0x240c1803110a2 0x2164014885b06ea 0x1c6a01bc01510ca 0x1f444ad87630592)))))) (q (q (q (q (q (w 0x25f442782e51a12 0x1b5430d8c5709da 0x21642fa86a311ce 0x216c014803110a2) (w 0x1de401b801510ca 0x8c42182230fba 0x55a020c0090132 0x13c45d886c7033a)) (q (w 0x26433788430082 0x106004801510ca 0x13c42cf8df30e61 0x17d445786fd0b72) (w 0xdd4004803110a2 0x214c42c802910b6 0xff2023c01510ca 0x219c6a98bc30aca))) (q (q (w 0x60c00480370082 0x3d201bc01510ca 0x1de401b82c50606 0x214c0048023008e) (w 0xde00a88650132 0x874361840f08dd 0x18f431f80770cbe 0x15d431481f918ae)) (q (w 0x24345be871c8083 0xffc3a089070f2e 0x210c422884905ca 0x1b544be83fd1096) (w 0x6f430d8627037e 0x1a3434e869f18ae 0x1b1427888670cbe 0x1044ef87311246)))) (q (q (q (w 0x214c04c80370bfa 0x21442fa80070046 0xdd400481830062 0x216c00088590052) (w 0x2632004c01510ca 0xd1c13980090496 0x1e01880070046 0x1c06e8dd111ed)) (q (w 0x219401880290b52 0x264df8007802a 0x60a00ac01510c9 0x5447b802389a2) (w 0x45a003c0070012 0x246a004c07b0686 0x384004897505da 0x1bc4ba40158162))) (q (q (w 0x1a2014c00901fa 0x194c4d440318272 0xc6c3478a16806f 0x11e4838a868083) (w 0x222a034c2c71439 0x20f40574077801a 0x94c3ac87050fee 0x3c0c359409985aa)) (q (w 0x15d444c40ad85be 0x2c242b08636815f 0x6ec0fd8e29034a 0x1b1c6bf80fb1422) (w 0xe6205cc5230946 0x1b0c6238ae30c1a 0xf0c2c4800500ba 0x2e428984370282))))) (q (q (q (q (w 0x1a0c32b86590cb6 0x23ec5728007180e 0x7cc4c140b989b2 0xe1420a89310c8e) (w 0x174571892b1e2a 0x2e423484d9000e 0x3c5205cc0af001a 0xf8c0d28c7b082a)) (q (w 0x1c05c81fb1256 0x13644a98ae508d2 0x24ac0d28b088173 0x2b9405c8437087a) (w 0x186463d40b989b2 0x28a44c181f3036e 0x2162067c46917fa 0x19c40c140b98172))) (q (q (w 0xb544d740d18d06 0x213a068c0d110ca 0x148c29288650a22 0x214c18d84f101a2) (w 0x23ec08e818f0b2a 0x215c0ec868b08d2 0x216426c88cd0172 0x2872057c0af10ce)) (q (w 0x2b0a05cc2330636 0x19c456740d1862a 0xc6294803081bb 0x30da06fc531192d) (w 0x206442940e98f0e 0x3ce17a885281e3 0x203207ac2a114b1 0x245c34240fb9846)))) (q (q (q (w 0x40e150885281fb 0x19646ff81cd0b89 0x245a085c0070d0a 0x2bcc1fe410f868e) (w 0x45e087868a822b 0xd9a08dc14b1b4d 0x10c2096c36b05ba 0x1bc54c8083007e)) (q (w 0x2ec429403f8086 0x18b467386e08087 0x2ee2b78bc88107 0x34fa09dc547157d) (w 0xb54380414191d2 0x5a6536885282af 0xff20b9c3131501 0x159453241819502))) (q (q (w 0x90c429418587f6 0x1a4427a89ea831b 0x6561a08a80831f 0x214a0cec2ff10a5) (w 0x9b4429414f829e 0x6961378852833f 0x214a0d8c27110a5 0x92c05f41bb91ae)) (q (w 0x2de05b8852817f 0x214a058c0b110a5 0x98c42940b5816a 0x2f605e8852838f) (w 0x214a0e6c26510a5 0x8fc429415382a6 0x5560aa885283a7 0x214a0acc15910a5))))))))) (q (q (q (q (q (q (q (q (w 0x92c153415b82b6 0x576125815c83ab 0x214a0b0c24b02c1 0x99c42941d984c2) (w 0x7be181885283bb 0x214a0f9ca0910a5 0x277442941f585da 0x7ee534885283f3)) (q (w 0x214a102c9df10a5 0x2c0c429421b8526 0x90659e8852847f 0x214a04dc09b10a5) (w 0x2f744294243906e 0x95e4a7885284a7 0x214a130c8d910a5 0x2d4c42942639796))) (q (q (w 0x99e60d885284cb 0x343a136c2f310a5 0x28bc429426f8496 0xa0e4fb885284e3) (w 0x3b7a143cd9310a5 0x3bbc42942938496 0xa9e4ba88528543 0x214a155ce2510a5)) (q (w 0xe3442941ad835a 0xae63758852856b 0x214a15dc5a710a5 0x260442942998532) (w 0xb065f68852857b 0x3b92161cc5510a5 0x92c13b42c98496 0xb6620b885284ef)))) (q (q (q (w 0x214a16ec24b1421 0x264442942e7867e 0x7e125801e85d3 0x214a176cad510a5) (w 0x92c4a541b98372 0x30e061885285e7 0x214a00ac01510a5 0x2cec42940298052)) (q (w 0x3d607a885285eb 0x224a085c24b0215 0x10342e5424b800e 0x38a17cc6090c8e) (w 0x240fa40e38596 0x146457d40098052 0x192c0f840298aaa 0xbfe1078c0083e3))) (q (q (w 0x2ce2181c12f1b81 0x9ee4b8827b0ca2 0x19dc35085650dbd 0xc3e00088648617) (w 0xf22188c5f5105d 0x3a92191c955120e 0xb4c5f84329827e 0x75c0ae432f8466)) (q (w 0x3a442e184a5004e 0x180a013c6590cb6 0xb5435a8c3b0816 0xcee0b5857683af) (w 0x4b6096873311c9 0x286c3268cdb1695 0xc6c50d433f8636 0x5f40ab434382d6))))) (q (q (q (q (w 0x344776417d8a02 0xd6e3fb8edc81a3 0x18fa1b0c2d5132d 0x5020e7ca83039e) (w 0x506280815705aa 0x33210ac18d0429 0x4d415d40cd8476 0x3ae27b80ea8577)) (q (w 0xd8e4da81a3187d 0xd8c1b4c6590d05 0x1204654801d00ce 0x103c235845707fa) (w 0x19e1c483e907c6 0x18c00e801f1951 0x9c4dd401f8712 0x9e1c483c5015e))) (q (q (w 0x10e401389771299 0x1c7ad83c307b2 0x9e1c48067144e 0x17458c87e50a75) (w 0x32a414f82f30cca 0x9c00282dd04ee 0xfbc05f40278712 0x128425486650906)) (q (w 0xff2013c389004e 0x2c58c805d19be 0x2614332848104de 0x9c1c484a11542) (w 0x2c22b881e80cf 0xe2424183fd04de 0xff422b81fc815f 0x32a4059800a817f)))) (q (q (q (w 0x14bc28e80bf015e 0x2be1c4802700ce 0x1474057801f07d9 0x7e1c4802700ce) (w 0xe2400f82bd0015 0x2fc22f8882804f 0xad4332826080cf 0xe240338026815f)) (q (w 0x30fa013c01f015e 0x32a41b489b5039a 0x7e00f80270902 0x9e30581590b95) (w 0x122c1e288df003d 0x2be33c8d30803f 0x692059c0330df5 0x113c27e40bf82b2))) (q (q (w 0x7f633889ba839b 0xf02130c6730bc5 0x19c426780dd0f56 0x2e206ec00707f6) (w 0x56c0d2426f85a6 0x29fc209817484ef 0x231454341758a72 0x59e0b3830e853f)) (q (w 0x24f215eca4b0349 0xb547688d3f0b6e 0x216a179c8b90a02 0xf1413543638526) (w 0x177a135c1830a46 0x19dc05d43698742 0x17bc1ad87b88177 0xc3a1adcc7f06ea)))))) (q (q (q (q (q (w 0x74515437394de 0xe0e54686b4803b 0x26c21c2c69111f1 0x17bc33a438d80a6) (w 0xf3400780b28723 0xcc6dd40b387aa 0x3e1ea83cd001e 0x1dba019c503109d)) (q (w 0x5d408243998e0a 0x139c62587a0820b 0x27ec1c287a30b62 0x397c66289ed1876) (w 0xb5434789551172 0x28c055823308e6 0x112c04083ce82eb 0x1c943d18ded0252))) (q (q (w 0x249c405854d095a 0xd4c1a88c511db6 0x1d843ca87c11086 0x2ac05181750ef2) (w 0x1a3c55a847305aa 0x1b3a040cf5714de 0x38fc2498c3b038a 0x259c3bc883d101e)) (q (w 0x1d6c4aa87050e8a 0x55c64484f90a16 0xb543478f570102 0x7643a8408188e6) (w 0x8644f2417583c6 0xe601c83d083b3 0x21420d7c1af10a1 0x55442842198452)))) (q (q (q (w 0x8a65e28b3882ab 0x1262fa83750091 0xa9a1c2ca9b061d 0xe76562827118a6) (w 0x1221d1c16b0e7d 0x25c41bf4049828a 0x82c0f387f10156 0xb8435841e79046)) (q (w 0x1d4c2fe831f015a 0x42c71b89d71066 0x62c2f9816b1cce 0x152434789370466) (w 0x22e41c18c88815b 0x127c033410b92aa 0x8243a640678a36 0x384c1a98357062e))) (q (q (w 0xb9442f420b8ec6 0x21601e808486af 0x4021bfc12510bd 0x18f2070c0e10162) (w 0x135c01141018c6e 0xe0e2b68cca8047 0x21320cac6790329 0xd2c187437f86fe)) (q (w 0xeae00388208697 0xc3a0c2c6770309 0x187c29640ef81de 0xebe2f98e66875b) (w 0x21521d8c17114d5 0x3d5c187429b8536 0x4e2f880128767 0x2d220f6c1ed061d))))) (q (q (q (q (w 0x4ac00443b78d1e 0xe443558d148013 0x214406085a11d86 0x1f14401879910ee) (w 0x1f044578edd0b36 0xc3c2f784730fae 0x88442840c186ea 0x53e0a788508443)) (q (w 0x2142109c21310a1 0x8ac428429d853a 0x85e10b88508457 0x2142032c06510a1) (w 0x164428405f80be 0x17602e885080b3 0x21420a9c15310a1 0x5ec428417982f2))) (q (q (w 0x5460a8885082f7 0x2142031c06310a1 0x68c42841a18342 0x5fe0bf88508347) (w 0x21421dcc9c110a1 0x6a442841a7834e 0x61e0c581868353 0x5720afc18b02bd)) (q (w 0x62c0ea415d8316 0x1960328b6e8317 0x168455c89731a9d 0x24f44f1825a83ab) (w 0xefe0a18c7c877b 0x20bc69f825118fd 0xf261ba8501120e 0x59e0b382db11a9)))) (q (q (q (w 0x1f3c35d84551c4d 0x5141ba84730182 0x1a12009c2d50026 0x1a2a1e7c673053a) (w 0x5440d443d58772 0x5fc00543d98442 0xf96003886282ff 0xfa611082170379)) (q (w 0x1ce40268039032d 0x140476840398f2a 0x1c1441d8ed287d7 0xff21f6c7bd12ce) (w 0x165c5798c8501ba 0x133c2ac43ef899e 0x18241c785ca87f7 0x18c02e800a871f))) (q (q (w 0x102611581ae80bb 0xfdc65f82dd0781 0xf06081897e85bb 0x2a114c2291be9) (w 0x7e206ccadd01b2 0x1a220fcc0bd1226 0x8400e440b853a 0x2404123817e803b)) (q (w 0x204187417f920a 0xfc472140818636 0x3072123c209172a 0x17c204440d80b2) (w 0xc7430f8b2080bf 0x19cc26b840a863b 0x8dc70c824e8813 0x180427c86ab196e))))))) (q (q (q (q (q (q (w 0x1fdc4b388ff0922 0x1d4c3ac875b12e2 0x258c12d837b06fa 0x11cc2d085f1028a) (w 0x7a42144237861e 0x2b7c36a88dd181e 0x16ea0f4c68f0b42 0x180456686010292)) (q (w 0x103c041424f85be 0x18346a986c3040a 0x230c63440838d36 0x103e2d083911dba) (w 0xe42209c5fd1949 0xac0ae4415915e 0x182c110864682bb 0x218c1b48858882f))) (q (q (w 0x106622c83fc86d3 0x132447185150229 0x10a617c83fc884f 0x10ae28a856107f9) (w 0x19846708c3d0979 0x10b633b86e30dca 0x412217c28510a9 0x34fc24a82c5013a)) (q (w 0x1404483836f14fe 0x97e4fc825e820b 0xff2218c55f0301 0x15bc216443780fa) (w 0x182c37f4439866a 0xdbc33382bc8877 0x293215ec5cb0b8a 0x140448388b914b6)))) (q (q (q (w 0x20c18583fc8897 0x67405f40838ad6 0x15a40728008817f 0x351c0ed83ea8013) (w 0x1ae400b81da833b 0x140445c844b1a7e 0xbe0178932802f 0xff20edc04d1bd9)) (q (w 0x19dc2af86e30d42 0xb3c5a3430b8ab6 0x20c31682048897 0x2672041c67719f6) (w 0x114263420585aa 0x5540d440459c56 0x6cc5c88e56889b 0x116601f867e8367))) (q (q (w 0x22222fc03310b5 0x2260958cfd086e 0x22421bc45b07f9 0xff2044c22b19fa) (w 0x4442b680f9141a 0xc1419e807b0fb2 0x27e409580d71402 0x2a7c2b6822e81f3)) (q (w 0x4ac06b845b00fa 0x15e410583f4845f 0xf4a232c5450892 0x20ba0edc3cd03b6) (w 0x5b40cb446d828a 0x38f429f4471809a 0x8d4034447d8db6 0x15ac12f88ce80d3))))) (q (q (q (q (w 0x255c310871a84bf 0x222168c2c505a2 0x14cc16844818256 0x1a405c82c505a3) (w 0x1a618d85bf03c2 0xd4c241c92f0005 0xb1c16844878636 0x7862df81e1058a)) (q (w 0x1a60f0848700d1 0x21d41fe862f00e9 0x12ac4fc806906fe 0x215443385bf0aea) (w 0x16fc14e821704be 0x13cc27f86710d0a 0x1874479406989e2 0x2e203ac54b088a))) (q (q (w 0x10441fe41e1890e 0x18fc32f862f04bf 0x375434142c78c8e 0x1a633880690956) (w 0x117a168c56f16bd 0x24da034ca2700d2 0x289c42d4411853a 0xff2243c50108bf)) (q (w 0x914148448987fe 0x21920dec337037a 0x1f52034c069090e 0xf1a148c1450936) (w 0x1b8c4638661008a 0x1c1a080d71956 0x62c49b40458ce2 0x121e2b6896a878f)))) (q (q (q (w 0x274431829110c2 0x2541568bd506de 0x140442d800705aa 0x170a148c06909e2) (w 0x311c32f8a6302ba 0x6dc430815d8c0e 0x124e43284f10b7e 0x1160c5856f0089)) (q (w 0x368a07fc0ff10b1 0x25c43cd80391186 0x1f543f887f9115e 0x51407f848d10b2) (w 0x124c60485a10be2 0xa441f2845f0066 0xadc06e403980d2 0x182460b810080d3))) (q (q (w 0x3fe095846700e2 0x1f62022c045126d 0x4ac242856708b2 0xa464a9885e8203) (w 0x118c2ae40398072 0x1a61fd806907fa 0x118c1fe86630309 0x616671882708d2)) (q (w 0xade432850110bd 0xb1e6238607058d 0x375408f803310bd 0x13c401c84ab10ae) (w 0xadc6ea4033980e 0xce2558c070066 0xa3201cc1a30b95 0x216a08fc1bd02f2)))))) (q (q (q (q (q (w 0x1a74163417992d2 0x379442d41a3988e 0xcc2678068837b 0xb7c3a3403389e2) (w 0x8440cc4069859e 0x11d41b88b90851b 0x22e424884950d62 0x193c6b142b7920e)) (q (w 0xfee4de858485bf 0x1b042ee839f1061 0x28641bb83710c9e 0x1ffc3ad8967092a) (w 0x8cc19189b90ec2 0x54405d43778152 0x2cc45b044598b96 0x29743fb87dd0892))) (q (q (w 0x5243dc890712ca 0xd6c63f83750bde 0x239c3bc846488bf 0x26f419183fb0b02) (w 0x2a6054812305a6 0x239a1fdc4451101 0xa7a222ce4511e2 0x1ad4128806908e2)) (q (w 0x241c45c82b70e7a 0x1a62f987610eca 0x6443c282df0f25 0x17cc3688bcd06e2) (w 0x22f214fc44f00a6 0x113c14f87df0d9e 0xa7e34785f300a6 0xe941cf85cf008d)))) (q (q (q (w 0x35a44e787e70fba 0x14c227820f024a 0xbcc06840478be6 0x1f741518d47127a) (w 0x2ac11982d50fce 0xa068cd6902ae 0xa8e0ab82f30ec2 0xb7e1628377109d)) (q (w 0xff4156852f05b9 0xdde003843885bb 0x2a921ccc3990f79 0xb94137439f85a6) (w 0xd421d2c363109e 0xd4618d87b10906 0x6bc2e587a90bb5 0x6dc110860b02a2))) (q (q (w 0x3f633880fc8873 0x6ba08dc3790235 0x216a1bcc1a71592 0x79e430886703ce) (w 0x78c16f82fd03c5 0x216c0038863001a 0x205414f884c85bf 0xb3c3a5874d174e)) (q (w 0xa7c14642cf858a 0x20f440a802f0e76 0x1d2c3a680a30156 0xb3c18f87010d6a) (w 0xcc40348df51292 0x1a3c1f08945088a 0x17cc0b582df10ca 0x1a14431886710b6))))) (q (q (q (q (w 0x19c400384ab0b52 0xbe1198a27001a 0x3401781e707c9 0x3f40198097144e) (w 0x3e40f1402f8522 0xbe017885680d3 0x3e601784cb06ed 0x197c350825f0c8d)) (q (w 0x1ba41b682250c16 0xa6c57541e78176 0x1d0c116813710aa 0x1fec3ff884d0526) (w 0x208c236804906b6 0x17cc0f38861028a 0xcc07c886310b6 0x3401780fd000e))) (q (q (w 0x10b41ae89428093 0x1c267855b07de 0x114017804910be 0x47a017c0fd005e) (w 0xa7421c833701ae 0x191c22d897c8093 0x78410b82c706fe 0x78c30382c51402)) (q (w 0x5f41d2886513f2 0x216c4a9885f0956 0x3e4024885481f3 0x19c40038867144e) (w 0x32cc24382dc8093 0x35c65a8c63146a 0x11fc2658a790316 0x3e61a38671000e)))) (q (q (q (w 0x19c434280690315 0x404113840280d3 0x3fc1fe40fd8ace 0x215406b822f01fa) (w 0x213c03488650676 0x216c02380a9109a 0x2164433885f01f2 0x1c4a9804910c6)) (q (w 0x151438d4047868e 0x12c0da840e8093 0x1e643fb80890446 0x4741bf897111a6) (w 0x31fc22f87b30f72 0x1a61ba85750bde 0x192c1a88d911d15 0x212c51c82510bfa))) (q (q (w 0x1d04483882f0dfa 0x27e403480030ec2 0xa7442a831b074a 0x19c425586a90d0a) (w 0x289c42d83750bde 0x2ca034c00710c6 0x2da41fa8b770af2 0xc7424a8a8b03d2)) (q (w 0x1ffc42189190fea 0x11d423b87790f2a 0x93c1e484451072 0xb5434789fb1192) (w 0x216c1ba806910ca 0x21642f785a1144e 0x2184148800710c6 0x1e8a034c04710ce)))))))) (q (q (q (q (q (q (w 0x35c11780fd0912 0xfec5968293118a 0x216c1ba886306b6 0x3a3c427408990b2) (w 0x4e408a40a986c6 0x133c06e80a90062 0x11c4426808910be 0x1c143cd896709ba)) (q (w 0x21543fd87f90e76 0x289c42d88b31046 0x219c43085f3028a 0x11c034886310b2) (w 0xc601780070066 0x1162022c3470089 0x1d6c4b3849506de 0x25f4162836304aa))) (q (q (w 0x15ac16881e30c0e 0x21541198a2710b6 0x10a2023c937053a 0xc4c0a88b8b1502) (w 0xc05d812b00de 0x55c3b0822b0526 0x21940688141109a 0x24dc14e8855008e)) (q (w 0x216c42c86710956 0xe6463f4003944e 0x25f442a8363109e 0x1a142b582d1053a) (w 0x282023c85b0ce2 0xa8c46280bb062a 0x8cc61786c102ae 0x1d842f785a10956)))) (q (q (q (w 0xb541ba88350ffe 0x1a4208885480d3 0xc430804710ca 0x216c42c800710c6) (w 0x217a001c045144e 0xbc01880030666 0x275a001cc090066 0x10c2017c2290c92)) (q (w 0xc633c83410606 0x227c73a88eb181d 0x1de43e08843076e 0x1162ff88ba8067) (w 0x11e119816b08b9 0x1f6c3598ac108f9 0x2c6a034c8330ea6 0x2261b3836b0426))) (q (q (w 0x8b45d383451635 0x17cc0b5802e8143 0x31da017c2330742 0x14c1d085f3075e) (w 0xc7c03440a9889e 0x8cc1d7802f128a 0x1b4a017c68f0a92 0x17cc4e840b3939a)) (q (w 0x17cc57040d18742 0x48c488839e81bb 0x29434a89da81f3 0x9bc5cc877d0892) (w 0x48c169839f01f2 0x324063831b0a92 0x1d7c0e640f98ba6 0x7ac36c40fd824a))))) (q (q (q (q (w 0xd434b88d30dee 0x1ddc0a58149013e 0x9bc1f9832f1732 0x48c169839f114a) (w 0x342201ac31b0466 0x34204fc5491c2e 0x3fe02980d1889e 0x141c597813b07e9)) (q (w 0x48c3bb87db0416 0x45619e87e88203 0xd4a07fc12501fd 0xc4c06d80f70e46) (w 0x103408c811300d6 0x7c412e406b80f2 0x1ff203cc1230a12 0x285a06dc66b064a))) (q (q (w 0x1dac38d83f10d26 0x20d4179819c81ef 0x55c05582d51172 0x26242e541198a02) (w 0xf640a8860b0312 0xafc4ac8824823f 0xbe421d4137861e 0x4ee40587d28273)) (q (w 0x37b20a4c3a10745 0x114c049848f1c96 0x5220a5c3a108e6 0x158c01841498be6) (w 0x2243998b288063 0x19cc2054089821e 0x27b406d825482fb 0x1e743c987051162)))) (q (q (q (w 0x136c0be40db8466 0x3c7c0bf417d90aa 0x12ba069c17f01a6 0x64a0bfc4b1041a) (w 0xc2425f824700ae 0x1de43b087390e16 0x5ac08c86f70dda 0xb5423982331896)) (q (w 0xf1a02bc0ab0146 0x62c345411984e6 0x24740db83788313 0x2220c9c273043e) (w 0x43c52840898262 0x6d618987ea833b 0x149c3158aa30d7d 0x5ec0b081a883c3))) (q (q (w 0x17400581b7042e 0x7c06f82f104ea 0x2cd4315863480bb 0x37e60a866d1bba) (w 0xff41e1838707cd 0x221c655800500c6 0x1c0ca834101a6 0x15ec35a4005853a)) (q (w 0x10ac57783fc80c7 0x34e26a897b0a2a 0xc140ae4161825e 0x57630385311056) (w 0xa5c4fa816318d9 0x79e11886510ca6 0x229c19483170a7d 0x212461d8407076e)))))) (q (q (q (q (w 0x283c3bf873b1172 0x22d425a87c90f82 0x1a3c16a83a10be6 0xe2c5fc800a83d3) (w 0xe9c05941eb88d6 0x7aa059c54f0c3a 0x150c0c741eb8736 0x19642a8868a831f)) (q (w 0x6d462741f18d0a 0x7c443281b58842 0x215c10c819d109e 0xc42e8549122e) (w 0x385413c8ae08417 0x113c0908a9d0fb6 0x4b4044811d109a 0x67442785490742))) (q (q (w 0x6d4339885510ca 0x17bc10c819d109e 0x1a14105886110ae 0x216c48b88670a92) (w 0x226001885d07ca 0x8cc12a87fd13d9 0x1bdc2fe8a46825b 0x4b41628ed91056)) (q (w 0x68c43085a10bde 0x213c29885bf042e 0x219416a812c833b 0x3243a987f1033a) (w 0x6ac07c8e15018e 0x1524119831b0ba6 0xf9443383cf10aa 0x216c001885d0112)))) (q (q (q (w 0x3e61e788548113 0x72c18f83210421 0x2a40e8887f1bf2 0x15241f283a112f2) (w 0x21320cec00310ba 0x7643c689d901a2 0xcb4528828f048a 0x67442a86730116)) (q (w 0x21742a483e5078a 0x282068c8570006 0x181c1988647155a 0x4c4116800703e2) (w 0xbc1988a528143 0x1e4c0508865015a 0x2a41d780c5109a 0x24ec42a8233110a))) (q (q (w 0x1c42b80d110c2 0xf941d085f30aea 0xc42e88670a92 0x1e1a017c08910b6) (w 0x186c14b863f048a 0x12d471a8163018a 0xc4c458897101ba 0x213c169809f0202)) (w 0xe842f9815d0c0e 0x19cc2a480ff109a 0x1c43182b110aa 0x50c00310ba)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16979255381),(1,1761333),(2,1148535566214029352),(3,231),(4,9408825852231861542964),(6,1581128),(7,6652887865707129181352586371047442),(8,948327659004351385512732008535),(9,172884213692896523706361996572115471867945),(10,77077212075463598836686900),(11,1032479775385655817067420942380),(13,7674764365205163180177),(14,972895731307323525),(15,15369674953),(17,16980320457),(19,125907236134964),(20,1148541614735728785),(23,9371382884792694997045),(24,140202833535133),(25,566250962586408649130423193323569379024956),(26,314467298934523583613484048413),(27,11437553328486693134374),(28,8707894634870131990568),(31,569512871704852527901645709457),(32,4686035998006323896349),(33,117108525670452),(34,309515538777373063562446471200),(35,257522661221262924919771308054),(36,314466089934844941142948429868),(39,31133566403654604560670725),(42,487341180580491557492088282619629269221392),(43,170158299238524121336928918244201081413653),(44,79723788034088),(46,626473225712081150496987324456),(47,828752501121523752),(49,114852565098900685274447905),(50,905332389907144744),(51,626466576804554228172527411335),(52,560806112347834887523251261998315533090857),(53,2475622302410814145571024186293283367046873117),(57,122609976590540),(58,38387195238936259928244256),(59,13422362688),(60,37782510954693659789369373),(63,68010157747887788702957702),(64,38386604889079406622335029),(65,1148557008570081332),(66,7674597723771606499463),(67,1126023616599310493),(68,9371382884792694906920),(69,12416639040),(70,1031448574113259726),(73,103669226418631032005124134),(74,122060556394709),(75,1581110),(76,309517654655852330344134361124),(77,118208037281844),(79,2576121064631516120100024168710173),(80,5132016670641851125787584545333289),(84,255044968012293730547548889105),(87,140202833780919),(88,86321663205428),(89,4686022490507453284431),(90,117107988783156),(91,86321663090740),(92,38385793119740276307656724),(93,17114521772),(94,117107988668468),(95,8449410521610939695156),(96,3800484190580992712726),(97,8458220404439972827368554343465012),(102,10256777044790457065478),(103,5152356030628971475908617729310921),(105,15101239456),(108,4990007617582904154594447344156804),(109,6673145518626021179388656301285404),(110,124825391327875845083963430),(111,140204712902869),(112,8117414157133615882292),(113,1842040971433844782),(116,7674683292164526555269),(117,29319882571365127322697757),(118,114852565098897933273899035),(119,38386863175029333871370295),(120,140204712845364),(121,106115556941876),(122,140200685862964),(123,20771155050723648655201906370292318237),(124,442408),(125,3992317973565353451042408611180873170270404681),(126,29319919442339125969518609),(127,255044968012293730548219977745),(128,8356667222794127889178185339052061),(129,12953526324),(130,567632863249777280155096209878090454409301),(133,8458299659202765941071749430304821),(135,12953526312),(138,5152286701149407783977300964548744),(139,14497095720),(140,1148523461787164713),(141,257522057164194996925963075589),(143,38219950075563806831830499833867730984),(144,12986944728737324965905),(150,762596453855863172514118254598),(155,250090185208498724755414097940),(156,69218825493241467210334340),(157,309513120556767426531526107140),(160,126038965866614135877804085),(164,255041945181172799619887079432),(165,11601829025275988563803390597605234129989233950726),(167,95118829191208),(168,125905692565544),(169,90718635196456),(170,125905154768936),(171,4612100396326712680468),(172,125905692565556),(173,125905155432500),(175,1026915284114505769),(176,15101239453),(179,314474552489432276285918814263),(180,104465886789684),(185,140204243116095),(186,9335083942173356630068),(187,1531277205459083284),(188,138552692973661),(189,96218475716648),(190,8265105231903791169576),(191,846782120179434928840827355140),(192,1148553158735790270),(193,16980295892),(194,1148541614803321047),(195,1035923583015108649),(196,972883084842541097),(197,864792845494951977),(198,12013690932),(199,4612122917624860868640),(200,99135754568056224505733137),(201,69521536531970241807704104),(202,17114554551),(205,8302016736649012650144),(207,828760198978109492),(208,101716705189928),(210,846774597487591476),(211,828759099600830504),(212,792724804889280552),(214,1139527816062410804),(215,828759099466383400),(216,846777896022474804),(217,940872212478506147679471886389),(220,1139516820946296884),(221,6936696433976699617332),(222,116558702551133),(224,51177306227248451100089599115793678342),(225,1148541064644821192),(226,114859759342613973703311405),(227,103916265185332),(230,12986944728737325260817),(231,9408979023553500119229),(233,12282388532),(234,257522661737848336671320621092),(235,940944446718709452740103675948),(236,869299194170900625),(237,54500457420635230259645813038768267282),(238,103914923008052),(239,8707709976289488240677),(240,9408870921767602397360),(241,1139536614034833596),(242,7708187255893969360900892949749789),(243,334869421927155717667215540251259956674611),(244,1416267478405993958169431044041305208742133768),(245,7969952817073873887303),(246,4685909891720541544480),(247,139100905775156),(248,139103590588600),(249,9076626847211917049908),(250,103915527053364),(251,113260906021007),(252,968391030155026484),(253,828760199582089268),(254,14430150857),(255,119998505561556615178936324),(256,7010555477762455486575),(258,37783433282878050243330084),(259,140204712870092),(266,7859020123015071555636),(267,11879702568),(268,12953460776),(269,9076626847213594787892),(272,11879686184),(273,1720444883154198590),(277,11879456808),(283,255046176679849913798575333396),(284,9335115469570643828884),(286,68725181423645),(287,1022420481855488052),(288,9335025395928627650612),(289,8458230325791942949723785084305460),(291,122112945055167462204842022),(292,71333560125763489279221905),(293,14227914836),(294,4612077878327770497053),(295,37783433336941040000999469),(297,139101979516980),(299,8412688192242478899252),(300,15385134050510213914643),(304,15101141175),(305,9408947485158680010804),(306,1139542110049198132),(307,7859141735599918260276),(308,762601591975086493424551100422),(309,1139536065151549513),(310,106115221299252),(312,1148515222295814196),(315,8449455560355388366900),(317,8377402720568368475406257415856166),(319,59489240967485719974240879451782438950),(321,139102919041076),(322,1499188),(323,17114341428),(324,765114954325617065973741264949),(325,16980386004),(328,1761376),(329,85767611654165),(330,13023869716791220813832),(332,14497013812),(334,12416639016),(336,81922609283100),(338,1135037413527888044),(339,1148513574035103796),(340,1507454),(341,74659618924862195027443764),(342,120960709206212),(343,564565947767651439914572292244),(344,314467903397401870129397424169),(345,128150638163960843855085594),(346,1031448572971753524),(347,69288544883576792459620847645014458388),(348,1031441425005322292),(349,123708011642932),(350,841870561786871402707760619572),(351,11363757335096324431892),(352,16510361652),(353,125909249400884),(356,1013398432549085205),(358,139102516682909),(364,117107988676660),(368,314474553005990655443782287404),(369,124825649627337671062511689),(370,85768417058849),(371,8449568153646620778548),(372,7932928714642998607924),(374,69219010019235597269631028),(375,139103053717710),(377,126035128835760413234176053),(378,8117540287063797243956),(379,139101174472756),(383,2576123542324171682465285062926344),(384,122113313990048935858929693),(385,123709957972125),(387,1783478785128718412),(388,11806353092076122742801),(389,1148541614467678398),(390,1135012671898640540),(391,8322211925),(392,126034243351505880654094372),(398,14093884498193162969135),(401,15384998935372755279892),(403,12953575596),(405,99135754586083817758990406),(409,17114603735),(411,12819292332),(412,140202632208556),(413,314474552710815711071929016361),(415,38387453524891682856165414),(417,314473646274736963220765335593),(420,17114521801),(421,4685909891720541683777),(423,99438207415430458393681993),(427,123155771826209),(428,12416639028),(431,122113314269277611119419424),(432,37781330218940160975093792),(436,886434588742153200628593516585),(441,4685909891720541708343),(444,69520023849412203543560232),(447,123154966519841),(449,118761685901447),(450,1531277205459083332),(454,257513593465923039463133675537),(455,125908377247908),(456,13134568225872584286281),(462,77076695566629534834950196),(469,999917329072111816),(470,38387896246749454301323311),(471,124825391327875845084078121),(472,31435871780660140451487751),(473,38386604889082705694171191),(474,9076770979996205916295),(476,12415565864),(478,8458527440169994770799553679892516),(479,7261360160767892008836136314413093),(480,140202229637172),(490,14495940648),(496,37783433282871452972195881),(498,102),(500,12483698728),(501,114852565035850290759737397),(502,12581242458804897357860),(504,1819489987813892140),(505,38386863053417298511839264),(506,224306412503116),(508,1144037465621446861),(513,8191178622027387027601),(516,117111478738984),(521,1139531664957087853),(522,15385071002865149583433),(523,125908041441320),(524,123709689569484),(526,14093884498192760496175),(529,9335178518306226675765),(530,12101532538946816909380),(531,123709488275616),(535,442420),(537,1148557007093473463),(538,255046176679795866753950859272),(539,119860794851473),(543,17531453724441157293981700),(546,38387896242242555535286345),(549,1711436584052023349),(550,8449401510561984184360),(552,831925025839625061987854589985),(553,103064763508823717417771046),(554,125732122554547016065908743),(560,17114833109),(568,89464348038160787060326407),(576,981871040161447976),(595,68916889244808478203216004),(610,13134969046239419998249),(614,140202431127709),(617,1013427028241260745),(643,12986944719391476154397),(648,38388006751547119590703133),(651,1819489987679600669),(659,1031444175731146949),(671,4021840609816753848364),(721,17114603721),(729,1148541614467752086),(735,139102986289309),(744,37783433323421443952320585),(745,38386973832963681350492182),(748,38388006841624609830600733),(752,1531274456545656883),(753,16510623945),(758,13208364209366676987945),(794,1139532216055480524),(801,25692699261630871540932613),(810,26297162171439285639913479),(832,314474552415622775944287592494),(844,108202661339699891323461673),(863,17114456236),(868,13208364209366677250121),(869,13134536697924534214661),(884,17114456257),(888,218254266122244),(889,1860020734655873062),(890,8377266582827395804328259190513686),(891,222652312633348),(892,3318039),(893,224851335888900),(897,126035128835757662777286697),(898,3547445),(900,15053106167432971141196),(903,216057927548972),(908,140204511576257),(909,3320765255823988736044),(912,139103590686933),(915,3350817),(925,3547433),(928,3547447),(931,217707194990636),(932,14499703845221684691022),(933,222105241501740),(936,1139536614034833592),(948,1950092727203282982),(949,222657145061452),(950,126035128804232467466305562),(952,11806208971389616332832),(959,3547457),(961,1769598),(971,3449161),(972,3481929),(973,3514697),(975,40877675831056917244956015904605003849),(977,217709342736460),(982,3542180230654153293840),(986,123625283051928447866822660),(989,1148538315932745878),(991,140202833682589),(995,1544804499565822014),(999,126034354072493372836585513),(1000,11806208965891655467037),(1001,1783494178157273166),(1003,12618036865013211799574),(1014,38388006882169101574660118),(1019,3481957),(1024,3449191),(1025,3481959),(1029,1787976884513071108),(1030,7261414630130764430353781572075593),(1042,12544240881519320178708),(1076,124825465155388385798840342),(1077,31435871731117794429165575),(1079,1148553159809441949),(1082,139101979672721),(1084,56494725369673081465992047972109565956),(1086,31133566511758590756855849),(1089,972891882211803271),(1090,31133049917338539434254358),(1098,99139628415836901037383697),(1101,2109625644049759195789689912344598),(1103,12618036868861838114889),(1104,12618036870511105556559),(1105,17113284648),(1107,1720444885033271358),(1109,6383316631413488566420),(1110,1878069770868924493),(1111,3416421),(1112,3383639),(1115,3383607),(1116,3416445),(1117,37782916796576829731733536),(1122,1787975784867209222),(1124,309521885785499995704404811836),(1128,1531274456680013844),(1129,3383679),(1135,14563311688),(1136,14563409992),(1142,69277554573364),(1150,2941271),(1155,3416405),(1158,3514721),(1163,12415664168),(1164,3449173),(1167,255044968012293734397450125334),(1168,981896882443124862),(1170,999917878962102407),(1174,243207025469734916),(1176,1135037963283595461),(1178,940872212773717115899065573449),(1179,2089144),(1180,37782658519626953905217568),(1184,12987070831176427577376),(1190,1135030266232430748),(1193,1843415),(1194,3416373),(1199,118211795779732),(1200,121510330744989),(1202,29319845709414273399390228),(1203,3514709),(1207,6936818032816577216652),(1208,3383655),(1212,255046176163273525740431646761),(1229,14056905430107952029764),(1235,12415582260),(1236,11437553318590417354790),(1238,38385793119740276106379296),(1245,16510525641),(1250,38387453520386983515840553),(1251,10921215642752396894246),(1253,30226466269133452689842180),(1257,6896247073412763711272389227724806),(1259,38387896201690914952200230),(1260,109960826789897),(1267,2924897),(1270,1387141674270367780),(1274,12618144956902162448454),(1277,1711437685778513980),(1281,14295834807),(1282,38387896215219308503482400),(1283,2695479),(1287,3514711),(1291,4612235510912603635741),(1293,314473646274736963220564008998),(1295,869298094524833937),(1296,15973613741),(1298,89464347867006408832720904),(1299,1761493),(1300,1135037963283595468),(1304,37783433354935644885319712),(1308,12544240884268099321929),(1309,3121493),(1310,567044848352715553701045698645),(1312,1135037963283333292),(1313,9408839379524223475862),(1319,17114325164),(1320,12953518237),(1326,257522661590296898781246423072),(1327,125907840344240),(1336,255046176052570540550318596104),(1340,14430150840),(1341,990909030103941206),(1342,1013428677307343008),(1344,140204243116222),(1346,12618144956902162473030),(1351,135254226051256),(1352,15237402456538739040278),(1353,314474552489409746191140593681),(1354,38388006873149807557795872),(1362,96718751479049958212427805),(1363,2535603289261842402432283144724521),(1364,37782658542155949306093600),(1369,4685909893919564873760),(1375,12986944728737727979552),(1376,114860939934234693262360653),(1392,124825428261900238379884582),(1394,15101141176),(1403,8781474434586324025489),(1407,1873567272162672702),(1412,130856984846512),(1418,116558702747783),(1419,1139534415078768788),(1420,125909249663177),(1425,1148553159809417388),(1427,1148553159809286316),(1428,106115490054289),(1431,12987079838376621506589),(1436,108202698242201285109932073),(1442,140200686092433),(1445,13208422760010325221414),(1447,15237573608719084118071),(1453,1711436584052072507),(1454,13208337187768711176199),(1460,7748194933777994114737284432904236),(1462,13208337187768912502791),(1467,11806488233050628382752),(1477,932341890627543180),(1480,4021840617514677665836),(1484,38387896201692564689485856),(1487,139101979844796),(1490,31133566403654604560826376),(1498,68916741670855888258367620),(1500,76170591772475986719899784),(1507,1616826354777866278),(1510,1824027674583752780),(1512,4685896367176019271718),(1517,29319919527907518755242016),(1519,1148536114828992690),(1521,12987070831177568362525),(1525,1148553160883159163),(1539,1769687),(1540,1761481),(1544,1148553160883306641),(1545,1148556458747240655),(1546,140204712829133),(1547,936844940499099788),(1548,140204511772847),(1552,2089176),(1553,107599010100150317097787465),(1567,14295834808),(1573,3800421137435417001991),(1584,12282159236),(1589,272378244514564324466885181462),(1591,14430052536),(1594,1507382),(1600,4612122917624860639254),(1605,990910679573217413),(1608,17114579119),(1614,14020097521897586565149),(1621,17114456254),(1625,9076770979996205965462),(1633,14093884498192558989367),(1654,1008923977697968213),(1661,140204712960188),(1662,7563957791726800871560),(1668,11806353092076257116189),(1673,140204712960220),(1677,1148518522240155798),(1685,314474552710761667876400570416),(1688,16510623957),(1697,14020088513049064284205),(1701,31133566520765789206003734),(1710,140200484135007),(1716,12986944727637813633041),(1727,1013430876733251744),(1741,8302007725051845279901),(1749,108202919607636519910301769),(1752,255046176679795867854066466838),(1755,1396163716931960851),(1756,15385147574503101579341),(1757,1918587496001439842308),(1759,26296165952668867930267652),(1760,1013431975707672733),(1761,14020088513049064382509),(1768,14564368470),(1770,14563328084),(1802,124826276812127629019258942),(1805,1769655),(1809,1139548160047980757),(1811,3136189716049103593478),(1816,15237506057474727665705),(1819,314474552969101674194794111049),(1822,11363649245956354228265),(1827,1531292598890307652),(1828,12544348975607361216585),(1829,12618144960200965808201),(1832,107598235323386772274356229),(1840,309517956776577237111638802478),(1851,4665484110048257434146167671890056),(1862,15053106165233746616398),(1864,135805055565988),(1871,11363487112520941248532),(1883,99135754523020228232028167),(1905,1148519072331612183),(1920,126034354081518715711144013),(1936,314465485176778209904411656236),(1939,1062963875161702575),(1952,125907840344228),(1961,37782068178780599597047837),(1962,1724930340168572998)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2754677 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x11ec49680a50235 0x27d425a8b6d0ca6 0x152408088b112e2 0x217415883a10be6) (w 0x1c43185a10006 0x31ac0b18200814b 0x2b62d083a11a96 0x10d4317816315ed)) (q (w 0xfe402580e507fa 0x31420181150222 0xcf410e807b015a 0x14c409585bf036e) (w 0x28443080a5109e 0xac442a85f30aea 0x1c43180ff109a 0x1ee001885d0a92))) (q (q (w 0x1d4c27a88d316d1 0x26471e82050bfe 0xb54001885d0a92 0x1f02050c1450d1e) (w 0x8d44fa82e10e06 0x168412780a10ca6 0x1a3c16a800310ba 0x3a7a050c61d0c3e)) (q (w 0x2e4437880690122 0x2b0427a87a30366 0x22e43ed86b50d66 0x1f243e088b10e0a) (w 0x7a425a804d00a2 0x187c34782d50a92 0xe8471b80a10c3a 0x1362f9800310ba)))) (q (q (q (w 0x50c38a87490409 0x6ca048c92d0196 0x20cc3ed80691582 0x11ec048816d01ba) (w 0xac42a48e4b13ea 0x187430f868f05aa 0x21741d08e370142 0x24602685f30006)) (q (w 0x1a44248317114d 0x152404888b1141e 0x38dc30f868f05aa 0x1a62f9800310ba) (w 0x79c4fa83130f8d 0x13406280690ca6 0x2154339807b10ca 0x218c2f983a10562))) (q (q (w 0xbc044800710b6 0x219c001885d0a92 0x186c1a783cc805f 0x171431f836f0b3e) (w 0x54430584430b96 0x13611083a1082e 0x142407b84490089 0x1bd454840458246)) (q (w 0x1a4c40182b280d3 0x1dac38d880d07e2 0x4b41348c23011e 0x11403487530fe2) (w 0x1b346d8816f02e2 0x118443282d50466 0xc42e83a101f2 0xbc1f285a11146))))) (q (q (q (q (w 0xc640b7836080d3 0x11616a8123008a 0x1d644b887f701f5 0x324022812d0ea6) (w 0x21842d08069018e 0x219416a86cd009a 0x21741f280f908c2 0x6fc01788a30006)) (q (w 0x1424035800a808b 0x213c083810d01ce 0x2a04277846f05ca 0x125c32f862b099a) (w 0x18fc24c839303c2 0x182c1c785cb0b8a 0x17bc430841702a2 0x32445938221008a))) (q (q (w 0x19b42a085430a8e 0x118443282d51842 0x21741f28575078a 0x11601788a30006) (w 0x27b430d82e30ea5 0x167c09e81a10c7e 0xff4046838f0c12 0xc42e804d0d7e)) (q (w 0x2fac12c404d926e 0x1c1413e812d0626 0x1f040b8861b0e82 0x12d46a58c6b0f92) (w 0xc42e83a10cda 0x152034c5a10466 0x734325835300c6 0x1de441e889f04f2)))) (q (q (q (w 0x22c44b88ae1121a 0x1d4c3ad89550e0a 0x1a406380c9025a 0xb5406d804d10c2) (w 0x11403c884f099a 0x228c07c846110ca 0xc42e83e50742 0x32ac1fe404d805e)) (q (w 0x9f409e8313071e 0x1f243a9874113da 0xc42e84b510d2 0x78401c40558466) (w 0x1acc11584810bfa 0x227c0e6864b109a 0x1c14458890d107a 0x32409687530eb6))) (q (q (w 0x17bc4308055018e 0x1e442784cd009a 0x219416a8937008a 0xf941d080f908c2) (w 0xbc451800310ba 0x10d4430403990b6 0x202c32f8051011a 0x21742a083070e32)) (q (w 0xffc1f2816b0006 0x19b419a8a8107fa 0x4f41c740458dd2 0xb144bc89ed10c2) (w 0xebc4268753168a 0x2a041fe80450152 0x8cc44286e9066a 0x21741f283a10cda)))))) (q (q (q (q (q (w 0x15fa022c8570006 0x25c43f086c91aba 0x113c1e987930f32 0x213c4ec884d0a12) (w 0x17cc1e28a510262 0x24da026c11d0742 0x216c02288550116 0x462022c039005e)) (q (w 0x10cc31a4055868e 0x18e60a8d1319f6 0x201c3ff87050779 0x4f4370861b1b56) (w 0xe3c32f86650b3e 0x32ac29383fd011a 0xc42e8341032a 0x18c43282d50cda))) (q (q (w 0x18e02a88550be6 0x215460a8195040d 0xdbc1de406980aa 0x201c3ff87050f9e) (w 0x151c371880d0cc2 0xc42e85410a86 0x5142f9866d0d9a 0x31ac30d8c1080d7)) (q (w 0x21741d085f30cda 0xff423385a10006 0x1ee0ca83411956 0x17f43fb84c5083d) (w 0x51471e80990eb2 0x2140c3408985aa 0x31404482311a36 0x25840388c1700f6)))) (q (q (q (w 0x213442784670256 0xffc03580ff00f2 0xd040ca8cab07fa 0x21741d085f3000e) (w 0x218402a88550006 0x1a443282d500c6 0xbc01c804507ca 0x3442b402f90b6)) (q (w 0x21742a488668073 0x7c43040458006 0x174427406390b2 0x219c34180350cae) (w 0x18c01c886510b2 0x2164204885480bb 0x4b202ec05d00d3 0x31c064884b0e0a))) (q (q (w 0x18c01a85d31986 0xc42e802f10ce 0x11402e803905aa 0xbc034802f11be) (w 0xbc46f8c2110b6 0x1a2c339818a806b 0x237c00688591376 0x219a017c035005e)) (q (w 0x1c43188570676 0xbe017885a806b 0x14444328e2304d5 0x34c0b0811d109e) (w 0x195c339886710aa 0x45c42b8d311842 0x116001885f09aa 0x176069813510ad))))) (q (q (q (q (w 0x9cc02e83470311 0x386c42a406989aa 0x217c022806909aa 0x47405c4045805e) (w 0x108c58b8d7f013a 0x42c57f40698a46 0x28a416a868f0c36 0x196c269806910ca)) (q (w 0x7c234831b0cae 0x216442b88671a62 0x1a6006885f09aa 0x3442c818b15c9) (w 0x114017806880d7 0xbc42f84d51842 0x1a65018854805f 0x114017807b90b2))) (q (q (w 0xf14676402f90b6 0xc42e83730aea 0x107429f4045805e 0x21242258d430d62) (w 0x1f0450788b91b72 0x24dc4338a850d1e 0x2174187850108e6 0x5f2042c02f0006)) (q (w 0x1142ba83c50916 0x2152044c003005e 0xe8443e80850116 0x2174187850107ca) (w 0x224022802f0006 0xe841a58866808b 0x2174017804507ca 0xc0e140458006)))) (q (q (q (w 0xbc2ba80450916 0x64c63a4045878a 0x217c48b88570432 0x172a042c007008a) (w 0x182c08f81390042 0x3244593822102a2 0x213c33685630606 0x9cc0408f5310ce)) (q (w 0x217c1e284730916 0xc3c0428007008a 0x3e4001885d005e 0x7dc01d81a88043) (w 0xa4089807f1156 0xff459383e901ca 0x304c6e08c911486 0xb2414985630cda))) (q (q (w 0x20409b8867013a 0x30406280850002 0x218c42e802110c2 0x1c001804510be) (w 0xda2010c0f9005e 0x153c30e889f11fa 0x1d2a014c5f3078a 0x52c18f832107c2)) (q (w 0x1c34780290fa6 0x1bdc405816b061e 0x17cc1d08047018e 0x8cc32a864307ca) (w 0xc42e802f08e6 0x158c43740298042 0x213c01488670cda 0xc3c119824d10ae))))))) (q (q (q (q (q (q (w 0xc022885f10ba 0x25c42b4029805e 0x20443340298052 0x84001885d00aa) (w 0x75a01dc02f0052 0x1c14023c8b91d3e 0x156347879d0f2a 0x11e3478955008d)) (q (w 0x150409488950b31 0x11c3bc803306be 0x17cc1d082d500aa 0x8411e884f025e) (w 0x1c9c278804510be 0x13e43b5881307ea 0x218c23980290166 0xc3c285868f000e))) (q (q (w 0xce017800310ba 0x22e4238813f03ad 0x3adc3ce87950e76 0x204c019848d118a) (w 0x142c27c87d30ed6 0xa405980210be6 0x1a3c003886308e6 0xc42e802f061e)) (q (w 0x1eb40b68a248067 0x76c71383710796 0x1e5c72587d7091e 0x28c39d88b11232) (w 0x55c41e88331072 0x1a3c059803313f6 0xa416a804508e6 0xe8401d802f061e)))) (q (q (q (w 0x218c2f9800310ba 0x6f2019c021000e 0x11442f848b0062 0xec42a802f061e) (w 0xefa023c00310ba 0x1c1412a825b1d3e 0x234419187bd0ffe 0xbc187802905aa)) (q (w 0x17cc001885d0742 0x156010800710c6 0x11c02a80310525 0x11442f803310ce) (w 0xc601d8855005e 0x21f4009804710cd 0x1c43185f30062 0xc42e802f061e))) (q (q (w 0xe12009c0290042 0x20e4032891906de 0x7b44fd839b06fe 0x216442f85010696) (w 0x4c006885705aa 0xc42e802f061e 0x28c62581c08043 0xafc4f682331a56)) (q (w 0x136414e828910aa 0x218c239802115ca 0x215c16a8859000e 0xbc1878013001a) (w 0x1612014c00310ba 0xe04032840106fe 0x7241f5403186de 0x259c1f6883b029a))))) (q (q (q (q (w 0x39da019c50105aa 0x161408e837f0456 0xc420083d707b6 0xcc1c2887906de) (w 0x1bdc37d872d0f16 0x28c05588a11896 0x55c3e087dd0466 0xa74280814110aa)) (q (w 0x308449b85e311c2 0xc3c01488670cda 0xc42e802f08e6 0x3442b800710c6) (w 0xa6430801310b2 0x1f0405180ab02fd 0xd42a4814102ae 0x1c43184730a02))) (q (q (w 0xc3c433802910c2 0x215c001885d005e 0x1aa018c013001a 0x297a019c85904c2) (w 0x18ac19c83fd044e 0x11ac60881950a82 0x2154184884d02fe 0x19b405180ab00ae)) (q (w 0xc40ab87790f82 0xcc42f85010282 0x218c23988610052 0x215c16a8859000e) (w 0xbc1878013001a 0x366a014c00310ba 0x215415f884f0592 0xa7414483f7047a)))) (q (q (q (w 0x2b9423484d9019e 0x122c00388670042 0x2174017830f0002 0x216400688570006) (w 0x601485a90026 0xc1c2c084510af9 0x28ec1f540218f5e 0xc3c1bd85ff070a)) (q (w 0xea40ff88548063 0x228401088c5000a 0x55c3e087dd0156 0x218c42c847305e6) (w 0xc3c2808001000e 0x3442b80290062 0xc42e802f0026 0x1efc427400590be))) (q (q (w 0x2b9414e88551ea6 0x21642398001000a 0xc3c009800d10ae 0x6001885d005e) (w 0x115445088c50041 0xc417987c10fba 0x17c40a284730a02 0x215c16a8001046e)) (q (w 0xbc1878013001a 0x218c014800310ba 0x386c0354003800e 0x4001885f11c2) (w 0x1c8413540018026 0xf8c44183c28007 0xbec19381d8800b 0x1062009cb2905d6)))))) (q (q (q (q (q (w 0x2afc3b5402188c6 0x48c2838b2f179a 0xbe28287088053 0x85c0bd80590899) (w 0x19a40d240318002 0x402181ef0482 0x402182388067 0xee24e8026806b)) (q (w 0x11600083b903e1 0x269c08182b110ad 0x18c39081f110be 0x11400388630b52) (w 0x289c432885d0002 0x73c21e82ee808b 0x181c67d8d1301be 0x219402288670cda))) (q (q (w 0xe247488a8e808b 0x11e00083b902aa 0x15600083b90d09 0x85202bc0010575) (w 0x83c0a440598002 0x9ea031c44f00a6 0x34243bb8065916e 0x2d40cf406b82d6)) (q (w 0x199c161407f831a 0x1fe000807e8103 0x69c15c803d0015 0x55403f8219035e) (w 0x10c05f403d8002 0x301c42e40858002 0x22e2458dd50113 0x212047c00107a9)))) (q (q (q (w 0x232040c0010102 0xa9c35f8c190cbe 0x20600084cd0102 0x213c426803103e9) (w 0xc6c2a4809f01fa 0xb1415c807f0016 0x218c1dc815505da 0x217c0238859000e)) (q (w 0x2154154800109aa 0x404783b90116 0x218c1588858808f 0x276417f407f800e) (w 0x34c08e8133109a 0x217c43188590be6 0x11c045800700fe 0x194c44d4085803e))) (q (q (w 0xe840b588850ca2 0x2460428782811b 0x32ac5408527004d 0x1ac2a083131646) (w 0x20442782db00f2 0x214433866d0742 0x17cc02284d510be 0x11c431848b11be)) (q (w 0x40458091000e 0xf442b404790aa 0xf4201ec0010772 0x1cdc02881970032) (w 0x3b43b640198f26 0xfd423c8e4b0f82 0x15f42c08449024e 0x202c37d8725005e))))) (q (q (q (q (w 0x187441987db0032 0x152471b80a9075e 0x17cc0b583a10d1e 0x215a017c0c70192) (w 0x2340178867050e 0x7c03b803d0be6 0x11c1f2808b008a 0x40c42b401f8002)) (q (w 0x442f84d50d16 0x7e42a8047003e 0x5a40f9803b066d 0xb9c339829918c2) (w 0x400f835903a6 0x17240828760803f 0x69411886671352 0x27ec35882c50bfa))) (q (q (w 0x1a3c2808575003e 0x2d744e9402f8002 0x88c32886530476 0x234c48c89a90502) (w 0x20cc41c874112e2 0x3a01dc31b107a 0x194c23b89a9140e 0xdc434782b71b72)) (q (w 0x334140400f8002 0xb400787611352 0x56c37c84490016 0x1ac4017874b0a7e) (w 0x187c01d8b5b1b86 0x5ac2f984450686 0xc6c50b85010b52 0xb600088650d1e)))) (q (q (q (w 0xbe09180290601 0x35a201ec1250719 0x116029820f052a 0xd4c3bb864d0de5) (w 0x11e09182db142e 0x59a028c09b0015 0x5a029c30f0a02 0x2f8c5ed87dd0412)) (q (w 0x1ae16d81230a02 0x5dc24780a71395 0x1de187850108e6 0x259c3bf883b03c9) (w 0x14042c280770f7a 0x48c18782db031e 0x1dfc3e8801680ef 0x151c03b87e70fba))) (q (q (w 0xc3c09182db00d6 0x1ae13b800a802f 0x1de0d8823f1479 0x206000812b0739) (w 0x1a2a03bc00100ed 0x41dc88650046 0x219400f83b90ea2 0xc3c04440858002)) (q (w 0x219400f802310b6 0x22600f885a8047 0x1de44d689070bc1 0xdbc0b585030123) (w 0x219c4278aa505ca 0x7bc2e5886310ae 0x181c0ba82c1058a 0x1c00f81e30106)))))))) (q (q (q (q (q (q (q (w 0x21443280010ce2 0x224187885d0046 0x20c4d387508107 0x400f88650046) (w 0x219c02988548047 0x31bc49b885d10ae 0x1ca041c0010772 0xad400589250706)) (q (w 0x1aa039c0011632 0x199c33283b50542 0x213c162809b00e6 0x1994260406b8002) (w 0x330c03980c50a82 0x1d04469809b0502 0x1ac35a883d1066 0x1a3c020831b109e))) (q (q (w 0x140433884d10f06 0x1c431816b0112 0x41e2800d10ae 0x293c35f818080d7) (w 0x1ce0008b190586 0xdfc1fe817306a9 0x2043bf862b0406 0xf7c3de8a210c8e)) (q (w 0x9c7a082bd07ba 0x7d415381590c16 0x3084039865f1832 0x5c433884f0cda) (w 0x215c035885d00a6 0x15d42d4808310aa 0x22428083c5001a 0x14200bc0010046)))) (q (q (q (w 0x17c1bc830d0062 0x24346b4884d0456 0x1dc16289fb1076 0x215c34781550772) (w 0xdcc42e86710582 0x5e4003885b10aa 0xc600086a9003e 0x172c39c834d138d)) (q (w 0x2dc1ca800f12ca 0xffc2028371013a 0x26c2fe853f005a 0x2d6c6e186b10256) (w 0x213c30f884d13f6 0x10450d80450076 0xc6c018816b0be6 0x111433882c110ae))) (q (q (w 0x16a41b9868f10ba 0x2164003886310aa 0x216c3548179002e 0x3e0008023003e) (w 0x98c0ac860b0491 0x21342b780bb04e2 0x7c0bc85f3008a 0x2164431816b0d52)) (q (w 0xb0a016c00110ae 0x15bc05d86e30cbe 0xb442780470626 0x136c1dc885702d6) (w 0x19b46108937050e 0x2154431800f10ce 0x8c0038575003e 0x152007c001002e))))) (q (q (q (q (w 0xc3c42e40178ce2 0x16c030800a8047 0xc6000819e805b 0x6ea028c0010205) (w 0x4021405b8002 0x17e00081c68087 0x74a030c0010179 0x40ee406b8002)) (q (w 0x1de00082f680e7 0x7ca041c00103dd 0x44d340858002 0x26600081f4812f) (w 0x7ea04ec0010509 0x410d409f8002 0x28e00082408143 0x90a04dc0010135))) (q (q (w 0x407840a58002 0x2a60008252814f 0x98a055c00104ad 0x413240ad8002) (w 0x2e60008266816b 0xa0a05ec00104e1 0x46dd40bf8002 0x3360008dbe8197)) (q (w 0x23b2068c001050d 0x415540db8002 0x37e00082c281bb 0xba2072c00105b1) (w 0x40dc40e78002 0x3c600082f481db 0x2c207dc0010359 0x406140b18002)))) (q (q (q (w 0x3f600083588187 0x9b207ac00101e9 0x407940ff8002 0x56000801481e7) (w 0x9a05bc001016d 0x41dc40278002 0x40e00081548203 0x382082c00102a5)) (q (w 0x40a740e18002 0x42e00083c0820f 0x10ba086c00103f1 0x400441118002) (w 0x7c145885e8003 0x372004c865001e 0x217c080805515ca 0x156007801f0206))) (q (q (w 0xa42032c16b00c9 0x4bc0cd40dd801e 0x6c31b4103810e 0x474584884d14fa) (w 0x176454a8203041e 0x40c42781bd05b6 0x219c00f84691632 0x52c37d8e8c8037)) (q (w 0x21ac06380191c96 0xecc04680650126 0x6c42c85f30742 0x196c43388570636) (w 0x308402886570cb2 0x5ac2e6868b0d06 0x6409d401b88e6 0x2cc18d80650296)))))) (q (q (q (q (q (w 0xe84239816b0d1e 0x17cc04680c70192 0x1bec2128e8c803f 0x642578e47091e) (w 0x25c404984530f36 0x1b8c59c8313100a 0x37c1b7865f0b3e 0x158c6488b27004e)) (q (w 0xe84239816b0cda 0x17cc04680c70192 0x215c0288056804f 0x23840138867003e) (w 0x217c06e885d0036 0x24044800f00aa 0x424185400987ca 0x6e05b800a801f))) (q (q (w 0x15a013c10115c9 0x2442a4055821e 0x19345e38b4a8013 0x27400440579436) (w 0x18408280308013 0x1f74780876a8063 0x28142c085170c96 0x140c18d8ab307e6)) (q (w 0x3c043a0803680c3 0xa45e687e70fba 0xc0428b80908053 0x1d430f80610052) (w 0xdd418d89c502d6 0x10fc4eb40298a06 0x2d6c0a3865308ee 0x241c45c8311091e)))) (q (q (q (w 0xdd418d8cc31086 0x41c1bc40378d1e 0xae015815e80c3 0x250200dc0b10035) (w 0x2172032cc2313ce 0x1abc20a4017802e 0x1a3c6618b991086 0x25341d540758636)) (q (w 0x10c5da4089812a 0x246004847f0996 0x2194427804110a9 0x7f442c404190ae) (w 0xdfc1c6884c8127 0x2ee42f8831b02d6 0x215c430886310aa 0x940048017000e))) (q (q (w 0x257c157810d003a 0x10c05180f10122 0x24c1e284cb08fe 0x3f4020401d8012) (w 0x1ac08680d8804b 0x9402084cb0ce2 0x9600484cb0156 0x322c02f8b9f072d)) (q (w 0x132c23f8a7b055a 0x1ddc01740918012 0xa043b388b7121a 0x2441778cb3018a) (w 0x218c427831b02d6 0x19c4003809710ae 0x1a1c1e284cb08fe 0x19c400b801d004a))))) (q (q (q (q (w 0x7604983c50996 0x7600e805114f1 0x122012cc0910b1 0x24d45ad80370bfe) (w 0x219401d868f154e 0x187430f837502f2 0x21842f8816b00ae 0x3a2017c0090636)) (q (w 0x6c005806d12de 0x1f422083bb0256 0xff422d809b0ada 0x186c04180a9017e) (w 0x5ac01e884d00ae 0x218c43085f10636 0x2e0048017000e 0x2c42782e50051))) (q (q (w 0x218443185f1005e 0x3f442a885b10ae 0x9400e8017000e 0x2c01740378012) (w 0x5c42d800710c6 0x215c00e80250222 0xa62f880288017 0x2140508b15030d)) (q (w 0xa442a80d701ce 0x216c4308863109e 0x2c42b800905ca 0x5c0038025006e) (w 0x5e2005c01d0ce2 0x2941c884f10826 0x21340c88795115e 0x218c50f85f106ea)))) (q (q (q (w 0x144003885b10c2 0x9600480f3001a 0x1e540c880ff1099 0x21841ba80c30053) (w 0x294014402f8012 0x17c4017886500ee 0x24281886106ea 0x1c42d8863109e)) (q (w 0x2c012800d00a2 0x2e42f8017003a 0x217200bc16b067d 0x1cc0d3400b8016) (w 0x21d432284a7016a 0x110c42686c70456 0x16042c181cd09e2 0x218c1ab8e150fb6))) (q (q (w 0x197418d88df0062 0x215c04786570cb6 0x2c00385490d0a 0x2194004810101f6) (w 0x216c00584ab0046 0x3e400584ab0046 0xa9422b8f26803b 0x27c5da821712c2)) (q (w 0xc402180b901e2 0x142442740258012 0x22e464e884e8053 0x2c2a48cc31086) (w 0x1aa432e80250052 0x9608086890cb6 0x94430801110c5 0x1c00585491986))))))) (q (q (q (q (q (q (w 0x4600e88570012 0x215c00ec05310b5 0x4608880110016 0x160432687690fcd) (w 0x187416b80eb140a 0x5c5e883f30c3e 0x48c18d816b0be2 0x12a4307802a802f)) (q (w 0x2429880350066 0x2443040258086 0x17c03386c68053 0x3944dd8c3f0cae) (w 0x5c03d402b8012 0xa4012884f10c6 0x1c2a483c509ae 0x218c1588110802f))) (q (q (w 0x2c432801710b2 0x5e42b80070022 0x10c02c81eb1671 0x10442685a10be2) (w 0x135c003886110c6 0x200400480c504e6 0x330c18d88450fda 0x2c2a480691526)) (q (w 0x5e00b86a90022 0x5c088807f0015 0x1ed41fa40118022 0x283c19586cb1c96) (w 0x20143c987f11a96 0x152434c83af02d6 0x5e1d085f10b42 0x442008c01110ad)))) (q (q (q (w 0x215c0058011003a 0x484009884c8023 0xd941898e150fb6 0x1dc16680ed109e) (w 0x216c1f280510a92 0x6dc030401386e6 0x187400b82191482 0x4c4328e370c36)) (q (w 0x17bc028800704e6 0x4e004886107ca 0x215403586730f3d 0x15241f288610026) (w 0x44004800d00a2 0x2172005c85f0016 0x3ba006c00b12a6 0x34187802900ea))) (q (q (w 0x2d3c3bb8b768023 0x15343408a311cc2 0xc6c23985a10022 0x34187868f075a) (w 0x229a008c0290bde 0x82009c30f1eaa 0x13c40de8599010e 0x4c2a086811192)) (q (w 0xeb42e88011023a 0x15442b831b0766 0xc3c23985ef0d1e 0x216c42c88550742) (w 0x1c006802910c6 0x195c04784d5004e 0x27408086850cb6 0xac58b40118016))))) (q (q (q (q (w 0x186c1a1401389aa 0x4c4328a290d1e 0x218c32d85f109a6 0x2b9423489bb012e) (w 0x4400580070052 0xc7479040138012 0x308c0e289a91986 0x22bc45c88470d1e)) (q (w 0x200c432877f0e82 0xc6c00188070ffe 0x21542d0869902d6 0x4c42c85f510c6) (w 0x1c00684ab0052 0x24c2001c0110016 0xfdc1a180050c36 0xc3c2f880cf0d1e))) (q (q (w 0x25c42d88630306 0x1b3457284d908d2 0x1c00684ab0052 0x1600480110016) (w 0x330a009c00904d5 0x7144d48c231e42 0x1d0445788b9108e 0x201c3ff88030efe)) (q (w 0x168434c816b075a 0x1a3c2fa800d0496 0x218a00bc31b0052 0x1c0068017003e) (w 0x2154008800510b2 0x1442c801310ca 0x34255800b0006 0x1602e800a8007)))) (q (q (q (w 0x2092005c3c50071 0x143c0a38907019a 0x30443e81d50ffe 0x2c42c80138d32) (w 0x5ac002885b061e 0xc1f288550be2 0x274008800d0052 0xb2c18a83528007)) (q (w 0x151c1d38078800b 0x22e448681e48017 0x201c3ff88050efe 0x2c2a18065101a) (w 0x17bc2d080790246 0x247a006c0030742 0x266a008c547088e 0x17fc45d86b90802))) (q (q (w 0x760018866802f 0x11a00fc101126e 0x8600f831902ca 0x9600e88df1841) (w 0x9e235802d0101 0x2f40408cfd086d 0xb6266802b8256 0x662017c771003d)) (q (w 0x6437b804b048e 0x31c01687410e76 0x213440389710192 0x18c34c83a1011a) (w 0x1c431816b0116 0x218442f88550bea 0x22200cc009003e 0x3442e402d8ade)))))) (q (q (q (q (q (w 0x213c0038863005a 0x219400c886110be 0x7401283c508c2 0x132006c09d0012) (w 0x42c0288dd5066a 0x217c06d885701ea 0x74012886107ca 0x24001801f001a)) (q (w 0x1484007400d90b6 0x37442d98185084e 0x2764538400f90ba 0xe840698133109a) (w 0x218442a800710c6 0xf1400e885b001e 0x2400f800d004a 0x74057885a801f))) (q (q (w 0x216a007c00d001e 0x36006800f00ba 0x32007ce1b1111 0x22b43ff40198916) (w 0x44311871b0bda 0x7c006830f1902 0xdf402740118006 0x1d1c40e80111016)) (q (w 0x24e4017800501c6 0xc3c28081250612 0x32a008c00d003e 0x22bc6db81771ca2) (w 0x1ddc3bc88b7120e 0x16840b583b10022 0x46006801f08e6 0x9602d841b01c1)))) (q (q (q (w 0x84005801701ed 0xb6c0c785011272 0x7c0068123061e 0x9460b80988017) (w 0x5e013812b00e2 0x25c4483827f1471 0x17d43bb8779116e 0x8600f800d02d6)) (q (w 0x39243118e310f65 0xbc387871b102e 0xdd45548a5d000a 0x34001801f0bea) (w 0x18440ef8ba4800b 0x2e2c01583fd0096 0x7c09580bd00de 0x1eec06a801a804b))) (q (q (w 0x2f401f80250002 0xb9405d80ad0256 0x8405d81bf000a 0x17d40b58045109a) (w 0x219442a817906ea 0x216442f886110c6 0x2400c800d003e 0x15bc1a48671000e)) (q (w 0x1ac07e8bde8003 0x215c00e80a70002 0x2482000c01d0666 0x5c00a86dd1502) (w 0x2f409580271822 0x213c008884d08d6 0x442e885f0016 0x7401485f10cda))))) (q (q (q (w 0x1c431801f0006 0x2162002c09d10aa 0x217c280802910fa 0x14000802310ba) (w 0x1c431801f001a 0x442e400590ae 0x1426c87828013 0x5ac009400b8006)) (q (w 0x4600f800d0be2 0xa4008800b10b1 0x3400080230012 0x2e2d180048003) (w 0x6003800110c5 0x1426c800b001d 0x1ac77140058006 0x25c42a88670182))) (w 0xa4000800510b2 0x218c001800d0012 0x34400e4001800e 0x2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  intro h12 h15 h28 h44 h58 h59 h64 h76 h79 h116 h120 h122 h128 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have u124 := (R (R (R Z3937 u12 12) u60 60) u76 76)
  have good : Claims4 f s2754677 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3787,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1180,(R u37 Z1906 37),Z2771⟩,⟨⟨Z370,Z4049,Z370,Z370⟩,(R (R Z1366 u28 28) u59 59),(R u121 Z2096 121),(R u124 Z3088 124)⟩,⟨Z720,Z1544,Z2341,Z3333⟩,⟨Z980,(R Z1735 u33 33),(R (R Z2458 u44 44) u64 64),Z3620⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3833,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u120 Z1221 120),Z1958,(R (R Z2829 u53 53) u56 56)⟩,⟨Z466,(R u124 Z1433 124),(R Z2164 u122 122),(R u121 Z3143 121)⟩,⟨Z792,Z1571,Z2366,Z3445⟩,⟨Z1026,Z1773,(R u57 Z2490 57),Z3663⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3881,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u121 Z1268 121),Z2009,(R u120 (R Z2908 u116 116) 120)⟩,⟨(R Z507 u76 76),(R u85 Z1493 85),Z2219,Z3204⟩,⟨Z896,(R u79 Z1598 79),Z2382,Z3515⟩,⟨(R u21 Z1077 21),(R Z1814 u97 97),Z2586,Z3718⟩⟩,⟨⟨⟨Z180,(R (R Z3932 u12 12) u76 76),Z180,Z180⟩,Z1325,Z2050,(R u121 Z2940 121)⟩,⟨(R u79 Z645 79),Z1519,Z2299,(R Z3259 u128 128)⟩,⟨(R Z934 u81 81),Z1644,(R u79 Z2417 79),Z3574⟩,⟨Z1129,Z1862,Z2636,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3794,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1193,(R u37 Z1911 37),(R u120 Z2791 120)⟩,⟨⟨Z404,Z4064,Z404,Z404⟩,Z1372,(R Z2112 u97 97),(R u124 (R (R Z3102 u116 116) u122 122) 124)⟩,⟨(R u79 Z756 79),Z1548,Z2345,Z3351⟩,⟨(R Z988 u81 81),Z1752,Z2465,Z3639⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3841,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u120 Z1226 120),(R u37 Z1969 37),(R u120 Z2839 120)⟩,⟨Z478,(R u21 Z1449 21),(R Z2169 u122 122),Z3158⟩,⟨(R (R Z799 u12 12) u15 15),Z1583,Z2370,Z3488⟩,⟨(R Z1038 u116 116),Z1785,Z2541,Z3670⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3885,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1282 u81 81),Z2022,(R u57 Z2923 57)⟩,⟨Z532,Z1503,Z2250,(R Z3209 u122 122)⟩,⟨Z901,Z1608,Z2388,Z3522⟩,⟨(R u21 Z1083 21),Z1825,(R Z2592 u122 122),Z3724⟩⟩,⟨⟨⟨(R Z191 u76 76),Z3943,(R Z191 u76 76),(R Z191 u76 76)⟩,(R Z1336 u122 122),(R u120 Z2054 120),(R u121 Z2944 121)⟩,⟨Z671,Z1529,(R u101 Z2317 101),Z3317⟩,⟨Z944,(R Z1656 u128 128),(R u79 Z2424 79),Z3579⟩,⟨(R u21 Z1140 21),(R Z1868 u116 116),(R Z2643 u116 116),Z3767⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3813,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1206 u56 56),(R u101 Z1934 101),(R u120 Z2795 120)⟩,⟨⟨(R u1 Z414 1),Z4113,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1390,(R (R Z2140 u44 44) u58 58),(R u57 Z3111 57)⟩,⟨(R u79 Z771 79),Z1552,Z2349,Z3412⟩,⟨Z995,Z1757,Z2474,Z3651⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3868,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1235,(R u101 Z1985 101),Z2849⟩,⟨Z491,(R u21 Z1462 21),(R (R Z2193 u44 44) u59 59),(R (R Z3179 u58 58) u64 64)⟩,⟨(R u79 Z811 79),(R u79 Z1587 79),Z2374,Z3501⟩,⟨(R u21 Z1044 21),Z1798,Z2548,Z3696⟩⟩,⟨⟨⟨Z157,(R (R Z3922 u12 12) u76 76),Z157,Z157⟩,Z1305,(R Z2034 u56 56),(R u57 Z2927 57)⟩,⟨(R u79 Z551 79),Z1511,(R u124 Z2257 124),Z3231⟩,⟨Z922,(R (R Z1628 u28 28) u64 64),(R Z2406 u15 15),Z3560⟩,⟨(R u85 Z1106 85),(R Z1842 u44 44),Z2604,Z3742⟩⟩,⟨⟨⟨Z288,Z3960,Z288,Z288⟩,(R Z1340 u122 122),Z2064,(R u124 (R u121 Z3028 121) 124)⟩,⟨Z683,Z1536,Z2329,Z3321⟩,⟨Z956,Z1723,(R u79 Z2428 79),Z3602⟩,⟨(R u85 Z1157 85),(R u37 Z1875 37),Z2651,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3821,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1216,(R u101 Z1939 101),(R Z2804 u117 117)⟩,⟨⟨(R u65 Z450 65),Z4141,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u124 Z1424 124),Z2154,(R u57 Z3124 57)⟩,⟨(R u79 Z775 79),Z1558,Z2359,Z3427⟩,⟨(R Z1014 u28 28),(R Z1763 u97 97),(R Z2485 u128 128),Z3656⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3876,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u57 Z1248 57),(R u101 Z1996 101),(R u120 Z2888 120)⟩,⟨Z503,(R u85 Z1482 85),Z2201,(R (R Z3184 u58 58) u64 64)⟩,⟨Z818,Z1592,Z2378,Z3509⟩,⟨(R u85 Z1062 85),Z1808,(R Z2562 u58 58),Z3712⟩⟩,⟨⟨⟨Z173,(R (R Z3928 u12 12) u76 76),Z173,Z173⟩,(R Z1313 u58 58),(R u120 Z2045 120),(R u121 Z2936 121)⟩,⟨Z558,Z1515,(R u124 Z2266 124),(R (R Z3236 u59 59) u64 64)⟩,⟨Z927,Z1633,Z2413,Z3568⟩,⟨(R u85 Z1110 85),Z1851,(R Z2615 u59 59),Z3756⟩⟩,⟨⟨⟨(R u79 Z331 79),Z4038,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1358,(R u57 Z2076 57),(R u121 Z3038 121)⟩,⟨Z705,Z1540,Z2335,Z3326⟩,⟨Z967,Z1728,Z2444,Z3615⟩,⟨(R u85 Z1168 85),(R u101 Z1891 101),(R (R Z2669 u56 56) u60 60),Z3782⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3789,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z1182,(R u37 Z1907 37),(R (R Z2776 u53 53) u56 56)⟩,⟨⟨Z400,Z4053,Z400,Z400⟩,(R Z1367 u59 59),(R u121 Z2100 121),(R (R u124 (R (R Z3099 u116 116) u122 122) 124) u128 128)⟩,⟨Z721,Z1545,Z2342,Z3337⟩,⟨Z982,Z1749,(R (R Z2460 u44 44) u64 64),Z3632⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3835,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1222,(R u37 Z1959 37),(R (R Z2830 u53 53) u56 56)⟩,⟨Z469,(R u124 Z1435 124),(R Z2166 u122 122),(R u121 Z3144 121)⟩,⟨Z793,(R Z1577 u15 15),Z2367,Z3452⟩,⟨Z1029,Z1774,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3665⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3882,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u121 Z1271 121),Z2011,(R (R u120 Z2909 120) u128 128)⟩,⟨(R Z509 u76 76),Z1496,Z2220,(R (R Z3205 u122 122) u128 128)⟩,⟨Z897,(R u79 Z1599 79),Z2383,Z3517⟩,⟨(R u21 Z1078 21),(R Z1817 u97 97),(R (R Z2588 u116 116) u122 122),Z3719⟩⟩,⟨⟨⟨Z183,(R (R Z3933 u12 12) u76 76),Z183,Z183⟩,Z1326,(R u120 Z2051 120),(R u121 Z2941 121)⟩,⟨(R u79 Z647 79),Z1521,(R u101 Z2304 101),(R Z3260 u128 128)⟩,⟨Z936,Z1649,(R u79 Z2418 79),Z3575⟩,⟨(R u21 Z1130 21),(R Z1865 u116 116),Z2639,Z3762⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3795,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z1194,(R u37 Z1913 37),(R u120 Z2792 120)⟩,⟨⟨Z405,Z4067,Z405,Z405⟩,Z1375,Z2117,(R (R u124 (R (R Z3104 u116 116) u122 122) 124) u128 128)⟩,⟨(R u79 Z760 79),Z1549,Z2346,Z3352⟩,⟨Z989,Z1753,Z2466,Z3641⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3854,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u120 Z1227 120),(R u37 Z1970 37),(R u120 Z2840 120)⟩,⟨Z479,(R u21 Z1452 21),Z2170,Z3166⟩,⟨(R u79 Z805 79),Z1584,Z2371,Z3491⟩,⟨(R Z1039 u116 116),(R Z1788 u33 33),Z2542,Z3683⟩⟩,⟨⟨⟨Z141,Z3886,Z141,Z141⟩,Z1288,Z2024,(R u57 Z2924 57)⟩,⟨(R (R Z533 u12 12) u15 15),Z1504,(R u124 Z2252 124),(R (R Z3210 u122 122) u128 128)⟩,⟨Z903,Z1609,Z2390,Z3524⟩,⟨(R u21 Z1085 21),Z1831,(R (R Z2593 u116 116) u122 122),Z3735⟩⟩,⟨⟨⟨Z247,Z3944,Z247,Z247⟩,(R Z1337 u122 122),(R u120 Z2056 120),(R (R u121 Z2945 121) u122 122)⟩,⟨Z672,Z1530,(R u101 Z2320 101),Z3318⟩,⟨Z945,(R Z1657 u128 128),Z2425,Z3591⟩,⟨(R u21 Z1142 21),(R Z1869 u116 116),(R Z2644 u116 116),Z3769⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3816,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1213,(R u101 Z1936 101),Z2796⟩,⟨⟨Z429,Z4117,Z429,Z429⟩,Z1391,(R (R Z2141 u44 44) u58 58),(R u57 Z3112 57)⟩,⟨(R u79 Z772 79),Z1553,Z2353,Z3415⟩,⟨(R Z1010 u28 28),Z1758,Z2479,Z3652⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3873,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u57 Z1239 57),(R u101 Z1986 101),Z2850⟩,⟨Z492,Z1470,(R (R Z2194 u44 44) u59 59),(R (R Z3180 u58 58) u64 64)⟩,⟨(R u79 Z812 79),Z1588,Z2375,Z3505⟩,⟨(R u21 Z1046 21),Z1799,Z2553,Z3707⟩⟩,⟨⟨⟨Z160,(R (R Z3923 u12 12) u76 76),Z160,Z160⟩,(R (R Z1310 u28 28) u58 58),(R Z2035 u56 56),(R u57 Z2928 57)⟩,⟨(R u79 Z555 79),Z1512,Z2260,(R (R Z3232 u59 59) u64 64)⟩,⟨Z923,(R (R Z1629 u28 28) u64 64),Z2409,Z3563⟩,⟨(R u85 Z1107 85),(R Z1843 u44 44),Z2607,Z3746⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4017,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1341,(R u57 Z2067 57),(R u124 (R u121 Z3029 121) 124)⟩,⟨Z684,Z1537,Z2330,Z3322⟩,⟨(R Z957 u17 17),Z1724,Z2429,Z3610⟩,⟨(R u85 Z1159 85),(R u37 Z1879 37),Z2657,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3823,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u120 Z1217 120),(R u101 Z1940 101),Z2806⟩,⟨⟨Z455,Z4147,Z455,Z455⟩,(R u124 Z1427 124),Z2156,(R u121 Z3132 121)⟩,⟨(R u79 Z776 79),Z1560,Z2361,Z3428⟩,⟨(R Z1015 u28 28),Z1765,(R Z2486 u128 128),Z3658⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3878,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u57 Z1251 57),(R u101 Z1997 101),(R u120 Z2889 120)⟩,⟨Z504,(R u85 Z1487 85),Z2205,Z3192⟩,⟨Z819,(R u79 Z1595 79),Z2379,Z3510⟩,⟨(R u85 Z1066 85),Z1809,(R Z2563 u58 58),Z3713⟩⟩,⟨⟨⟨Z174,(R (R Z3929 u12 12) u76 76),Z174,Z174⟩,(R (R Z1314 u28 28) u58 58),(R u120 Z2047 120),(R u121 Z2937 121)⟩,⟨Z618,Z1516,(R Z2271 u76 76),(R Z3237 u59 59)⟩,⟨Z929,Z1637,Z2414,Z3569⟩,⟨(R u85 Z1111 85),Z1853,(R Z2616 u59 59),Z3758⟩⟩,⟨⟨⟨(R u79 Z334 79),Z4041,(R u79 Z334 79),(R u79 Z334 79)⟩,(R (R Z1363 u28 28) u59 59),(R u57 Z2080 57),(R u121 Z3039 121)⟩,⟨Z709,Z1541,Z2336,Z3327⟩,⟨Z968,Z1729,Z2450,Z3616⟩,⟨(R u85 Z1169 85),(R u101 Z1895 101),(R (R Z2672 u56 56) u60 60),Z3783⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3791,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1187,(R u37 Z1908 37),(R (R Z2777 u53 53) u56 56)⟩,⟨⟨Z401,Z4057,Z401,Z401⟩,Z1368,(R u121 Z2102 121),(R (R u124 (R (R Z3100 u116 116) u122 122) 124) u128 128)⟩,⟨Z723,Z1546,Z2343,Z3339⟩,⟨(R Z983 u81 81),Z1750,(R (R Z2461 u44 44) u64 64),Z3635⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3837,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u120 Z1223 120),(R u37 Z1960 37),(R u120 Z2837 120)⟩,⟨Z476,(R u124 Z1438 124),(R Z2167 u122 122),(R u121 Z3150 121)⟩,⟨Z797,Z1580,Z2368,Z3471⟩,⟨Z1032,Z1775,(R u121 Z2516 121),Z3666⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3883,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u121 Z1274 121),Z2016,(R (R u120 (R Z2910 u116 116) 120) u128 128)⟩,⟨Z512,Z1500,Z2221,(R (R Z3206 u122 122) u128 128)⟩,⟨Z898,Z1601,Z2385,Z3519⟩,⟨(R u21 Z1080 21),Z1818,(R (R Z2589 u116 116) u122 122),Z3721⟩⟩,⟨⟨⟨Z186,(R (R Z3938 u12 12) u76 76),Z186,Z186⟩,Z1328,Z2052,(R u121 Z2942 121)⟩,⟨(R u79 Z648 79),Z1524,(R u101 Z2307 101),(R Z3261 u128 128)⟩,⟨Z941,(R Z1654 u128 128),Z2420,Z3577⟩,⟨(R u21 Z1131 21),Z1866,(R Z2641 u116 116),Z3763⟩⟩⟩,⟨⟨⟨⟨Z35,Z3800,Z35,Z35⟩,Z1196,(R u101 Z1932 101),(R u120 Z2793 120)⟩,⟨⟨(R u1 Z408 1),Z4068,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1388,Z2135,Z3105⟩,⟨(R u79 Z762 79),Z1550,Z2347,Z3403⟩,⟨Z990,Z1754,Z2468,Z3644⟩⟩,⟨⟨⟨Z88,Z3861,Z88,Z88⟩,(R u120 Z1228 120),(R u37 Z1972 37),(R u120 Z2841 120)⟩,⟨(R Z480 u12 12),(R u21 Z1455 21),Z2188,Z3167⟩,⟨(R u79 Z806 79),(R u79 Z1585 79),Z2372,Z3495⟩,⟨(R Z1040 u116 116),(R Z1791 u33 33),Z2545,Z3689⟩⟩,⟨⟨⟨Z151,(R (R Z3895 u12 12) u76 76),Z151,Z151⟩,Z1294,Z2026,(R u57 Z2925 57)⟩,⟨(R (R Z534 u12 12) u15 15),Z1506,Z2254,Z3211⟩,⟨(R Z906 u17 17),Z1620,Z2394,Z3525⟩,⟨(R u85 Z1103 85),(R Z1839 u44 44),Z2594,Z3737⟩⟩,⟨⟨⟨Z284,Z3946,Z284,Z284⟩,(R Z1338 u122 122),(R u120 Z2057 120),(R u124 (R u121 Z3026 121) 124)⟩,⟨Z674,Z1532,(R u101 Z2322 101),Z3319⟩,⟨Z946,(R Z1658 u128 128),(R u79 Z2426 79),Z3594⟩,⟨(R u21 Z1144 21),(R Z1870 u116 116),(R Z2645 u116 116),Z3773⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3817,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1214,(R u101 Z1937 101),Z2797⟩,⟨⟨(R u65 Z434 65),Z4133,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1392,(R (R Z2143 u44 44) u58 58),(R u57 Z3117 57)⟩,⟨(R u79 Z773 79),Z1554,Z2356,Z3424⟩,⟨(R Z1011 u28 28),(R Z1760 u97 97),(R Z2482 u128 128),Z3653⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3874,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u57 Z1242 57),(R u101 Z1987 101),Z2851⟩,⟨Z495,(R u85 Z1475 85),(R (R Z2195 u44 44) u59 59),(R (R Z3181 u58 58) u64 64)⟩,⟨(R u79 Z813 79),(R u79 Z1589 79),Z2376,Z3506⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z1800,Z2557,Z3708⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z3924 u12 12) u76 76),(R Z162 u12 12),(R Z162 u12 12)⟩,(R (R Z1311 u28 28) u58 58),Z2042,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨(R u79 Z556 79),Z1513,(R u124 Z2261 124),(R (R Z3233 u59 59) u64 64)⟩,⟨Z924,(R (R Z1631 u28 28) u64 64),Z2411,Z3564⟩,⟨(R u85 Z1108 85),(R Z1844 u44 44),Z2610,Z3749⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4026,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1353,(R u57 Z2070 57),(R u121 Z3036 121)⟩,⟨Z690,Z1538,Z2332,Z3323⟩,⟨(R Z959 u17 17),Z1726,Z2435,Z3613⟩,⟨(R u85 Z1166 85),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2663,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3825,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u120 Z1218 120),(R u101 Z1941 101),Z2823⟩,⟨⟨Z459,Z4153,Z459,Z459⟩,(R u124 Z1429 124),Z2158,(R u121 Z3137 121)⟩,⟨Z777,Z1562,Z2362,Z3430⟩,⟨Z1017,Z1770,(R Z2487 u128 128),Z3660⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3879,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1256 u17 17),(R u101 Z1998 101),(R (R u120 (R Z2906 u116 116) 120) u128 128)⟩,⟨Z505,(R u85 Z1488 85),Z2217,Z3193⟩,⟨Z883,(R u79 Z1596 79),Z2380,Z3512⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z1811,(R Z2565 u58 58),Z3715⟩⟩,⟨⟨⟨Z177,(R (R Z3930 u12 12) u76 76),Z177,Z177⟩,Z1315,Z2048,(R u121 Z2938 121)⟩,⟨(R (R Z640 u5 5) u15 15),Z1517,Z2276,Z3257⟩,⟨(R Z930 u81 81),Z1638,(R u79 Z2415 79),Z3570⟩,⟨(R u85 Z1112 85),Z1855,(R Z2618 u59 59),Z3759⟩⟩,⟨⟨⟨(R u79 Z335 79),Z4042,(R u79 Z335 79),(R u79 Z335 79)⟩,(R (R Z1364 u28 28) u59 59),(R u57 Z2083 57),(R u121 Z3040 121)⟩,⟨Z718,Z1542,Z2339,Z3328⟩,⟨Z969,Z1732,(R (R Z2456 u44 44) u64 64),Z3618⟩,⟨(R u85 Z1170 85),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2753,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3792,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1188,(R u37 Z1910 37),(R u120 Z2790 120)⟩,⟨⟨Z403,Z4058,Z403,Z403⟩,Z1369,(R u121 Z2106 121),(R (R u124 (R Z3101 u122 122) 124) u128 128)⟩,⟨(R u79 Z753 79),Z1547,Z2344,Z3341⟩,⟨(R Z985 u81 81),Z1751,Z2462,Z3637⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3840,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u120 Z1224 120),(R u37 Z1961 37),(R u120 Z2838 120)⟩,⟨Z477,(R Z1441 u76 76),(R Z2168 u122 122),(R Z3155 u117 117)⟩,⟨(R (R Z798 u12 12) u15 15),(R u79 Z1582 79),Z2369,Z3475⟩,⟨(R Z1037 u116 116),Z1782,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3668⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3884,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u121 Z1277 121),Z2020,(R (R u120 (R Z2911 u116 116) 120) u128 128)⟩,⟨Z528,Z1501,Z2222,(R (R Z3207 u122 122) u128 128)⟩,⟨Z899,Z1606,Z2387,Z3521⟩,⟨(R u21 Z1081 21),Z1822,(R (R Z2591 u116 116) u122 122),Z3722⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R Z3939 u12 12) u76 76),(R Z188 u76 76),(R Z188 u76 76)⟩,Z1331,(R u120 Z2053 120),(R u121 Z2943 121)⟩,⟨(R u79 Z657 79),Z1527,(R u101 Z2311 101),(R Z3262 u128 128)⟩,⟨Z943,(R Z1655 u128 128),(R u79 Z2421 79),Z3578⟩,⟨(R u21 Z1133 21),(R Z1867 u116 116),(R Z2642 u116 116),Z3764⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3810,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1199,(R u101 Z1933 101),(R u120 Z2794 120)⟩,⟨⟨(R u1 Z411 1),Z4069,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1389,(R (R Z2138 u44 44) u58 58),(R u57 Z3106 57)⟩,⟨(R u79 Z766 79),Z1551,Z2348,Z3410⟩,⟨Z992,Z1755,Z2472,Z3645⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3866,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1229,Z1983,(R u120 Z2842 120)⟩,⟨(R Z481 u12 12),(R u21 Z1456 21),(R (R Z2191 u44 44) u59 59),Z3178⟩,⟨(R u79 Z807 79),Z1586,Z2373,Z3500⟩,⟨(R Z1041 u116 116),Z1797,Z2547,Z3691⟩⟩,⟨⟨⟨Z153,(R (R Z3918 u12 12) u76 76),Z153,Z153⟩,Z1296,Z2029,(R u57 Z2926 57)⟩,⟨(R u79 Z550 79),Z1507,(R u124 Z2255 124),Z3227⟩,⟨Z920,(R Z1627 u28 28),Z2399,Z3545⟩,⟨(R u85 Z1104 85),(R Z1840 u44 44),Z2600,Z3739⟩⟩,⟨⟨⟨Z287,Z3953,Z287,Z287⟩,(R Z1339 u122 122),Z2059,(R u124 (R u121 Z3027 121) 124)⟩,⟨Z677,Z1533,Z2325,Z3320⟩,⟨Z954,Z1712,(R u79 Z2427 79),Z3598⟩,⟨(R u85 Z1156 85),(R u37 Z1873 37),Z2650,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3820,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u120 Z1215 120),(R u101 Z1938 101),Z2799⟩,⟨⟨(R u65 Z449 65),Z4140,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1393,Z2145,(R u57 Z3118 57)⟩,⟨(R u79 Z774 79),Z1557,Z2358,Z3425⟩,⟨(R Z1013 u28 28),(R Z1761 u97 97),(R Z2484 u128 128),Z3654⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3875,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u57 Z1245 57),(R u101 Z1995 101),(R Z2858 u117 117)⟩,⟨Z502,(R u85 Z1481 85),Z2198,(R Z3183 u58 58)⟩,⟨Z817,(R u79 Z1591 79),Z2377,Z3508⟩,⟨(R u85 Z1060 85),Z1801,Z2560,Z3710⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z3925 u12 12) u76 76),(R Z163 u12 12),(R Z163 u12 12)⟩,(R (R Z1312 u28 28) u58 58),(R u120 Z2043 120),(R u121 Z2935 121)⟩,⟨(R u79 Z557 79),Z1514,(R u124 Z2263 124),(R (R Z3234 u59 59) u64 64)⟩,⟨Z925,(R (R Z1632 u28 28) u64 64),(R u79 Z2412 79),Z3566⟩,⟨(R u85 Z1109 85),Z1849,Z2613,Z3752⟩⟩,⟨⟨⟨Z319,Z4034,Z319,Z319⟩,Z1355,(R u57 Z2074 57),(R u121 Z3037 121)⟩,⟨Z695,Z1539,Z2333,Z3325⟩,⟨(R Z962 u17 17),Z1727,Z2439,Z3614⟩,⟨(R u85 Z1167 85),(R u101 Z1889 101),(R (R Z2668 u56 56) u60 60),Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3830,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1219,Z1957,Z2824⟩,⟨Z465,Z1431,Z2161,(R u121 Z3138 121)⟩,⟨Z791,Z1566,Z2365,Z3441⟩,⟨Z1020,Z1771,Z2488,Z3661⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3880,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u121 Z1265 121),(R u101 Z2000 101),(R (R u120 (R Z2907 u116 116) 120) u128 128)⟩,⟨(R Z506 u76 76),(R u85 Z1490 85),Z2218,Z3194⟩,⟨Z894,Z1597,Z2381,Z3514⟩,⟨Z1076,(R Z1813 u97 97),(R Z2567 u58 58),Z3716⟩⟩,⟨⟨⟨Z179,(R (R Z3931 u12 12) u76 76),Z179,Z179⟩,Z1316,(R u120 Z2049 120),(R u121 Z2939 121)⟩,⟨(R (R Z642 u5 5) u15 15),Z1518,(R u37 Z2278 37),(R Z3258 u128 128)⟩,⟨(R Z932 u81 81),Z1643,Z2416,Z3572⟩,⟨Z1128,Z1859,(R Z2619 u59 59),Z3760⟩⟩,⟨⟨⟨(R Z349 u69 69),Z4043,(R Z349 u69 69),(R Z349 u69 69)⟩,(R (R Z1365 u28 28) u59 59),(R u121 Z2093 121),(R u121 Z3041 121)⟩,⟨Z719,Z1543,Z2340,Z3331⟩,⟨Z970,(R Z1734 u33 33),(R Z2457 u44 44),Z3619⟩,⟨(R u85 Z1171 85),Z1905,Z2770,Z3786⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
