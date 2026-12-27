import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2570404 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 33538661834773) (lf 16711885015) (lf 3342667)) (node (lf 10134659219) (lf 69823216607263) (lf 136905372803303) (lf 15301640227)) (node (lf 34086941048854) (lf 127008023044231) (lf 132507192058031) (lf 16107724912)) (node (lf 1044928033423917192) (lf 5436465169) (lf 8389492796) (lf 1044928033423917192))) (node (node (lf 10000343173) (lf 31339772698647) (lf 139103053766869) (lf 14362001424)) (node (lf 12147925139) (lf 1597507) (lf 9150666052579048063176) (lf 100066832859176)) (node (lf 95119098552453) (lf 128106595131529) (lf 62129789599792) (lf 117661971955796)) (node (lf 7315365933) (lf 6107603027) (lf 69827176546366) (lf 7315365933))) (node (node (lf 11208351879) (lf 171527639580712) (lf 1876069) (lf 15301640220)) (node (lf 12282159251) (lf 97926090784102505085681668) (lf 62129722662957) (lf 109963242962996)) (node (lf 56628540153895) (lf 1925339) (lf 811059) (lf 126459138850916)) (node (lf 7449600047) (lf 5704810516) (lf 17249067249) (lf 7449600047))) (node (node (lf 900812293645844612) (lf 11658617006051033448476) (lf 60480052543526) (lf 16912449566)) (node (lf 1777801) (lf 1630279) (lf 9298240007368016167084) (lf 131953610063926)) (node (lf 8486322024707362447522) (lf 5302181903) (lf 8523849851) (lf 16912449643)) (node (lf 132503030849705) (lf 122610110882003) (lf 3195179) (lf 132503030849705)))) (node (node (node (lf 1597573) (lf 270246767524986900) (lf 16711885001) (lf 3211631)) (node (lf 12013723795) (lf 17114325175) (lf 136904835915945) (lf 1925155)) (node (lf 319523) (lf 8486466157489704943750) (lf 140203773452495) (lf 16913031292)) (node (lf 1433773) (lf 7583965257) (lf 139104127525053) (lf 1433773))) (node (node (lf 11074183301) (lf 252231819058266134) (lf 138553297944780) (lf 16912449552)) (node (lf 14295408773) (lf 811075) (lf 9150666052579047833768) (lf 116559507521576)) (node (lf 125905424130181) (lf 8560262138234951729288) (lf 132507192107185) (lf 15772319828)) (node (lf 12684992677) (lf 14430150867) (lf 140204578693311) (lf 12684992677))) (node (node (lf 13356032135) (lf 12819341499) (lf 55531914428452) (lf 16912449564)) (node (lf 14429905047) (lf 112713432342661) (lf 68726792429645) (lf 126455917625396)) (node (lf 88859811084653856798556166) (lf 5167947789) (lf 2056403) (lf 16644866148)) (node (lf 12819226791) (lf 121510330671253) (lf 17249018097) (lf 12819226791))) (node (node (lf 13691363460) (lf 139100906021045) (lf 128108608413863) (lf 12080021539)) (node (lf 50029859676187) (lf 47833655336967) (lf 1957999) (lf 13422362691)) (node (lf 1384489) (lf 14966989007) (lf 8523833403) (lf 16644964464)) (node (lf 16174686381) (lf 118211661586583) (lf 3326251) (lf 16174686381)))) (node (node (node (lf 1335443) (lf 103915996995749) (lf 14832853203) (lf 3252619)) (node (lf 1220629) (lf 1144019321196298414) (lf 132506789388457) (lf 16107462768)) (node (lf 1368227) (lf 43985364615176) (lf 9372026984762366017742) (lf 125357748158536)) (node (lf 1532079) (lf 132505178595529) (lf 1139548160517701820) (lf 1532079))) (node (node (lf 1105927) (lf 105015642742935) (lf 122610177982670) (lf 1335324)) (node (lf 1237015) (lf 1859779) (lf 1007723) (lf 11275165736)) (node (lf 125906229436549) (lf 1695949) (lf 9445818464107210014896) (lf 139652204838996)) (node (lf 15906218125) (lf 14430134419) (lf 1153061709118423230) (lf 15906218125))) (node (node (lf 40134926016521) (lf 1548349) (lf 130307497435301) (lf 11274616862)) (node (lf 1237141) (lf 125908377247941) (lf 132507057823917) (lf 139650057355316)) (node (lf 100616656707719) (lf 14832738501) (lf 1728691) (lf 131956831289446)) (node (lf 16040452239) (lf 990909030104334484) (lf 3293443) (lf 16040452239))) (node (node (lf 43432789811215) (lf 139100905971885) (lf 1071984270166999206) (lf 1335363)) (node (lf 14631256219) (lf 127007486189767) (lf 69826572574799) (lf 14362001475)) (node (lf 216195324652584968) (lf 16040714439) (lf 17114816731) (lf 17047683198)) (node (lf 3557187603) (lf 972895731106496662) (lf 3178813) (lf 3557187603)))) (node (node (node (lf 4630585349) (lf 99517749035156) (lf 16846151899) (lf 1335312)) (node (lf 29139004465157) (lf 1548465) (lf 136905372803273) (lf 16912769148)) (node (lf 29139809902597) (lf 119310502125705) (lf 9372022478413690945710) (lf 131954818023496)) (node (lf 3288703013) (lf 131955422773448) (lf 8523825262) (lf 3288703013))) (node (node (lf 10134560903) (lf 104465886920854) (lf 6913040483) (lf 1597468)) (node (lf 47830836371463) (lf 42336097181701) (lf 2056427) (lf 139649252048936)) (node (lf 8412526040113556504708) (lf 1695939) (lf 1007715) (lf 131955757547606)) (node (lf 4228259887) (lf 46734747664404) (lf 141304359002353) (lf 4228259887))) (node (node (lf 11342520453) (lf 33538661785629) (lf 1062975421309026468) (lf 15301640222)) (node (lf 14563860617) (lf 7822338331541218279556) (lf 139104127590605) (lf 116560447045686)) (node (lf 127005875364007) (lf 15906480269) (lf 17181909208) (lf 16107044971)) (node (lf 26941055115281) (lf 5839142934) (lf 3211559) (lf 26941055115281))) (node (node (lf 13825851535) (lf 69823216705591) (lf 132506789404901) (lf 14227767331)) (node (lf 15944663597068) (lf 127007083520135) (lf 110620845065368920025317422) (lf 15435874371)) (node (lf 128104984289445) (lf 8781650092566125265038) (lf 2072701) (lf 128104984289445)) (node (lf 12550856883) (lf 136903762043093) (lf 3342661) (lf 12550856883))))) (node (node (node (node (lf 1106053) (lf 31339638464533) (lf 136903762026697) (lf 3318163)) (node (lf 10403094675) (lf 12819325111) (lf 132506789404873) (lf 15302156388)) (node (lf 34086941016078) (lf 8486466157489772093634) (lf 140203907735759) (lf 2031683)) (node (lf 1044931881915957384) (lf 62127843418185) (lf 141304224768189) (lf 1044931881915957384))) (node (node (lf 11074084997) (lf 34638307680279) (lf 139103053717709) (lf 1925136)) (node (lf 14295408787) (lf 565315) (lf 9150666052579048063144) (lf 11274838056)) (node (lf 125905692598437) (lf 128107668971721) (lf 62129655382064) (lf 125358553464916)) (node (lf 3984766962290204639244) (lf 5704933395) (lf 141304358887615) (lf 3984766962290204639244))) (node (node (lf 13355835527) (lf 171527639564328) (lf 59380406698052) (lf 15435874332)) (node (lf 14429642899) (lf 97926681079912863791333380) (lf 68727060930637) (lf 116560312827956)) (node (lf 56627600613383) (lf 1053962173398220994) (lf 679987) (lf 15301697636)) (node (lf 11879702695) (lf 121510330785941) (lf 141304224751857) (lf 11879702695))) (node (node (lf 24740957921293) (lf 11658900734477227884572) (lf 56631426072614) (lf 17046683678)) (node (lf 118757323341960) (lf 47834058006599) (lf 8855504637150434525356) (lf 16644489270)) (node (lf 8486285992611741450374) (lf 7449731087) (lf 8389615707) (lf 16913358972)) (node (lf 16174686383) (lf 119311441649815) (lf 3244331) (lf 16174686383)))) (node (node (node (lf 1204359) (lf 252230719546621972) (lf 1794139) (lf 3244399)) (node (lf 14161207443) (lf 17114325167) (lf 128108608430249) (lf 1335403)) (node (lf 417827) (lf 1646665) (lf 140203773452463) (lf 17047249022)) (node (lf 1532077) (lf 5436416017) (lf 1153060609606910172) (lf 1532077))) (node (node (lf 13221666949) (lf 279253416822489110) (lf 138553297895628) (lf 17046683664)) (node (lf 14295670933) (lf 1614019) (lf 893035) (lf 117659019165736)) (node (lf 99517413499013) (lf 8560262142083443769480) (lf 132507192074449) (lf 131955623329876)) (node (lf 11611185293) (lf 14698586323) (lf 140203773386943) (lf 11611185293))) (node (node (lf 7305658333200028598407) (lf 16845873339) (lf 59380406452260) (lf 17046683676)) (node (lf 118209782145171) (lf 125908377215173) (lf 110016382146554406048989228) (lf 131953475846196)) (node (lf 100617059377319) (lf 14027432133) (lf 2056371) (lf 138553766936676)) (node (lf 11745419407) (lf 990910679573217476) (lf 3195139) (lf 11745419407))) (node (node (lf 13691617421) (lf 12685058221) (lf 127008828350631) (lf 12080930868)) (node (lf 50029725442067) (lf 56629748359175) (lf 69826572574823) (lf 13423370312)) (node (lf 31339370061863) (lf 16040730831) (lf 17114833147) (lf 138554572243056)) (node (lf 16174686377) (lf 122609976533143) (lf 3211577) (lf 16174686377)))) (node (node (node (lf 1597587) (lf 99517816152213) (lf 16846135515) (lf 3187075)) (node (lf 29139004465171) (lf 1564861) (lf 136904835899593) (lf 2031651)) (node (lf 1466531) (lf 128106595147973) (lf 9372026984762366017710) (lf 126457259802696)) (node (lf 1532067) (lf 132505178579145) (lf 1153060608667254972) (lf 1532067))) (node (node (lf 2617319431) (lf 104465887019174) (lf 139652943790294) (lf 11274616860)) (node (lf 47830836371475) (lf 1613893) (lf 1941739) (lf 131952670539816)) (node (lf 6641602578041397330052) (lf 1679555) (lf 9445818464107209818288) (lf 125358687682646)) (node (lf 8707709976289488437388) (lf 8043744303020015894674) (lf 1153061708313116862) (lf 8707709976289488437388))) (node (node (lf 11342520455) (lf 33539064504349) (lf 1062977070778040516) (lf 13422362654)) (node (lf 14563860629) (lf 117111747289221) (lf 139104396091597) (lf 12214362166)) (node (lf 127005875314855) (lf 15906480325) (lf 137454121795762) (lf 16644882534)) (node (lf 8781505959783715618958) (lf 990910679573102740) (lf 3326211) (lf 8781505959783715618958))) (node (node (lf 113811198697607) (lf 1135011022429913260) (lf 1044962122311188646) (lf 1597603)) (node (lf 15944730714125) (lf 113812943986823) (lf 69826572574767) (lf 14362894422)) (node (lf 252227970163572744) (lf 13893165199) (lf 17114816699) (lf 139654889193596)) (node (lf 12282405043) (lf 999917878962077846) (lf 3277117) (lf 12282405043)))) (node (node (node (lf 4630618117) (lf 846776247694688404) (lf 14967070875) (lf 1597456)) (node (lf 46731190509573) (lf 2105533) (lf 136905372803241) (lf 17046683683)) (node (lf 55528894308389) (lf 128106595147913) (lf 1974385) (lf 16644636744)) (node (lf 4094042157) (lf 131955422757064) (lf 69827176546366) (lf 4094042157))) (node (node (lf 11208302727) (lf 855784546461073558) (lf 106993846205060452603936802) (lf 13422362652)) (node (lf 47832447049751) (lf 55531042054213) (lf 1941613) (lf 100067638165556)) (node (lf 1368103) (lf 1794255) (lf 1007699) (lf 16644751446)) (node (lf 7449485359) (lf 5704925204) (lf 17249067261) (lf 7449485359))) (node (node (lf 13490004101) (lf 68723570810925) (lf 1062977070777794724) (lf 15435874334)) (node (lf 1220745) (lf 8412634141899923931268) (lf 139104127590573) (lf 117659958689846)) (node (lf 127005338427527) (lf 8707854109071898083468) (lf 16712007896) (lf 16108052592)) (node (lf 62125695672361) (lf 47834259308566) (lf 3227943) (lf 62125695672361))) (node (node (lf 360314359609671688) (lf 69823216705567) (lf 136904835916005) (lf 14228414548)) (node (lf 32987295203348) (lf 127008023109831) (lf 110621361574202983892762670) (lf 15436636262)) (node (lf 128104447385737) (lf 1712209) (lf 8389607532) (lf 128104447385737)) (node (lf 12282388627) (lf 14564384981) (lf 3195211) (lf 12282388627))))) (node (node (node (node (lf 1204357) (lf 33538661720085) (lf 14564368585) (lf 3342691)) (node (lf 12013707411) (lf 17114325179) (lf 132506789404841) (lf 15435874339)) (node (lf 1335331) (lf 7896134315035445444742) (lf 140203907735727) (lf 2031811)) (node (lf 1044931881915941000) (lf 7583965261) (lf 139105067180221) (lf 1044931881915941000))) (node (node (lf 13221568645) (lf 279253966913945638) (lf 121510666338508) (lf 16107044880)) (node (lf 117110136283283) (lf 581699) (lf 8855486620552901755048) (lf 13087604776)) (node (lf 99517145063557) (lf 8560262142083443769540) (lf 141303419363565) (lf 126458065109076)) (node (lf 11879686309) (lf 6107619411) (lf 140204578824415) (lf 11879686309))) (node (node (lf 11208417415) (lf 4228358203) (lf 59380406698020) (lf 16107044892)) (node (lf 12282159239) (lf 117111747322053) (lf 68727060930605) (lf 117659824472116)) (node (lf 56628540203047) (lf 1679437) (lf 67076786634802) (lf 15772450916)) (node (lf 12819243183) (lf 117112149942421) (lf 17249050873) (lf 12819243183))) (node (node (lf 42333143965709) (lf 12685107381) (lf 131407277777095) (lf 11274616867)) (node (lf 17044376608787) (lf 56630151028807) (lf 9298240007368015970476) (lf 138550679928886)) (node (lf 8486322021408760414342) (lf 495439944778039310) (lf 8389615675) (lf 17046683755)) (node (lf 11879686313) (lf 122609976631495) (lf 3260715) (lf 11879686313)))) (node (node (node (lf 1335431) (lf 270245118056103956) (lf 67076316872730) (lf 3285391)) (node (lf 14161240211) (lf 140200551866551) (lf 136905372803301) (lf 1925283)) (node (lf 811043) (lf 43985364631620) (lf 131407143362735) (lf 116561655005256)) (node (lf 1925293) (lf 62127843385361) (lf 1153060609606910140) (lf 1925293))) (node (node (lf 13221798021) (lf 105015642841255) (lf 140202699612375) (lf 245788)) (node (lf 117110136283269) (lf 1630403) (lf 909419) (lf 125355600674856)) (node (lf 125906229502117) (lf 8560262142083443753096) (lf 132507192074417) (lf 16644735060)) (node (lf 15906218149) (lf 14295916691) (lf 1153061709118554334) (lf 15906218149))) (node (node (lf 1122313) (lf 16845889723) (lf 130307766132901) (lf 286750)) (node (lf 118209782145159) (lf 117111478853765) (lf 139104396091621) (lf 16644472884)) (node (lf 96218610196615) (lf 14832771277) (lf 1859795) (lf 139653278580836)) (node (lf 16040452263) (lf 990910679573217428) (lf 3227907) (lf 16040452263))) (node (node (lf 17043571204103) (lf 16980091061) (lf 131407143297191) (lf 12214255651)) (node (lf 12483518610) (lf 56630687948871) (lf 62129856897103) (lf 14227767363)) (node (lf 31338833174537) (lf 14027448463) (lf 16980599003) (lf 139654083887216)) (node (lf 1466419) (lf 999917878962176198) (lf 3227961) (lf 1466419)))) (node (node (node (lf 873787397950718084) (lf 103366241173668) (lf 14832853147) (lf 3219847)) (node (lf 46731190509587) (lf 1564849) (lf 136904835899561) (lf 2031779)) (node (lf 1859747) (lf 110514274869385) (lf 8855513644349823500462) (lf 13422649416)) (node (lf 1053944579064430754) (lf 114912791199944) (lf 2089087) (lf 1053944579064430754))) (node (node (lf 4764917767) (lf 104465887019158) (lf 139652943790286) (lf 12080021532)) (node (lf 47832446984211) (lf 46734412161093) (lf 1958123) (lf 16644374568)) (node (lf 8412490009117514285188) (lf 1794253) (lf 9445818464106941382832) (lf 126458199326806)) (node (lf 1433647) (lf 1744981) (lf 1148555359906676926) (lf 1433647))) (node (node (lf 13490004103) (lf 68723570860085) (lf 1062977070778040484) (lf 14227767326)) (node (lf 1237129) (lf 125907840311429) (lf 139104396091565) (lf 13087719478)) (node (lf 127004935774343) (lf 15906611405) (lf 141303956185305) (lf 138553901154406)) (node (lf 26941189333009) (lf 1761367) (lf 3350935) (lf 26941189333009))) (node (node (lf 13825597574) (lf 1564735) (lf 1071984270166769830) (lf 13422362659)) (node (lf 33537051025429) (lf 127008023060679) (lf 69826438291535) (lf 15301640259)) (node (lf 92919941079177) (lf 16040845519) (lf 16846119099) (lf 92919941079177)) (node (lf 12550840499) (lf 999917328870719638) (lf 3350935) (lf 12550840499)))) (node (node (node (lf 2483200005) (lf 103366241058964) (lf 14698569883) (lf 13422362640)) (node (lf 46732801187861) (lf 2105521) (lf 132506789159081) (lf 17046986878)) (node (lf 55528894341157) (lf 128107132035269) (lf 62129789829200) (lf 138551887888456)) (node (lf 7315267629) (lf 1728595) (lf 8523825214) (lf 7315267629))) (node (node (lf 13355786375) (lf 31339772813353) (lf 15504023779) (lf 14227767324)) (node (lf 47832446984199) (lf 46734143692805) (lf 68727060930661) (lf 12080144436)) (node (lf 30239724216359) (lf 1925327) (lf 1007667) (lf 138552827412566)) (node (lf 3154436111) (lf 46734747664404) (lf 141304358969585) (lf 3154436111))) (node (node (lf 110512261111941) (lf 68723570810909) (lf 1892455) (lf 16107044894)) (node (lf 1777813) (lf 8412670170696942895236) (lf 130307497500845) (lf 125356540198966)) (node (lf 127005875298439) (lf 1695823) (lf 140754200363224) (lf 2031723)) (node (lf 62125695639569) (lf 5839044630) (lf 3309863) (lf 62125695639569))) (node (node (lf 360314359609655304) (lf 69823216672815) (lf 128108608659657) (lf 14362001443)) (node (lf 32987295154188) (lf 118211393151111) (lf 140203907735783) (lf 1597547)) (node (lf 792726454291169416) (lf 62127843434569) (lf 68727664902204) (lf 792726454291169416)) (node (lf 6863008549520194945170) (lf 136903762043081) (lf 3244363) (lf 6863008549520194945170))))) (node (node (node (node (lf 1335429) (lf 270246767524986916) (lf 16711885013) (lf 3178861)) (node (lf 14161191059) (lf 12819292335) (lf 136904835915977) (lf 15436374118)) (node (lf 303139) (lf 8486430125394151096454) (lf 132507191861423) (lf 16912449603)) (node (lf 10994736881380318609442) (lf 5436448785) (lf 141304224522429) (lf 10994736881380318609442))) (node (node (lf 11074117765) (lf 279253966913945622) (lf 138553297944788) (lf 2031632)) (node (lf 12147925125) (lf 680003) (lf 9150634525732254580904) (lf 109962437656616)) (node (lf 125906229469349) (lf 7969930299079227113608) (lf 132507192107217) (lf 14227955796)) (node (lf 15906250925) (lf 5839151123) (lf 140204578824383) (lf 15906250925))) (node (node (lf 13355901063) (lf 4501284810151336230938) (lf 486444291670442020) (lf 2031644)) (node (lf 14429642887) (lf 125907840344261) (lf 62129722466349) (lf 125356405981236)) (node (lf 88858040197222780681601030) (lf 7315497029) (lf 2056419) (lf 131956697071716)) (node (lf 16040468655) (lf 121510599237829) (lf 17249050865) (lf 16040468655))) (node (node (lf 11543879812) (lf 16980091067) (lf 131407277777063) (lf 11275624488)) (node (lf 32437673631771) (lf 56630687899719) (lf 9298226494919463764140) (lf 139650191573046)) (node (lf 8486322024707295297670) (lf 14027448519) (lf 8523833435) (lf 17047576702)) (node (lf 132503030833321) (lf 122609976631447) (lf 3309867) (lf 132503030833321)))) (node (node (node (lf 1597575) (lf 270246767524872212) (lf 14967087323) (lf 3342703)) (node (lf 7748434236364146507923) (lf 140200551833775) (lf 132506789388489) (lf 16107044899)) (node (lf 1351843) (lf 43985364631560) (lf 140203773255855) (lf 117661166649416)) (node (lf 1433763) (lf 7583965201) (lf 1153060609606779068) (lf 1433763))) (node (node (lf 7231862348606289805445) (lf 100617327796375) (lf 140202699579599) (lf 286748)) (node (lf 954862087049461892) (lf 1728707) (lf 876643) (lf 126455112319016)) (node (lf 125905692565637) (lf 12175328519692063703106) (lf 141303419347121) (lf 138552693194836)) (node (lf 15906349229) (lf 14698602707) (lf 1153061709118554302) (lf 15906349229))) (node (node (lf 40134925950981) (lf 9224227824150620029082) (lf 128108474179749) (lf 1335326)) (node (lf 963870385950048390) (lf 125907571875973) (lf 132507057823949) (lf 138550545711156)) (node (lf 127005338443943) (lf 15906513101) (lf 1859763) (lf 15772467302)) (node (lf 16040583343) (lf 972894631594852500) (lf 3252619) (lf 16040583343))) (node (node (lf 25840603766799) (lf 16980091053) (lf 1071984270166999238) (lf 12215148598)) (node (lf 14631002258) (lf 118211393167559) (lf 62129856897071) (lf 14228676692)) (node (lf 252227970163589156) (lf 14966972615) (lf 16980598971) (lf 16913465468)) (node (lf 3691421747) (lf 999917878962176150) (lf 3326265) (lf 3691421747)))) (node (node (node (lf 1089541) (lf 103366241173652) (lf 14967070931) (lf 245776)) (node (lf 46732801122323) (lf 2105535) (lf 128108474212521) (lf 16912449571)) (node (lf 1351717) (lf 128107132035271) (lf 9372026984762365821102) (lf 15772221512)) (node (lf 1417261) (lf 131955422773452) (lf 69827243663423) (lf 1417261))) (node (node (lf 4765048839) (lf 100617260679318) (lf 139652943757518) (lf 12214255644)) (node (lf 30238650327047) (lf 55530505183301) (lf 1925347) (lf 138549740404776)) (node (lf 8412526037914533249156) (lf 1925325) (lf 9445818463007429755056) (lf 15772336214)) (node (lf 3288719399) (lf 5704925252) (lf 141304359002361) (lf 3288719399))) (node (node (lf 110512261111943) (lf 68723570860061) (lf 1044961022799544484) (lf 14362001438)) (node (lf 1777815) (lf 125908377182341) (lf 132507057627309) (lf 109963377180726)) (node (lf 100617059360903) (lf 14832738445) (lf 17181909224) (lf 139653412798566)) (node (lf 62125695688745) (lf 5839142982) (lf 3211543) (lf 62125695688745))) (node (node (lf 113261375774854) (lf 34638576148511) (lf 1071983720075411622) (lf 13423108168)) (node (lf 33537050976269) (lf 118210990497927) (lf 69826438291503) (lf 15302418532)) (node (lf 128104447402149) (lf 16040714383) (lf 9372081034554964132026) (lf 128104447402149)) (node (lf 12148170899) (lf 119311441764553) (lf 3178821) (lf 12148170899)))) (node (node (node (lf 4630683653) (lf 1499191) (lf 9224371956933029675162) (lf 14227767312)) (node (lf 46732801122309) (lf 140750240579760) (lf 136904835670185) (lf 98967321215016)) (node (lf 99517413531813) (lf 119310502109321) (lf 62129789829168) (lf 139651399532616)) (node (lf 3020201997) (lf 5839167571) (lf 8523726910) (lf 3020201997))) (node (node (lf 10134610055) (lf 1405154423445291048) (lf 8634112179769926238370) (lf 14362001436)) (node (lf 10256632915856606773254) (lf 55530236715013) (lf 62129722662989) (lf 13087703092)) (node (lf 30239321546759) (lf 1794243) (lf 811091) (lf 139652339056726)) (node (lf 7449468967) (lf 46734747664404) (lf 17249067257) (lf 7449468967))) (node (node (lf 13490266249) (lf 68723570745373) (lf 60480052543558) (lf 2031646)) (node (lf 14563844233) (lf 8412670172895966150788) (lf 139104127393965) (lf 126456051843126)) (node (lf 6715398561535624495238) (lf 7449731143) (lf 2056315) (lf 2031851)) (node (lf 11879702697) (lf 47834259308566) (lf 3162411) (lf 11879702697))) (node (node (lf 1543675923) (lf 69823216672799) (lf 128108608659625) (lf 14362632278)) (node (lf 34636696870935) (lf 127007486173319) (lf 132507192058063) (lf 16107044931)) (node (lf 1044931881915957412) (lf 7583965263) (lf 8389607484) (lf 1044931881915957412)) (node (lf 1482805) (lf 14564384969) (lf 3293515) (lf 1482805))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x8d23bac2e707ad 0x15842ce477783e6 0xf623bdc27f0ef3 0xaec225477d873e) (w 0xa2c0ca477f897a 0x14ec2ce4285850a 0x1e0e21783ec8f03 0x15ea3c2c2e707b9)) (q (w 0x153c23847878992 0x133401582da8f13 0x15b42c583cb079a 0x20c076478b8756) (w 0x167429e82268f1b 0x1e462a183d88f1f 0x1e4e05d81ef044d 0xeea3cac56b0b15))) (q (q (w 0x29c00a4797873e 0x15842bf47998142 0x2b416683ce8f37 0x1e7e21c845e8f3b) (w 0x1b3436084030d85 0x101c204870c8f43 0x1c6c202872c8f47 0x16ec2c747a58f46)) (q (w 0x2ac1e647a78ad6 0x16fc2e287728f53 0x17ee30a85fa8f57 0x1dc23d6c26d0f4d) (w 0x1ebe3d5876f0b76 0x1b5c3d8c49f0ab9 0x14fc22447b38dc6 0x1ece3d986a08f6b)))) (q (q (q (w 0x114a1dcc39f0771 0x54c23947b7892e 0x1eee17a84728f73 0x16623dec2f507e1) (w 0x1f061eb87bf8a76 0x16323e1c2c50795 0xbdc1f947c58ad6 0x2fe2eb80be8f8f)) (q (w 0x1b322ebc1e50329 0x1b023e4c6c10812 0x1b623e5c70d0156 0x156a3e6c6bb0156) (w 0x2ac39647cf893e 0x13342c947d18d9a 0x1f562a5858c8fa7 0x1f5e36880ab0e61))) (q (q (w 0x1f6636580ab0e55 0xcbc2f386030bfd 0x54411b45ff830e 0xd841b187c08fb7) (w 0xd8e0f5829e86c3 0x163a3e0c2f70029 0x17542f447dd84da 0x2ec31b45e9830e)) (q (w 0x1f7e3c083be8c6f 0x8e23f0c3a90799 0xa1414f47e382a2 0x11223f2c26d023e) (w 0x15bc0ca45418a82 0x1fa60f982168fcf 0x1fae194834b0655 0x523f6c1a50329))))) (q (q (q (q (w 0x1cea382c6950e0a 0x1c3a3f7c3ff0812 0x1fc63f7871b0802 0x6523f9c14b0471) (w 0x16dc2ab428d851a 0x1f0615687c08feb 0x6023fbc1eb0309 0x16723fcc10f0222)) (q (w 0x154411b47fb8ace 0x1ffe14b82348ffb 0x6122f3c5e7030d 0xf62400c1e5023e) (w 0x77c0c148038f02 0x7d40678195008a 0x200640087f90112 0x44408982370cdd))) (q (q (w 0x3140608014900b 0x12740f58182900f 0x1c2c40386e69013 0xbec178870e900f) (w 0x20362df87309017 0x115a407c35309c9 0x15d42a948118596 0x204e2a182088aeb)) (q (w 0x13e419785fb0c11 0x20562b585ac8bf7 0x178c40bc6110b99 0x6b427248198002) (w 0x61240dc45308ae 0x207627281a7035a 0x207e13482710329 0xcbc00088170bf9)))) (q (q (q (w 0x208616b881a902f 0x114a411c1f30431 0x136422a482589b2 0x20a60f78224904f) (w 0x174a415c11b0891 0x7dc04745d38baa 0x69c297880e8bab 0x49c22a818508ae)) (q (w 0xedc29f84428a5f 0x20b60fc8552901f 0x15ea417c1f90329 0x2741dd48318ac2) (w 0x20d613f859c9067 0xf5a41bc1170415 0x135c1a14839873e 0xab429a853106ce))) (q (q (w 0x20ee2b9819489af 0x241ec2bb076d 0x1cca2e6c5cf0b9a 0x173e25d84bd08a6) (w 0x20fe0e481c3053d 0x14c429a834f09cd 0x173e2e787389083 0x210e38884bd0e31)) (q (w 0x1b5a2bac3af0ae9 0x15ea422c6dd0576 0x20bc11a4847868e 0xb72417c11102b2) (w 0x7cc10a42dd805a 0x7e412685529093 0x5640888195105e 0x21360a781949097)))))) (q (q (q (q (q (w 0x1ab42e484bd0d65 0x21461c4830e909f 0x212240cc819030d 0xe241864853825a) (w 0x178e2f1818690ab 0x110a42bc53b0af5 0x17f419748598a72 0x216e13281948bfb)) (q (w 0xedc42ec53b0afd 0xe2415d830c90bf 0x218e014821690c3 0x1872432c1a9042d) (w 0x115230ec389071e 0x12e441d486789b6 0x173e15985ce9077 0x8a2434c56b0b5d))) (q (q (w 0xe2439c486b83de 0x21be16b845690db 0x824438c53d0afd 0xbec436880a90e7) (w 0x21b616b83d29017 0x21d61d681fb0aa5 0x11a443bc4070ab5 0xb8441c872e90f3)) (q (w 0x156c20085c50e7a 0x11a42ab887908d2 0x21ee2e2855690f3 0x156a43ec09d0f2d) (w 0x10242ad487f8802 0x220e204855c9103 0x974442c09d0411 0x222612e857e910f)))) (q (q (q (w 0xfba445c4bd0af5 0x222431e488d8752 0xb8441c888f8ac2 0x2246234887710f2) (w 0x202c2bd85cf0619 0xc14448870f0b92 0xab4170855b0812 0x158423584690092)) (q (w 0x11ae234887f10f2 0x100439f887d0c95 0x11ac43b855b0e62 0x72c03b446b88d2) (w 0x72e2df846a80ef 0x1b0a235c46910fd 0x72c17086c51072 0x72e234887708d6))) (q (q (w 0x195a2e7c2e11071 0x224636d880b8ef6 0x85c42dc26b10b5 0x1cfc44881f302b2) (w 0xcf408887990b9e 0x72c2ad8409060a 0x12423582ad08d2 0x19522e7c5bf10f2)) (q (w 0x7cc36c83dd0176 0x4443cc82e1042e 0x1c8414d82ad0092 0x11a40e588770b9e) (w 0x12f441841cb88d6 0x1c8c398872b08d7 0x72c23485568b9f 0x115c1a984548397))))) (q (q (q (q (w 0x21e61d483ce8f33 0x224613f80bb0455 0x224e29a834f0a61 0x117a44ac3f90ab5) (w 0x69410a48978a7e 0x22660d3858d0a96 0x17fa44dc4eb0b31 0x11ca44ec0e701d2)) (q (w 0x65244fc47b087a 0x218c42448a18a16 0x1d8c42d486383e6 0xacc22c48a384da) (w 0x7d409a8214914b 0x12411b48a78316 0xa438248a9808e 0x7cc10b88490102))) (q (q (w 0x22b61b885169157 0x13d627a84f70bfd 0x11c2457c53f08c5 0x121c2ad48b1887a) (w 0x22d60e481629167 0x22de2a887fd046a 0x8dc11a88a91169 0x117a45ac0c907e2)) (q (w 0x12ec2c648b98a72 0x201606488049177 0x8f436848b5916a 0x1bc44e48bd8dce) (w 0x1b40378818917f 0x40408180e701ca 0x1be25e857c80db 0x39627482e108ed)))) (q (q (q (w 0x15f609d80b1046d 0x85a40cc47b0ab5 0x112a460c58f0a96 0x85c08b854b1176) (w 0x56411948bb843a 0x231614482329187 0x8601080230439 0x724118804502bd)) (q (w 0x231e266858c8463 0x232639584eb0e49 0xeea0e2c1c50fd9 0xf423947ed8122) (w 0x233605583ce9197 0x233e23b85470b5d 0xc42468c54f0429 0x153c10c48d3871a))) (q (q (w 0x235e1d488cc91ab 0x246cc1c70b5d 0x18c44e45d38ba6 0xc4246dc0fb01fa) (w 0x57411b48dd80a2 0x1db40ee862a91bf 0x238e17383da91c3 0xa32472c77b0cbd)) (q (w 0x4c410c428d851e 0x23a60e6823291cf 0x7cc3bb81c9046d 0x23b621c846091d7) (w 0x862477c2f90655 0xc067486590ca 0x9d411c40cf800a 0x92c2a948f18276))))))) (q (q (q (q (q (q (w 0x23d6146877691e7 0x23de173843908c5 0x16ba47cc2890eed 0xb2c09a48fb9076) (w 0x1daa47ec219079e 0x1caa47fc62903ba 0x8ca480c61f03ba 0x87c4024903808a)) (q (w 0x9bc1338194920b 0x6240c88272920f 0x242621e846e84e7 0x1b8a485c025079d) (w 0x243e366890d847a 0x16cc2d885051075 0x198405d86e49223 0x24562a384589227))) (q (q (w 0x245e38e82bb0e95 0x246601381ab0269 0x8c2020c04100ed 0x43c48c40778222) (w 0x59608881648463 0x7f20b0c11102c1 0x12e42bb41fd8226 0x146625a85188aef)) (q (w 0xc22288c4b50a21 0x12d428a4309855a 0x144e25a85128a2b 0xc1a181c2ad0605) (w 0xac421f4307855a 0xc161568304887f 0xb7a1d9c2af0765 0xaac16c42df8556)))) (q (q (q (w 0xb6e15582da85b3 0x59a0afc11102bd 0x4440b141678222 0x145e25a851682c7) (w 0x1392271c4b309c5 0x12cc27044e58966 0x139e25984e689c3 0x4ca09ac10f0269)) (q (w 0x43c09b4133821e 0x4e60878138826f 0x235a16ec2ab05b9 0x43c0e248d787f6) (w 0x22b625a88ac838b 0x51a265c4ab0995 0x4240a441478212 0xb0e15182c28293))) (q (q (w 0x13ea160c2a30581 0x12b427c44fb895a 0x10ee257843a89f3 0x156a403c69d100d) (w 0x9c444c491987fa 0x6360c684d69133 0x229a26bc4b31039 0xcfc3c5481d8326)) (q (w 0x13d625684f48f17 0x22d23f2c10f0fc9 0x174400048a7843e 0x62e580008ba3) (w 0x61a2e5c5df030d 0x17940c345df8bc2 0xcbe300832e830f 0x172a21dc6050875))))) (q (q (q (q (w 0x185400045cb8c26 0x177e30a85de8003 0x17b22edc6110bb5 0x18340c345e18c22) (w 0x174630185d0830f 0x522f2c5f50bdd 0xabc00a43398672 0xaae1558014855f)) (q (w 0x522f6c6fd0029 0xab400a42a18542 0xac61588014855b 0x52199c3330029) (w 0x1a9400a433f867e 0x17d637b80148bdf 0x52300c6eb0029 0x1c2400a46038dde))) (q (q (w 0x183638580148c0b 0x52308c7010029 0x1b5400a46138de6 0x1a9637d80148c2b) (w 0x5235fc6bf0029 0x18e400a461b8c36 0x4e0098342802b 0xd0a31cc6730685)) (q (w 0x3c1a140098012 0xd0e3468638801f 0x17b221fc115087d 0x19c415045ed8d16) (w 0xac608a82b08543 0x17ba21dc10d0875 0x1a0c2fa45ef8cce 0x180633b86008beb)))) (q (q (q (w 0x1812301c67b0c05 0x1a7430646058d32 0x184634886108c1b 0x1852309c67f0c25) (w 0x1a1c35246158cde 0x199e33586be8c73 0x5230cc6190c35 0x20bc11c40158c62)) (q (w 0x19be19a878a8c37 0x2002297c4950a5d 0x1504103467183e6 0x8c09a45418236) (w 0x1c12339c21910ca 0x1d7c004800f0026 0x31406082aa8d07 0x31406087048d17))) (q (q (w 0x1a9606780e28d1b 0x1afe27181af0b1d 0x1b560c081a50271 0x1b22375c28d0469) (w 0x1732377c6c105ce 0xf641ee83a705d2 0x1bde09282188de7 0x54415746fb83e6)) (q (w 0x1afc2c546fd8ffa 0x1c061e583530d7f 0x1c408088bf0205 0x46c10347098206) (w 0x1be037853d0e17 0x7d43c5c0290429 0x14e42bd4801903a 0xe8440b481d888a)))))) (q (q (q (q (q (w 0xe2418848178746 0x87408b8448905f 0xf041db80910a7e 0x22fe0d684e2916b) (w 0x69c3f3491b86aa 0x15623f3c5930b1e 0x15ac2d8491d87f2 0xa40d68134923f)) (q (w 0x163c2a58215042e 0x200410b49218b26 0xe14197480183ea 0x15241f8437f86fe) (w 0x248e0a088ec870b 0xeea492c35509c5 0x10b434149278f02 0x21a448f83751253))) (q (q (w 0x24b62b7858e9257 0x118a497c02d05b5 0x9fc2cf49318282 0x24d617983269267) (w 0x24ac49bc3550b1d 0x1e0a495c56b0f8a 0x1084341493985de 0x15ac3e2858f06aa)) (q (w 0x1f0e21187c29277 0x247a49ec13f0451 0x13ac22f493f8b76 0x9ec2ce49418872) (w 0x43422286809287 0x12f42214945820e 0xaa437a8707128f 0x17c413046f58546)))) (q (q (q (w 0x17c625e881c84c3 0x15fa258c4b10af5 0x1f1212bc2570aca 0x252e26a89498b76) (w 0x7c16085d30bf1 0x16e440a42c18546 0x12be25784448bf3 0x12c2112c1b90449)) (q (w 0x9b43f444b18956 0x253e1368848929b 0x12ba4a8c2f508dd 0xb415544af8956) (w 0x255626a813492a7 0x24009800f0be9 0xea41fb87bc92af 0x9b434c88a292b3))) (q (q (w 0x256e27e84749147 0x254a4aec2750b39 0x182c27c4953821e 0xf3c1a884288c17) (w 0x9c426a87c492bf 0x258e400819492c3 0x11c24b2c0130559 0x184a4b3c50102b2)) (q (w 0x1cdc0098009001e 0x29443288fc92d3 0xfc247ec79d03ee 0xc9a4b5c2f7019a) (w 0xe43418393058a 0x24e41f683f1085a 0x258a162c2f70752 0xa144884963903e))))) (q (q (q (q (w 0xa1447d49118b82 0x23ee2e081e903c6 0x25b61c883930d05 0xf341e7835105b5) (w 0x25c600280a512df 0x16324b9c56f0b19 0x25d60ca881f09aa 0x254a2d4c5a90aa5)) (q (w 0x2416d4977801e 0x25e61e683cf06a2 0x16d24bdc5b70f89 0x78c0ca497d86e2) (w 0x16b43b3497f83d2 0x43c10a49818972 0x12d44c049838226 0x25864b082849303))) (q (q (w 0x16324c2c54b0431 0x217a4c3c54b1236 0x203a4c4c8b504a2 0xbdc4b2480f897a) (w 0xbd41f9496585de 0x1fac16f83289317 0x11bc0e6815e931b 0x1fac1cb498f88e6)) (q (w 0x12dc21f49918656 0xcac0128324887f 0x265616f83249327 0x14523c5c78b042d) (w 0x247c40a8997839e 0x266e49b897a9333 0xfca4cec4130aed 0xaba4cfc2f7019a)))) (q (q (q (w 0x15842cc49a18762 0x269628285ae9347 0x134e26984230f29 0xa94151830d0dd1) (w 0x26a60a58232934f 0x11ba4d5c42d07d9 0x11c24d6c4fd0906 0xc1a4d7c46f0396)) (q (w 0x10042ac49b186e2 0x10ac19a84269367 0x10ae0558216884f 0x15724dac2cb0269) (w 0x13ac28e49b78b92 0x26ee1b783089373 0x4d24dec4cd0b15 0x13f447d49bf805a))) (q (q (w 0x270e01e83069383 0x14da465c03b1195 0x45c10649c5899e 0x27262df8558938f) (w 0x22224e5c2e7061d 0x18cc35b89cd8ac2 0x273e4e485c50d72 0x274611b803b01c5)) (q (w 0xf724e7c9cf0ab1 0x17142ac49d385c6 0x25224ebc6b713ab 0x1414483829f0a52) (w 0x55c11c452990d2 0x273e4e786b493b3 0x276e419825d10b9 0x1240e6846d02c5)))))))) (q (q (q (q (q (q (q (w 0x277e2dd886893bb 0x249a4f0c0b10ef9 0x170c2ac49e3813a 0x3243fe83f093cb) (w 0x27a602a82ae93cf 0xc424f5c4930ab5 0xdbc18349ed8576 0x117a4f8c3ef13df)) (q (w 0x167a4f9c4ed05ca 0x2ec3be49f589d6 0x178c279859893ef 0x158412b857f04be) (w 0x27ee358866513f3 0x1a9c4fec39f0ee9 0x120424c86ab0d5e 0x1acc2e4855d1366))) (q (q (w 0x1aa44e486b913f6 0x1ad412185e113ae 0x1a7a4ebc9cf0c66 0x26fa4fdc9cf04da) (w 0x163446681ad08a2 0x85c10e854b0aa2 0x1a7c4eb80ab13f6 0x9fc4014451939e)) (q (w 0x1aac2dd86b9137f 0x38c05880c70ca2 0x27ee01682db00aa 0x27ec22788770d69) (w 0x1ea435089530846 0x15440fb81f3119a 0x275c0558217043a 0x9b422889cf0d3e)))) (q (q (q (w 0x4d2228c9cf0d3e 0xc324fdc02d089e 0x233415989ff85ce 0x28064e7869f13ae) (w 0x31c1f8803d01c5 0xe242f78a010d56 0x86435786b303ee 0x113c40c848d0d4e)) (q (w 0x21dc05582cb05ae 0x275c4e7869f119a 0x154414d82169403 0xa6c10e4a038156) (w 0x26e43574a05805a 0xb6c427837f090e 0x28042f286b90d66 0x90c4e488770b92))) (q (q (w 0x10a42058a050d6a 0x280c46687a906a2 0x275c05586b10d46 0x114435b89cf0d3e) (w 0xdfe29d83d88487 0x156435a440b8afe 0xb344da42438486 0x864432813488a3)) (q (w 0xeec00f80008bcb 0x2e411f85eb076e 0x19441ec80bb0166 0x1aa41cf86a30cca) (w 0x7fc1ff86ab080a 0x20cc319401f8486 0x1aa41ff86ab073e 0x90c00f869f080a))))) (q (q (q (q (w 0x1a7c06e894c803f 0x1ae413a87811066 0x101c35a423f8512 0x8fe11f86a90bd7) (w 0x213e4a680d30eed 0xe7c42788330d3d 0x1aa435a84010d56 0x90c319823f0bd6)) (q (w 0x1a7c06b8776847f 0x1aa420086ab10fa 0x27e435c45eb880e 0x9042f085eb0512) (w 0x87c12186b10cca 0x8fe35a823f0d6e 0x12ec120c8310d71 0x10f42ab84530b7e))) (q (q (w 0xaec35786ad08f6 0xe7c1db87750566 0x8fe11f86328bc3 0x1ab41dcc2bb0771) (w 0x18cc246869f013a 0x1adc06e8557129a 0x172435586a90bc2 0x1acc35a8401080e)) (q (w 0x90c00f86a7047e 0x8fe4578774803f 0x1786268812d08a9 0x101c35589f70d51) (w 0x1a8412186b50802 0x1aaa00fc651003e 0x37410e42438802 0x16ec2b5858d089a)))) (q (q (q (w 0x18ce24085568bd7 0x155a328c43d08a9 0x1a7e2de8665891a 0x1a8623d843d08a5) (w 0x73c47446b18976 0x22be1d483f0909f 0x1dda474c15d113d 0x1992481c1f31206)) (q (w 0x258429449b58b86 0x275e0228162939f 0x27e62c6855f0b39 0x280623d843d135d) (w 0x1662501c47b0aad 0x69c14f4a0789e2 0xb8c1b083649413 0x10e44a3436189e2))) (q (q (w 0x282e2498918928f 0x16cc2d8884f1075 0xff44594a0d851a 0x283e15d84489167) (w 0x22ba508c5bf0b61 0xaec1e04a13819a 0x285e21c8444942b 0x28661e5802b0799)) (q (w 0x87410b81f712a5 0x28762748a009437 0x16ca50fc5c50e0d 0x2ec1ec4a218a0a) (w 0xa8c15288549447 0x2896178846e90ab 0x49c10e4a278a12 0x28ae27e85ac9453)))))) (q (q (q (q (q (w 0x38a516c1ad0265 0xa944984a2f80be 0xb2c1e749318552 0x26564c989949463) (w 0x15ac519c26f0b19 0xa9c1db4a3589b6 0xdbc1f84a378546 0x10044ea4a3987de)) (q (w 0x28f620389d49477 0x28fe1e68351079d 0x26ca4afc95f0799 0x11c1f74a418b7e) (w 0x1bd437f4a4387da 0xbf41f94a458932 0xea41fc8a42948f 0x56c1ba85169493))) (q (q (w 0x115a525c47308de 0x209e4138a4d85b2 0x4ca527c04507e1 0x265c2d84a5189ba) (w 0x124c52249978b5a 0x294e20487ce948b 0x85a52ac0530305 0x23341e985510b0e)) (q (w 0xea41fb87c294af 0x296e2a4858e94b3 0x82252ec2f90651 0xb2c1e94a5f83de) (w 0xec40474a618156 0x298e06180a103ee 0x291a4b9c4cd12e5 0x6c42724a47818e)))) (q (q (q (w 0x299e1d68a3094cb 0x16ca534c43d08ad 0xc9a535c36906d6 0x24c437c4a6d80b6) (w 0x290a498c4810df3 0x28c1504a6f875e 0x29c6244855a8543 0x127c24386f90d45)) (q (w 0x155c36988550dd2 0xa9c15283d68df3 0x1bc448c89a694e7 0x15e44d38a4514e6) (w 0xff4522855a9233 0x15e448c83890dd2 0x1ef248cca730de2 0x246450f49a78762))) (q (q (w 0x2a415046f98df2 0x12642e488828543 0x126c49886a29107 0x1bfc36985c90aba) (w 0x17242ab46a38df2 0x10041eb86f08da7 0xa9615382a50d46 0x14c2351c3910a69)) (q (w 0xcaa37cc53706d6 0xda419342f185e2 0x246606383f300aa 0x103c498c30707d9) (w 0x287e51f84290676 0x2982522ca6b0a65 0xfec3f04a61880a 0xa9438147e18156))))) (q (q (q (q (w 0x29d61d783ee854b 0x28b622b8a2d08a5 0x28c5334a778a9a 0x274606289d094cf) (w 0x155a53cc2970471 0x16dc2ac4a7b8b7e 0x29fe2df88ac94fb 0x1562540c05f1011)) (q (w 0x12044db4a83880e 0x2a1e2e18556950b 0x1bb22dec5bd0aad 0xfec43c4a37946e) (w 0x10d2544ca730de2 0x8e41e5840f0512 0xdbc54482a10092 0xfec1d483ef07e2))) (q (q (w 0x29cc37882a50192 0x2a2614482388543 0x28da545c0910781 0x54c11b42a18542) (w 0x2a3e0558218951b 0x2a46012802b01c5 0x2a4e01d803d13cd 0x1ba254ac3350869)) (q (w 0xa8615082cb10aa 0xa8615085790de9 0x1c0c374c5c91505 0x2532150c2a10dfe) (w 0x28243e246f58156 0x1c1c51e87028dff 0x120454342a18542 0xa861508a368e0f)))) (q (q (q (w 0x86242ac40913d5 0x4ca4f5c1270142 0x1e441144a098356 0x240098602946f) (w 0x180a54bc729001e 0x268254cc0a1014e 0x26861f983ef0602 0x2a6e09381f50429)) (q (w 0x60a2ebc1df0bad 0xb7a54ec14f03c2 0x17fa1e4c02b0792 0x4ca13cc27904fa) (w 0x10f43dc4a9f805a 0x25c04f85d29543 0xeb405285d49547 0x6bc1248194814b))) (q (q (w 0x1d22eac58f0b16 0x1060208239007e 0x2a824d5c3af1355 0xe7c2a24aa188fe) (w 0x1004203867d0cf2 0x2a962b0810d0216 0x1a12553c29b0fd1 0x127c244867511ee)) (q (w 0x29c4734aa98212 0x2ab606e89d49557 0xa1c40f81f3042e 0x2532557c1050d12) (w 0x1ddc2e2855901a6 0xa1c4d44aaf955e 0x2ac63ba86849353 0x2ac2559c39f0902))))))) (q (q (q (q (q (q (w 0x1a3c3bf868108f6 0x19f433a839f1566 0x2a0c4d984090cf2 0x1a5c08385570ab2) (w 0xb9c2314ab1955e 0x1112559c10d0212 0x16fc5584ab5897a 0x2ade27584609563)) (q (w 0x233255cc10d0212 0xaec33c8abb880e 0x1514224839d0566 0x19d408681070216) (w 0x1a3c24684990d02 0x2abc34b85611572 0x2ae6558869b0d0a 0x2ae4552caa50ab5))) (q (q (w 0x2ac434d8aaf0d2e 0x2ac4552869a9573 0x2512552caaf0d2e 0x1a3c4a2c681097a) (w 0x2ae4552848108f6 0xfc2552caaf0d2e 0x2b437b4aaf8192 0x1bde06687da815b)) (q (w 0x22c23cec4050f39 0xa1c11948b182b2 0x2a943494ab182b2 0x2ae63df83d8954b) (w 0x155a55ec5510431 0x19f424a86811552 0x219a554c5571366 0x71c4b14abf825a)))) (q (q (q (w 0x15ac2d789c90bd6 0x9fc14f869b1132 0x155c344810504ea 0x2a94336864d04da) (w 0x193405d822b1552 0x2a94336810b0212 0x42e4d9867c820b 0x13f44344105820a)) (q (w 0x4160828692838f 0x4122f5c43d12a1 0x16f2082c6930b8a 0xd4c16c45bd8936) (w 0x11ec55b86848c9b 0x4260868109128a 0x41434b8a410d36 0x15642e4868f0ab6))) (q (q (w 0x10244e4466d8802 0x1a3c55a86808d13 0x43408384990926 0x1a1244cc1050d2e) (w 0x19f424089519566 0x258e44c86750cda 0x1a5c08681071569 0x41e4b1868f020a)) (q (w 0x41c340847b12a1 0x226433a866d0cfa 0x4362b0889a820f 0x268c336ca7b0d35) (w 0x19d60828697020e 0x19d408384eb0cd9 0x1a1450089448cdb 0x1a5c33a84e90cda))))) (q (q (q (q (w 0x41c3694105820a 0xc3a082c1050d1e 0xeb447e41078716 0x41608286928cdb) (w 0x61233ac2651535 0x974317468180be 0x11c41b883048d0b 0x19a4342857e9133)) (q (w 0x140c3514685820a 0x23f62df8a828d47 0x1a1434985610d36 0x120443b46858cf2) (w 0x25460fc8232928b 0x41433489db0c5d 0x20cc31746858d0a 0x4160828669073e))) (q (q (w 0x19e2317c4070ab9 0x1a1434b8105147a 0x19a62828906820b 0x1a4a33cc28913bd) (w 0x42e0858105820a 0x42434b46858b92 0x1a3c2df85c50d36 0x19f2084c10b0d0a)) (q (w 0x416084810510fe 0x1462084c0c3134d 0x42e298853706d6 0x1ef233ec02d05b1) (w 0x2a44af468587fe 0x1a5e14482348d1f 0x10ea082c1050d25 0xd6453242a98552)))) (q (q (q (w 0xf261a883c88877 0x71a349c5bb1469 0x2ac54c41c78b72 0x1ef62028a668d37) (w 0x2a72084c3ff0211 0x121c4404963890a 0x19be210866e9103 0x266a336c0110cd9)) (q (w 0x16ec3f2499b8ad6 0xb161fb82c48fcb 0x25824d3c02b1409 0x17044e749618b82) (w 0x14a62dd8528939f 0xe661cd83310731 0xe6e219833b086d 0x25c2219c1f713d5))) (q (q (w 0x16dc4cd4437875a 0xd861be836092e3 0xdf635a80570e09 0x25da415c4391055) (w 0xaa42a249778026 0xb9c05a82230ba6 0xf5c1ec877905d2 0xaf4082821f054a)) (q (w 0xe7c1db839f0576 0x266e1cf883c8447 0x164a4f5c49b150d 0xd4433e4a0586a6) (w 0x28d624d85568cfb 0x2996016844f05b5 0x299e05588cd147e 0xaba543c4bd0b01)))))) (q (q (q (q (q (w 0x1544011867300a6 0xb9c22f4a99821e 0x255e3a28956953b 0x51a552c56b0aa5) (w 0x5440c040338066 0x30c3064aa980a6 0x15643b84ab3818e 0x2c00180ae956b)) (q (w 0xadc25f8442956f 0x53c50f4ac18a7e 0xd04067817d10b6 0x2864071895f0532) (w 0x7cc02c8003000e 0x2ac092821d04da 0x287e05685510f3a 0xf1c017835700d5))) (q (q (w 0x1cf43cd873e86af 0x1c743cd871e9587 0x1d543cd8756958b 0xdec5618ac513fe) (w 0x7342d784a10a66 0x1d7c42d49ff829e 0xb4c27389ff1587 0xd5c1e882b305ae)) (q (w 0xa6414d817d030a 0x152c02c80070526 0x874136826b04a2 0x15443ce80ab024a) (w 0x2b620383fb015a 0x216c2eb81cd02f9 0x2b450f42d3896a 0xd5e21483d0815b)))) (q (q (q (w 0x27fe199833f0556 0x1d2250fc2db07a1 0x1da43b78a87950e 0x5f40a68ac2958b) (w 0x15444ff80530532 0x10cc09382190226 0x9b420380ad0156 0x12cc1ca85329587)) (q (w 0x128442d8337067a 0x5f40c28155029a 0x14c16982990536 0x44c2a881f713fe) (w 0x101405680ab0432 0xb4e132826d080e 0x1dc2563c4070ebd 0x1dbc3718ac98ef6))) (q (q (w 0x9b42d78acb8cbe 0x11941b88302959b 0x295456681d10096 0x152415786fd029a) (w 0x141c181804a88cb 0x103c50f430383a2 0x2b2a37ec431066a 0x74c03986fd0b66)) (q (w 0x8e413684a10606 0x258c5624073829a 0x27fc0a68a5500e6 0x101c1fd840508ca) (w 0x175c42d826d04a2 0x43c13280ad158e 0xa6c1498ac305a6 0x287a039c0ab01ae))))) (q (q (q (q (w 0x2940788335082a 0x2b40558073075a 0x2b0c06b8265080a 0x2ac54c89fe80e7) (w 0xb6c1ab40a5821e 0x1ce070807285a7 0xcbc22482bf0ba5 0x14fc1d283a71582)) (q (w 0x2ec01883d913a6 0x1d243d286e30e76 0x1d7432f87690e0a 0x2b41da81050542) (w 0x1fa4514840707f6 0x87408b821703ee 0xb4a181c0ab00e6 0xcdc1a084b30b1a))) (q (q (w 0x15442a58a29015a 0x10a2169c0ab042e 0xb6c1e882d30b8e 0x101405683370682) (w 0x1cc10b85511452 0x1e12169c3030156 0x1cec3a983578176 0x258c32f87a50dc6)) (q (w 0xc0c169819501c2 0x1fa410e81f5023e 0xed403982171306 0x1ce20383fb0156) (w 0x10c2169c0bb137d 0x16bc2d883ab0a1e 0x5340be43038aa6 0x52c06b823887a3)))) (q (q (q (w 0x10cc21b4465850e 0x1bf614d8a828a1f 0x111c49984bd0f5d 0x111e14b81d309d2) (w 0xa143b7877b1569 0x10e4223829f0b1a 0x122c27187690ea6 0x175c0ca865f1012)) (q (w 0x31c01f80450ce2 0x38c3af87490dc6 0xacc155805f14a6 0x47c51f83cf05b6) (w 0x15440fb81f5022e 0x260c3f4821d0a96 0x111e0558a29042e 0x1d4c271c4bd142d))) (q (q (w 0x19c624e848b0ed2 0x15341d483031591 0x6543388a670a92 0x1d7c3a486e30ede) (w 0xa6c37e868d0cbe 0x2ac0bd80e30526 0x43c132826d04d6 0x1cc2238211022e)) (q (w 0x292181c127015a 0x9b4056818314aa 0x17c21b40a5824e 0xa640938183014a) (w 0xc244c840a580e6 0x53c4af88410676 0xeb421b80c3039a 0x15743af8705032a))))))))) (q (q (q (q (q (q (q (q (w 0x5d4071829b008a 0x49c1818299014a 0x9b413580ab021e 0x2b4039844704ca) (w 0x175c1e88194814b 0x257c4ff834100a6 0x864089855103ee 0x9ac1368265014a)) (q (w 0x1cc05680ab088e 0x11dc25a88a080e7 0xe3c1c58718814b 0x240098618815b) (w 0x205a0bac623001e 0x130c1dd83c1057a 0x6fc2904303820a 0x14ec50341b7836e))) (q (q (w 0xe401e83f2837f 0xd1c26085fe87a3 0xd1e0828449088a 0x2272036c10500d9) (w 0x41446d4437820a 0x13d608284f4888f 0x174a000c1050001 0x4142e645d3820a)) (q (w 0x174608285d08b9b 0x1c222f3c1050bcd 0x4142f44619820a 0x178e08285e28bd3) (w 0x177a2e5c1050b95 0x4140c345df820a 0x188e08286f2830f 0xb022ffc1050bfd)))) (q (q (q (w 0x41413c42c1820a 0x4160828aa284f3 0x156a338c40f0861 0xfec39d46f3892a) (w 0x12543a04709880e 0x100439048098912 0x2276203872a902f 0x17762e885dd0291)) (q (w 0x17aa450c40f0869 0x17442f345eb88fa 0x205e384881691b7 0x11c24c8c789046d) (w 0x26fe21e815308fe 0x51a340c49f0d01 0x14820a3c5e30bb6 0x174c19749ff8712))) (q (q (w 0x28161a88a04940f 0x16342c9856d0849 0x82e08d820a943f 0xc9a334c66913bd) (w 0x8c0bf4a55869a 0x4444264a678306 0x8d223ac475109b 0x223254cc5510192)) (q (w 0x414154488d8192 0x2fa082c2e705d2 0x6ec27c40bf8002 0xaa604e88728377) (w 0x1aa27cc28d0b69 0xad45034aa38362 0x2b0e20283d2956b 0x1dfa562c2cd0152))))) (q (q (q (q (w 0xf41824ac78236 0x2b2e23c84709593 0x8da566c5511199 0x15841114acf8192) (w 0xcf421889808447 0x504414433d8682 0x13d627a859a9303 0x166e52483a91261)) (q (w 0x16ba498c4c50bfd 0x58c1194a498b7e 0x8cc4eb823495a3 0x2b4e064823893af) (w 0x2b4648181f315a1 0x114a56ac05102e1 0xf6254fc455153e 0x121c43b40b5816a))) (q (q (w 0x116022815e95af 0x228e128879b1145 0x2b6606180a301c5 0x20e01580830559) (w 0x20aa56dc7fd07dd 0xb9c11f482b8576 0x5840248a12847f 0x1245274a1382c6)) (q (w 0x2b762f4860e949f 0x284a56fc4ef0bfd 0x46c50b4a1387f2 0x1c5a571c4bd15c3) (w 0x1d3c394873713fa 0x26bc20384010812 0x2b962ae84b5096e 0x26bc573c10d0e9d)))) (q (q (q (w 0x17243ad84b7096a 0x17143b185bf0ece 0x14e454e44b595ca 0x109225bc4eb1136) (w 0x162c1a083371506 0xcde2e284b90966 0x2a0c39b899b0e51 0x12d424387171366)) (q (w 0xcdc23587628683 0x12e616d83ca8967 0xd042df84b30ecd 0xd0625a84810eb6) (w 0x1cdc394899b0e2d 0x15644d98a830812 0x1724573875a8967 0xd0425985bf0ece))) (q (q (w 0x203a1a0c3370ec6 0x12dc19e44b38576 0x1c5c23d874f07aa 0x1d14246875b0926) (w 0x1cda19ec4b50682 0x1d6a19ec33d1366 0x16fc3b3848d021a 0x1d1423d874f067a)) (q (w 0x12d419b87630682 0xcf621483ca866f 0xd0626084bf0bfd 0x181a25ac043060d) (w 0x13cc2f146078b96 0x5242ef85d88e2f 0xc6c18a845a8293 0x226c29c8460862b)))))) (q (q (q (q (q (w 0xcdc3af45d989d6 0x177e05480e2866f 0x148a394c3ff145d 0xaec45a47378342) (w 0x1d3e15d87b48e8b 0x61e13181870be5 0x1812131c2e3065d 0xb8c50345f380aa)) (q (w 0x171c3e9475b857a 0x176447889f48ebf 0x1d9e0ae84728ec7 0x1ed62af895d0469) (w 0xa0c14381110329 0x203e19b8235046e 0xcba45ac48312b5 0x7542f1432f856a))) (q (q (w 0x23c62b4894283ab 0x1d6c08285670a89 0x25c1cf82bb056a 0x15162a5880e820b) (w 0x1d6e2b482450b39 0x250e0ed81d70bc5 0xeda0eac1d903a9 0x9c50441d9865e)) (q (w 0xa2449f402788b2 0x44c0888232865f 0x282627e85ae92b7 0x2a7621e84fd1595) (w 0x1812565c2890b61 0x151c2294ae5818a 0x2ba623c845295cf 0x2ba2575c4db0265)))) (q (q (q (w 0xcdc1424ae9887a 0x65619b8194850b 0x20823f2c3370fc9 0xcdc30d4821866e) (w 0x212e19b884a8c37 0x2102297c3370a5d 0xcdc40d4841866e 0x216e19b885a9037)) (q (w 0xa320e2c3370389 0xcdc483428d866e 0x207e19b881e920f 0x1baa47ac33711e9) (w 0xcdc00446eb866e 0x1f9e19b87e68013 0x4a007c337001d 0xcdc47d4013866e))) (q (q (w 0x25d619b897491f7 0x24424bcc33712f1 0xcdc4e74911866e 0x14a619b8528939f) (w 0x25824bfc33712fd 0xcdc4e04961866e 0x259619b89649383 0x1752506c3371419)) (q (w 0xcdc2eb45d5866e 0x25de19b89768baf 0x11d227cc33709f1 0xcdc4264475866e) (w 0xcde19b8668909b 0x982334c8c50c29 0x9b410e42618b96 0x2bbe14d85b095db))))) (q (q (q (q (w 0x1c00681110cd1 0x175a334c0110226 0x87410b87e503ea 0x6123f2c26d1306) (w 0x14f41034af18246 0x29a623f8a688a7b 0xf6a29ec53d0afd 0x12f422543db85d2)) (q (w 0x29a60938a688897 0x6523f1c0c50fc5 0xf6a579c1e103ce 0xdd421843db8172) (w 0x5257ac91f10d2 0x2bde0048013001e 0x1b9257cc5630819 0x12741cb4ae595ca))) (q (q (w 0x2a3257dc329064e 0xa0c0ca4afd83f6 0x2c06277852095ff 0x2c0e546854f0f71) (w 0x253c34c4b058916 0x9b4460494f821e 0x2c1e12781949183 0x762584caf30305)) (q (w 0x175c0c241d98ba6 0x2c2e0938675092e 0x76604d809503b1 0x5f257fc28715fd) (w 0x4e2586c14d00a6 0x2c3e0be81830922 0x26fa55ac2bd1569 0x2c22550caa1115a)))) (q (q (q (w 0x2c14546831903f2 0x1a1a582c49d02a6 0x2c0a584c113151a 0x176c2fe4b03890a) (w 0x2c461c885188bb7 0x2c4e08788230cd5 0x122444cc89908e5 0x116c21d802e962b)) (q (w 0x23d634688f48877 0x3044a6879b0c09 0x21944074b17818a 0x49458b4b1983e6) (w 0x7cc10b82511046 0x982411c0911632 0x2be40ec42618342 0xf6407a803505c6))) (q (q (w 0x1af42b0857f07ae 0x12dc36440f5873e 0x27ac2ab86cb0912 0x1b0407a86cf0b8a) (w 0x208c366863514a6 0x18d64d4885a81eb 0x1af604881f3042e 0x1b2c37788610d8d)) (q (w 0x294c3e48489092a 0x16fc4e48557146a 0x3d435e86cd0da2 0x18d207ac0911626) (w 0x3d43cb463583e6 0x1af6564818281eb 0xdc40ca81e7160a 0x1ee42ad81cf115a))))))) (q (q (q (q (q (q (w 0x153c11c84890f12 0x155a377c23703f2 0x287436448238912 0x219a430c89b0b32) (w 0x14042384a1d8246 0x2c162838532946b 0x197a58bc0530e09 0x1b8c3be8b1b8176)) (q (w 0x22e258fc0f5163b 0x219c0ca48b989d6 0x2c861a882d890cf 0x219a591c2e107bd) (w 0x70c40f8a9b11a2 0x222a433c181030a 0x21144c44a9b90b2 0x2c9622080f50dca))) (q (q (w 0x2c9e3bd82230ca5 0x29ea369c49b0da5 0x9442c04b298912 0x11042de8843043a) (w 0x2cae06e89c89087 0x210c596c1170be1 0x1c7c2de87191656 0x2c9458f8b271336)) (q (w 0x16402986049087 0x210c41e871c964b 0x17242724843873e 0x11540d783530aae) (w 0x125451488d508ae 0x1b743f68b27824e 0x158c0ec4b2f873e 0xb8c17483bb0afe)))) (q (q (q (w 0x94438886411072 0x7661cf821d164e 0x115c171c64d08a9 0x2cce04887969663) (w 0x2c7c42182a503b2 0x202453d41d981ea 0x88c3a6883905ce 0x2cbc0ec81270e22)) (q (w 0x7664218b1f01ea 0x7643a58b33164d 0x2c7c5298b1f1086 0x20265568aec83b3) (w 0x21ea224c4390891 0x112436f88398912 0x171445d4449908a 0x76458f82bb04da))) (q (q (w 0x211651186529087 0x45c224839f1086 0x3d458f81d91012 0x11241dc88449087) (w 0x288c32d43b9873e 0x210c04883b88893 0x2c7c0ec8809022e 0x288c32c43b981ea)) (q (w 0xee436e839f1013 0x1fe443343b981ea 0xac44134843824e 0x10cc421805900a6) (w 0xed41dc8495024e 0x2c7c52981d9163e 0x126c2e1855c83b3 0x147e0cc851e8773))))) (q (q (q (q (w 0x115c22a802b0c99 0x209e2df87568c9b 0x1182297c31f0a5d 0x24c20a2c4ef028a) (w 0x266c36044618986 0x1b42422c1d90d8e 0x3d435d822314f6 0x211424a86c10d9e)) (q (w 0x60a07ac1d90d9a 0x294c36646bb8daa 0xd1a07ac0f503b2 0x20e436446d58a72) (w 0x1b0436680f513fa 0x17142ae484583b2 0x1b34422849f0812 0x189a07ac1d901ea))) (q (q (w 0xb6440d41d9871e 0x219e24a8556908b 0x1ec2498c40f0849 0x2bcc35e4aed8812) (w 0x2c0c0fc878906e2 0xc2235ec153151a 0x2bce194832d06ce 0x281a581c1530ddd)) (q (w 0x54c58a4b1f85d2 0x8e42d18788964f 0xab2597c153151a 0x122459748a99152) (w 0xd4c02c84d6966b 0x2cde0e1816689af 0xe7c59cc8330c8d 0x132a59ec0f51677)))) (q (q (q (w 0x273432244cb8c0e 0x41259fc76d0c0f 0xf5c1ed879b0402 0x196c4138797076e) (w 0xf543ba8b091606 0x294c31d4105873e 0xe7c08283bb013a 0x278459e85bf01ea)) (q (w 0x1dec32e41058542 0x18b2100c6e10eda 0x1df43cb809d0c6e 0x147415986b087b7) (w 0x4141ed80f48c5b 0xf6e4198648820b 0x41607a839f020a 0x8da31bc9cd0c8d))) (q (q (w 0x20cc31d46b18182 0x2c0e04e863a904f 0xe7c413caed104d 0x2cf408280f51336) (w 0x43c088817e9683 0x1ee418c81829687 0x1dd43a0431982a6 0x219c57687111046)) (q (w 0x2d0459e8105073e 0x197c05d86e2820b 0xb1c573858a9683 0x2bfc14f4ae789b2) (w 0x28025a2c1eb09aa 0x171459e4b47915a 0x7bc1054105820a 0x280c3204b3d847a)))))) (q (q (q (q (q (w 0x22043534b498c86 0x18ec44086429697 0x2745a4809d1336 0x234e02888d29693) (w 0x1d025a6c38b11b9 0x1e5a5a7c481091a 0x102431d4b499692 0x3a42064b5193aa)) (q (w 0xe7c4198b5096a7 0xa125a4cb4913fa 0x2d462d886938d26 0x18aa296c52d11f5) (w 0xdd448f48fb80a2 0x194a48fc56b0b5e 0x2d5e36b8b5593ee 0x275420487c9129a))) (q (q (w 0x2d665a489d501ba 0x85a5adc99b0d8d 0x2d6c460821d130e 0x1b2415d88ba930f) (w 0x261c4fe8481169e 0x11343ea48bb8aae 0x1b223eac21d042e 0x11ec3ea89878eea)) (q (w 0x1f562ab839f1176 0x9b45ad847b130d 0x2ab41cf85570faa 0x1f562e28b4916b2) (w 0x275a151c2a31569 0x8e245dc233107e 0x73428a49d7839a 0x2d2626a8284956b)))) (q (q (q (w 0x1a9a5a7c56d0b1d 0x6a409946a78812 0x71c5a487c496b3 0x2d2627f8534838f) (w 0x167427984f10da9 0x115a36ac8f10b3e 0x2532575c45315d6 0x115a5adc6e31666)) (q (w 0x14da5aec2cf0262 0x25fc16389770722 0x25de22a84530ada 0x60c02f80d50d79) (w 0x60a35ecb4302a6 0x25da5a1c7f90bae 0x133446389730a8e 0x2d7e28589de92ef))) (q (q (w 0x19dc3fcc05f0ff1 0x2d8e285847096c3 0x28742eb884d02fd 0x19d621e8675024e) (w 0x287657f80c10c35 0x1b3432f89f716b5 0xa242944b5b9676 0x1f563ea8b5a96cb)) (q (w 0x2d6e27589330cbd 0x19607e8065088d 0x241c137828516bd 0x25de2478976888f) (w 0x4c004800f0c01 0x14c4280890696bf 0x25ce4b9897e96cf 0x2d8e0ca884d16c5))))) (q (q (q (q (w 0x2d22412c2c71049 0x13540ca4b498722 0x1204241871a96d3 0x289627f8a2496d7) (w 0x70e0e681c30a61 0x6525b6c0550095 0x2dbe2a3856f12ce 0x21a2328c4790ca1)) (q (w 0x151c54f4b718a2a 0x247c5b84b738b16 0x2b7e2768ade96e3 0x236046841d0765) (w 0x22321acc3591545 0x7cc555441d87f6 0x2a8e1fd8ad8911b 0x166a512c4831449))) (q (q (w 0xa8405f459b87f2 0x28760088a1c817f 0x118218cc48b0631 0x12ac1a044618956) (w 0x2aae2e38b448683 0x2b7a33ac47f0ce9 0x152c3da4ad9895a 0xd1e25783468f6b)) (q (w 0xaa24c0c23d1301 0x12ac18142a984ba 0x2b7e09d823e8607 0x2da2503c04f140d) (w 0x2d162c785930ade 0x2da61c885070a69 0x1d325baca530e3d 0x162a5bbc71f0926)))) (q (q (q (w 0x24dc3e2435186a2 0x24de56e84fa8f8b 0x23d256ec2691001 0x1a540f9888d10ca) (w 0x11ec28489ae91eb 0x2743604b79887a 0x153c11a4b7b8c76 0x2dfe17c82ac96fb)) (q (w 0x45434e84fd08e1 0x7e45b14b818222 0x54c14682330a9e 0x2a860e78aa096c7) (w 0x1e9a5c1c289123d 0x44411b4b85888e 0x5640ca4b878226 0x10f423e88109713))) (q (q (w 0x2cd458486ee9717 0x1ee2377c15308ba 0x2c262448b27008e 0x5fc53381ad0271) (w 0x1084211868294cf 0x15b43e18682964f 0x2aac29b4b358a92 0x4a44374b8d83d6)) (q (w 0xab43dc4b8f887a 0x2a844df4b918562 0x94c12c85e6937f 0xe9456085fc9543) (w 0x2b061b083d90c46 0x9d423b854f0465 0x2ae43c082e109d2 0xaaa5c9c3d907ba)))))))) (q (q (q (q (q (q (q (w 0xb441a1800f0026 0xadc58f4b9585ae 0x182a58fc311061e 0xf7455c862306be) (w 0x2e5e02382388c17 0x2ae41ec81c10f01 0x1bbc2ab460b8c16 0x9d43c946ef8912)) (q (w 0xcc419a84309733 0x2e761d283d89737 0x148c29084c70e2d 0xe0e2fe89430706) (w 0x131e2e680b90c45 0x2d4a05ac3a70169 0x20a22fec3a50ace 0xf5a13ec27d027a))) (q (q (w 0x30457e40e581ca 0x11dc1bb804a8e2f 0x3942cf437785fe 0x16458b40e58f02) (w 0x2f605e893c9053 0x1af624281eb0d79 0x174249ecaff0c35 0x24e55080930132)) (q (w 0x2c9a4a1c1ef0e15 0x7bc4484aa196d2 0x60c09d865f0dc6 0x22460f5805f093a) (w 0x2e342c6856d12d9 0x22440a589071556 0x12740f5805f0306 0x2dca448c6950d6a)))) (q (q (q (w 0x2a84266897704de 0x25dc133897f120e 0xf32550c48f0d2a 0x1c1445b8afd8146) (w 0x276245bc68d0d2a 0x15124ecc9070526 0x27642c9858f09aa 0x1a54562868d116e)) (q (w 0x162414c8b048a8b 0x58c11c48b7920e 0x93c077800b0182 0x25fc14a856f03f2) (w 0x62409a4b1783c6 0x152c2a889750f3a 0x25dc10e821715ba 0x1afa4bac07304da))) (q (q (w 0xa245cd8af50842 0x197a57ac56b065e 0x1b8c48782750f26 0x111c49d8b83123e) (w 0xb025a9c69503fe 0xf2a0f8c20f03e2 0x71a107c4210756 0xa4c19b41c7888e)) (q (w 0xcde52284308583 0x2244522c7850e35 0x1e341e648918ea6 0x1e362b683ab083e) (w 0x36c382814d161d 0x53650c83cd0146 0x5a43f980b11121 0x1a541378aff120e))))) (q (q (q (q (w 0x74c56f871a9123 0x141c45b836d0722 0x99c4bf8907164e 0x144083436d8d2a) (w 0x151438d82e7020f 0x224435a862706da 0x1d4c34a826f15fe 0x14cc27485a086db)) (q (w 0x8fc2be83dc8a8b 0x15141c8871b05ce 0x2c9c2a5855f04ea 0x2aac2c9858d053e) (w 0x1f9a2bec69503d6 0x22460f18b170842 0x1516522896d0a89 0x4dc550823f0e35))) (q (q (w 0x58c00180690366 0x151405882370276 0x1084211854b0abe 0x2bfc26a85930b1a) (w 0x224414f8275050e 0x1a540ff836d0afa 0x1a0a1b6c7530ee2 0x224c2c483670f1a)) (q (w 0x1214298853508ea 0x9fc11e879288eb 0x1041b984768a8b 0x56411981d30a9e) (w 0x1ad42a286e315fe 0xf541cd865f08ea 0x99c4bf826f0ee2 0x10634a89070a02)))) (q (q (q (w 0x1334115813b14cd 0x121459384ff0a62 0x13540a6829088eb 0x163c2c985490ade) (w 0x1b8c0f780bb08ea 0x7ac1b182750d7a 0x197c02083d503fe 0x1b40598000829b)) (q (w 0x6ec15f82e90c12 0x5c42d08b4d061e 0x11dc3a4813b0236 0xdec1b3847900a2) (w 0x289429985310e36 0x151c2af835d09fe 0x13542c9858d164e 0xa7c13a8aff032e))) (q (q (w 0x11742a286e30d2a 0x628d87030eba 0x7e421080ef049d 0xa5450e87e70ade) (w 0x40f481e312fe 0x1ad42a286e30c4e 0x1a5432f8647029a 0x8ca020c0410ee2)) (q (w 0x1334533414d8aa2 0x6ee242884d0a62 0x1e9417381070c4d 0xf7222ec6b50faa) (w 0x11942c4c6e30176 0x1e941738695120e 0x15f42c445a18faa 0x1f543d282e70b42)))))) (q (q (q (q (q (w 0x186a22ec65f08ba 0x1514371828701ae 0x25fc28081bb0d6a 0x7fc1378267120e) (w 0x186a0ddc7530d2a 0x189c00081e9052a 0x151437180d70c8e 0x197c22e81bb0ea6)) (q (w 0x2ec23a892c8003 0x258c371829103de 0xd8c13a80e10d7a 0x6ec00086b503d6) (w 0x1d4c32f81ff07aa 0x852000c77108ba 0x3a458f40e1823e 0x4d400b8101016a))) (q (q (w 0xe2c028874909aa 0x189c463858d06ba 0x2c9c38d827f0176 0x25d410e86e30a96) (w 0x2ac37a82171182 0x191c34a875d0e06 0x2d632f86b504da 0x6ee0c4818b0521)) (q (w 0xb0414284d512f5 0x7e11e801e88bb 0x1ec21dcc4070771 0x22fc2c644758806) (w 0x24a280c21d0a96 0x25fc582457d817a 0x23da133c267120e 0x241c5a245898282)))) (q (q (q (w 0x44c13682148b43 0x10143e14609821e 0xd0e1a182ae8d7b 0x19623c6c0bb1005) (w 0x120c5a447b185a6 0x1f9e4ae829e8f87 0x2b32426c4050795 0x2132448c42b080a)) (q (w 0x774291484d8596 0x12ec45fc38f116f 0x24b60ae82329183 0x28c24aec9830cd5) (w 0x2e6448f4963880a 0x2ac280842a92eb 0x188c05984c68a03 0x1c2c0f88540898f))) (q (q (w 0xafc41741f18236 0xbb43cf42bf809e 0x10f4254454189da 0x12ec08b845908b6) (w 0x237429181730566 0x5ce18581dd00a2 0x12a647884c70705 0x2b0a3cfc7810ee9)) (q (w 0x2a0433b497b8596 0x1a2c07149838222 0x125c1964a1d87a6 0x2916165840500be) (w 0x2092517c405145d 0x125c4214a678a9a 0x2a8624b88109087 0x1ef41658b7f0651))))) (q (q (q (q (w 0x2aae5c7840500be 0x114a561c3ad15f9 0x2aaa1a5c34f0696 0x1af2555cb8b021e) (w 0xd9c184800f14ce 0x17c522820f0652 0x2542107c2cb080a 0x29da35ecb430506)) (q (w 0x182433549518152 0xe441c980088c13 0x2b36274859e94cf 0x1d243a98ae10d99) (w 0x2c16317871a95fb 0x1d4a57ecafd0d69 0x18bc3a486b50b12 0x12dc3b44b17960a))) (q (q (w 0x15e43d7871b0ea6 0x2c5c58fc5c50b8e 0x2bf625d8afc962f 0x2d1610580930e15) (w 0x1a545b2800106d9 0x1e545c18b2686db 0xdb43b484b70ee2 0x1d4c36686e315fa)) (q (w 0x2c7c5828b170c5e 0xdb451e84a686db 0x117622e852886db 0x1a544e780b50ee1) (w 0x129e541836d016b 0x9b428084231241 0x2c7c1b684a70a03 0x2d4c000804086db)))) (q (q (q (w 0x2d41b686b50d9a 0xafc2fe84a88003 0x1d74381865f06c2 0x1b343238b530ee2) (w 0x1ad43a4836d0a02 0x638d80010ed2 0x197a020c5790f5d 0xdb637180b585a6)) (q (w 0x2fa020c0410dea 0xf5c07480eb05d2 0x2fe1d28567081a 0x1c0c05f84a90cbd) (w 0xafc56083610eba 0x2fe10f875d0e06 0x1c2c105827d0af9 0x2fc371890f03de))) (q (q (w 0x1da43ae87030c8e 0x1043d787490d9a 0x438d86b50af2 0x1b52000c0010b8e) (w 0x28fc49740418ff6 0x87410b8551119a 0x2a3a05fc0ab080e 0x1ea41e9855113f6)) (q (w 0x2ac05f82710b0e 0x2075c877080e 0xadc2ff4001947a 0xd041a38443023a) (w 0x1fec2ce84f30a72 0xdc428a427d8b3e 0xd1e06486848683 0x259c237818d0329))))))) (q (q (q (q (q (q (w 0x16bc2a385710ae6 0xa242e084fd1382 0x110e08d8a0e831b 0x29f2253c05b0bbd) (w 0x13fc48444a98802 0x14564c982aa8a03 0x14a614f824f12fd 0x159e1e989510795)) (q (w 0x1dbc2bec8e50dc5 0x4542a945878faa 0x9bc2c945fd8226 0x1b1237ac4d50dab) (w 0x19ea484c6c30faa 0x4445c4490f8faa 0x2a5a490c43d08ee 0x11da497c9690faa))) (q (q (w 0x162a4a8c3ed0a9a 0x105c21a49c1870a 0x11ba507c3f307e2 0x175a54bc50905f6) (w 0x10a2560c23703f2 0x10461e983cf0822 0xfb257ec551147d 0xabc1f64b058aa2)) (q (w 0x1f5436c4b17855a 0xe340b94b1f8db6 0xe3614b89b282e7 0x240a553caa70ab1) (w 0x1564553869b052e 0x240e50087228d37 0x2a9e06b80dd1631 0x9f4481469b8d36)))) (q (q (q (w 0xd842cf88f109d2 0x273439787070e56 0x1ba13ec7270dda 0x11ec22b490384ba) (w 0x2b3656684769693 0x16ba5a9c80d0aad 0x119e2a5822d08ce 0x20342ac4b659512)) (q (w 0x35c5b2869696d3 0x1cc45b48b530aaa 0x10414085e296a7 0x1c9c37684c711e2) (w 0x5743018655002e 0x19ec49e81970472 0x195413e863c8ddb 0x7ec376827d84ea))) (q (q (w 0x1b0c23d87230236 0x2d4c24486a90d36 0x1c34240872b102e 0x9f411a46ed890e) (w 0x121c3868b530dda 0x35c40b869b0d86 0x11ac397427d8ab2 0x1cac5a9827d0b8a)) (q (w 0x9f623d87230902 0x56430d81cf1321 0x223c361461b8312 0x1cba376cb530d36) (w 0x9f613e86ed10f6 0x1562376c1f912fd 0x2d4e2e4887b81ae 0x1aa417381070c3d))))) (q (q (q (q (w 0x27944f587a5102e 0x41e13e87250e5e 0x1cc41448adf0471 0x1a6c361863d139a) (w 0x9f4392810716a6 0x41c441870c820f 0x187e2e489b2820f 0x26da083c1070e42)) (q (w 0x273439749b78936 0x18f44e489d50e62 0x118234dc69b0d86 0x118612b857f0ac6) (w 0x284452483751569 0xa2434b82390a96 0x205c25b87311423 0x9f4392869b0f4a))) (q (q (w 0x5f234dc1070e56 0x35c4ea4adf8242 0x21ec34d4b538d36 0x203446489a28d37) (w 0x9f45a9872f0d36 0x17242ac4107820e 0x2aa402c8b9084fb 0x1a6e38b81530302)) (q (w 0x7cc31a80e115fd 0x45423947178eee 0x19fc17a887b8222 0xc9452785149193) (w 0x145617a810907fe 0x1772246c48d1459 0x201430a401d803a 0x177600680070022)))) (q (q (q (w 0x63c0888b47113d 0x2c5424487f8900b 0x1fe608a8111001a 0x2262328c4cd0ca1) (w 0x226608a8111001a 0x28b60878113151d 0x32420e89ef07e1 0x231a4f7c3fb0752)) (q (w 0x2042554c56b0b72 0x204608a810f091e 0x2d82435c14110d5 0x5258ac30b093e) (w 0x34003801110fa 0x27243bd869c968f 0x184c20089d50d32 0x340038011168e))) (q (q (w 0x26042f74b478c9e 0x9fc00680070022 0x2d4e20389c90d3a 0x171434c89cd0c61) (w 0x180c20389c90d3a 0x18c6008800d000e 0x18c44d983570cfd 0x180c5a98b150c02)) (q (w 0x340038011168e 0x4400387050c9e 0x266c33d4601801a 0x17243328a830bea) (w 0x1c00884b70c22 0x18c6482867f001a 0x2754348810d0d31 0x18c433b84091106)))))) (q (q (q (q (q (w 0x1c30a86690d3a 0x18043828011001a 0x180600680070022 0x19fa318c18f1145) (w 0x18342df89b30f2e 0x3400380110c62 0x244547867b12ba 0x19ac08986950432)) (q (w 0x1e6210cc10f0c02 0x1a1a300c115021e 0x177433f84b71726 0xa2434e8b870162) (w 0x1c008861512b6 0x243a2eec111001a 0x86431c46318002 0x227c5bc83048c9f))) (q (q (w 0x19a6088800d100a 0xf5434a88390c62 0x5400f89028c63 0x43c0898a8f0cce) (w 0x4400680070bde 0x54259867a802b 0x4433487f90bea 0x1a641ea800d000e)) (q (w 0x177410c86870c62 0x44382851b0616 0x1a1a00ac00d000e 0x1a5410c84011032) (w 0x4400380150c26 0x104c25c4113801a 0x17f44e48577066a 0x1a6425986030752)))) (q (q (q (w 0x44c2fa840113aa 0x4400a86130d2a 0xc2c0c9800d000e 0x44e1fd83ec802b) (w 0x3400380110c9d 0x11c453f855c8973 0x864343848708e6 0x63e0c781150222)) (q (w 0x3400380110e09 0x1574204818e8abb 0x5628d80150cee 0x10d20c7c27f1301) (w 0x165400a833f0672 0x11bc0e685168abb 0xfe41e745dd88e6 0xff61fe87ce8bfb))) (q (q (w 0x542ae8401162d 0x16fc48e455d8e0a 0x1574520860c8c63 0x124c40d455d8e0a) (w 0xeec04e8af68c9f 0x15744b48603073e 0x5419f83330672 0xcfc2bc84288cd3)) (q (w 0xaac15783cb0666 0x19a62048669002a 0x102433489d50c09 0xce419f8b5f0e0a) (w 0x2d7a334c0150666 0xcfc19983390812 0xcfc34189c9002a 0x19ae00a83330672))))) (q (q (q (q (w 0x17d4335846b0c19 0x2d7c2bc86830c9e 0xaac1998339067e 0x193e28d82b1002a) (w 0x24bc34184031199 0xabc155864f0c0a 0xce419f8b5f0aba 0x19a433380150666)) (q (w 0x3d455d86028807 0xaac15781ff0bda 0xccc19c855d12d2 0x2aea327c015067e) (w 0x19a600a82af0556 0x15744b489fd0805 0x5419f83330672 0x19a430186390cd7))) (q (q (w 0x12f435089568cef 0x1e662bd86998976 0x7cc2a9855f0cee 0x181415782ab0562) (w 0xcfc2ae8669125e 0x19de00a83390666 0xaac49787990c09 0xccc19c855d0cd2)) (q (w 0xaec42c8015067e 0x1a644c7847b0bea 0x193c15682ab0562 0x157449786050806) (w 0x5419c8333067e 0x17d633b86690c06 0x180c2fa89fd0c71 0x100c2ae89690cd2)))) (q (q (q (w 0x5419f83390666 0x41608288228beb 0x199c2f68ac70bde 0x19ac31c84030bea) (w 0x15744b487d50c0a 0x5419f83390666 0x255c23d881a8bdb 0x146c33586390bda)) (q (w 0x25a43ea82ab0562 0xcfc19983390aba 0x122443b45ed802a 0xabc155833c8bdf) (w 0xcfc19985ed0c06 0x17b43018407002a 0x18342db8a828c9f 0x193c2f78639096e))) (q (q (w 0x15744b485ed0c06 0x5419f83330672 0x15843cc464f8806 0x177423d80010c0a) (w 0x146c30684b70c72 0xc2c15682ab0562 0x25a432785ed0c06 0xcfc19983390aba)) (q (w 0xcf231cc403002a 0xabc1558579080e 0xcfc19985ed0c06 0x10c44cb433d802a) (w 0x15ac2db8aeb08f6 0x18e419e86050002 0x17d42f686030c9e 0x25a415582b10a36)))))))))) (q (q (q (q (q (w 0xcfc19983390aba 0x1c14201830b002a 0xcfe29d883c867b 0x184a201c0a9079d) (w 0x184a2f6c0a1014e 0xf3a2fac0c1018a 0x87431cca3f14ca 0x199e438820c8c9f)) (q (w 0x160e2a58583042d 0x21da334c74f076d 0x9b405f466b893e 0xde205fc1270cd6) (w 0x38c559803f0736 0xc84210800f0a26 0x2bf4440831d0626 0x219407585911436))) (q (q (w 0x113c0c48271035a 0x21dc52b89fb005a 0x2fc54185830b86 0x112c3a6403f880e) (w 0x1264159844f0eda 0x15442ad8abb0c9e 0x1dcc20381170856 0x1cc43eb86fd007e)) (q (w 0xbec280403f8da2 0x6940d6810a817f 0xfc3b840eb8312 0x42e2e48664807f) (w 0x14f20d2c4cf08a5 0x1dcc08b864b04ba 0x272c39f4271947a 0x18ac11c80511426)))) (q (q (q (w 0x2ddc3b68389052e 0x201c541887704fa 0x6243ab801f117a 0x4cc220881904e2) (w 0x7fc20386b9026e 0x12f456a8b7684e3 0x8cc1c785230276 0x172414b876d11c2)) (q (w 0x21dc54180cf0c56 0xf3c07185510752 0x9c40548023005a 0x1ae408b8a3d0ee6) (w 0xd341cb4271880e 0x9c613887708627 0x32418ec7850e7d 0x2dd40bb8a790162))) (q (q (w 0x29c43ab8a8310ee 0x9743254177880e 0xc721bcc091041a 0x34438f86390752) (w 0x101c5388757093e 0x1eba18ec8770162 0x1dc4317837986f2 0xa441bc829e8737)) (q (w 0x4e40c4818b0352 0x2a41cd849502f2 0x1b9c0f7831d01c6 0x101c0ff811702ee) (w 0x21da0bbc77104e2 0x1dc4138817702f6 0x5e61d485fc82ef 0xfe3988177007d))))) (q (q (q (q (w 0x5de40781f90329 0xfc4207836f1729 0x16020bdc3a91342 0x2d2212fc25f098a) (w 0xb342014271887a 0xa404282ac863b 0x133c248853686f3 0xcc419d84288737)) (q (w 0x127e1b483968807 0x14064b282ef0011 0x2952289c34d0659 0x29f4367453d8612) (w 0x1a4c48f4583880e 0x160c25489088b87 0x28ec36744a98d9e 0xed451d89088b07))) (q (q (w 0x1e844ea45fd8d9e 0x21da2fec5fd0d9e 0x12dc364862b88f6 0x12a436889b50d96) (w 0x1b3c1ea89090bfa 0x12dc1dc86ca8c5f 0x1b442fe85ef0d92 0x1b3c1ea89090952)) (q (w 0xee431780008773 0xf5448485fd0616 0x160c36243b98d9e 0x100453843b98772) (w 0x186c45689908953 0x135c22b458387c6 0x1b1a26bc12908aa 0xee42b0888b10c2)))) (q (q (q (w 0x18be2af857e8bfb 0x1b32332c6ed053d 0x280c4c346779482 0x16fc360883d0d8e) (w 0x1b14361839f0d9a 0x23f436684090cee 0x19de36689c90d9a 0x1b4234cc5c90c65)) (q (w 0x17f633b86cd0bfa 0x1b342fe827d0d95 0x1b0636684070cef 0x1b1c200899b0d89) (w 0x1b3436086c30216 0x19de33b87c90cee 0x1b2a0edc1db0a45 0x27122fec6770bfa))) (w 0x3938726 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,9335079439123485098071),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,1335409),(14,2068969201561778894193766430818310),(15,92362802389045),(16,103366240837765),(19,71335072983970160288530573),(25,10846928735012546469897),(31,139649050722388),(32,314470926044055346575397126175),(34,819750800968704151),(50,2150128556582695424374146664136721),(54,2150098844812236392267466812825604),(55,37783101282014371540017193),(57,14295670953),(59,105014636109975),(65,7342691439533838475398),(70,117661972979867),(73,262463237855265752723526688774),(82,631419243840446821342454792354),(86,131954817769489),(90,136347965382711),(94,3209985700644520271879),(95,8892375605650516533455),(103,117659959222405),(112,846776247694762153),(114,8523413666837587222590),(117,77380624486820780614983845),(122,761166616981053492),(130,9187518973137126088789),(131,136903426236500),(132,127008023060627),(133,16712081637),(134,69827377897575),(137,999917329072144582),(153,810742502202318980),(154,1026915284316102788),(155,1026919682362613892),(156,1026919682631049348),(162,508963389318815791),(163,262460819745340580137078677510),(164,262474118076930293647676858374),(166,116011228913830),(175,819750800968704134),(176,1035927981531660455),(177,1035923583082487942),(178,1035927981128999046),(179,1035927981531652230),(185,5030631862141673035564050385543185),(186,119860593524752),(187,824254400864469142),(188,1121514519011033236),(189,38386103597323469354081110995491799172),(195,37480611392548597035008028),(198,9408924972660920082594),(199,4685936895723972141087),(202,102266259734690),(210,8892375604550803497156),(219,62127776063527),(221,139650796011693),(223,69826572345423),(225,9445818463007429484711),(226,105015844151461),(227,9445881522748665946274),(229,136904701436071),(234,14610298719827592028177),(236,16643924049),(237,508966136889843753),(248,2048731366867665830776191452520454),(254,837769598330101906),(256,1144046258962276464),(261,3726494533608876089364),(263,626467786062473783474191409321),(268,1335399),(273,4686035992510108082231),(274,2066283061726054572070),(280,125355601207437),(287,56630687899686),(288,1144006672718331944),(289,1121515615501860904),(299,8389091357),(303,68727060406301),(304,32947139568993738032529436),(305,1010191111911895880212456988738),(307,633901773564598933446817456290),(312,1121523316177797284),(313,138551150149807),(316,2576128490155799620174094440783916),(318,16712081624),(322,140200551743650),(326,1148522920622260386),(336,67),(337,262470492295739760873408970758),(338,1491011),(340,562996686424023069),(341,887298196832829572),(342,896305396087570564),(343,950348591616016516),(344,124804368744580),(351,508962288129351685),(352,1148557009375174818),(353,11953940561512800755716),(354,77078171670978891817230471),(361,69824827285535),(364,954875284611965060),(365,1026932878649892996),(366,1026937276696404133),(367,1026937276964839556),(369,574473397570472579475550011524),(376,70126220906302428560302216),(385,2535581007851702181247616786006022),(386,963883583378350214),(387,1035941177416278150),(388,1035945575865442438),(393,131956228104398),(394,8707894637619850805385),(396,69823804988457783896965289),(398,972894631594893445),(407,140204712902839),(409,923326993851793540),(411,42540468476325277838567920784264118448),(412,932334193106534532),(414,80273342496881),(415,67626743799881),(416,1080995317645107374),(417,65894242622850078675615876),(419,1040449725517078711),(421,1044961022799651021),(424,9445872513899808006341),(427,463918595274367007),(428,1941645),(432,572019280922140745),(433,1153054008510218409),(438,136351656697943),(443,69823804943402543954854023),(444,7342610376390283010182),(446,9150490364358582894632),(447,8255102998),(449,65799361937179488204363274760380432425),(450,1130522268155822230),(454,16711868607),(457,77380144830940816575373488),(460,16107839688),(461,77380144817418472820965545),(473,981902380739747986),(476,136901278269492),(484,125359158239381),(488,999917878961578119),(493,1134975281523212341),(510,136903627710633),(513,16913244367),(517,68725315698710),(520,9298131907780806213780),(526,122060220833975),(531,16913244372),(533,117110606307506),(537,125906229469331),(539,2150128559605231334346751075393563),(541,5111761501465224958596606862622853),(543,15436906723),(545,3726683702386955296809),(547,1148557008704086178),(548,1035883995227373623),(549,563012082606833700),(552,7859218307238809895077),(558,1148557009912471714),(560,309519165997490707126494281757),(562,119309293969577),(563,77380661344279578105241767),(565,69827377897573),(570,1153058408100339881),(582,616566985794377865346520776836),(591,131956362322124),(595,972894630990495877),(596,136904701567145),(599,7181475876),(600,1024107),(601,563012082606973001),(602,1035941177416278159),(603,572019281995948105),(604,1884323),(611,14647106647829569069060),(613,277331515939669825596911108140),(617,9445881522748665798861),(619,76171182117838041390588037),(624,1135039063399366828),(625,563012082741321764),(626,1135039063399170220),(627,1135037413527748780),(634,2576168108166508387948204992708652),(636,77078245444448234050519202),(637,13503584176538181550126),(640,8043748802220925706402),(647,7969952816526467080339),(648,1144046262788341966),(649,70125851971419304699134088),(650,574474001627545014367587459234),(651,1144046262788145326),(652,1144045712428351662),(655,508967238280519717),(660,633900866870027045895014727834),(662,1148550411768438946),(663,42706561148373901544179663888843186345),(670,38219787826193520468763713548881821830),(672,508963389520404559),(674,4685864838129934213151),(686,968354193227153521),(691,574473397349129672136303476904),(698,1017933926738911410),(699,1144052860663316666),(702,136351656697981),(705,5152326320672602181024429347627174),(707,1116992771669549141),(708,3800484190580187258921),(717,75264118773201901591314632),(720,9445872508950931685538),(724,9408857413717297979570),(734,140204444623017),(737,9445881522747860443298),(741,1751958533056086060),(742,1787965337157812228),(743,9372026978713574809684),(744,1823994134176776196),(745,1842008532686258180),(746,77380587633858430155210914),(747,102266461036706),(748,69826572509222),(749,10884056434532395089986),(750,76775645027646455489872070),(751,972894627567829125),(752,8892375604550803300525),(753,1783483730447679532),(754,8412530547011919970436),(755,1819512527466643500),(756,1842030525603495980),(757,1071983720276877513),(758,963869836059918422),(759,136904701550761),(760,68727060865060),(761,9298064316948259307644),(762,963870935705747542),(764,1148557009375576286),(765,2271904730338006202848682145497134),(766,1474612),(767,262470492037476332793191841836),(768,127558718431395),(769,954843394345042004),(770,1134987379439861884),(771,1080933737946808373),(772,16979877940),(773,314470623664963443782202867716),(774,1143994578694602878),(776,1080944183911415920),(777,963850593599782998),(778,819735405523927094),(780,2150123604822612060822142651121681),(781,1044962119425319062),(782,13422698577),(783,16712081623),(785,14647106647829568995332),(789,136904701681877),(790,75264155698159164395749445),(791,16845348924),(792,140204444410069),(793,140754200436967),(794,851280947035054242),(795,136347965694005),(796,70427898945374174726889620),(806,70126147164364328548991125),(807,576945348160505239364223541396),(808,1139543212379906212),(818,77380144641767090760868002),(819,562982942327210004),(820,454910296508104740),(821,136903493492905),(822,7969952817076222886035),(823,77380587593325485431103688),(824,122610379309262),(825,8412530547011919970441),(826,9335092958717185171618),(828,140204713033911),(830,995412079304810661),(832,1121506819946389668),(833,136354073264332),(834,1040449725517078678),(836,17114800329),(837,887309742778802308),(838,136351724003460),(839,9298140916629932490885),(841,1148557008569884834),(843,140200014921878),(844,16712081639),(845,8560329682331811217570),(847,140204444623077),(848,1121526065091354820),(849,77380661380308926490812592),(850,7969957310228274937989),(851,1121515615501746216),(856,100617260679315),(861,70126110063686956488917124),(862,1044935730206654600),(863,77380587633869427754893516),(873,16712081577),(874,1153060608667254957),(884,16712081621),(885,9408663734191759048854),(887,9187518997881305768086),(889,136904567357609),(890,1153060609002799277),(891,968374537145360519),(892,9445818463007429746864),(893,824258248953725061),(894,16711852221),(895,9445881522745243041965),(896,42540427933789595742189732397735125202),(898,136349240836228),(899,139104932995303),(900,14564368470),(901,3726512549656854413353),(907,824258248953839766),(916,968384432145875092),(923,508950742452011053),(930,846776242526658633),(941,8523325499),(943,1139543212245614780),(945,824241203704635495),(947,8560329705973257527431),(954,56630687973449),(955,104465887043734),(956,8523849790),(957,69827377422367),(958,5839167510),(959,4612194980716322824228),(960,8523505726),(961,9408812373322977894598),(962,56630687899670),(963,68727664844877),(964,1071984270166614182),(965,103366241173637),(966,572004985593061407),(967,571991241295061014),(968,5838888982),(969,3210012722792375951391),(970,1153061709319864540),(971,5839167508),(973,8523849788),(974,959382182841196677),(975,572013783363952702),(977,136903760969800),(978,14563311688),(979,140204712886460),(980,990910679573217461),(981,141303955308668),(982,140204712886453),(983,17248010364),(984,1026890540740436023),(985,9445705843319192862760),(986,138000991436927),(987,8707894651363880632489),(988,8560329705973257527465),(989,8560329705974398525606),(990,125908377215123),(991,8523726931),(992,7933005284632488460420),(993,9445818460256972906672),(994,9445881522749269713084),(995,8191327264457543041159),(997,900801844728102964),(998,819737051435286580),(999,136903694819497),(1000,136349441753140),(1001,9445872508951536042172),(1002,16979255381),(1003,1143996227424780340),(1004,1080945831702069300),(1005,824256599686299783),(1006,1153060609606779061),(1007,572003886484144148),(1008,120960709206197),(1009,104465886945415),(1010,1148557005348479124),(1011,1153024870512058490),(1012,103366375415956),(1013,8560262140434176327816),(1014,9999917138),(1015,14564270166),(1016,14563328072),(1017,855784546259771542),(1018,140204713124072),(1019,1085495064887853192),(1021,8523571262),(1022,116010759012502),(1023,141299526549654),(1024,1026924081684324520),(1025,69824827342870),(1028,1026875696461004855),(1029,963840147634962487),(1030,1157562007659987028),(1031,100617260728470),(1032,1085493418573504675),(1033,373831758179115028),(1034,1153061709319880926),(1035,136903760986196),(1036,136904701681880),(1037,76171182117838041390874820),(1038,68726725320740),(1039,1139514621721690274),(1040,623994323909329235074650570885),(1042,9335097462319832735945),(1043,77380439695040046311211061),(1044,136350784438409),(1045,3800484189480675614761),(1046,1126024165750956215),(1047,62127306473480),(1048,8523849836),(1049,46734747541533),(1050,69827176095775),(1051,743124728398888980),(1052,139104932913321),(1053,1148555905367113890),(1054,55531042127945),(1055,140750106255527),(1056,633901471333153050184327233708),(1057,9335083936124767641736),(1058,5111761501465225093730987721425028),(1059,68727664648261),(1060,103366375415972),(1061,69823804956922690162450582),(1062,1031445275242807497),(1063,131403921899695),(1064,62127306489864),(1065,1031427681043259565),(1066,16711983305),(1067,8389492819),(1069,103915996954786),(1070,8389287996),(1071,68725181546556),(1073,103366375415941),(1074,99517749108884),(1075,140754200338601),(1076,1153061709319880894),(1077,3800281511003427250198),(1078,8449599696438547349637),(1079,8560320698775009263749),(1081,562982942528675860),(1082,1126024165952250003),(1083,16712007893),(1084,972895731307806868),(1085,127558852591779),(1086,47834460495901),(1087,16712007895),(1088,16711999689),(1089,16712081609),(1090,3136216739298148761629),(1091,4612068855185597153309),(1092,68727664451613),(1094,125906363785349),(1095,954832948380205109),(1096,959377234703384757),(1097,9445818464106941358256),(1098,136904768676053),(1099,60480052420678),(1100,1044962121505898659),(1101,69827176570983),(1102,1121528263174127700),(1103,1121523316177813670),(1104,139652943814862),(1106,1062975421308764229),(1107,69521204589670400959856808),(1108,7342628397935618048132),(1109,9150431837907345137798),(1110,1144046262788087982),(1111,972895731307823254),(1112,8781695141208258961583),(1113,136904701567177),(1114,9408924972109151125670),(1115,508966136889810961),(1116,572024780225306694),(1117,77379738813397469150724264),(1119,62129655062545),(1120,130299711528977),(1121,1040435979809603759),(1122,140200014921894),(1123,9445872513900143747260),(1124,1044962120633180246),(1125,1044962122310688903),(1126,972894631594852533),(1127,77380661366797577248817318),(1128,124807187701924),(1129,508946894631018513),(1130,124806717800596),(1131,118211795779765),(1132,9445881521095975510191),(1133,262463237744553761983627837444),(1134,360328106927792145),(1135,1040432131183132807),(1137,463918595878494230),(1138,136347965694007),(1139,1031423832416747653),(1140,9187519006128649724039),(1141,100617462079638),(1142,60480052568102),(1143,70126220906302428157116551),(1144,8523309087),(1145,1017928977191755954),(1146,9408956496205822992532),(1147,463926292795432998),(1148,140200014946454),(1149,1143983579483938825),(1151,1135039055814598697),(1152,1080980464439009321),(1153,37783101282012172315336733),(1154,14429905059),(1155,139100905914530),(1157,7969952822021810364549),(1158,1116992766971650089),(1160,1148550411030200482),(1161,1135007169977704471),(1162,1130533264211607716),(1163,9298185943824139460677),(1164,65289927291497307614773383),(1165,1080994217999442085),(1166,140754200223957),(1167,1153061709319626942),(1168,71939609694265668510605484),(1169,495452590638030889),(1170,1080994217999442092),(1171,69824693125140),(1172,9408956492909435797708),(1173,77380661434360918649061564),(1174,1040435979809603719),(1176,122610379292876),(1177,69826370789407),(1178,65289669037080275546341511),(1179,311994441502579288907440308268),(1180,9408812373322977894601),(1181,77380661434360918514974908),(1182,1040432130780577942),(1183,140204712902846),(1184,572019281996062790),(1185,3726512549656988655657),(1186,136905372786901),(1187,563012082741321796),(1188,140204713017532),(1189,1148557009375166637),(1190,139100503318676),(1191,100617461981308),(1192,71939609662750368669941926),(1193,108312969494662),(1194,76473450488747290592059524),(1195,1026940575633997924),(1196,1040449725718405270),(1199,9298140916629932490900),(1200,9408979020801566482594),(1201,1031441426750709908),(1203,8892375605650314944687),(1205,7969961829224622252167),(1206,1117025213370474697),(1207,68916741670855888258367620),(1208,1148557009912176828),(1209,77380587593330981109899426),(1210,5192928284427058606986463535341599),(1211,77380587593330981982404770),(1212,564566552341255224669725327508),(1213,1031445275242733716),(1214,9408965499558397796542),(1215,132503634845858),(1216,463904850171043881),(1217,132502493880392),(1218,138000857333908),(1220,815220258809487428),(1221,8523395679932774949014),(1222,574473094970082794893887996036),(1224,8781695141205171814550),(1225,8560262142083443769477),(1226,574473094970082798742581878982),(1227,77380661420845722727334094),(1228,77380661434356521609445582),(1229,55531176370249),(1230,1144052860663341242),(1231,8191327264457543311495),(1232,69823657410009289765077124),(1233,8523849838),(1234,9445881521099398168751),(1235,141300466098309),(1236,100617260753065),(1237,1148538315999994054),(1238,9408924972110828871878),(1239,1121527164670107874),(1240,1076486768202145926),(1241,17181909207),(1242,139104932995301),(1243,136905372663977),(1244,572019282331623504),(1245,1035950524204638342),(1246,9445872513900143747292),(1247,76775645023141754001875113),(1248,633901773380059439514267467926),(1249,1035941177416278153),(1251,743126927422144532),(1252,17114800344),(1253,463918595744276488),(1254,69827377405981),(1255,1148557009375109282),(1256,972878136772558983),(1257,47834058006550),(1258,16980582616),(1259,1076464776828543126),(1260,9334903782242792947847),(1261,68725181423645),(1262,131404995559591),(1263,140204713033918),(1264,10134151253),(1265,572003886081417245),(1266,139104932995288),(1267,972895730301067430),(1268,7785431311700773118084),(1269,139104932995241),(1270,454910296977907720),(1271,8486470664937690030214),(1272,569517707998579934010404946054),(1273,508963389319012425),(1274,69826572509246),(1275,47834460512287),(1276,9445872506200004747326),(1278,56630687998025),(1279,62129789542448),(1280,136905171460325),(1281,140754200355045),(1282,1153060606586691772),(1283,17614096554156082378927494518110494726),(1284,9445881521099398504638),(1285,136904567349449),(1286,77380661294713593589498018),(1287,9371918885175290282134),(1288,9408961005855918448790),(1290,55531042054164),(1291,59380540940324),(1292,990910679573217413),(1293,887312492832915590),(1294,544758907138963734133501657220),(1295,9445872506201615990972),(1296,9445881516150320775343),(1297,47834259185695),(1298,1085494518957596873),(1299,9408884439714182586569),(1300,1031427680908943508),(1301,9445881521099398504670),(1302,14295670947),(1303,959377232891134100),(1304,8449581680390569533588),(1305,1153060609606910125),(1306,8892375605650314879142),(1307,391843957598109718),(1308,972895731106570390),(1309,16980582615),(1310,16980582613),(1312,17114800343),(1313,999917878962176135),(1314,1031441426616492201),(1315,999917878962151559),(1316,1148555360645005502),(1317,628946084066479763374172848263),(1318,574473397570472581674774593668),(1319,972895731106242695),(1320,71637304344289428509073540),(1321,16711753897),(1324,1139528917520589001),(1325,1153060607593439420),(1326,70126220906298579530875015),(1327,270246767659229204),(1328,1031445275242733749),(1329,118209647952019),(1331,1085487370991116421),(1332,1040457421158785193),(1333,1153061706366836926),(1334,7969930299079227113605),(1335,999919528296767623),(1336,136904701575337),(1337,712771),(1338,999919528296767638),(1339,70126147096801536703266948),(1340,141299526451350),(1341,17114800360),(1342,140204713124056),(1344,132504641413286),(1345,17181909205),(1346,136905372786904),(1347,1117018060302983228),(1348,140200014823574),(1349,9999917124),(1350,1040432131183288470),(1351,117110136520868),(1352,118760477474949),(1353,972895729294057607),(1354,139652943691981),(1355,9408884439714182652111),(1356,118211661512887),(1357,563012083076866116),(1358,1148550411634647206),(1359,71335183677961894102401192),(1360,8449626716386238996644),(1361,118211795378312),(1362,1148557008368713906),(1363,14564122805),(1364,1148557009375502524),(1365,8560329707623531749545),(1366,16980582549),(1367,972895731106496695),(1368,127005875388591),(1369,1144032512986611838),(1370,1080995317645164711),(1371,116560313360519),(1372,69826371051542),(1373,1121513419298078901),(1374,116010624778388),(1375,9335097462319832539309),(1376,6752305561031614414998),(1377,120960776315027),(1378,120960574890117),(1379,37783101282028116576215081),(1380,963883583378350217),(1381,1153061709118423223),(1382,8523413684432390840382),(1383,118209782366374),(1384,8486358058453056209064),(1385,118210252169382),(1387,136904701550793),(1388,279808000370424893023302664236),(1389,8191327264456335212694),(1390,1139536062601142440),(1391,6494033129601170997381),(1392,486445391383273513),(1393,4612194981816908029993),(1394,9297839136966555172918),(1395,77380587552798586611278025),(1396,1085497268072390852),(1398,140754200109225),(1399,1148555358832672957),(1400,8560320671284534255752),(1401,574473699433001609407595872390),(1402,633902378470248623924529766583),(1404,68725584314394),(1405,534852364178171346622323433608),(1407,105015642783906),(1408,508963388110798895),(1409,900766659550552085),(1410,999917878962077875),(1411,619027450555899340452879679642),(1412,616563963369094323335022846103),(1413,8449514108801221148808),(1414,792729753027379335),(1415,596741507091464576815783280772),(1416,76775681952659249403863214),(1417,100616253898804),(1420,100617461874836),(1421,136345280765975),(1422,136351656370261),(1423,1139528367697477686),(1424,995412079304810628),(1425,109407246106646),(1426,1135000024628928636),(1427,1139547059999383758),(1428,140204444541097),(1429,17114800277),(1430,90718098825317),(1431,77682892794679635771465878),(1432,70126147164364328548991108),(1433,9999933525),(1434,76473819473161766634635465),(1435,1035927981732978822),(1436,136345146769461),(1437,136345281011765),(1438,454893802491289620),(1439,1144046255136964661),(1440,136351656370199),(1441,1044937379474096264),(1442,17614319630945116237413140402324873222),(1445,1121523312083140648),(1446,40136738152465),(1447,1153060607593504956),(1448,77380661434362019100475554),(1450,900767759934750775),(1451,900819986871394376),(1452,851279296895164548),(1453,1116962534160392247),(1454,8560320698774204096645),(1457,77077581330114941900103842),(1459,5192923329041194570895913798467746),(1461,132506789404744),(1462,7416482921626991706247),(1463,626473528865958842727098843298),(1464,77380661434356521609183406),(1468,1148554809681158351),(1469,900818887225442325),(1470,124807321936022),(1472,1085495069048594558),(1473,1153061709319626935),(1474,1148557008704340130),(1475,12282257558),(1481,8523220012053610291222),(1482,1031444175731146949),(1483,896320791733649543),(1485,14967029965),(1486,6107619350)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570404,get4 s2570404 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570404 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19de0f1890712e5 0x2141f784190aa5 0x2242a940858102 0xf341e7841302f6) (w 0x21621e83a9010a 0x2265ca84cf15d1 0x19ba042c0050109 0x29bc183417b8b8e)) (q (w 0xea408944139356 0x1b062e08a2a8227 0x117a214c34d0851 0x14942c746c395b2) (w 0x171c33b46c58b22 0x1b1e2dd8b508cef 0xfd22e1c5bb0b85 0x11ca364c551045e))) (q (q (w 0xbd421e847d039a 0xc9a365c5110a2e 0x254c19446cd80aa 0xc9c1a983508d9f) (w 0x16c4f4435187ca 0x1bb61988a948da3 0x17e6281842f0bf1 0x14ca05fc479017d)) (q (w 0xa8c1db474f8b56 0x1e8618083f08f33 0x1f260fd80cb046d 0xc3a3fcc0a91215) (w 0xb6a402c3f105c2 0x20c20f42db8dda 0x15c44cb40838796 0x134e2dc84d2900f)))) (q (q (q (w 0x16c42ea81cf1029 0x20ca2dcc5b90ad6 0xf32409c09d1026 0xbd436748238e12) (w 0x270a367c3ff0212 0xc6e51c83f10636 0x25f2013c02706b5 0x1d9a42cc30506de)) (q (w 0x6bc424486185f2 0x10f4438c12d08aa 0x10f40968b3108fa 0x22c40e7823a9117) (w 0x9243f448a382b2 0x92404587768493 0x2043bb4087810e 0x154c125824d0fd2))) (q (q (w 0x21e0f9843d010e 0x10f40ac88710329 0x8da045c0870022 0x92604581f30102) (w 0x4b422a81af0435 0x6bc4278194835f 0x21c04584710492 0x21e0f9843d0022)) (q (w 0x4c45ae864d11cd 0x17740ae83388117 0x10f404588a908e6 0x23ca124c08703e6) (w 0xcec10d81950766 0x1154182864d09a2 0x92e001813116ba 0x2dbc3628b2108a5))))) (q (q (q (q (w 0x228c28b881f099a 0x11cc238804705fe 0x2afc0f9886102ba 0x194434842ff887a) (w 0x114a362c10f002a 0x92417f84cd0556 0x7cc21e86c50116 0x2bfc49642ff810e)) (q (w 0x21c4a7888b0c0a 0x181621e81f30116 0xabc09689e11095 0x57442486030c26) (w 0x22a44b3847310b6 0x7cc04580870492 0x268c34e408b887a 0x22e17f86050116))) (q (q (w 0x86c27282690329 0x115432682d5035e 0x4c45ae824b08ae 0x22c4088815d055a) (w 0x7cc21e847108de 0x207c5834249810e 0x15ac285828d011a 0x10f455f82ff154a)) (q (w 0xb62046c24903e6 0x1154098895310c2 0xecc19a84e51036 0x7cc21e883b0aa6) (w 0x92427e808d010e 0x193443082aa811b 0x4b40d784570056 0x92e04381f3087a)))) (q (q (q (w 0x23412484e90115 0x2d74182408d8496 0x228c2398047055a 0x10f404681590a1a) (w 0x236124808703e6 0x5434884fd0115 0x22e12484e9011a 0x5434888111131)) (q (w 0x2e540d2800e811b 0x8ec12685530756 0x7cc2368305008e 0x10f44b385e1032a) (w 0x69627f808b011a 0x92622b886f0555 0x93629285570e09 0x11cc0ae82490262))) (q (q (w 0x23421e8087034a 0x9244a984530116 0x10f40d2847302ba 0x696045808d010e) (w 0x57415681310491 0x21c21e847108de 0x184216cc08b011a 0x92409882ff867a)) (q (w 0x6bc1e28456866b 0x169c1468553025a 0x11c451823b115a 0x10f419a815d08e6) (w 0x22c046808703e6 0x101419241af85b2 0xb2c15684530a4e 0x6bc0d2886116ba)))))) (q (q (q (q (q (w 0x10f4045808d05b2 0x254c46b408b810e 0x10f404580870492 0x2a744ce87e0811b) (w 0x64c00a86910d8a 0xea42a9808d0222 0x23621e81f30116 0x13920c9c3010ecd)) (q (w 0x1154004826909fe 0xac4a982d50436 0x1842015c43d0556 0x114c098855d049a) (w 0x6542ba802b08ae 0x11bc43d81590496 0x23404381f308e6 0xae21e808b0326))) (q (q (w 0x56451a858509c9 0x15d41d781950aa6 0x193416a821b0012 0xab4098845708aa) (w 0x23404381f30496 0xbec17a843d0326 0x2932043c08b0056 0x21c003810f0c02)) (q (w 0x64c046802b05ea 0x1a42015c43d0116 0xb5422c4087802a 0x1ac4454408b8262) (w 0x21c23481f3111a 0x2482046c02b08f2 0x99442d8193909e 0x21c0f987e910ca)))) (q (q (q (w 0x696046802b08f2 0x6be2bb833b0a2d 0x214a10dc4230b21 0x237a11dcaff10b6) (w 0x213c11d4249818a 0x11e404381f3125a 0x10f40ae84770056 0x23ac11d424b811a)) (q (w 0xac23c80870eee 0x216c1358192849b 0x20417f878b04ca 0x7cc0d2824b049a) (w 0x2340158479010e 0x1aa43ea86aa8057 0x2365ca84528103 0x1cea0c9c8870c75))) (q (q (w 0x9c20d2c72d0faa 0x10f45ca808d14a2 0xe8457c408d88f6 0x28c05483388497) (w 0x7160fc81c4849b 0xca2134c405094d 0xab415582ff0906 0x986122826085ab)) (q (w 0x194216cc4df0da9 0xc062668ae90cfa 0x4c410b81f70679 0x123c22a4335843a) (w 0x1a4408a810f099a 0xc1c1f84015802a 0xc1e5c08086822b 0x2e0a1e2c811010d))))) (q (q (q (q (w 0x260c04344538b76 0x11be06485f488d3 0x1fca1bcc10f06f1 0x1b1433a44a7850e) (w 0x38613580e089bf 0xe4a292c4971555 0xa1c11d4393891e 0x71e2dd81c68477)) (q (w 0x1682293c5c712ed 0x12ac130455d8b8e 0x99e2e3826684c3 0x83a2bac00d13b1) (w 0x44428a420f8a4a 0x145611e89428223 0x188a292c2bb0cd1 0x29cc263457794e6))) (q (q (w 0x16165c38ac0898f 0x1021a8c54906a1 0x5a40b94041895e 0xe6e0f5839a82e7) (w 0xb8a257c00905fd 0xb8e21e8a69024e 0xab41578aaf0c29 0x1ccc3ea8722855f)) (q (w 0x6660cc84448b43 0x5ba2d3caff0465 0x11f43dd416f844a 0x29c10e4225887a) (w 0x17d618285dc8bc3 0x2b22300c3ff1315 0x2d0c1b883190b06 0x1e242ad87b90bae)))) (q (q (q (w 0x54c53d854f03f2 0x180e04e86488633 0x1a5a302c2d30cc1 0x244a308c0c103f6) (w 0x24cc3304613843e 0x17ce02d85f28c47 0x1df2326c0d71391 0xe7c1ed46138c26)) (q (w 0x2c43f68b1887b7 0x1dbc1cf83b907b2 0xee630986e507b6 0x2c6437d80c115c9) (w 0xc8431c40c1843e 0x8742a888771576 0x2a0c071829b0856 0xee4397876f080e))) (q (q (w 0x2b5c27587548643 0x21dc13f86390b3e 0x1fa410e85510dca 0x1ebc14d876b0856) (w 0x19843b78a830b92 0x1cbc19083db81ae 0x19b42f946138772 0x17ce05580e3145e)) (q (w 0x257c030840f07a1 0x1f8446b83a9004a 0x2ac07183210e7a 0x2c9407140258be6) (w 0x17cc01280ab0a1e 0x186309873c804b 0x9601280ab07b5 0x2ac01283fb00c1))))))) (q (q (q (q (q (q (w 0x29c05088a8804b 0xff43b7406183e6 0x9439783b90e7a 0xfbc20d80f08643) (w 0x143e4e4877287b7 0x1cbc1dc873d0802 0x1b922f9c76f004a 0x17cc27580c10c46)) (q (w 0x12a424d87550ed6 0xee439e876f10fe 0xf02060c0250e5e 0x1cf443f8495122e) (w 0xc84012872f0772 0x3063b780c10122 0xeec1d083a30545 0x245c46942a38782))) (q (q (w 0x1d5445988190e3a 0x1dac1c7852109d6 0x17243d7862911fe 0x1cbc1dc873d0802) (w 0x1cf43b789b30ede 0x1adc012872f0772 0x35c50840258182 0x3062df8a031392)) (q (w 0x1ccc4e484b30fe1 0x1a5a190c51b0182 0x19c435f449b8c9a 0x292439e83751736) (w 0x126c2a583211596 0x16fc0608a830e42 0x1bfa190c2890a36 0x54c35e45f384de)))) (q (q (q (w 0x2bfc2eb8ade8c27 0x48c34d46238506 0x193623f8b6308fe 0x19460ca883b1059) (w 0xfd61fa846d0b69 0x12d2236c33b100d 0x28410b437386e6 0x20044bf44b583ee)) (q (w 0x19a60f5826d0cee 0x33c01087f101c5 0xedc39981350576 0x6ec2a58781118e) (w 0x2444a6821d042e 0x258439f8275124e 0x171c1368669053e 0x2a0c39d43b78cfe))) (q (q (w 0xede2e383b70e42 0xede1db89eb0e75 0x1dda336c6d30e75 0x5ba33ac88d08de) (w 0x99c2c6413d827a 0x99e267845882df 0x17f2267c85b0bf9 0x9b42fe43b7876e)) (q (w 0x1e040df82788cfb 0x9e62178928837f 0x54c119864d137d 0x1a463d082fe8c9b) (w 0x1e8234dc8b91135 0x7cc547469d818e 0x222405d837e8d63 0x1954083863d0db2))))) (q (q (q (q (w 0x1cfc060873286ff 0x1aac31f89cd158e 0x217441946bd8e72 0x1d8c40c86428d8b) (w 0x12cc4ed864b0c82 0x10044e48b3f1392 0x1c7a35ec6bd0192 0x194a36ac76d1106)) (q (w 0x2c6237dc65d1106 0x1e8c0488b7b01ae 0x1fc41cf83bb0812 0x288c37d46ff8f46) (w 0x1d9e3f887a3073e 0x10243b386ff0dad 0x1c6638c827d0dff 0x1bea3b3c6ff1391))) (q (q (w 0x1b844ea876b0ef6 0x1b5438c88830dfe 0x3443bb46fb8ece 0x7cc14b829b042e) (w 0x27343b547818ab2 0x1b543c085fd0c8a 0x1bfc37d89d50ece 0xbfa322c7191106)) (q (w 0x1cba36ac5e50142 0x11b237dc73d0772 0x7240b3446d885a 0x14dc58885308dff) (w 0x70401a88da8e33 0x27c2ce825b04aa 0x1e6c4d183d9012e 0xe7c3cb83d70ac2)))) (q (q (q (w 0x1db4169865c812f 0x1b3417f409f8b7e 0x96e1ff810905ea 0x2702366c42d14e9) (w 0x21e23b3c34d069e 0x30c39447899436 0x246c10e47bb8142 0x1fce13689490f5a)) (q (w 0x1da2400c6cd12bd 0x7ec17f48078c8a 0x9a4453896b1023 0xffc06483a912b2) (w 0x20464088234903f 0xee024803b064d 0x20b606680cb05fd 0x2322332c6651175))) (q (q (w 0xd8c33248498906 0x216c14988c28ccb 0x4ae09585e09097 0x145a0f1c1e3053d) (w 0x1392429c5c90b7e 0x10f4138845505a2 0x2c7a168c13308f6 0x18ae40c862b0802)) (q (w 0x10f4534852f05c5 0x16fc50142e388f6 0x216e20486d68a5f 0x10f44d784e91345) (w 0x1b9429786e708f6 0x18b4417452f8c56 0x10f44d784e90712 0x100437d462b88f6)))))) (q (q (q (q (q (w 0x23a2316c55b10ee 0x1bba417c15d172e 0x23400946ef9612 0x21d40d7857116f2) (w 0xb440c58189087a 0x139454f408d8056 0x160e4ee858285a3 0x23a4410808d0671)) (q (w 0x10f442988ad0662 0x16fc2e2808708f6 0x20bc182408d9406 0x56428681cf113e) (w 0x20641fc8ad7011a 0x11ec18c864c811b 0x11ec43f4159810e 0x1442a8844860b))) (q (q (w 0x6bc2a983050766 0xcc419d82d10316 0x16fc015884f10a6 0x10f44d78159011a) (w 0x6be23d8a030b8a 0x4cc19880030be9 0x1a84138881b035a 0x192a099c47b087a)) (q (w 0x12ec41882d193b6 0xac2fe802d08aa 0x280c2df847b087a 0xcc430d8516860b) (w 0x4cc18288450d16 0x16fc043802b10aa 0x10f44d78159011a 0x11ec50185c50c5a)))) (q (q (q (w 0x17741ba86c88267 0x41c099858308e6 0x16fc0ac808d035e 0x26bc08588191406) (w 0x236297847b087a 0x153c3dc83e30ddd 0x2cbc2d182330267 0x12242ab855b02a6)) (q (w 0x8cc099823882b3 0x4ce244855b02a6 0x2a3406cc0d90c25 0x73c45687b90a9e) (w 0x4cc244855b02b2 0x3642ad41339102 0x54c09989910912 0x20f442d40d98912))) (q (q (w 0x4ce20086db073e 0x122409988770db1 0x29c406c808d0dba 0x20f444086d681b3) (w 0x4ce04686dd073e 0x12cc0acca3b0dc9 0x4cc36d88b30dae 0x4ce04686dd0dc2)) (q (w 0x2724373846b02b1 0x101c370808d0dba 0xaba0acc1330db2 0x6be1d4896f0146) (w 0x6bc54880a902f1 0x101c56b808d0f42 0x20c437341af8752 0x1b9425e84071392))))) (q (q (q (q (w 0x1b740ac86db0002 0x2b5c37080d9011a 0x18fa099c1330db2 0x920acc63d0faa) (w 0xc16128826d0f36 0x2c43be889d0f01 0x29c58c80c90e72 0xc660f982490daa)) (q (w 0x1cac19ccad70001 0x272459f43758faa 0xdd43b583b5113a 0xe7c41e880686eb) (w 0x17f43a383750e56 0x23406c81330632 0xece416869086eb 0x4cc04380c9035d))) (q (q (w 0x1daa0d7c3750e72 0x6bc3958a3b0d7a 0x17f41ba8739100e 0x36404681330632) (w 0xcf40ae87fc835f 0x1ffc4d943198766 0x72e0e583f10aa2 0x4cc0e5838d0471)) (q (w 0xcf614485f28397 0x4cc06484010395 0x8e423385568397 0xdd62df8289046a) (w 0xe360f9884b10c5 0xece25e811b1039 0xf8e0838a3d0e3a 0xf8c1cf8b7b0775)))) (q (q (q (w 0x41a1f1c70f03fe 0x1c4222ac7d50002 0x14fc1de43e387c6 0x131c2f143bd8886) (w 0x23c402082bf0502 0xafc26081da857f 0x1d843308a830f5e 0xe2415081cb0df6)) (q (w 0x3640998455035e 0xf8c08d85f1011a 0x4cc04681af0396 0x27544f6881683b7) (w 0x1884028846b0e7a 0xe240ed83210e7e 0x23409981cb07c6 0x273432041db835e))) (q (q (w 0x272406b8374857f 0x11543a582bf0e9a 0x36404681db0e66 0x76e44081cb0266) (w 0xafe35583390101 0x12f420389c90481 0x6bc0e582bf0d6e 0x36404681db0d5a)) (q (w 0xe7c41e8b4a835f 0x1ab435581af0d52 0x72c06c808d03b6 0x9241c686d4835f) (w 0x6bc2fe81f3010e 0x23609980d9011a 0x23206cc2bb0779 0x23604685c90c66)))))))) (q (q (q (q (q (q (q (w 0x4ce39f87650209 0x1d34243883d0e3d 0x1cfc1cf88190ab6 0x1d3447d862a835f) (w 0xe7c204871f107a 0x6bc09986b90e7e 0x1d32099c6990eda 0x12cc3d541af9032)) (q (w 0x2064240874d0eda 0x4cc4d9840110fe 0x4ce09988b30e3e 0x72e0998ad70e61) (w 0x76e2038abd0799 0x1dcc0d7811b0895 0x1f5c0ed41af93aa 0xfc39881af0bfa))) (q (q (w 0x1cc4203876d0266 0x1ae20d7c2b30266 0x4cc39881af0bde 0x6be0998731128a) (w 0x17f20edc4bd1535 0xf1c5424241934e 0xafe0998731035e 0xacc3a681db0f5d)) (q (w 0xf1c40c82bf0eda 0x15640d781330e62 0x4cc39881af078e 0x4cc5418730835f) (w 0x2acc3d0860c83b7 0xfe41d480a30152 0x4cc39881af02f2 0x1db41d986b882f3)))) (q (q (q (w 0x2af455d42bf8ee6 0x172415f85fd0fae 0x29c4000803f0e62 0x9c43a681cb0e62) (w 0x76c099803f035e 0x1cc420381790e7e 0x135c17141338266 0x15fa0bcc489087a)) (q (w 0x5e42e741af8ac6 0x1cbc53885570da6 0x17f20bcc4891072 0x2ca40998179139a) (w 0x21dc41c872f0c7a 0x12c408241798912 0x202c099410582f2 0x20e437d808d0397))) (q (q (w 0x1bec0828b29076a 0x12a40bc83b51072 0x5e606382fe820b 0x76e3ea80010ca9) (w 0x2d12138c1791341 0x87c152813d017a 0x17f205ec11b03de 0x30c4d042bf8f12)) (q (w 0x11ac32e427184e2 0x2343bd8401150a 0xb8c3bd865885c7 0xb8e04684011032) (w 0xb8c190c9c90265 0x180c06c42e38802 0x10219cc74b0e3a 0x18c4099866104fe))))) (q (q (q (q (w 0x17f408d83390e5e 0x1adc012874b0ed6 0x22cc542881905c6 0x87c1528a3b0802) (w 0x1eba152c105011a 0x1bec39e8a830c0a 0xb8e152808d13aa 0x76a19cc01f0179)) (q (w 0x3743f941db85a6 0x41404681db0266 0x171450187070812 0x76c19c85fc83b7) (w 0x18f42e28a030e46 0x205c39787270d52 0x41404682e3080e 0xb4e04e80d883b7))) (q (q (w 0xb4c2fe826d0e89 0x280c3f8873302b2 0x17144ea87d50102 0x4140ed83b50df6) (w 0x29ec0e54081854a 0x1ce4259873308f6 0xa94390808d0d32 0x266c3a34159880e)) (q (w 0x72e34c8159113a 0x2341cf883d1011 0x12f4480852283b7 0x4140ed86a90e46) (w 0xe2434c840702b2 0x4ca082c0810396 0x280c27485bf1346 0x41604081051402)))) (q (q (q (w 0x4143d18b550fe1 0x194a082c08d0812 0x272409981598ef6 0x1cca0e5c881011a) (w 0xc820edc7390966 0xa9404681db0446 0x72e0e58a851032 0x4ca0edc1051391)) (q (w 0x20425e81db1062 0x88c3d887328447 0x2340828819054a 0x2a0a099c1db0266) (w 0x4cc39c872b013e 0x2040828a850396 0x23ba040c08d054a 0x85c2fe408d9196))) (q (q (w 0x100420385a0813f 0x4ce0ad80a4820b 0xca20e5c0b10f1d 0xd0a0edc2f91196) (w 0x3c25742178012 0x2b431242238026 0x9b62b1857a815b 0x88a10bc00f042d)) (q (w 0x16dc4b8858f081e 0x108c11142a58ad6 0xb3457942d38842 0x108404183cc85c7) (w 0x27f435440838ada 0x20435786ab1506 0x26cc28d86450b92 0x101c35443218b92)))))) (q (q (q (q (q (w 0xe7c3ba86a68673 0xce619c80810d5e 0xd0e096826b0429 0x2724121c3390485) (w 0x20444d86ae8673 0x1acc19c86b90ac2 0x103c2cd43218642 0x24ca19cc95f0806)) (q (w 0x90c4ea437589d6 0x2052121c3210d6e 0xc86217878306e2 0xdc62a4857112bd) (w 0x17f21c6c2891531 0x6dc0a443bd8f16 0x92e12585fe878f 0x11121f1c2ef1231))) (q (q (w 0x159a1fcc4c10a3e 0x91a221c4050596 0x1ddc2fe424781ce 0xcec2168412888b) (w 0x7de0fb85fc8827 0x2562225c5c70de9 0x47c2fe4455818e 0x7f60ff81fc823f)) (q (w 0x17f210ac2150bf9 0x9ac2fe426584ca 0x2ae05585fc84d7 0x2ba10ec21d0bf9) (w 0x2842fe40af83fe 0x29e05385fc8143 0x17f2092c1250bf9 0x8442fe41f383e6)))) (q (q (q (w 0x84e10985fc8423 0x17f20fac1f50bf9 0x4b42fe4127824e 0x4c609885fc825b) (w 0x4e209bc1ff026d 0x1ea42fe413983fe 0x11ce47c85fc88cf 0x17f2010c0210bf9)) (q (w 0x235c2fe447b919a 0x121e45585fc8903 0x17f2244c8e70bf9 0x23542fe44a991a2) (w 0x9ce0ff8272895f 0x17f2258c6730bf9 0x1fa42fe44d7929a 0x145e3d685fc8a1b))) (q (q (w 0x17f228fc9cf0bf9 0x28a42fe452f94c2 0x158e50d85fc8aaf 0x17f22b3c7dd0bf9) (w 0x7fc53b458394c6 0x16863ce85fc8b37 0x17f22d1c7e10bf9 0x1cc2fe44338866)) (q (w 0x16de0ff8ab680e7 0x17f22e7cad10bf9 0x2c642fe45dd91d6 0x17ce31a85fc8bdf) (w 0x2c3a2facb0b0bf9 0x1f942fe460383fe 0x137e26f85fc8c0b 0x17f2309c8f50bf9))))) (q (q (q (q (w 0x10ac2fe461b95ba 0x38607085fc8857 0x17f2315c8430bf9 0x1c5c2fe462d9122) (w 0x12360ff848c8c67 0x17f231aca2d0bf9 0x7fc5ac463d8c9e 0x17962f285fc8c9b)) (q (w 0x17f211dc23b0bf9 0x7fc35d408b8116 0x9e0ff80268c9f 0x17f219ac3350bf9) (w 0x942fe402b8056 0x194e4c285fc804b 0x17f232ccabd0bf9 0x1842fe45e18bc2))) (q (q (w 0x19ce33a85fc80c3 0x17f233ac6b10bf9 0x17b42fe468b8f02 0x4ae09585fc8bdb) (w 0x17f2334c6690bf9 0x1eec2fe44b5896a 0x1a6655385fc8d23 0x17f2182c3050bf9)) (q (w 0x1d142fe46a18fe6 0x1ab64c485fc8d4f 0x110a1a1c3430bf9 0x20439241ff83fe) (w 0x161c3b844438e5a 0x7bc44245878e76 0x231c15285b08bfb 0x1cfc2b58693123e)))) (q (q (q (w 0x1cd2152c5c50cfe 0x154a357c4430faa 0x3c22b9c57303ea 0xa640e94415882a) (w 0x25b419246b18516 0x96a359c71b16d6 0x164a12dc2f514da 0x1a543b787af088e)) (q (w 0x148c25e86b78b2a 0x1dc2da46b983ba 0x289c284848b12a2 0xfb42a6854907e6) (w 0xd34341407785ea 0x193422c4509881e 0xf2c1e9854d0152 0x1aee054886c8c9b))) (q (q (w 0x19520ccc19d0331 0x2bb4386819d86ae 0x41c2e287250db2 0x275235ec72d0102) (w 0x1b8639686d58f4a 0x1bbe2d682970b69 0x1aa37ac2f71319 0x12bc13583590116)) (q (w 0x16c167821d005e 0x10b42d6406b8262 0x16f439643598ae2 0x162436c44af8e62) (w 0x146c3228721020e 0x1c9408587230d52 0xc7c1f645ad8102 0x1f541dc4315862a))))))) (q (q (q (q (q (q (w 0x1d4c59c802a863f 0x1da425987750e92 0x1dc21dcc31f073e 0x11e4015818d012e) (w 0x1a54381875d063e 0x266c3a4402b8ea6 0x1dc2015c3b90056 0x184c2868097860a)) (q (w 0xe7c3ba802a831b 0x8ec339402b8dc6 0xee6371802b0d2a 0x7cc37b84870c65) (w 0x1d22243c6950be6 0x133c1dc86338d4e 0x1cec06486950bba 0x1dba1dcc6e30056))) (q (q (w 0x278c32345dd8b8e 0x1a5c11a877104ea 0x19ce064870503f6 0x75413d8253048d) (w 0xaf403885cd00f6 0xa8c2a1853b0746 0x2741c588330782 0xb94151407b80a2)) (q (w 0x2a240ae8753061e 0x1ad4028807b0ee2 0xe2c01880c90e06 0x756323809d0c4e) (w 0x27340d6858d0edd 0x1dc414b829302fa 0x1f8c2a581770b0a 0x129c0a888291512)))) (q (q (q (w 0x1a5432381d50dee 0x756339800b0192 0x163422c829716f9 0x1d2409784db122a) (w 0x1dbc1e08a150566 0xcf2123c09d139a 0x276c3b742a38b76 0x91c3b882a305cb)) (q (w 0x9bc17242478c8e 0x1eba123c647048e 0xb963b885af13b6 0xb9403d82eb061d) (w 0x7342a586b500a2 0x203c11c8753094e 0x91c57f893d02ee 0x75431386470716))) (q (q (w 0x1cec34a87030192 0xae3ae802b0dc6 0x1ee09f80b70451 0x21da09fc5c103c5) (w 0x2ac39d87090c7a 0x2ac04f855112c6 0x75437e873a83ab 0x1cfc4e6873c83ab)) (q (w 0x75431f89c9147a 0x12cc40b41d58e76 0x78e43385590e66 0x29c2f6846f0fb5) (w 0x19fc2f9850d03e6 0x126c2ec873e8453 0x1b4c39c813b045e 0x91e39d80810e6a))))) (q (q (q (q (w 0x1cf4172c4b30e41 0x17140168733079e 0xa7c0be84950aaa 0x5340fc85d71686) (w 0x16412386230466 0x294c387867f08de 0x91e39d86d30e72 0x91c50887630e7d)) (q (w 0x20439a86d30e72 0xa6c0f142478e76 0x19fc25389070e7a 0x1b4c39c8a530e1e) (w 0x275219ec2470e76 0x4840ca827308ca 0x7e411785d702fa 0x273431f422f80b2))) (q (q (w 0x241c39f873d0747 0x11bc11789a90936 0x8a433f8247067a 0x79457842298e76) (w 0x11ac25381770e66 0x1cfc06f80d30aaa 0x2ab439e81e30b7e 0x1b4c39c867f0452)) (q (w 0x37e39d8a530e1e 0x1bcc39984bd1371 0x78c2df873f01be 0x1ce41c48aad0e7a) (w 0x8a452986d30e1e 0x37e39d80810e6a 0x1ce40f1c10d0e7d 0x1cd4433810b0b7e)))) (q (q (q (w 0x2852114c73b0102 0x19b439c422f813a 0x1ccc40b87f10966 0xb9438742478e76) (w 0x1ce43998aed1506 0x1cec1148247136e 0xb942df81e285cb 0x8a412389b70e72)) (q (w 0x78e39d80810e6a 0x1cfc302809d0781 0x1b6c06e83750c7e 0x195c4f5873901be) (w 0x1ccc15d80810e6a 0x275440b87f110ce 0x1cec0f1873d0b8a 0x1cd44c083b681bf))) (q (q (w 0x1cec06f86ab0102 0x20439a89f50e72 0x17ba0f1c27f0e76 0x37406b87331056) (w 0x27944da88170fe2 0x37c35580810e6a 0x78e39d81e30db6 0xe2c114c1dd0a41)) (q (w 0x13ac4ea86210fe2 0x20439a81e30e72 0x78e06f86ab0e76 0x94433e801f1025) (w 0x129450882a50db6 0x18fc40b87ef01ae 0x37c04089d50fea 0x1cf40f1873b0e7e)))))) (q (q (q (q (q (w 0x1cf40f1873f08ba 0x23720f1c73b0cfe 0x1ccc123c38b0576 0xa9628d810b0c8a) (w 0xbac03e80f70605 0x13bc276830f08c2 0x1fc4290852300a2 0x272407bc1dd071e)) (q (w 0x188439082a50e72 0x1bc42df8a830c7e 0x37c35580810e6a 0x78a06fc1e30e76) (w 0xa9606f873f0746 0xa94172c6990d15 0x1dec36d42a58e76 0x37c39f81e3054a))) (q (q (w 0x156c4f284a481bf 0x37c32b41e38102 0x11640d8802e81bf 0x13e4352402f825e) (w 0x9a405883de825f 0xb841d4839d03aa 0x101419382f3055a 0xb2c3de83c50da2)) (q (w 0x11c05580e28363 0x11f41d481b10612 0x10141658327065a 0x7563de83c50da2) (w 0x11c20283c301c5 0xcb423e83a90612 0x1b4420282cb064e 0xa963de81b1078a)))) (q (q (q (w 0x1dbc175c25d0b01 0x9c25d84d90c8e 0x6c410b81d5054a 0xb2c522832d0926) (w 0x1b441d5854d080a 0x21ca013c7bd078a 0x75612e81b1921a 0x75434b879b007d)) (q (w 0x9742c084bb08b2 0x124c35a876f0c8e 0xed404880a90b36 0x7562a685510596) (w 0x75412e868d0361 0x124c35a876f0c8e 0x2b144bd809103fe 0x7561d580270852))) (q (q (w 0x48c4b6834f09c9 0xb2c5508a530f6e 0x75401383ab0a9a 0x7fe1b3800883ab) (w 0x21ca152c1d71601 0xd9c10b430384ba 0x125c3db8329069e 0xeac2a684050596)) (q (w 0x9c3de83c50da2 0x166c41281fe8613 0x86a0ffc54d0652 0x85c169834f0c9a) (w 0x164210dc3ab0a92 0x63c371433d8c9a 0x1ebc34683758cbe 0x14821d1c57901c6))))) (q (q (q (q (w 0x4bc3b843b789d6 0x7741d1802f076e 0x1ad43b487530c4e 0xcf41e1854d0752) (w 0x7741db402f8a92 0x1da43a9812f8c4e 0x205401f833d8d6a 0x15341da8459005e)) (q (w 0x1dc43d78814805f 0x1da445b86268747 0xda401784bb0d6a 0x123c23e821b06d6) (w 0xb2c0ea81ff0926 0x9c1bd86d1080a 0xc243de83ab078a 0x15e419e83a2805f))) (q (q (w 0xca423e837b0852 0xe441b5836706d2 0x14bc1a68855042e 0x1b440138309005e) (w 0x1ef416583c50756 0x11f452e4027880a 0xb4c2078428805f 0xbdc1f183f3064e)) (q (w 0x75602a8405018e 0x83c52284030625 0x1ef417f81d5092e 0x9c4268405063a) (w 0xc0c3b741d58596 0xd9c1cb41ff8c8e 0x83e013884d069a 0xa9403282511291)))) (q (q (q (w 0x7743ae85230976 0x189c19e87710cbe 0x1ad4189835d0806 0x124c3b487530c8e) (w 0xa841bd820f0652 0x1540178a310122 0x101418e87bd05fe 0x7541658027109a)) (q (w 0x24345448770841f 0x191c3b781ff139a 0xbcc02386b505a6 0xcb4193803b0926) (w 0xbfc02a81d5041e 0xc74165847b0f7a 0x21342028a310122 0x154156403b804e))) (q (q (w 0x12320eac32d064a 0x1c14158832900be 0x11ec3de83c5055a 0x1014013831d0596) (w 0xea0ffc03b091e 0x243452f420f9106 0x27343b88a890dc6 0x24435a864704ba)) (q (w 0x1241078a810ede 0x3c1948421008e 0x28c423d81ff00aa 0x7541c8884d069a) (w 0x1014013831d091e 0xec1e282cb0f7a 0xee2e089a4804f 0x169a023c28d0b5d))))))))) (q (q (q (q (q (q (q (q (w 0x7560f985cf02ae 0x13b4176889707ad 0xde01b814683ff 0x17820a3c2430d69) (w 0xd6c280420f8262 0x6ec14f4217862e 0x1c6c3c2873a8377 0x231c4aa858c8437)) (q (w 0xa96092821c8487 0x1f1a156c4d90445 0x31c1ea871b0fe2 0x1634492858e8563) (w 0x19543bd87308597 0xc2639786d905db 0xc4e198833b0849 0x160a18bc7bf0775))) (q (q (w 0x158c1558265082a 0x2ac24085a30c6a 0xc9601e88ae8557 0xfec05580c701c6) (w 0xcee28f86a0865b 0x51a1b3ca67064d 0x19f404f4397830a 0xcac22782de8747)) (q (w 0xfcc001836907c6 0x159a1dbc055018e 0xfcc1c286ed1262 0xf1616f83e28787) (w 0x18ac16f83e315f5 0xb7e02a82f70006 0x19f428b83551291 0xd4c1a7832686ab)))) (q (q (q (w 0x7340e8804a879f 0x133c14d82930b5e 0x3432c821501b6 0x194c2d743df8aa2) (w 0x103e2a7809e87c7 0xddc23b81d100f1 0x154404f43778096 0x10a63bd865a8843)) (q (w 0xbfa095c26b0255 0x11ca16ac2d51092 0x1874056444f8192 0x37414b83c2815b) (w 0x143403080c9088a 0xe8a030c6090cfa 0x11121e1c0a103ee 0xcb415f423b8476))) (q (q (w 0x3ba15fc0ab07f6 0x1f044c6445d885a 0x11a43fb85f5024a 0x1a441ff805f093a) (w 0xc143f344658616 0xa940bc872888d3 0xb7c37683f282f3 0x29c06882ff0f82)) (q (w 0x21c03983ff02f2 0x920bcc3c30cfa 0x201c3b8874908d6 0xff402f85f502f2) (w 0x1c4a0bcc0870616 0x1c6c38f8081021a 0x12cc4dc872485bf 0x1d02237c389097a))))) (q (q (q (q (w 0x204039846f021a 0x2034259874c88df 0x11be03989b308de 0x11bc3b8846b0e91) (w 0x11ae06f817905be 0x1d1c237c2bb0d59 0x11ac3b486450e56 0x1004379446b80e6)) (q (w 0x1dc4243857c88f7 0x11ae06f846b08f6 0x1da426f8b5b0ea5 0x1c6c24386e30c66) (w 0x19f451d872d0ee2 0x5e4039846b004a 0x20d41dc417981be 0x1244414818488d7))) (q (q (w 0x197a0c2c433024e 0x1cb42b0843388d6 0xcfc234448780e6 0x6143a480250b8e) (w 0x121c039872d03d6 0x119436987710e36 0x5e603980df02f2 0x231c38d855f0865)) (q (w 0x61634a85c70a4e 0x13c449380950f31 0x11ac49987fb0a76 0xcfe1dc827f0eba) (w 0x1d4c21e847d1495 0x1c6c15889f50f82 0x191c371833f04fe 0xc434a865f00c2)))) (q (q (q (w 0x1da410783c30e0a 0x1dc415f872d030a 0x8ea030c0df0e92 0x23943b841858192) (w 0x9434a81850dc6 0x1863a480df00c2 0x9211dc32d0555 0x1b8c030867d11ca)) (q (w 0x1a5406f8749030a 0x1dec37140618ee2 0x16c071865f0192 0x9442bf418587fe) (w 0x61438d42ab8ac2 0xaac15f872d08de 0x8aa0c2c0a701be 0xe1c1c785fb0282))) (q (q (w 0x18c03e42ab8702 0x8ac036816b02da 0x24cc3fd82ab0f1e 0x38c32380b10c4e) (w 0x7b43ae82a107fe 0x1b8c32f827f0746 0x2d34313407d89ae 0x6d403e871b0576)) (q (w 0xafc01081950e5a 0x614012867d0c36 0x37c00b80a70256 0x1f62208695028e) (w 0x1c6c3f887c107e1 0x5ae38280c70d2a 0x28540b585510429 0x1cb410e80910142)))))) (q (q (q (q (q (w 0x283a0b6c0df0476 0xac43e086ed076e 0x31c50a871b0fe2 0x1a5404880a10e0a) (w 0x1f406f823b0e5a 0x6160bc80610ee2 0x30e06180c70e09 0x61407186a70fe1)) (q (w 0x37c061823b0e5a 0x5e43b8807d02da 0xf6c2c1418580c2 0x1fc402a87050762) (w 0x62c0c282470e36 0x30c0a3816d026a 0x1dc403e823b0e5a 0x5e4030844101be))) (q (q (w 0x1863b883050c4e 0x93a03ec3bb0611 0x4b40d9413583ea 0x74c0348135032a) (w 0x1444376841b0832 0xfbc25d8043086a 0x15ec52783f11472 0xc6a021c53b073a)) (q (w 0x20404f80e30aa2 0x1f20b6c87f0802 0x9404084b90086 0x1004345823b1476) (w 0x5b40488297053a 0x172425a82ff018e 0xf12021c9b30536 0x1f041f98a0f0dda)))) (q (q (q (w 0xbfc0638043094a 0x100411d829b096a 0x172404084b910fe 0x127c19340439366) (w 0x85a03ec3eb0dda 0x3b403e8b05083e 0x7d425284e10462 0x840b6854b0aa2)) (q (w 0x21fc1de820f0bc2 0x4ac00280810972 0x9042408427014e 0x10044d985c91476) (w 0x1844d980430536 0x16d2002c0df02f2 0x12242a58b051362 0x2a1c053800300d6))) (q (q (w 0xa1433e802504a2 0x9ac34a89110ed2 0x152457740439482 0xa1402180c307de) (w 0x10e520869504d6 0x27cc1708b6d0e35 0x14e4230807106ca 0xa841c7857f0b02)) (q (w 0x184282876880c3 0x13a40e681d10c4e 0xdcc3584061836a 0x15241c28a4f0f82) (w 0xccc14d80610b5e 0x9426782510186 0x9ac14286470cfa 0x197c13c87530d2a))))) (q (q (q (q (w 0x99407885831482 0x452030c043085a 0x38c011805b0cb2 0x51a035c0a70006) (w 0x1da40be838f0452 0x16bc2748505039a 0x169435840718ca6 0x8440b2843f0aa6)) (q (w 0x1d403881250262 0x35414d82990c4e 0xc053806b07ce 0x113c021842f00c2) (w 0x1a541358285099e 0xdec35c40439482 0x1acc1e783270ed2 0x51c3a482470e36))) (q (q (w 0x12243968427005a 0x152c1b88653029e 0xa6c31385af119e 0x142c33e826b050a) (w 0x10b434a84cf0086 0x3540538a4104f2 0x8c1f1406187d6 0x29c03080e30536)) (q (w 0x10c285826b050a 0x8e5208695099e 0x1e8414d85490b5d 0x160c01180c30666) (w 0x994216827901e2 0x10c285826b050a 0x8e5208695099e 0x142c011829b0b65)))) (q (q (q (w 0x9ac14284cf0086 0x2bba011ca410d2a 0x9ac14282510c5e 0x19f40128a410d2a) (w 0xaf404a85cc8087 0x131442f83bb0bc6 0x15fc2c0853b0aca 0xc4317803b0ed2)) (q (w 0xc60da875d0542 0x12ec244854f0115 0x18625985810e92 0x1ae3a48247028d) (w 0x152c3298489024a 0x1843b4803b0c4e 0x160c0188705014e 0x10c216827901e2))) (q (q (w 0x8c1fd87f10e5a 0x133c0128647050a 0x94433e826b04ca 0x37c0028a410d2a) (w 0x83c152806a8047 0xa1409f81948063 0x14943a4812d0ae6 0x87408b840f07c2)) (q (w 0xafc396869501ba 0x4b403540439482 0x8740218911023e 0x1cb434a80dd0c4e) (w 0xb2a021ca41057e 0x1ebc2b58949035a 0x165408b877f004a 0x18406e821c80c3))))))) (q (q (q (q (q (q (w 0x1fb2030c7690e92 0xb84099406b90ae 0xa8407b830f0ea6 0x14434a81950712) (w 0x7d431386470fe2 0x155c04f812d028e 0x1da406e821d081e 0x18410784b50e0a)) (q (w 0xafc39687f10086 0x8c00280df1482 0x1ebc349892a80eb 0x16540308075004a) (w 0x290415f872d0d2a 0x1401187f10086 0x4ac138404381be 0xc4c13c82851332))) (q (q (w 0x145c1aa851f1256 0x1a542ca80250f5e 0x2a2a030c2bf1482 0x137410e84a9114a) (w 0x1cb42598749025a 0x1d2203ac769057e 0x12c0a381610d72 0x1e40708343071e)) (q (w 0x1f041e785510c4e 0x1d438d816b00aa 0x113c025c42f04f2 0x1843b48579084e) (w 0x30c14582bf0086 0x1a54142812b0e0a 0x12d406f80051482 0x1d434140798046)))) (q (q (q (w 0x1e403aca470562 0x4ac06187050d9a 0x10c0308695050a 0x12d406f80051482) (w 0x1d438240798046 0x1b3402584b50256 0x62409580c30e0a 0x15e42138695089e)) (q (w 0xafc02180610ed2 0x12d406f80051482 0x640b8404b8046 0x51c161814103ba) (w 0xbc3db85f70ea6 0x97c3a482b30b96 0x6d42f883bf04ae 0x4d408b8091032a))) (q (q (w 0x15341ef80e30c4e 0x1f041e78549073a 0x1d7438d816b00aa 0x191c22786e30d2a) (w 0x10c25a845d00c2 0xd1401182bf0e5a 0xc0028a4104f2 0x51a00cc0df018e)) (q (w 0x1da454588d30aae 0x1342a88804805f 0x12ec03580e3013e 0x19c01782b306b6) (w 0x12cc3a486270732 0x31c00c830b0712 0x1da42bc84270006 0x9e4025807900c2))))) (q (q (q (q (w 0x8c15f872d0086 0x6606f80051482 0x1784017cb2d0e91 0x64199804b841e) (w 0x1843b4869504f2 0x37c0028a410086 0x38a00cc023096a 0xfbc1e8839d0fda)) (q (w 0x30c25a80190e0a 0x10c03087690096 0x290401182bf0e5a 0x1c1200cc0df000a) (w 0xd9a025ca41096a 0x38c38d842d07d6 0x8401680311222 0x1cb410e804b0256))) (q (q (w 0x290434a8627057e 0x29c05087048043 0x1d3a010ca410042 0xcac29483cf0a5a) (w 0x1f044b6854904f2 0x1a5438d816b0562 0x1b34001800b0b82 0xe743f64031818e)) (q (w 0x20ec294404b87e2 0x1d240968285027e 0x17041098031142a 0x2c06386cd01de) (w 0xafc39680430042 0x6406d80910046 0x37c0028a410d2a 0xaec1338748809b)))) (q (q (q (w 0xbf434183c10566 0x12e04880c70096 0x12c0b585510061 0xc06d804d0952) (w 0x2c06386cd01de 0xafc39680430042 0x1452080190046 0x10841f8400b81be)) (q (w 0x31c00580e3007a 0x8c02180190042 0x184a002c0df000a 0x288c1dd86e30122) (w 0x11da005c005073e 0x1d4c21e801982b6 0x148417082e709d2 0xe3c0ee805110a2))) (q (q (w 0x49c0ef8b0c8043 0x12d43828021028e 0x51a010c005041e 0x266c3968073116e) (w 0x140108749097a 0x863b48627071e 0x8e3a484bd117d 0x51c03980f50e59)) (q (w 0x8e002875d0046 0x9c396800b0cbd 0x1da4010871b0046 0x654142813f0c4e) (w 0x704125400b8d2a 0x68413d80ff06be 0xf5c3cd87870cbe 0x20c42ce859907b2)))))) (q (q (q (q (q (w 0x15841cf87030eba 0x152c04f40218ee2 0x65446c829e8047 0x47c2524031850a) (w 0x16fc2048031025a 0xf60408a7b1392 0x27c0fa81f3163a 0x8740878023000a)) (q (w 0x43c01e40438a36 0x12f4291403d83ea 0x1d241c781dd004a 0xc409686270676) (w 0x1cb4039814703ea 0x10c011851b007a 0x1d22021c21d021e 0xbc10e404b8be2))) (q (q (w 0xbc096800a805f 0x7d401e80430f5e 0x146c10e85950046 0x27dc371400b813e) (w 0x17044bf829f0512 0x13f44918752805f 0x1014233404389d2 0x2e6c1b48671072a)) (q (w 0x1cb402186ef0a66 0x47c3a48147005e 0x25fc018812d035a 0x197c3b486e30b82) (w 0x43c011800507aa 0x7d42a8800b043a 0xe52017c09f03e6 0x1bbc2998b9b06d2)))) (q (q (q (w 0x255c12381748087 0x140c295841f06b6 0x51c07680430b56 0x16b421381ad0356) (w 0x42c28f82dd053e 0x14b420380310b7a 0x16fc01e86450932 0x7dc0178a7b1392)) (q (w 0x2c04f855103ea 0x43c011800507aa 0x12dc370400b843a 0x652017c0050886) (w 0xcd427482e10032 0x1d4c49983dd025a 0x103c18584b70002 0xcf2000c0bb021e))) (q (q (w 0x38c1c78045159a 0x1540c4862705e6 0xf344a98451164e 0x438d87a50c5a) (w 0x28f432f86e304fe 0xf0c207802f00e6 0xfc1d181f50aa2 0xc7c26b821d0016)) (q (w 0x1caa000c025000a 0xc7c0008769147a 0x18f2000c005004a 0x10ac2a88877080e) (w 0x20421486de8033 0x1425b857d005f 0xbe086802e8063 0x1cb438d80270095))))) (q (q (q (q (w 0x14018802f163a 0x198a017c21d022e 0x1b9c01f803193ee 0x14100802f007b) (w 0x1434000800b043a 0x2c2be803e8003 0xf542c3821d03e6 0xbe0f9800b000a)) (q (w 0x9d4371878d0cbd 0xc7c2e3803f053e 0x7cc4bf802f004a 0x410e810f03ea) (w 0x1d22017c0050016 0x27a010c72d0042 0x162458f402f805e 0x2041ea81050d5e))) (q (q (w 0x238c3ab4043828e 0xfc33180bb073e 0x10c01287790dce 0x15644bf829f04ea) (w 0x1724322801903ea 0x27c369810b05ca 0x43c002802f0102 0x428d800b043a)) (q (w 0x19543bd86d88033 0x178c04d85cc805f 0x7041228261006a 0xf6403f84ab0342) (w 0x20c44d1879b07ae 0xd61cf87790f2e 0x400c88830af9 0x2c002821d007a)))) (q (q (q (w 0x16840d2403d8a1a 0xa4441f8a810486 0xe8c14f855103ea 0x942e3866909ae) (w 0xf5400c8883007a 0x8740878023000a 0x12000c0010016 0x144428400b963a)) (q (w 0xb9c1ab865d0c2e 0x139c19b40198892 0x141401d8b9b0ae2 0x1b7a011c10b1442) (w 0x2041cf80190eea 0xa640118b57000a 0x19f400283d5028e 0x20425c8285099e))) (q (q (w 0x66000826b0016 0x3d438a899b0e85 0x14005801910ce 0x64344800a8033) (w 0xe54013872c8017 0x2104449853514d6 0x9ac26782850a0a 0x29ec00580010cfa)) (q (w 0x86418386868033 0xf44bf8018807b 0x662ca800104ca 0x105c19184670e59) (w 0x29ac3388431072a 0x11341f1403d9736 0x2e6c01e853309ce 0xa142828a210046)))))))) (q (q (q (q (q (q (w 0x9ac00283d5099e 0x6400580010cfa 0x8e31a867a8033 0x4132897f0031) (w 0x102a00cc00b0046 0x1436c86550176 0xf633e802504a2 0xf4c1e684510cb1)) (q (w 0x86c4e984fa8087 0x17a438d860f0a42 0x18643a48277004e 0x160412f84c3097a) (w 0x1da405d838f03ba 0x1b8c323865f0c4e 0x1cc54181470eba 0x141ea82a1007a))) (q (q (w 0x165433e802504a2 0x8c26781b50032 0x1dc2005c0010016 0x25c00040198f36) (w 0xd401740238016 0x1b9c0188730805f 0x8c541802f0063 0x9400282a10016)) (q (w 0x414d80010cfa 0x111406b868a8017 0x4005826b15fe 0x128c2b8896c8047) (w 0xb45798327008e 0x1c44dd80d7109e 0x843138a0d08e6 0x1c6c02d829b0532)))) (q (q (q (w 0xc01187491336 0x19f4012800507aa 0x133c558826b15fe 0x2c0f980011626) (w 0x8600581f30bca 0x84172818d0015 0x41c39640218016 0x8c4d480208047)) (q (w 0x7cc0008b13099e 0x2c447140218016 0x14ec2b0877108e6 0x433e8025000a) (w 0x94128857f0016 0x82011c0010cfa 0x14f2017c0010dfa 0x104425881d50806))) (q (q (w 0x1e94013804308a2 0x19f400283d50e36 0x2bfc33a8073076a 0x18d42678ab104d6) (w 0x2c0f980010042 0x8c3a94035805e 0x18d42678ab1005e 0x2c0f980010042)) (q (w 0x10243454001806a 0x1dec3cb87cc8017 0x1e5c32a40218122 0xc405580910042) (w 0x10244ea80250016 0x405580050d12 0x2c3cb87d08017 0x2e00280010122))))) (q (q (q (q (w 0x14010cb330001 0xbe3e880008047 0x26d406e86bd03c5 0x405580050016) (w 0x20d432a4031805e 0x1f6401880250ac2 0x1400587cb096e 0x2ac01781070db2)) (q (w 0x2cac398400b8002 0x4055802f0016 0x51a002c0050042 0x8c221400b80a6) (w 0x600280010156 0x16040864310fa 0x862df88270001 0x46c36b80c10e21))) (q (q (w 0x9741548667003e 0x146c0008b030c76 0xe7c01081470c8a 0x27f400240218d12) (w 0x27f431d40058042 0x192a010c0810c86 0xc2c3228643021a 0x20cc00280810042)) (q (w 0xb7a002c39f0002 0x37a010c5950f9e 0x1c7a011c00507fa 0x8401180259392) (w 0x37c2008001003e 0x64a010c645000a 0x294c010800103de 0x2b8c15486408047)))) (q (q (q (w 0x190c4818740805f 0x4017ca0b005e 0x9400280df0102 0x191400280df0802) (w 0x9601181470042 0x51c012802f02b1 0x37c04080010046 0x860108645000a)) (q (w 0x18ec4e489cd0e3d 0x1902011c4010002 0xb844e686431282 0x156414b8a9907e2) (w 0x191420080810002 0x37c06480231416 0x12f41754025800a 0x943a6864b005f))) (q (q (w 0x191420080011392 0x1406f80231416 0x46c2df87b2804b 0x1b7408684e30dce) (w 0x8c50580250dbe 0x20400086450042 0x8600280df0802 0x100400089c905a1)) (q (w 0x37a011c00501be 0xc600280258c3e 0xf0429282050afd 0x8400082bb0ac2) (w 0x13dc26540358046 0x16640d08255056a 0x1442bd857f0622 0x15841858625015a)))))) (q (q (q (q (q (w 0x1d4401180010eb2 0x8423d8081028e 0x1406f80350e8e 0x43432140058062) (w 0x8c0408001139a 0x27418b4005800a 0x1d5400084eb0c92 0xc7c06f8a3b0102)) (q (w 0x28ec200850f000a 0x86002831f01be 0x28ec010861f0ed5 0x16002831f01be) (w 0x3244f78a4f14f1 0x24cc37240218752 0x17243b584eb0042 0x18c43aa8773123a))) (q (q (w 0x28ec002872f0cc2 0x1b92010c0810802 0x19ac0a3881f031e 0x1dcc2e486610042) (w 0x1cbc3aa8631123a 0x1404080011476 0x23fc1c785208043 0x51c3b584eb0c52)) (q (w 0x1dac25b871d0f9e 0x1dcc04087550b92 0x37c37d84071392 0x8437d8a830042) (w 0xc6380858a8047 0x1b5201aca3d0045 0x110c01080df096e 0xf600280350046)))) (q (q (q (w 0x8406f819d0885 0xf43988a7d0f4a 0xd401181070db2 0x16240a34023800a) (w 0x8c0ce8644807b 0xd422181070db2 0x86002802101be 0x84000888f095d)) (q (w 0x110c01e80050e56 0x9432281070db2 0xbb2011c0050e56 0x1cac01187230d3e) (w 0x1408386d90042 0x41bf80208047 0x26cc06f4025800a 0x226c0114025804a))) (q (q (w 0x9440685610886 0x82011c021000a 0x27340004025821a 0x9404086430042) (w 0xd63748022804b 0x9401a86070001 0x9f43b640258042 0x8c20389c9004a)) (q (w 0x1a0414e8474806b 0x211c503403d8e3e 0x14ec1d383a50286 0x8fc18681ff10a2) (w 0x1d9415083890eea 0x1d34013871f05ce 0xd4000802115c6 0x272404080250eae))))) (w 0x10e0a38023080e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,52),(2,2039893),(4,119860593524869),(5,9195020328),(7,119860593524871),(9,119860593524883),(10,139103590490275),(12,139654620749884),(14,2068969201561778894193766430818310),(15,92362802389045),(16,2039932),(17,2040020),(18,2039935),(19,15369674953),(21,9149967906664062820383),(23,563012082606710813),(24,5192923331761425220960975106777298),(25,10846928735012546469897),(26,2039920),(27,262464748901864310168371920935),(29,1148555360107741359),(30,76775976983437300319895624),(31,139649050722388),(32,38387564191824985064767519),(33,16711483479),(50,2150128556582695424374146664136721),(54,2150098844812236392267466812825604),(55,37783101282014371540017193),(59,77077544396112542662516937),(61,2066283061725517570055),(64,2040039),(65,5131999341297973902823682334802054),(66,571997517233665424539738456211),(67,1966243),(68,72846304058987637320040653),(70,70126220951342822947627143),(73,262463237855265752723526688774),(82,631419243840446821342454792354),(87,954845044417790005),(90,136347965382711),(94,262473816915431588309997264925),(95,1085494519158989007),(97,136353871487108),(103,117659959222405),(108,3726625148993387438100),(111,1753174),(114,8523413666837587222590),(117,77380624486820780614983845),(132,127008023060627),(136,70126220901799928511668391),(137,122060220833990),(151,9150157079841933492265),(155,1026913085091250229),(156,1026915284114505781),(158,2066283061725920305188),(159,1148550408882847919),(162,508963389318815791),(163,1376296),(164,262474118076930293647676858374),(166,116011228913830),(175,819750800968704134),(177,1035923583082487942),(179,1035927981531652230),(183,633901773896662860164956283042),(185,614090803483843226753248337937),(187,824254400864469142),(189,9335137989218249908424),(195,37480611392548597035008028),(199,4685936895723972141087),(202,102266259734690),(204,55531914272813),(210,139104865665236),(215,8389353532),(216,74960115993932781435822100),(219,62127776063527),(221,9445876983410950799533),(223,2576145826152495647344923907645484),(225,9445818463007429484711),(226,860288146155643045),(227,1148557009375518882),(229,680113366882517047),(236,16643924049),(237,70126220951342822477824135),(248,2048731366867665830776191452520454),(254,837769598262722613),(261,3726494533608876089364),(269,1117010368754671638),(273,131956026753228),(274,1040457422434017446),(279,454910296507981853),(287,56630687899686),(292,127005875388551),(294,959380530956247174),(299,8389091357),(301,72544072545535535267520708),(303,68727060406301),(305,1010191111911895880212456988738),(308,117111478468741),(310,8389492827),(313,138551150108725),(316,1148554259388358860),(322,140200551743650),(326,1148522920622260386),(336,67),(337,140204712583341),(340,562996686424023069),(342,9335133495515099644110),(343,65289927088805083517845558),(344,1117014767808077896),(352,1148557009375174818),(354,77078171670978891817230471),(357,77380587633869427754631340),(361,1139542661952872654),(362,571993587560353594931449725014),(364,1153060607593390253),(365,9371972932768462577796),(369,4706088545755149238312969694134405),(373,68726724927517),(376,70126220906302428560302216),(383,131951194325124),(384,76473450461726246140805320),(385,562980743303897108),(393,14832795855),(394,4787215710103102958647505293967497),(396,4868350298464477930817219225223281),(397,70428415467721786926481545),(398,972894631594893445),(399,8322211925),(400,77380661434343326463181007),(402,7969961830870466764935),(407,140204712902839),(412,41875732756735378455175950854394544276),(416,1080995317645107374),(419,1040449725517078711),(421,1044961022799651021),(424,42540427866933579254128202743440547976),(428,1153061708313092311),(432,572019280922140745),(433,1153054008510218409),(435,596752993362621062023832731781),(438,136351656697943),(442,9150404785518020042793),(443,69823804902870147308519559),(444,896314743211597958),(446,9150490364358582894632),(449,65799361937179488204363274760380432425),(454,140202162675895),(457,9445818459157327061168),(459,1044931881580167208),(461,9445818459157528420521),(473,563012082606710825),(483,2292174759331527398982125820895238),(484,125359158239381),(487,8744729581171271843976),(506,5172633488774476053746941877870742),(508,508967237811191853),(517,68725315698710),(521,9408875425917187055816),(522,14832582811),(526,122060220833975),(539,2150128559605231334346751075393563),(541,5111761501465224958596606862622853),(543,15436906723),(547,1148557008704086178),(549,139104395952301),(553,140204712779959),(554,1040449725718405255),(566,9445881515601102069975),(603,572019281995948105),(604,1884323),(611,1787976885721096196),(617,1148557009375371469),(634,2576168108166508387948204992708652),(636,77078245444448234050519202),(640,8043748802220925706402),(644,1117015317967151310),(649,70125851971419304699134088),(650,454896551404675113),(652,1144045712428351662),(659,9335137994714801209506),(672,508963389520404559),(674,4685864838129934213151),(686,1139543211641258146),(698,1139514621855711367),(699,1787976885721022468),(724,9408857413717297979570),(731,116558232870965),(732,9408979020803647176866),(737,1148557008570015906),(744,1823994134176776196),(745,1842008532686258180),(746,77380587633858430155210914),(748,69826572509222),(749,10884056434532395089986),(750,141303889141884),(751,972894627567829125),(753,1783483730447679532),(755,1819512527466643500),(757,1071983720276877513),(764,1148557009375387855),(766,3136216739298283003933),(767,262470492037476332793191841836),(768,1040453574143320214),(769,596740298018057497146769309749),(773,314470623664963443782202867716),(774,1143994578694602878),(776,17114259603),(778,819735405523927094),(780,2150123604822612060822142651121681),(795,136347965694005),(796,70427898945374174726889620),(807,70126110014145709307101237),(808,77077359874610465344946338),(818,77380144821912175702892706),(823,77380587593325485431103688),(824,122610379309262),(827,1139543212245262498),(828,140204713033911),(833,136354073264332),(834,1040449725517078678),(838,136351724003460),(839,9298140916629932490885),(841,1148557008569884834),(843,140200014921878),(845,69826572509254),(846,1040450275608510599),(849,77380661380308926490812592),(859,9408956500057335234684),(861,1031445275444158597),(863,77380587633869427754893516),(864,1148555360108077278),(865,2292167330482734883046410131292204),(866,562996686692458525),(867,9408979025751919280290),(868,8191322751510859112615),(869,76775645059170552631640265),(870,1148538315999994006),(871,70126220901794977823129734),(885,9408663734191759048854),(887,140204511707358),(889,136904567357609),(890,4706083593995028985776417889378436),(892,9445818463007429746864),(895,1035932929870848134),(898,136349240836228),(900,14564368470),(901,3726512549656854413353),(908,5192925804921273141655914646208686),(923,508950742452011053),(941,8523325499),(943,1139543212245614780),(947,633901772642167154718786764950),(954,56630687973449),(956,8523849790),(962,56630687899670),(967,571991241295061014),(968,5838888982),(969,3210012722792375951391),(970,1153061709319864540),(973,8523849788),(975,572013783363952702),(976,8523368657784918950023),(978,14563311688),(979,140204712886460),(983,17248010364),(986,138000991436927),(992,7933005284632488460420),(993,9445818460256972906672),(994,9445881522749269713084),(996,118209782268051),(999,136903694819497),(1001,9445872508951536042172),(1007,572003886484144148),(1013,8560262140434176327816),(1020,972894631594369157),(1024,631425590332141492711053246612),(1025,69824827342870),(1031,100617260728470),(1032,8855292939925166538884),(1033,382838957433856029),(1034,1153061709319880926),(1041,990909030103941206),(1045,3800484189480675614761),(1046,1080982120351064196),(1049,46734747541533),(1051,743124728398888980),(1055,140750106255527),(1068,77078245336349749439611014),(1070,8389287996),(1076,1153061709319880894),(1077,3800281511003427250198),(1079,8560320698775009263749),(1084,972895731307806868),(1086,47834460495901),(1097,9445818464106941358256),(1098,136904768676053),(1101,69827176570983),(1104,139652943814862),(1111,972895731307823254),(1114,9408924972109151125670),(1120,130299711528977),(1122,140200014921894),(1142,60480052568102),(1144,8523309087),(1147,463926292795432998),(1153,37783101282012172315336733),(1154,14429905059),(1155,139100905914530),(1158,1116992766971650089),(1160,1148550411030200482),(1167,1153061709319626942),(1177,69826370789407),(1178,65289669037080275546341511),(1179,311994441502579288907440308268),(1180,9408812373322977894601),(1181,77380661434360918514974908),(1182,1040432130780577942),(1183,140204712902846),(1187,563012082741321796),(1188,140204713017532),(1189,1148557009375166637),(1199,9298140916629932490900),(1205,7969961829224622252167),(1206,1117025213370474697),(1207,68916741670855888258367620),(1210,5192928284427058606986463535341599),(1212,564566552341255224669725327508),(1215,132503634845858),(1225,8560262142083443769477),(1226,574473094970082798742581878982),(1227,77380661420845722727334094),(1228,77380661434356521609445582),(1231,8191327264457543311495),(1237,1148538315999994054),(1238,9408924972110828871878),(1241,17181909207),(1246,9445872513900143747292),(1251,743126927422144532),(1252,17114800344),(1253,463918595744276488),(1254,69827377405981),(1256,972878136772558983),(1257,47834058006550),(1259,1076464776828543126),(1261,68725181423645),(1263,140204713033918),(1267,972895730301067430),(1271,8486470664937690030214),(1272,569517707998579934010404946054),(1273,508963389319012425),(1274,69826572509246),(1276,9445872506200004747326),(1279,62129789542448),(1282,1153060606586691772),(1284,9445881521099398504638),(1287,9371918885175290282134),(1290,55531042054164),(1291,59380540940324),(1292,990910679573217413),(1294,544758907138963734133501657220),(1295,9445872506201615990972),(1298,1085494518957596873),(1305,1153060609606910125),(1307,391843957598109718),(1308,972895731106570390),(1313,999917878962176135),(1319,972895731106242695),(1324,1139528917520589001),(1325,1153060607593439420),(1327,270246767659229204),(1340,141299526451350),(1348,140200014823574),(1352,118760477474949),(1353,972895729294057607),(1355,9408884439714182652111),(1356,118211661512887),(1361,118211795378312),(1364,1148557009375502524),(1369,1144032512986611838),(1370,1080995317645164711),(1372,69826371051542),(1377,120960776315027),(1378,120960574890117),(1383,118209782366374),(1385,118210252169382),(1389,8191327264456335212694),(1392,486445391383273513),(1393,4612194981816908029993),(1395,77380587552798586611278025),(1401,574473699433001609407595872390),(1402,633902378470248623924529766583),(1407,105015642783906),(1421,136345280765975),(1425,109407246106646),(1427,1139547059999383758),(1434,76473819473161766634635465),(1435,1035927981732978822),(1437,136345281011765),(1438,454893802491289620),(1440,136351656370199),(1447,1153060607593504956),(1459,5192923329041194570895913798467746),(1461,132506789404744),(1464,77380661434356521609183406),(1470,124807321936022),(1474,1148557008704340130),(1475,12282257558),(1481,8523220012053610291222),(1482,1031444175731146949),(1485,14967029965),(1486,6107619350)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570404 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x2ec04087850ead 0x8c20389c90cc6 0x9401f803d004a 0x1401184071392) (w 0x176c019403d8086 0xb9c187826d036e 0x251c47b8541056e 0x1d3438f8389097a)) (q (w 0x8415086f30f9e 0x20401287570eca 0xd401184071392 0xce01e804302d2) (w 0xea418d87f91565 0x5f400f8302806b 0x293c325829d0122 0x4559860d01c6))) (q (q (w 0xea4002803f0042 0x225401a8aa31366 0x20420389c9004a 0x16011803301be) (w 0x2a418e83391431 0x37c1d480210af2 0x20401184070066 0x293c53c86e68043)) (q (w 0x84559860d000a 0xea444a80351546 0x9401980df1366 0x20401184071392) (w 0x1b8a010c771000b 0x31c0028a4f1512 0x1dba011c4b9055e 0x8e44e682870baa)))) (q (q (q (w 0x106432386e314f2 0x293c51c84351142 0x8400280011486 0x12e415780c70046) (w 0x241415740219546 0x1a7401040238c2a 0xd8a010caa30046 0x62c0d481fd0b52)) (q (w 0x17040f5860302fa 0x14540a3864f0942 0x87c000843f0e92 0x17041cd4023800a) (w 0x3a429c86c2804b 0x3ec12f82570afe 0x9400f8a5e8067 0xf2c28480330ed2))) (q (q (w 0x9e41a28023172a 0x9744e687710d9a 0x24455180010542 0x1d4c32f864701c6) (w 0x31c00280210d3a 0x7e024836f05c2 0x9fc0bd89f50ed1 0x1432f842d0ee2)) (q (w 0x16ec1a987948047 0xf2c0118435001e 0xdbc00f876f164e 0x1434e87530042) (w 0x862e3816e803f 0x7e063801f115d 0xfba011c181028d 0x22ba00fc0c7003e))))) (q (q (q (q (w 0x34063801f0f82 0x42416a401f9546 0x1b02012c3ff07aa 0xce2178a970a8e) (w 0x14dc2c6856f12fd 0x29640418500806b 0x6ca01ec2f70752 0x1431b403f83d2)) (q (w 0x2cd42c740438002 0x13545194045964e 0x10d44508b4e808f 0x1362b587c48097) (w 0x14e216842f0445 0x1422030c49d028d 0x54293406786d2 0x1ae1988088802b))) (q (q (w 0xc72038c42f00ed 0xa2c09f4073880a 0xee145803a80eb 0x5da03bc56b0d8d) (w 0x12b449b4079970e 0x1fe1ff825a80fb 0xc62040c3e106a1 0xa9c0df4083905a)) (q (w 0x22e0f281468113 0x51a04ac1e7028d 0x77c0a340978242 0x27e0f581468137) (w 0x51a050c491028d 0x125c0a340a788fe 0x2b624281468157 0x51a060c48b028d)))) (q (q (q (w 0x17c0a340c783c2 0x16602c814680bf 0x51a02bc057028d 0x5540a340dd8296) (w 0x3860a9814681bf 0x51a076c123028d 0x1740a340ef8252 0x3c60a8814680bb)) (q (w 0x51a07ac17f028d 0x60c0a340f782fa 0x41e0b4815e820b 0x4da085c16902c5) (w 0x5a4251410d82d2 0x45628d8172821f 0xca208fc09f0209 0xe5a090c3ff00be))) (q (q (w 0xa24332412381b6 0x49e0028704824b 0x2bfa094c0e10471 0x4ae0118233012e) (w 0xfd2096c0f1024d 0x2a6454486970a96 0x25406381948263 0x3bc167843a812b)) (q (w 0xc20282e2818f 0x4d607088c48267 0x8dc13a854f01c9 0x3845c980b10472) (w 0x4de04b80f681cb 0x8e209fc00b003d 0x49a066c0f1019a 0x264c09341418146)))))) (q (q (q (q (q (w 0x10f4365836b011a 0x23617a85eb08fa 0x50e1b48a9100fd 0x1f2411a828f0215) (w 0x154093810903f6 0x324071805b00be 0x1a5c068895e828f 0x52e2a4854b0ae2)) (q (w 0x177a0a7c38d068d 0x3c4544415180b2 0x27c445740c5818a 0x10f4077886e82a7) (w 0x2ad407b40a7814e 0x265c01486ef053a 0xbbc3e083e501c6 0x5561d8854907d2))) (q (q (w 0x21e20acc01b01f9 0x2a4c00f415b85ae 0x4fa0afc3a90006 0x4aa09fc0030752) (w 0x26c09c819503f2 0x38408280230116 0x7e404a412b8182 0x23204acacf020a)) (q (w 0xea40a9408d8212 0xe601c832482a7 0x1f2411a81c90215 0x8a065c1fb0196) (w 0x4120b0c397166e 0x58e11c8237038a 0x7e411c80dd0329 0x47a0b2c6eb051a)))) (q (q (q (w 0x2b4082411f81e2 0x16409b416981c2 0x7ec32881270116 0x314070854f0aa2) (w 0x30442c4137826a 0x152c2a780a508e2 0x3840c481910a16 0xa2409b8135018a)) (q (w 0x4d631c80f6814b 0x47a09bc11701ed 0x42a02bc05700c2 0x152c01d85af09fa) (w 0xa2456980c90d2e 0x1d613980748077 0xc0208fc26f0375 0x13345b387d3002a))) (q (q (w 0x1e520b5c67708f2 0x1dc169842d055a 0x4c093416d8b86 0x49a004c009001e) (w 0x1e0088007001a 0x49a006c25d0bf9 0xe5a007c00b00b2 0x4b2008c1a7035a)) (q (w 0x1cda009c163012e 0x14fc4f940598336 0x5940098396812f 0x8c0248160825b) (w 0x26c0e681048047 0x15ac3498b710b5e 0x22024c0870b76 0x16ec2e1846d009a))))) (q (q (q (q (w 0x22c0914163810e 0x3240a381650026 0x21c02f861107fe 0x34c04581648247) (w 0xb3c063839715e6 0x48c024812701de 0x21c02f8611018a 0xc5422d40498156)) (q (w 0x244407684d1072e 0xe4c004842d075e 0x1704030809f0d46 0x1844064812c8117) (w 0xb3c01240c580be 0xbd4060805f0242 0x88a012c22501be 0xffc4d580710fd6))) (q (q (w 0x31e17a80c100be 0x2e14026842d0849 0x16ec003844700ee 0xd640198008809b) (w 0x2b444984fd0b82 0xce04f85c109fa 0xa240708ad30149 0x275c27c40a5800e)) (q (w 0x1b22069c189051e 0x8e411a85b50682 0x2ad454440d381a6 0xdac4ca40ed8cf2) (w 0x2054087833105de 0x16ec00380771332 0x324144813080ef 0x1a5c2a5828901a6)))) (q (q (q (w 0x58a069c0070192 0x142c083410f809a 0x89423e843d03b6 0x25aa083c2c70bd6) (w 0x1704144803b1532 0x14c01e83ec8247 0xfdc04383a914b2 0x14e0398126807b)) (q (w 0x38404a87c9001d 0x374483400f815a 0x256064880e810f 0x4b627981d713fd) (w 0x3a098c1b7006d 0xd2c004400f800e 0x14dc29885470a0e 0x16e4269827882c7))) (q (q (w 0x1a74093416f800e 0x1a0a0b8c3a90146 0x58a035c0bf00d6 0x1a6a05fc9bd099a) (w 0x16ba01bc5d9006e 0x8d411c854b156a 0x2842b680be82c7 0x171c2ae809f137a)) (q (w 0xfe409840bf800e 0x10e42ec869b11e2 0x1741be413189d6 0x1c070812b0f92) (w 0x13040dc803680bb 0x1474290859f0ad2 0x52201bc4eb1136 0x1bc3a440e1837a))))))) (q (q (q (q (q (q (w 0x286409f814080df 0x1cb41d487091046 0x30c51c414187aa 0x133437c8b268293) (w 0x171c04f80bf0142 0x8e4043829e817f 0x2c9c0b74087800e 0x1c142416f8bf2)) (q (w 0x5d6003890682e7 0x71a0bbc00715fd 0x1c2234179800e 0x5f6003869282f7) (w 0xb020bfc0071709 0x1c2ae4181800e 0x616003893c8307 0x2120c6c0071439))) (q (q (w 0x1c33b4085800e 0x656003824c8327 0x820cdc0070b85 0x1c3324021800e) (w 0xd60038034833b 0x312092c0070249 0x1c0b640c5800e 0x22e003808a82db)) (q (w 0x4aa0aac00702a9 0x1c0b5412b800e 0x1e003816482d7 0x1c241d4815b0291) (w 0x474020414987aa 0xc8208ec27f00da 0x189c08e87710f5e 0x54405880c90dc6)))) (q (q (q (w 0x5243a4896f002e 0x4fc16981950cbe 0x1cb40a083a90e12 0x191c381875d07aa) (w 0x22208ec5790ed2 0x7bc10680fd033e 0x52412c80888293 0xf0415a83bb0742)) (q (w 0x191c3ae86e3013a 0x197a0a4c71b0ed2 0x67e10f81658056 0x189c1dd809700c9) (w 0x197c3a98251036a 0x5f4026810f16e2 0x1d740a487710f5e 0xed42bc87690e06))) (q (q (w 0x4740cf8647013a 0x8bc3a4404d8e36 0x191c08e804d0e36 0x2160428126809b) (w 0xfbc16984350d76 0x1c241d487a11472 0x1d4c0e5809787aa 0x8f432f827f031e)) (q (w 0x27ba08ec72d0b2a 0x1b8c064815f012e 0x1cb43848595023a 0x28640b8409787aa) (w 0x24c28a411d92f2 0x1e3c05b813d0416 0x7bc11e865f04fe 0x1d2408d87030eba))))) (q (q (q (q (w 0x286416d83ca8127 0x32420e8a3905a6 0x1c2404b80930dc6 0x16541ea872d0752) (w 0x25e11e88128127 0xeec15a83a10111 0x27404b82590782 0x25e0c7865e8113)) (q (w 0x59438d875d0111 0x2263b480930e36 0x5b4018832105a5 0x15ac1ea83a90e12) (w 0x43c12888128063 0xac11e80d90e92 0x197c018872d013a 0x13404487710f5e))) (q (q (w 0xae38d86470af2 0x54c209868f0185 0xc61ea87090752 0x13606181711001) (w 0x1c241d48031014e 0xbc3a4408987aa 0x27343b88089005f 0x191c1ea8709027e)) (q (w 0x1cb2044c7690ede 0x191c044809393b6 0x1dba044c02b0ede 0x2440d840a78c6e) (w 0x104c018895f02be 0x1c241d4876f04ba 0x56a048c64707aa 0x24402680a98152)))) (q (q (q (w 0x1361ea87090752 0x1dbc02683b30e91 0x22404980a70ee2 0x1da4323802b0ede) (w 0x4fc55180528057 0xffc396804d8752 0xde422b405380be 0xacc1f880e316fa)) (q (w 0x3341df80c9046a 0x9d429d86e31532 0x13ac4fa889b1266 0x14c05580250ea6) (w 0x961ff805f0cbe 0x22627589330261 0x1b8c159827f0fbd 0xbd4060805d0242))) (q (q (w 0x943a480890ea6 0x9632f80530eba 0x24163851315cd 0x296a004c0ab0336) (w 0x5cc189893904de 0x1762b5893f132e 0x186407b8221106d 0x19413a829504b2)) (q (w 0x13a4276813b13be 0x189c170845f08c6 0x197c381875d07e2 0x14c04e83ff00be) (w 0x4da044c14503de 0x21a4106809b039a 0x164c0b9825102ea 0xf3c193834d05b2)))))) (q (q (q (q (q (w 0xffc06183eb0592 0x202048c27900be 0x24404481550ece 0x1da4029809d03de) (w 0x11b400487490872 0x31c3a983ff00be 0x58a004c279068a 0x1b8a040c0c90512)) (q (w 0x17421780810012 0x943b887af018e 0x14c1da809d03b2 0xac1ff87690c8e) (w 0x76409740098af2 0x1a1402ec753004b 0xf403987710186 0xf63b4872d0752))) (q (q (w 0x1d2408782510411 0x1b8c48681ef167a 0x1ebc03b842f0102 0x1da43a980250ee2) (w 0x2741da857907fe 0x191c0158009007a 0x18040a18a0e804b 0xbd41ff80c90106)) (q (w 0x2cf437140778212 0x1654046874900ee 0xf404e83ff0ed2 0xac01286470012) (w 0xd3c1a686b68013 0x26ac3418a0500fe 0x1dc43d7807102f6 0x15e401282f50012)))) (q (q (q (w 0x132004c02b07fe 0xfba012c05f07fe 0x3bc06181270762 0xffc18582b102c2) (w 0x8a01ec0ab00be 0xf413c87eb138e 0x12405586e303de 0x274017805f07fe)) (q (w 0x27343b880250e5a 0x17f2011c76904ba 0x9612e86e3121a 0x189c16388c108b1) (w 0x9e45be80af0052 0x34c3088289028e 0x9c39680250192 0x27343b88ae30e92))) (q (q (w 0xffc32387530046 0x27343b840238ed2 0x2432014c0c7004b 0x2343a4890300ee) (w 0x1ba017c76907fe 0x1a0c0a7890d020e 0xa401780711356 0x1dbc12e802305ea)) (q (w 0x191c01583ff0012 0x4ec11540098ed2 0x54401680b101ee 0x6544b788790ff2) (w 0x2fc32f8b2704fe 0x2404f813f0282 0x1cb438483a903de 0x1d4c371809707aa))))) (q (q (q (q (w 0xa64e6876e8047 0x13d2011c6470046 0x39c1a480630a76 0x3f41e0883301d2) (w 0xd2015c09d01f6 0x13343af8a1f069a 0x94450a87490142 0x171c323809d076a)) (q (w 0x197c13f86270056 0xa432380090e06 0x73c14f402b8c8e 0xc4c1a685330a32) (w 0x64c266875f143e 0x9743b7402d8b8e 0x1d244098251005a 0xed4015890d1056))) (q (q (w 0x2432385950046 0x8e3a986e30e36 0xf54384813f0061 0x8c3b8800902de) (w 0xc401c801e8057 0xf5438483a90152 0x1d2200fc00902de 0xac00f802d8a2a)) (q (w 0x191c0b7876f04ba 0x8c3b886e30012 0xa7c4a58172803f 0x27c015c5c10302) (w 0xe5c0058166805f 0x7bc05089c701ea 0x1d22005c09f0dc6 0x9740058031942a)))) (q (q (q (w 0x24017876f00ea 0x1dba005c647013a 0x204c128825d1552 0x2c4868b3d0e92) (w 0x1dc400f872d013a 0x1c6c00486470046 0x19c089400b8dc6 0x2c9c27f82fb0a6a)) (q (w 0x2b404f872d0282 0x2740b58030803f 0x191c2e3801f076a 0xcc3b880290012) (w 0x47200fc0090c8e 0xf5438483a9164e 0xbe13f82268047 0x8c51c80b10cbe))) (q (q (w 0x5bc337806b0ee2 0xf5439683a90e12 0x1d22011c1ef0012 0xed404e816b01b2) (w 0x2432385c70046 0x2a404240238e36 0xf54384869d00d6 0x97428a40318752)) (q (w 0x2432380310e92 0xaa439640318ede 0x2434011876f0062 0x191c371800b003e) (w 0x57c4f7400b8e36 0x1cb200fc3d50e12 0x1c6c00f802382ca 0x2c9c225401f843e)))))))) (q (q (q (q (q (q (q (w 0x942e0803a8063 0x57c51c80310ede 0x191c1ea83a90e12 0x7c0c28009001e) (w 0x2c10f80230192 0x7bc106400b8e36 0x4e400186fe801f 0x3c1288015053e)) (q (w 0x171c029811f013a 0x41437189cd0ede 0x18404f8397022e 0x17c3b886470012) (w 0x1774075400f8016 0x32406e80790086 0x4141cb8771001e 0x17c0048061013e))) (q (q (w 0xb1437a400f8016 0xac03a81670006 0x414007808b018a 0x24030809f00be) (w 0x1dc2001c00b07fe 0x3e001875306ea 0x57c13480cb0e09 0x2b4a00fc0c907fe)) (q (w 0x5438c82930386 0x171c2478193099a 0x2540f6820c8047 0xc4c45040258312) (w 0x1e4085844b133e 0x9606483ff004a 0x2b6c17782930095 0x3241ff89e715a6)))) (q (q (q (w 0x42c2db89d08057 0x9440ce883f045a 0x1d2408d802b004a 0xffc00485c70046) (w 0x7c3968647013a 0xa40058003001e 0x7c2007c6470ee2 0x2b8412e84c900f6)) (q (w 0x5bc3a4865f0ede 0x2432383b5004e 0x7e0f7800b0616 0x1dba011c1810029) (w 0x2cf43a48023001a 0x243400f872d013a 0xc00781230dc6 0x2c1ff80090c8e))) (q (q (w 0x37c36740038ea6 0x27c02f8397020a 0x1cc382400d8906 0x3e08484550752) (w 0x5ac04e8b3d0e91 0x1dbc2e3800f0e5a 0x1dc432386e3139a 0x240058003001a)) (q (w 0x283c2a68a24801b 0xbd41ff80c9068e 0x240058003001a 0x15344b68110801b) (w 0x344d688b51356 0x24001848305ea 0xe002800b07fe 0x2604f85c7010d))))) (q (q (q (q (w 0x81c1d3801d146d 0xf6437184f30412 0xba40728ab90f22 0x1dc425b875307ba) (w 0x1c6c001873b0e06 0x2c9c4ba86e28017 0x1e143a9817f014a 0x69400585bb0cbe)) (q (w 0x1c6c001873b0ede 0x1d2408a86268017 0xc39d87910e16 0xdb2005c00b0e36) (w 0x1dc425b875301ca 0x1c6c001873b0ed2 0x65c07383c6801b 0x9d40b981010456))) (q (q (w 0x2c9c3718791123e 0x1d4c174817f014a 0x191c32f878507ba 0x6943ae800d0b76) (w 0xe24001873b0ede 0x2042006c7690e36 0xe0c2bb80170d1a 0x57413a865f11e2)) (q (w 0x1dc45c98b9d1006 0x1c6c3b4875d0e06 0x114c0bd893a801f 0x1e143a9800f0b76) (w 0x274c005800d121a 0xc39d876f034a 0x1cea005c7690e36 0x3632f827f1006)))) (q (q (q (w 0x44165400f8006 0x15ac060817b1292 0xa4c5cd893e8023 0x762b587a70d7e) (w 0x80c0cc84c10345 0x4043c9806d01e6 0x9d448f401f8132 0x745938065003e)) (q (w 0x197c3ae87030c4e 0x15043b781a50c8e 0x10e40a280030e76 0x443a987690e92) (w 0x9c00787710f5e 0x1dbc0d2800b00be 0x76401b400f8006 0x4601387490eba))) (q (q (w 0xcbc22986710039 0x1d4c00887710f5e 0x17c00786e30256 0x69400580270ed2) (w 0xb2007c0030ede 0x694005801d804e 0x7e00780030ede 0xdda011c05d0ed1)) (q (w 0x92417c815d0a9e 0x63434680a30e0a 0x1032012c405158a 0x17fc21b8029874a) (w 0x23c430c82810b2e 0xd7426084bf0a42 0x7740128b270a46 0x197c3238627071e)))))) (q (q (q (q (q (w 0x9c3a4875d0e06 0x62c20a83cc8057 0x28c0fd83ad011e 0x15434682ff030a) (w 0x1cec011802b00b6 0x1dbc0d284050ed2 0x1ebc57a402b8006 0x7c371802b0ee2)) (q (w 0x6940058027001e 0x412005c0030ede 0x354068814d026a 0x5d400480dd01ae) (w 0x9d413f829f0dc6 0x197c04f85c71006 0x4e40678150801f 0x3ac09c401f823e))) (q (q (w 0xe5c00f81690266 0x3c202805f00c2 0x27c2e3873b0b2a 0x3e00181a5017e) (w 0xe5c09980310271 0x86c02f80610d46 0x3c3b881790ea6 0xc0d2809f017e)) (q (w 0x264106400f8b8e 0xb9c30587910232 0x1c0c38d864707ba 0x7e001873b0a36) (w 0x76001801d0349 0xe741d58b2306cd 0xb62028073059a 0x1141e483911269)))) (q (q (q (w 0x28c09385750b1e 0xb434680e30f6a 0x69439d8405004e 0x42c11c402d8006) (w 0xf3420a81910506 0x1c140fd83ad011e 0x16c02a80db01aa 0xc0d28405005a)) (q (w 0x2c9c1c882f0805b 0xc2c5b58405004a 0x62c20a844a8063 0x6140fd83ad011e) (w 0x15406d80d50e0a 0x1b8c016803100b6 0xc0d2801f003a 0x7e0c08124803b))) (q (q (w 0x7c371890d10d5 0x743b881790ea6 0x1dbc00585c7001e 0x12f417586468017) (w 0x1cb200ec0270e92 0xce323801d0d8a 0x86a01ac6370ee1 0x102c39d40378006)) (q (w 0x4ec47640398006 0x19c4562868d1512 0x16bc2d884e90a06 0x1e9401387490296) (w 0xc3a9830b0e5a 0xe4005403b8512 0x1b8c15180068017 0x1dbc058865f0176))))) (q (q (q (q (w 0xf658d873a8073 0x39437140438006 0x1da425b87530086 0x1cec01c87710e36) (w 0x1e7c3a940498006 0x1b8c004827501ca 0x1dc4024865f0176 0x2c058876f0072)) (q (w 0x26001873b0e36 0x1cec024c85d0ee9 0x9d43bc404b8006 0x1d4c05281290ee2) (w 0x2ec371871b0096 0xc39d80090cbe 0x27d2004c00b0162 0x8e43b4875304ea))) (q (q (w 0x1b8c07880570256 0x197c05180bb0e0a 0x1dc4013826901c6 0xc7c01c81a50f4a) (w 0x2c4001873b0ede 0xcc025c05f0616 0x184400980068067 0x197c05d86e3006a)) (q (w 0x1da404f8061072e 0x2402f804b0066 0x2c05880030e76 0x174c13183d6800f) (w 0x2a004c53b0986 0xc42009c003007a 0x1744027809902b2 0x2cc05c88f10bce)))) (q (q (q (w 0x65c323812d0cbe 0x1dc425b8753030a 0x1cec058875d0e06 0xc38d87690712) (w 0x114c0c280ec8067 0x4c37180330546 0x1c00580b10ede 0x160400b80088067)) (q (w 0x1d4c0ae82ff0afe 0x2cc05c81af0092 0x1c6c3b4875d0e06 0xd43088a890cbe) (w 0x1cec01980130dc6 0x2600580b10006 0x272c3a980470309 0x189c028838b0f6a))) (q (q (w 0x4e3b8876f0b8e 0x1c6c05887710f36 0x10c37180030e76 0xce00580070012) (w 0x4ec504823f0ea5 0x1a5c54482890a96 0x10c37180330b82 0xc39d871b0012)) (q (w 0x1c12004c00b0162 0x9402a80339586 0x17fc2cb8028804b 0x23c4290828101fe) (w 0x148c1ae84bf0082 0x6140cb8025164e 0xe3c05d86e30046 0x189c32f811b03ba))))))) (q (q (q (q (q (w 0x1e9401382690e92 0x1c0c3b7831f034a 0x1dc418580b10eba 0x8e3b480030e76) (w 0x24003800b0f36 0x55c01940258ee2 0x112c0c181770472 0x1ed425d80208053)) (q (w 0x135401f4021942e 0x82019c1770526 0x28943a940218162 0x1a40198b7d0042) (w 0xa459384230722 0x197c08d80bb0dc6 0x9c1348749021a 0x1dbc18f81a50f4a))) (q (q (w 0x1cec3b8830b0162 0x9400c80218006 0x1e00480070016 0xa8c229818502c5) (w 0x197c05d86e30512 0x2c439d876f0f5e 0x743b440198b2a 0x7459d872c803b)) (q (w 0x2c001873b0032 0x2d0200cc0070012 0x1cec3b78179003e 0x21f401d401d8b82) (w 0xa242a58a090c8e 0x197c05d86e30d2e 0x642e0801d0af2 0x2c0588009000e)))) (q (q (q (w 0x1cea003c0030e76 0x263b88003016a 0x1da425b80e50ea5 0x2e39d87710e36) (w 0x9d40bb84d513f1 0x27c3b785c7053e 0x7612e86468033 0x24371800b0032)) (q (w 0xc3b8800704a2 0x6c21b80f88017 0x13c04c83110572 0x178c0c3865f098e) (w 0xd843ad812d00b2 0xe24003875d0e06 0xc39d87690016 0x1c00e871b0ee2))) (q (q (w 0xe2c4e5860a8033 0x1a34313801700a2 0x1c6c38180130162 0x6400e851b0ee2) (w 0x1c00580090dc6 0x1f2004c0030e76 0x1e14291851d03ae 0x40a005c65f0176)) (q (w 0x247c13a822b01c2 0x197c1ee878505d2 0x114c371875d0072 0x1da41c4800b0ede) (w 0x1cec4a484bb0e36 0x191c12c825306ba 0x24ec22986e303de 0x1c12885950f5e))))) (q (q (q (q (w 0x243b78003034a 0x1d4c05d80368017 0x1b8c00581790cbe 0x1ebc0d2893b08a6) (w 0x944001873b0ede 0x740048595000e 0x343b84009800e 0x2e004804b0006)) (q (w 0x1b8c09580110ea5 0xc3b781a5004e 0x1dc4005800900be 0x8c015400b8ed2) (w 0x3600587710012 0x24340f780bb005d 0x1dc4005800d0dc6 0x2e001865f0e76))) (q (q (w 0xa7c09d82750455 0x69c0d6805f01ee 0x2524013856b0596 0x16ec02284530dc6) (w 0xc7c0d2830b0f4a 0x2f2006c76f0e76 0x7bc05d800d121a 0x191c02284530dc6)) (q (w 0x9c3a4800b0b76 0x1dbc18f81a50f4a 0xc2c00382510eba 0x197c001873b0012) (w 0x3a005c007003a 0x1dbc00580090096 0x1dc42a2865e801b 0x3e00680030e76)))) (q (q (w 0x289414a80d516f9 0x8401687c30062 0x1143b8800f0dc6 0x1e94006800704a2) (w 0x24185873b063e 0xc0d2800b0b8e 0x2b843a940038ede 0xc4a481790976)) (q (w 0x1dbc00a8749001a 0x2c004800704a2 0x40028007003a 0x0) (w 0x0 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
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
  intro h44 h46 h47 h48 h52 h58 h59 h64 h76 h80 h92 h96 h122 h123
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u79 := (R u96 (R u80 (R u76 Z809 76) 80) 96)
  have u78 := (R u96 (R u80 (R u76 Z815 76) 80) 96)
  have u72 := (R u96 (R u80 (R u76 Z820 76) 80) 96)
  have u112 := (R u96 (R u80 (R u76 Z822 76) 80) 96)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u176 := (R (R u48 (R (R (R (R Z2458 u16 16) u44 44) u46 46) u47 47) 48) u64 64)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u176 Z3758 176)
  have u208 := (R u176 Z3759 176)
  have u210 := (R u176 Z3760 176)
  have u212 := (R u176 Z3761 176)
  have u213 := (R u176 Z3762 176)
  have u214 := (R u213 Z3763 213)
  have u178 := (R Z3782 u214 214)
  have u179 := (R Z3791 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3885 u214 214)
  have u5 := Z3893
  have u69 := Z3894
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u136 := (R Z3395 u211 211)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3510 u209 209)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3654 u209 209)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have good : Claims4 f s2570404 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1294,(R u76 Z2259 76),Z3670⟩,⟨(R u65 Z434 65),Z1573,Z2678,Z4001⟩,⟨(R (R (R Z747 u16 16) u47 47) u143 143),Z1811,Z2839,Z4096⟩,⟨(R Z1039 u92 92),(R u48 Z2020 48),(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190),(R Z1039 u92 92)⟩⟩,⟨⟨(R u65 Z63 65),Z1349,Z2361,(R Z3908 u72 72)⟩,⟨(R u76 Z488 76),Z1659,Z2694,Z4018⟩,⟨Z921,Z1860,(R (R (R Z2884 u52 52) u64 64) u184 184),Z4114⟩,⟨(R u21 Z1085 21),(R u57 Z2070 57),(R (R (R Z3237 u47 47) u59 59) u191 191),(R u21 Z1085 21)⟩⟩,⟨⟨(R u65 Z126 65),(R (R (R Z1419 u12 12) u32 32) u60 60),Z2541,(R Z3953 u78 78)⟩,⟨(R u76 Z541 76),Z1734,Z2766,Z4038⟩,⟨Z945,(R u101 Z1901 101),(R u57 Z2927 57),Z4141⟩,⟨(R u21 Z1144 21),(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),(R u96 Z3299 96),(R u21 Z1144 21)⟩⟩,⟨⟨(R Z190 u72 72),(R Z1521 u32 32),(R (R (R Z2616 u52 52) u59 59) u179 179),(R Z3979 u79 79)⟩,⟨(R u80 (R u76 Z609 76) 80),Z1765,Z2801,Z4061⟩,⟨Z984,(R u37 Z1971 37),(R u57 Z3106 57),Z4158⟩,⟨Z1215,Z2197,Z3519,Z1215⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z1311 u58 58) u154 154),(R u76 Z2269 76),Z3820⟩,⟨(R u65 Z446 65),(R u96 Z1586 96),Z2682,Z4006⟩,⟨(R u21 (R u1 Z842 1) 21),Z1817,Z2849,Z4100⟩,⟨(R u85 Z1060 85),(R u48 Z2028 48),Z3204,(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z69 65),(R (R Z1365 u59 59) u155 155),(R (R Z2379 u78 78) u112 112),(R Z3916 u72 72)⟩,⟨(R u76 Z500 76),(R u37 (R u1 Z1678 1) 37),Z2698,Z4023⟩,⟨Z925,Z1868,Z2889,Z4119⟩,⟨(R u85 Z1107 85),(R u121 Z2093 121),Z3253,(R u85 Z1107 85)⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1475 85),(R (R (R Z2565 u52 52) u58 58) u178 178),(R Z3959 u78 78)⟩,⟨(R u76 Z548 76),Z1751,Z2770,Z4043⟩,⟨Z959,(R u37 Z1912 37),(R u121 Z2940 121),(R Z4145 u60 60)⟩,⟨(R u85 Z1166 85),Z2161,(R u96 Z3308 96),(R u85 Z1166 85)⟩⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u78 78),Z1533,Z2630,Z3983⟩,⟨Z622,Z1774,Z2806,Z4079⟩,⟨Z989,(R u101 Z1986 101),(R u57 Z3118 57),(R Z4162 u60 60)⟩,⟨(R u96 Z1223 96),Z2211,Z3525,(R u96 Z1223 96)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1319,(R u101 Z2307 101),Z3854⟩,⟨Z459,(R Z1605 u79 79),Z2686,Z4010⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R (R Z1844 u44 44) u52 52) u164 164),Z2853,Z4106⟩,⟨(R u85 Z1066 85),Z2043,(R Z3209 u122 122),(R u85 Z1066 85)⟩⟩,⟨⟨Z88,Z1384,(R (R Z2430 u79 79) u112 112),(R Z3942 u78 78)⟩,⟨Z512,(R u101 (R u65 Z1704 65) 101),(R u37 (R u21 Z2720 21) 37),Z4028⟩,⟨Z929,(R u101 Z1889 101),Z2907,Z4123⟩,⟨(R u85 Z1112 85),(R u121 Z2106 121),(R Z3260 u123 123),(R u85 Z1112 85)⟩⟩,⟨⟨Z160,Z1500,Z2586,(R Z3963 u79 79)⟩,⟨(R u80 (R u76 Z592 76) 80),Z1755,Z2792,Z4049⟩,⟨Z970,(R u101 Z1936 101),(R u121 Z2944 121),Z4150⟩,⟨(R u85 Z1171 85),(R Z2168 u122 122),Z3325,(R u85 Z1171 85)⟩⟩,⟨⟨Z309,Z1544,(R Z2642 u123 123),Z3991⟩,⟨(R (R (R Z668 u69 69) u78 78) u79 79),Z1797,Z2814,Z4083⟩,⟨(R (R Z1012 u52 52) u148 148),(R u101 Z1996 101),(R u121 Z3143 121),(R Z4166 u60 60)⟩,⟨(R u57 Z1245 57),(R Z2220 u123 123),Z3598,(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z1338 u92 92) u122 122),(R u101 Z2316 101),(R Z3899 u72 72)⟩,⟨Z476,(R u96 (R u80 Z1646 80) 96),Z2690,Z4014⟩,⟨Z897,Z1853,Z2858,Z4110⟩,⟨(R u21 Z1077 21),(R (R Z2062 u72 72) u112 112),(R (R (R (R Z3232 u47 47) u59 59) u64 64) u191 191),(R u21 Z1077 21)⟩⟩,⟨⟨(R u65 Z116 65),(R (R Z1392 u92 92) u123 123),(R u57 Z2490 57),(R Z3948 u78 78)⟩,⟨Z530,Z1725,(R u101 (R u85 Z2746 85) 101),Z4033⟩,⟨Z934,(R u101 Z1894 101),(R u57 Z2923 57),Z4129⟩,⟨(R u21 Z1131 21),(R (R (R Z2139 u44 44) u46 46) u170 170),Z3292,(R u21 Z1131 21)⟩⟩,⟨⟨(R u76 Z181 76),Z1517,(R Z2592 u122 122),(R Z3973 u79 79)⟩,⟨(R u76 Z600 76),Z1760,Z2796,Z4054⟩,⟨Z980,(R u101 Z1941 101),(R (R (R Z3101 u92 92) u122 122) u123 123),Z4154⟩,⟨Z1194,(R (R (R (R Z2193 u44 44) u47 47) u59 59) u171 171),Z3500,Z1194⟩⟩,⟨⟨(R (R (R Z350 u69 69) u72 72) u79 79),Z1566,Z2674,Z3995⟩,⟨(R (R (R Z693 u16 16) u46 46) u142 142),Z1801,Z2829,Z4089⟩,⟨Z1028,Z2009,Z3158,Z1028⟩,⟨(R u121 Z1274 121),Z2252,Z3641,(R u121 Z1274 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1302,Z2263,Z3756⟩,⟨(R u65 Z437 65),(R u96 Z1580 96),Z2679,Z4002⟩,⟨(R (R (R Z749 u16 16) u47 47) u143 143),Z1812,Z2840,(R Z4097 u60 60)⟩,⟨(R Z1040 u92 92),Z2023,Z3188,(R Z1040 u92 92)⟩⟩,⟨⟨(R u65 Z64 65),Z1353,Z2372,(R Z3913 u72 72)⟩,⟨(R u76 Z489 76),(R u37 (R u1 Z1666 1) 37),Z2695,Z4020⟩,⟨Z922,Z1861,(R (R (R Z2885 u52 52) u64 64) u184 184),Z4116⟩,⟨(R Z1102 u150 150),(R u57 Z2074 57),Z3246,(R Z1102 u150 150)⟩⟩,⟨⟨(R u65 Z127 65),(R (R (R Z1420 u12 12) u32 32) u60 60),(R (R (R Z2562 u52 52) u58 58) u178 178),(R Z3954 u78 78)⟩,⟨(R u76 Z542 76),Z1735,Z2767,Z4039⟩,⟨Z946,(R u101 (R Z1904 u69 69) 101),(R u57 Z2928 57),Z4142⟩,⟨(R u85 Z1156 85),Z2150,Z3301,(R u85 Z1156 85)⟩⟩,⟨⟨Z261,(R Z1524 u32 32),(R (R (R Z2618 u52 52) u59 59) u179 179),(R Z3980 u79 79)⟩,⟨(R (R u76 Z615 76) u92 92),Z1770,Z2802,(R Z4062 u60 60)⟩,⟨Z985,(R u37 Z1974 37),(R u57 Z3111 57),Z4159⟩,⟨(R u96 Z1217 96),Z2205,Z3521,(R u96 Z1217 96)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z1312 u58 58) u154 154),Z2276,Z3821⟩,⟨(R u65 Z447 65),(R u96 Z1588 96),Z2683,Z4007⟩,⟨(R u21 (R u1 Z847 1) 21),Z1818,Z2850,Z4102⟩,⟨(R u85 Z1062 85),(R u48 Z2029 48),(R Z3205 u122 122),(R u85 Z1062 85)⟩⟩,⟨⟨(R u65 Z70 65),(R (R Z1367 u59 59) u155 155),(R (R Z2381 u78 78) u112 112),(R Z3917 u72 72)⟩,⟨(R u76 Z501 76),(R u101 (R u65 Z1692 65) 101),(R u37 (R u21 Z2710 21) 37),Z4024⟩,⟨Z926,Z1869,Z2891,Z4120⟩,⟨(R u85 Z1108 85),(R u121 Z2096 121),Z3257,(R u85 Z1108 85)⟩⟩,⟨⟨Z139,(R u85 Z1482 85),(R (R (R Z2567 u52 52) u58 58) u178 178),(R Z3960 u78 78)⟩,⟨Z554,Z1752,Z2776,Z4046⟩,⟨Z967,(R u101 Z1932 101),(R u121 Z2941 121),Z4146⟩,⟨(R u85 Z1167 85),(R Z2164 u122 122),Z3319,(R u85 Z1167 85)⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u78 78),(R u96 Z1537 96),Z2636,Z3984⟩,⟨Z625,Z1775,Z2811,Z4080⟩,⟨Z994,(R u101 Z1987 101),(R u121 Z3132 121),Z4163⟩,⟨(R u96 Z1226 96),Z2214,Z3582,(R u96 Z1226 96)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1322,(R u101 Z2310 101),Z3866⟩,⟨Z465,(R u96 (R u80 Z1635 80) 96),Z2687,(R Z4011 u60 60)⟩,⟨(R u85 (R u65 Z873 65) 85),Z1847,Z2854,Z4107⟩,⟨(R u85 Z1069 85),Z2049,(R Z3210 u122 122),(R u85 Z1069 85)⟩⟩,⟨⟨(R u1 Z91 1),(R (R Z1389 u92 92) u123 123),(R (R Z2431 u79 79) u112 112),(R Z3943 u78 78)⟩,⟨Z525,Z1712,(R u101 (R u85 Z2736 85) 101),Z4030⟩,⟨Z930,(R u101 Z1890 101),Z2909,Z4125⟩,⟨Z1128,Z2112,(R Z3262 u123 123),Z1128⟩⟩,⟨⟨(R u76 Z175 76),Z1506,(R Z2588 u122 122),(R Z3969 u79 79)⟩,⟨(R u76 Z595 76),Z1756,Z2793,Z4051⟩,⟨Z971,(R u101 Z1937 101),(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z4151 u60 60)⟩,⟨Z1180,(R Z2169 u122 122),Z3327,Z1180⟩⟩,⟨⟨Z345,(R Z1551 u78 78),(R Z2644 u123 123),Z3992⟩,⟨Z676,Z1798,Z2815,Z4084⟩,⟨(R (R Z1015 u52 52) u148 148),(R u101 Z1997 101),(R u121 Z3144 121),Z4167⟩,⟨(R u121 Z1265 121),(R Z2221 u123 123),Z3602,(R u121 Z1265 121)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z1339 u122 122),(R u101 Z2317 101),(R Z3905 u72 72)⟩,⟨Z477,(R u96 (R u80 Z1648 80) 96),Z2691,Z4015⟩,⟨Z898,Z1854,Z2859,(R Z4111 u60 60)⟩,⟨(R u21 Z1078 21),(R (R Z2063 u72 72) u112 112),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u21 Z1078 21)⟩⟩,⟨⟨(R u65 Z117 65),(R Z1393 u123 123),Z2511,(R Z3949 u78 78)⟩,⟨Z531,Z1726,Z2753,Z4034⟩,⟨Z936,(R u101 Z1895 101),(R u57 Z2924 57),(R Z4130 u60 60)⟩,⟨(R u21 Z1133 21),(R (R (R (R Z2140 u44 44) u46 46) u58 58) u170 170),(R u96 Z3294 96),(R u21 Z1133 21)⟩⟩,⟨⟨(R u76 Z182 76),Z1518,(R Z2593 u122 122),(R Z3974 u79 79)⟩,⟨(R u80 (R u76 Z602 76) 80),Z1761,Z2797,Z4055⟩,⟨Z981,Z1957,(R (R (R Z3102 u92 92) u122 122) u123 123),Z4155⟩,⟨Z1195,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3501,Z1195⟩⟩,⟨⟨(R (R Z378 u16 16) u136 136),Z1569,Z2675,Z3996⟩,⟨(R (R (R Z694 u16 16) u46 46) u142 142),Z1808,Z2832,Z4090⟩,⟨Z1031,Z2011,(R (R (R (R Z3179 u46 46) u58 58) u64 64) u190 190),Z1031⟩,⟨(R u121 Z1277 121),(R u76 Z2253 76),Z3663,(R u121 Z1277 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1305,(R u76 Z2264 76),Z3774⟩,⟨(R u65 Z440 65),(R u96 Z1583 96),Z2680,Z4003⟩,⟨Z830,Z1813,Z2841,(R Z4098 u60 60)⟩,⟨(R Z1041 u92 92),(R u48 Z2025 48),Z3193,(R Z1041 u92 92)⟩⟩,⟨⟨(R u65 Z65 65),(R (R Z1363 u59 59) u155 155),(R (R Z2377 u78 78) u112 112),(R Z3914 u72 72)⟩,⟨Z495,(R u37 (R u1 Z1672 1) 37),Z2696,Z4021⟩,⟨Z923,Z1865,Z2887,Z4117⟩,⟨(R u85 Z1103 85),(R u57 Z2076 57),Z3251,(R u85 Z1103 85)⟩⟩,⟨⟨(R u65 Z128 65),(R u21 Z1449 21),(R (R (R Z2563 u52 52) u58 58) u178 178),(R Z3957 u78 78)⟩,⟨(R u76 Z546 76),Z1749,Z2768,Z4040⟩,⟨Z954,Z1905,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4143⟩,⟨(R u85 Z1157 85),Z2152,(R u96 Z3303 96),(R u85 Z1157 85)⟩⟩,⟨⟨Z262,(R u96 Z1527 96),Z2626,Z3981⟩,⟨Z619,Z1771,Z2803,Z4063⟩,⟨Z986,(R (R Z1983 u47 47) u167 167),(R u57 Z3112 57),Z4160⟩,⟨(R u96 Z1219 96),Z2207,Z3522,(R u96 Z1219 96)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z1313 u58 58) u154 154),(R (R (R Z2299 u46 46) u47 47) u173 173),Z3823⟩,⟨(R u65 Z450 65),Z1592,Z2684,Z4008⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R (R Z1839 u44 44) u52 52) u164 164),Z2851,Z4103⟩,⟨(R u85 Z1064 85),Z2030,(R Z3206 u122 122),(R u85 Z1064 85)⟩⟩,⟨⟨(R u65 Z71 65),Z1378,Z2420,(R (R Z3940 u78 78) u79 79)⟩,⟨Z505,(R u101 (R u65 Z1698 65) 101),(R u37 (R u21 Z2716 21) 37),Z4026⟩,⟨Z927,Z1870,Z2892,(R Z4121 u60 60)⟩,⟨(R u85 Z1109 85),(R u121 Z2100 121),(R Z3258 u123 123),(R u85 Z1109 85)⟩⟩,⟨⟨Z141,(R u85 Z1488 85),Z2580,(R Z3961 u79 79)⟩,⟨Z558,Z1753,Z2790,(R Z4047 u60 60)⟩,⟨Z968,(R u101 Z1933 101),(R u121 Z2942 121),Z4147⟩,⟨(R u85 Z1168 85),(R Z2166 u122 122),Z3321,(R u85 Z1168 85)⟩⟩,⟨⟨Z305,(R u96 Z1539 96),Z2639,Z3985⟩,⟨(R (R (R Z665 u69 69) u78 78) u79 79),Z1782,Z2812,Z4081⟩,⟨Z997,(R u101 Z1988 101),(R u121 Z3137 121),Z4164⟩,⟨Z1235,(R Z2217 u123 123),Z3583,Z1235⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z1336 u92 92) u122 122),(R u101 Z2311 101),Z3868⟩,⟨Z466,(R u96 (R u80 Z1640 80) 96),Z2688,(R Z4012 u60 60)⟩,⟨(R u85 (R u65 Z875 65) 85),Z1848,Z2855,Z4108⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R Z2059 u72 72) u112 112),Z3211,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u1 Z103 1),(R (R Z1390 u92 92) u123 123),(R (R Z2432 u79 79) u112 112),(R Z3944 u78 78)⟩,⟨Z528,Z1723,(R u101 (R u85 Z2742 85) 101),(R Z4031 u60 60)⟩,⟨Z932,(R u101 Z1891 101),Z2910,Z4126⟩,⟨Z1129,Z2117,(R Z3263 u123 123),Z1129⟩⟩,⟨⟨(R u76 Z176 76),Z1507,(R Z2589 u122 122),(R Z3970 u79 79)⟩,⟨(R u80 (R u76 Z596 76) 80),Z1757,Z2794,Z4052⟩,⟨Z972,(R u101 Z1939 101),Z3095,Z4152⟩,⟨Z1188,Z2170,Z3328,Z1188⟩⟩,⟨⟨(R (R (R Z348 u69 69) u72 72) u79 79),Z1553,(R Z2645 u123 123),Z3993⟩,⟨Z677,Z1799,Z2823,Z4087⟩,⟨Z1018,(R u101 Z1998 101),(R u121 Z3150 121),Z1018⟩,⟨(R u121 Z1268 121),(R Z2222 u123 123),Z3613,(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z1340 u92 92) u122 122),(R u101 Z2320 101),(R Z3906 u72 72)⟩,⟨Z478,(R u96 (R u80 Z1652 80) 96),Z2692,Z4016⟩,⟨Z901,Z1856,(R (R (R Z2880 u52 52) u64 64) u184 184),Z4112⟩,⟨(R u21 Z1080 21),Z2064,(R (R (R (R Z3234 u47 47) u59 59) u64 64) u191 191),(R u21 Z1080 21)⟩⟩,⟨⟨(R u65 Z118 65),Z1396,(R u121 Z2516 121),(R Z3950 u78 78)⟩,⟨Z532,Z1727,Z2764,Z4036⟩,⟨Z941,(R u101 Z1896 101),(R u57 Z2925 57),Z4131⟩,⟨(R u21 Z1141 21),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3295,(R u21 Z1141 21)⟩⟩,⟨⟨Z183,Z1519,Z2594,(R Z3977 u79 79)⟩,⟨(R u80 (R u76 Z604 76) 80),Z1762,Z2798,Z4057⟩,⟨Z982,Z1958,(R (R Z3104 u92 92) u122 122),(R Z4156 u60 60)⟩,⟨Z1201,(R (R (R (R Z2195 u44 44) u47 47) u59 59) u171 171),Z3505,Z1201⟩⟩,⟨⟨(R (R Z379 u16 16) u136 136),Z1571,Z2676,Z3997⟩,⟨(R (R (R Z697 u16 16) u46 46) u142 142),Z1809,Z2837,Z4093⟩,⟨(R Z1036 u92 92),Z2017,(R (R (R Z3180 u58 58) u64 64) u190 190),(R Z1036 u92 92)⟩,⟨Z1282,Z2257,Z3665,Z1282⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z1310 u58 58) u154 154),(R u76 Z2265 76),Z3810⟩,⟨(R u65 Z441 65),(R u96 Z1584 96),Z2681,Z4004⟩,⟨(R u21 (R u1 Z836 1) 21),Z1814,Z2842,Z4099⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u48 Z2026 48),Z3200,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u65 Z67 65),(R (R Z1364 u59 59) u155 155),(R (R Z2378 u78 78) u112 112),(R (R Z3915 u60 60) u72 72)⟩,⟨(R u76 Z499 76),(R u37 (R u1 Z1677 1) 37),Z2697,Z4022⟩,⟨Z924,Z1866,Z2888,Z4118⟩,⟨(R u85 Z1106 85),(R u57 Z2080 57),Z3252,(R u85 Z1106 85)⟩⟩,⟨⟨(R u65 Z129 65),(R Z1470 u157 157),(R (R Z2564 u52 52) u178 178),(R (R Z3958 u60 60) u78 78)⟩,⟨(R u76 Z547 76),Z1750,Z2769,Z4042⟩,⟨Z957,(R u37 Z1911 37),(R u121 Z2939 121),Z4144⟩,⟨(R u85 Z1159 85),Z2154,(R u96 Z3305 96),(R u85 Z1159 85)⟩⟩,⟨⟨(R (R (R Z294 u69 69) u72 72) u78 78),(R u96 Z1530 96),Z2627,Z3982⟩,⟨Z621,Z1773,Z2804,Z4064⟩,⟨Z988,(R u101 Z1985 101),(R u57 Z3117 57),Z4161⟩,⟨Z1221,Z2209,Z3524,Z1221⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z1314 u58 58) u154 154),(R u101 Z2304 101),Z3825⟩,⟨Z455,Z1597,Z2685,Z4009⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R (R Z1843 u44 44) u52 52) u164 164),Z2852,Z4104⟩,⟨(R u85 Z1065 85),(R u48 Z2031 48),(R Z3207 u122 122),(R u85 Z1065 85)⟩⟩,⟨⟨Z87,Z1381,Z2425,(R Z3941 u78 78)⟩,⟨(R Z510 u78 78),(R u101 (R u65 Z1703 65) 101),(R u37 (R u21 Z2719 21) 37),Z4027⟩,⟨Z928,(R u37 (R Z1888 u5 5) 37),Z2900,Z4122⟩,⟨(R u85 Z1111 85),(R u121 Z2102 121),(R Z3259 u123 123),(R u85 Z1111 85)⟩⟩,⟨⟨Z157,Z1496,Z2583,(R Z3962 u79 79)⟩,⟨(R Z564 u79 79),Z1754,Z2791,Z4048⟩,⟨Z969,(R u101 Z1934 101),(R u121 Z2943 121),Z4149⟩,⟨(R u85 Z1170 85),(R Z2167 u122 122),Z3322,(R u85 Z1170 85)⟩⟩,⟨⟨Z308,(R u96 Z1541 96),(R Z2641 u123 123),Z3986⟩,⟨(R (R (R Z666 u69 69) u78 78) u79 79),Z1796,Z2813,Z4082⟩,⟨(R (R Z1011 u52 52) u148 148),(R u101 Z1995 101),(R u121 Z3138 121),(R Z4165 u60 60)⟩,⟨(R u57 Z1239 57),(R Z2219 u123 123),Z3587,(R u57 Z1239 57)⟩⟩⟩,⟨⟨⟨Z35,(R (R Z1337 u92 92) u122 122),(R u101 Z2313 101),(R (R Z3897 u72 72) u79 79)⟩,⟨Z469,(R u96 (R u80 Z1642 80) 96),Z2689,Z4013⟩,⟨Z883,Z1850,Z2856,Z4109⟩,⟨Z1076,(R (R Z2061 u72 72) u112 112),Z3226,Z1076⟩⟩,⟨⟨(R u1 Z104 1),(R (R Z1391 u92 92) u123 123),(R (R Z2433 u79 79) u112 112),(R Z3945 u78 78)⟩,⟨Z529,Z1724,(R u101 (R u85 Z2745 85) 101),Z4032⟩,⟨Z933,(R u101 Z1892 101),Z2911,Z4128⟩,⟨(R u21 Z1130 21),(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),Z3291,(R u21 Z1130 21)⟩⟩,⟨⟨Z177,Z1510,(R Z2591 u122 122),(R Z3971 u79 79)⟩,⟨(R u80 (R u76 Z598 76) 80),Z1758,Z2795,Z4053⟩,⟨Z979,(R u101 Z1940 101),(R (R (R Z3100 u92 92) u122 122) u123 123),Z4153⟩,⟨Z1189,(R (R (R (R Z2191 u44 44) u47 47) u59 59) u171 171),Z3424,Z1189⟩⟩,⟨⟨(R (R Z349 u69 69) u72 72),Z1565,(R Z2646 u123 123),Z3994⟩,⟨Z688,Z1800,Z2824,Z4088⟩,⟨Z1019,(R u101 Z2000 101),Z3155,Z1019⟩,⟨(R u121 Z1271 121),Z2251,Z3632,(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1341,Z2325,(R Z3907 u72 72)⟩,⟨Z479,(R u96 (R Z1654 u92 92) 96),Z2693,Z4017⟩,⟨Z920,Z1859,(R (R (R Z2881 u52 52) u64 64) u184 184),Z4113⟩,⟨(R u21 Z1082 21),(R u57 Z2067 57),(R (R (R (R Z3236 u47 47) u59 59) u64 64) u191 191),(R u21 Z1082 21)⟩⟩,⟨⟨(R u65 Z125 65),(R (R Z1415 u12 12) u32 32),Z2537,(R Z3951 u78 78)⟩,⟨(R Z533 u12 12),Z1728,Z2765,Z4037⟩,⟨Z944,(R u101 Z1898 101),(R u57 Z2926 57),Z4132⟩,⟨(R u21 Z1142 21),(R (R (R Z2142 u46 46) u58 58) u170 170),(R u96 Z3297 96),(R u21 Z1142 21)⟩⟩,⟨⟨(R u76 Z187 76),Z1520,(R (R (R Z2615 u52 52) u59 59) u179 179),(R (R Z3978 u60 60) u79 79)⟩,⟨(R u76 Z606 76),Z1763,Z2799,Z4058⟩,⟨Z983,(R u37 Z1970 37),Z3105,(R Z4157 u60 60)⟩,⟨(R u96 Z1213 96),(R (R (R Z2196 u47 47) u59 59) u171 171),Z3517,(R u96 Z1213 96)⟩⟩,⟨⟨(R u1 Z408 1),Z1572,Z2677,Z3998⟩,⟨Z736,Z1810,Z2838,Z4095⟩,⟨(R Z1037 u92 92),(R u48 Z2019 48),(R (R (R (R Z3181 u46 46) u58 58) u64 64) u190 190),(R Z1037 u92 92)⟩,⟨Z1288,(R u76 Z2258 76),Z3668,Z1288⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
