import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s2652847 : Store4 := (node (node (node (node (node (lf 286739) (lf 12685058227) (lf 62129722662957) (lf 105563585773596)) (node (lf 10671546503) (lf 9298023808194401632412) (lf 2023607) (lf 12080414772)) (node (lf 811043) (lf 7315628109) (lf 3522841) (lf 811043)) (node (lf 1925307) (lf 123710025195679) (lf 3408225) (lf 1925307))) (node (node (lf 13355901063) (lf 9076626847213796245654) (lf 132507192058063) (lf 123155906297886)) (node (lf 981886983818403986) (lf 106115691372703) (lf 16980598971) (lf 138550679928886)) (node (lf 1368103) (lf 62128917192783) (lf 3260715) (lf 1368103)) (node (lf 3154436111) (lf 1153045214564843680) (lf 3285391) (lf 3154436111))) (node (node (lf 42333143932933) (lf 4228358203) (lf 141303419117745) (lf 1335363)) (node (lf 8191210140627843072142) (lf 7121298999747529801888) (lf 1720442135247568958) (lf 16912449603)) (node (lf 127005875298439) (lf 16577716375) (lf 3522871) (lf 127005875298439)) (node (lf 62125695639569) (lf 13208364209916567371814) (lf 3473785) (lf 62125695639569))) (node (node (lf 7674638256168252850312) (lf 68723570810925) (lf 2023603) (lf 98967321215016)) (node (lf 4362346513) (lf 15503777927) (lf 3187075) (lf 136354877866086)) (node (lf 101716705222793) (lf 137453853434010) (lf 3244363) (lf 101716705222793)) (node (lf 3959857203) (lf 66528037642341) (lf 3539327) (lf 3959857203)))) (node (node (node (lf 1335443) (lf 846777897163571364) (lf 68726792429613) (lf 126454307012636)) (node (lf 270359) (lf 35738356211743) (lf 17181909238) (lf 131953475846196)) (node (lf 1859747) (lf 7449747535) (lf 3359007) (lf 1859747)) (node (lf 7315267629) (lf 14967070879) (lf 3375461) (lf 7315267629))) (node (node (lf 1140924423) (lf 101717107974313) (lf 1974385) (lf 15771877406)) (node (lf 51131384602653) (lf 35738356260913) (lf 14020088513050675347516) (lf 126456722931776)) (node (lf 56628540153895) (lf 15101206735) (lf 3178801) (lf 56628540153895)) (node (lf 16040468655) (lf 128658297348258) (lf 3441009) (lf 16040468655))) (node (node (lf 43432789811215) (lf 35738222026805) (lf 9445818464107209818288) (lf 1335396)) (node (lf 35736342749213) (lf 9445602264933327044768) (lf 141304224686305) (lf 15772418144)) (node (lf 1384489) (lf 16510402710) (lf 3408193) (lf 1384489)) (node (lf 106114751783057) (lf 1108016365720846534) (lf 3375485) (lf 106114751783057))) (node (node (lf 12013723795) (lf 95509714816837451367415836) (lf 137455464104114) (lf 123156577386536)) (node (lf 106113677910161) (lf 1630345) (lf 3293443) (lf 16643981419)) (node (lf 828755251310133384) (lf 53332555702301) (lf 3178833) (lf 828755251310133384)) (node (lf 12282405043) (lf 1925227) (lf 100065222246416) (lf 12282405043)))) (node (node (node (lf 1006706695) (lf 1396149973036711958) (lf 1957999) (lf 138548935098396)) (node (lf 17044376608787) (lf 4228341815) (lf 17181909176) (lf 12214362166)) (node (lf 29139809902597) (lf 7449731087) (lf 3375401) (lf 29139809902597)) (node (lf 15906250925) (lf 6510338141) (lf 3506533) (lf 15906250925))) (node (node (lf 9740061023700435124228) (lf 136901614297257) (lf 62129856716849) (lf 11274616867)) (node (lf 103914654638235) (lf 1441187619047604256) (lf 140754468946108) (lf 136352327729216)) (node (lf 88858040197222780681601030) (lf 123709085573265) (lf 3473717) (lf 88858040197222780681601030)) (node (lf 35737416622121) (lf 13134568226422340206628) (lf 3359091) (lf 35737416622121))) (node (node (lf 96217938927759) (lf 68723570860061) (lf 958563) (lf 1335403)) (node (lf 6509830175) (lf 811075) (lf 141303956250817) (lf 15435874404)) (node (lf 57727649128487) (lf 1794139) (lf 3547567) (lf 57727649128487)) (node (lf 132504104607917) (lf 1108016365720617126) (lf 3473789) (lf 132504104607917))) (node (node (lf 1482909) (lf 139100906021021) (lf 8389566565) (lf 15771959336)) (node (lf 123708011454621) (lf 12175328519692063703106) (lf 3547567) (lf 136355548954736)) (node (lf 1433773) (lf 1826911) (lf 3227993) (lf 1433773)) (node (lf 1482805) (lf 1007723) (lf 136349106503696) (lf 1482805)))) (node (node (node (lf 11208302727) (lf 101717107859607) (lf 7584210991) (lf 98966650126366)) (node (lf 120407194837147) (lf 4228309023) (lf 8389615675) (lf 12214689846)) (node (lf 55528894275589) (lf 13893165199) (lf 3522857) (lf 55528894275589)) (node (lf 4228259887) (lf 12986944728738600452128) (lf 3424615) (lf 4228259887))) (node (node (lf 11342585993) (lf 136902151184553) (lf 13577312605488242360368) (lf 12214255651)) (node (lf 86441664369572614550765582) (lf 141300197744817) (lf 210014909087838) (lf 15435874371)) (node (lf 100616656707719) (lf 132506252353681) (lf 3408183) (lf 100616656707719)) (node (lf 62125695672361) (lf 1892455) (lf 3375481) (lf 62125695672361))) (node (node (lf 1187857) (lf 35738221912093) (lf 811059) (lf 16643981347)) (node (lf 6509830173) (lf 15503843527) (lf 1157563659344150720) (lf 16912449636)) (node (lf 10920940892388331929608) (lf 6376087635) (lf 3293511) (lf 10920940892388331929608)) (node (lf 7084346957107568115856) (lf 57731273498665) (lf 3408255) (lf 7084346957107568115856))) (node (node (lf 3691241495) (lf 139101174472877) (lf 2040055) (lf 100067638165556)) (node (lf 1335331) (lf 15705260238) (lf 3326223) (lf 1335331)) (node (lf 1433763) (lf 6376087583) (lf 3211615) (lf 1433763)) (node (lf 1387172460461703204) (lf 2056427) (lf 10940022812) (lf 1387172460461703204))))) (node (node (node (node (lf 9518817198302440767492) (lf 12685090997) (lf 68727060930637) (lf 10469531676)) (node (lf 12282224791) (lf 1564735) (lf 2039929) (lf 126455917625396)) (node (lf 1351843) (lf 12249124504285802504204) (lf 3277083) (lf 1351843)) (node (lf 1053944579064430754) (lf 15101321423) (lf 3490145) (lf 1053944579064430754))) (node (node (lf 13356032135) (lf 9076653869361651826838) (lf 132507192058031) (lf 10604019742)) (node (lf 981886983952621714) (lf 864796144299262110) (lf 1135045110511911098) (lf 12885450816)) (node (lf 30239724216359) (lf 62128917192781) (lf 3309867) (lf 30239724216359)) (node (lf 4228243471) (lf 140752589553824) (lf 3342703) (lf 4228243471))) (node (node (lf 11544002701) (lf 4094124083) (lf 1153054011731837136) (lf 15033172003)) (node (lf 1318945) (lf 9445602264933595545776) (lf 141304224751857) (lf 15033204832)) (node (lf 6715398561535624495238) (lf 16510599366) (lf 3277117) (lf 6715398561535624495238)) (node (lf 62126769446929) (lf 13208337187768711561254) (lf 3539321) (lf 62126769446929))) (node (node (lf 1237139) (lf 68723570810909) (lf 2056419) (lf 100066832859176)) (node (lf 6509830161) (lf 15503843527) (lf 3195139) (lf 138553901154406)) (node (lf 6789194545579406164104) (lf 68725987057755) (lf 3293515) (lf 6789194545579406164104)) (node (lf 3557187603) (lf 62129454227497) (lf 9663963152) (lf 3557187603)))) (node (node (node (lf 10872832134) (lf 1499191) (lf 110016824881924623630434348) (lf 15771861020)) (node (lf 188425) (lf 4362592311) (lf 140754200477880) (lf 136351522422836)) (node (lf 1351717) (lf 5436465167) (lf 3490079) (lf 1351717)) (node (lf 4094009381) (lf 14966972575) (lf 3391845) (lf 4094009381))) (node (node (lf 2751537159) (lf 136901614297269) (lf 62129856946257) (lf 131951999451166)) (node (lf 10478164998020239958042) (lf 35738221944865) (lf 14020088513050675216444) (lf 12885778496)) (node (lf 56627600613383) (lf 16174948559) (lf 3375413) (lf 56627600613383)) (node (lf 16040452263) (lf 59930430971941) (lf 3457393) (lf 16040452263))) (node (node (lf 9961593105863934074886) (lf 35738222026781) (lf 1153054011731607728) (lf 15435874339)) (node (lf 53328528793629) (lf 9445602263833815416992) (lf 141304224686273) (lf 131956428636256)) (node (lf 26940786663461) (lf 135254830006422) (lf 3440961) (lf 26940786663461)) (node (lf 132504104607919) (lf 1108016365720846502) (lf 3391869) (lf 132504104607919))) (node (node (lf 12147990675) (lf 106115557187765) (lf 8389599349) (lf 11275108392)) (node (lf 123705863954577) (lf 1712265) (lf 3326211) (lf 16644923512)) (node (lf 828759099802173576) (lf 68725987057693) (lf 3293521) (lf 828759099802173576)) (node (lf 12550840499) (lf 893035) (lf 105562780467216) (lf 12550840499)))) (node (node (node (lf 1543577607) (lf 1396146124410372118) (lf 7584211047) (lf 10603487262)) (node (lf 32437673631771) (lf 4228341791) (lf 2056315) (lf 123157516910646)) (node (lf 55528894308389) (lf 14966989007) (lf 3408169) (lf 55528894308389)) (node (lf 15906218149) (lf 53332690051153) (lf 3539301) (lf 15906218149))) (node (node (lf 92918464454791) (lf 106115288703145) (lf 62129722499121) (lf 11275624488)) (node (lf 12684861581) (lf 1441187618913386528) (lf 139105000063164) (lf 138551351017536)) (node (lf 88859811120685952352403462) (lf 16175079633) (lf 3506485) (lf 88859811120685952352403462)) (node (lf 62125695688745) (lf 13134604255219359170596) (lf 3391859) (lf 62125695688745))) (node (node (lf 113810124972175) (lf 35738221977645) (lf 958515) (lf 1925283)) (node (lf 53330676293663) (lf 1630279) (lf 141303956119745) (lf 1925220)) (node (lf 57727112241161) (lf 6376104027) (lf 3162439) (lf 57727112241161)) (node (lf 132504104607913) (lf 9076870067985174806694) (lf 3539325) (lf 132504104607913))) (node (node (lf 12080873618) (lf 106115557138605) (lf 8389566517) (lf 131952670539816)) (node (lf 123708011454609) (lf 1794255) (lf 3383707) (lf 138554572243056)) (node (lf 1417379) (lf 6510338139) (lf 3293529) (lf 1417379)) (node (lf 1387141674136125476) (lf 1941739) (lf 138548129792016) (lf 1387141674136125476)))) (node (node (node (lf 13355786375) (lf 7010591510958326464662) (lf 7449927759) (lf 100066161770526)) (node (lf 120409073901723) (lf 4228243487) (lf 1007707) (lf 15772074038)) (node (lf 99517413531813) (lf 16040845519) (lf 3162411) (lf 99517413531813)) (node (lf 3288719375) (lf 140752589668560) (lf 3457383) (lf 3288719375))) (node (node (lf 92368641532038) (lf 864792845495992488) (lf 13577312604388730732592) (lf 12215148598)) (node (lf 88521357582479) (lf 106115557171361) (lf 210014909087806) (lf 1925187)) (node (lf 127005875314855) (lf 1080987069898670224) (lf 3424567) (lf 127005875314855)) (node (lf 62126769446957) (lf 61029942616103) (lf 3408249) (lf 62126769446957))) (node (node (lf 44533509398543) (lf 68723839311917) (lf 13651140117477859147826) (lf 16644333688)) (node (lf 35736342732817) (lf 13893165191) (lf 1157563658807279808) (lf 15435915366)) (node (lf 10920940892388331913224) (lf 16846151899) (lf 3342663) (lf 10920940892388331913224)) (node (lf 8855301943827497320616) (lf 66528037642343) (lf 3441023) (lf 8855301943827497320616))) (node (node (lf 3691175943) (lf 139101174472861) (lf 16712130743) (lf 105565196386356)) (node (lf 303139) (lf 6241787981) (lf 3375385) (lf 303139)) (node (lf 1532079) (lf 6375989279) (lf 3244383) (lf 1532079)) (node (lf 11363716799950764785700) (lf 1941613) (lf 92369446043676) (lf 11363716799950764785700))))) (node (node (node (node (lf 1204359) (lf 12416622757) (lf 68727060930605) (lf 123155772080156)) (node (lf 12282159239) (lf 35738356244535) (lf 206716307144808) (lf 12080472116)) (node (lf 1368227) (lf 5436465223) (lf 3293467) (lf 1368227)) (node (lf 3288703013) (lf 15101321375) (lf 3514795) (lf 3288703013))) (node (node (lf 7305658333200028598407) (lf 9076653868811560468630) (lf 132507191861423) (lf 126454441230366)) (node (lf 1286173) (lf 860289795624386718) (lf 2072701) (lf 123158187999296)) (node (lf 56628003282983) (lf 62128917192721) (lf 3326251) (lf 56628003282983)) (node (lf 91277957943850287122137102) (lf 1859683) (lf 3375473) (lf 91277957943850287122137102))) (node (node (lf 17043571204103) (lf 12685107355) (lf 1153054011731837104) (lf 15033720928)) (node (lf 2214846493) (lf 9445602264933595545760) (lf 141304224751841) (lf 126458870415456)) (node (lf 8486322024707362447522) (lf 14899789974) (lf 3350935) (lf 8486322024707362447522)) (node (lf 91882494582086001678942224) (lf 13208364209916567142438) (lf 3187075) (lf 91882494582086001678942224))) (node (node (lf 1269907) (lf 68723570745373) (lf 2056371) (lf 105564391079976)) (node (lf 6510092321) (lf 13893165191) (lf 3227907) (lf 16107044971)) (node (lf 828759099802173604) (lf 68725718605853) (lf 3342667) (lf 828759099802173604)) (node (lf 3959873587) (lf 66527500738601) (lf 10939924496) (lf 3959873587)))) (node (node (node (lf 2483101701) (lf 34638307581975) (lf 139104396091565) (lf 131951865233436)) (node (lf 153933775552520) (lf 4362592303) (lf 140754200477880) (lf 138550545711156)) (node (lf 29140078370853) (lf 7449731143) (lf 3522847) (lf 29140078370853)) (node (lf 7315234853) (lf 1008928926708908190) (lf 3424613) (lf 7315234853))) (node (node (lf 2751537157) (lf 106115288719529) (lf 62129856946225) (lf 136350046027806)) (node (lf 10478164998020239958028) (lf 1441187619047702576) (lf 140754468946156) (lf 15772155968)) (node (lf 56628540203047) (lf 14027448465) (lf 3391797) (lf 56628540203047)) (node (lf 8781505959783715618958) (lf 13134604257418583777378) (lf 3482023) (lf 8781505959783715618958))) (node (node (lf 87420906365063) (lf 68723839311931) (lf 1153054011597390000) (lf 15436374118)) (node (lf 2214846481) (lf 581699) (lf 141304224555201) (lf 136354475212896)) (node (lf 22542605918217) (lf 991329) (lf 3473729) (lf 22542605918217)) (node (lf 106114751766697) (lf 1071983720075411622) (lf 3416479) (lf 106114751766697))) (node (node (lf 1286291) (lf 106115557187741) (lf 8121131109) (lf 126455112319016)) (node (lf 123708011454623) (lf 13960265864) (lf 3350935) (lf 16912449643)) (node (lf 828759099802157192) (lf 68725718491165) (lf 3227987) (lf 828759099802157192)) (node (lf 12282388627) (lf 909419) (lf 123154966773776) (lf 12282388627)))) (node (node (node (lf 4765048839) (lf 1396149973036613654) (lf 62129856897071) (lf 10940039198)) (node (lf 50029859676187) (lf 34638307647519) (lf 1024123) (lf 12214632502)) (node (lf 55528088969221) (lf 16040730831) (lf 3424553) (lf 55528088969221)) (node (lf 15906349229) (lf 6510338129) (lf 3359079) (lf 15906349229))) (node (node (lf 9731907719) (lf 136902151184565) (lf 13577312605488510992464) (lf 12080021539)) (node (lf 1302559) (lf 106115691421873) (lf 140754468831420) (lf 15033172035)) (node (lf 100617059377319) (lf 15101206673) (lf 3522869) (lf 100617059377319)) (node (lf 62126769446959) (lf 13134604257418382426148) (lf 3539315) (lf 62126769446959))) (node (node (lf 927828394321764486) (lf 35738221977629) (lf 1007715) (lf 16107044899)) (node (lf 2214830097) (lf 1468216364241534982) (lf 141303419248833) (lf 16107044964)) (node (lf 10920940892388331929636) (lf 6241869907) (lf 3211591) (lf 10920940892388331929636)) (node (lf 132503030800529) (lf 62129454243941) (lf 3359103) (lf 132503030800529))) (node (node (lf 1237015) (lf 139101174472885) (lf 7852564533) (lf 136350717116456)) (node (lf 864779649745649808) (lf 1925327) (lf 3178761) (lf 138555109113976)) (node (lf 1532077) (lf 6510338127) (lf 3178845) (lf 1532077)) (node (lf 11363716799950764785700) (lf 1958123) (lf 86871887822876) (lf 11363716799950764785700)))) (node (node (node (lf 10134610055) (lf 9076653869361651925158) (lf 7449927727) (lf 105563719991326)) (node (lf 837756402579759250) (lf 106115691405495) (lf 1007675) (lf 131953610063926)) (node (lf 94569275629730) (lf 14966972559) (lf 3195179) (lf 94569275629730)) (node (lf 7449485359) (lf 123709957996704) (lf 3539303) (lf 7449485359))) (node (node (lf 24740957921293) (lf 1116998273120780468) (lf 141303419363537) (lf 12885426211)) (node (lf 122606218076311) (lf 141300197728433) (lf 210014908956734) (lf 16107044931)) (node (lf 127004935774343) (lf 6107586579) (lf 3473719) (lf 127004935774343)) (node (lf 35737416572945) (lf 61029808365607) (lf 3424633) (lf 35737416572945))) (node (node (lf 6493974569610265067656) (lf 68723839311901) (lf 2056439) (lf 16912449571)) (node (lf 53328528777233) (lf 1892551) (lf 1157561459784024256) (lf 15772467302)) (node (lf 101716168335497) (lf 14967070875) (lf 3162443) (lf 101716168335497)) (node (lf 1466419) (lf 62129454243881) (lf 3473791) (lf 1466419))) (node (node (lf 10671546515) (lf 139100905971869) (lf 2023655) (lf 12080144436)) (node (lf 319523) (lf 7315529805) (lf 3408153) (lf 319523)) (node (lf 1925295) (lf 12913153249393756454942) (lf 3318163) (lf 1925295)) (node (lf 1387172460931489828) (lf 68727060930661) (lf 98966515908636) (lf 1387172460931489828))))) (node (node (node (node (lf 1335431) (lf 12685058213) (lf 68726792429645) (lf 10469802012)) (node (lf 819742003734659206) (lf 4362592315) (lf 141303956299961) (lf 15772057652)) (node (lf 1466531) (lf 6376005711) (lf 3522845) (lf 1466531)) (node (lf 4094042157) (lf 123710025097375) (lf 3539297) (lf 4094042157))) (node (node (lf 1122313) (lf 106115288719541) (lf 1080995317913600174) (lf 10604077086)) (node (lf 51131384569883) (lf 1581121) (lf 14020088513050675347548) (lf 12885721152)) (node (lf 30239321546759) (lf 12396716465226540220432) (lf 3457327) (lf 30239321546759)) (node (lf 11879702695) (lf 6913040483) (lf 3408241) (lf 11879702695))) (node (node (lf 25840603766799) (lf 1548349) (lf 1085498367919390896) (lf 819235)) (node (lf 18144022470673) (lf 9445602264933595480224) (lf 141304224751809) (lf 15033262176)) (node (lf 8486285992611741450374) (lf 16510599318) (lf 3375425) (lf 8486285992611741450374)) (node (lf 106114751783081) (lf 13208364209366475784230) (lf 3219847) (lf 106114751783081))) (node (node (lf 1466515) (lf 95509714830349899919622172) (lf 1859763) (lf 11274838056)) (node (lf 123705863954589) (lf 15503777927) (lf 3252619) (lf 16108052592)) (node (lf 792726454291169416) (lf 68725987057741) (lf 3391821) (lf 792726454291169416)) (node (lf 3691405331) (lf 66528037642281) (lf 98965710602256) (lf 3691405331)))) (node (node (node (lf 1105927) (lf 1396149973036711974) (lf 131957302050988) (lf 136349911810076)) (node (lf 1269787) (lf 4362592287) (lf 16712122552) (lf 105565330604086)) (node (lf 55528357437477) (lf 5302181903) (lf 3227943) (lf 55528357437477)) (node (lf 7315365933) (lf 1843297) (lf 3457381) (lf 7315365933))) (node (node (lf 2751602697) (lf 136902151184567) (lf 62129856913457) (lf 138549069316126)) (node (lf 10805813403) (lf 1441187619047702560) (lf 1153060609606910140) (lf 131954281152576)) (node (lf 56628540137479) (lf 132506252353743) (lf 3424565) (lf 56628540137479)) (node (lf 1450033) (lf 107598678076773038304280612) (lf 3539313) (lf 1450033))) (node (node (lf 113809185431687) (lf 68723570860085) (lf 1007733) (lf 1925155)) (node (lf 4362346527) (lf 680003) (lf 141303956250849) (lf 138553498501216)) (node (lf 26940786663433) (lf 23086432352) (lf 3522881) (lf 26940786663433)) (node (lf 106114751766673) (lf 1108012517094375590) (lf 3441021) (lf 106114751766673))) (node (node (lf 1482899) (lf 139101174472891) (lf 8121131061) (lf 11275165736)) (node (lf 123705863938193) (lf 745551) (lf 3416479) (lf 16913358972)) (node (lf 10994736881380318609442) (lf 12839366271999406604316) (lf 3178841) (lf 10994736881380318609442)) (node (lf 6863008549520194945170) (lf 876643) (lf 15771762704) (lf 6863008549520194945170)))) (node (node (node (lf 10134560903) (lf 11437260579116744491030) (lf 7584211023) (lf 92369580261406)) (node (lf 10404369013426366930962) (lf 4228309039) (lf 8389615707) (lf 126456051843126)) (node (lf 55528894341157) (lf 16040714439) (lf 3457321) (lf 55528894341157)) (node (lf 3288719399) (lf 6510321697) (lf 3408231) (lf 3288719399))) (node (node (lf 11342520455) (lf 136901614280873) (lf 13577312605488510992432) (lf 12080930868)) (node (lf 86441664369572614550798358) (lf 106115691389105) (lf 7449862207) (lf 819267)) (node (lf 127005338443943) (lf 16174948497) (lf 3359031) (lf 127005338443943)) (node (lf 35737416605737) (lf 13134604257418583777316) (lf 3252619) (lf 35737416605737))) (node (node (lf 927837191354310790) (lf 68723839311925) (lf 1007667) (lf 16107462768)) (node (lf 4362346525) (lf 1695943) (lf 1157563659344281792) (lf 16643981412)) (node (lf 10920940888539839889416) (lf 6241869851) (lf 3227975) (lf 10920940888539839889416)) (node (lf 132504104607889) (lf 66527500755045) (lf 3383707) (lf 132504104607889))) (node (node (lf 3691175955) (lf 106115557073053) (lf 16712130791) (lf 138549740404776)) (node (lf 1008894837821505680) (lf 1925339) (lf 3293455) (lf 1008894837821505680)) (node (lf 1925293) (lf 6510338079) (lf 3244381) (lf 1925293)) (node (lf 1387172460931489842) (lf 1925347) (lf 10469269532) (lf 1387172460931489842)))) (node (node (node (lf 11208417415) (lf 9076653869361651925142) (lf 110620845065368920025317422) (lf 10603749406)) (node (lf 981871590655615122) (lf 106115691372719) (lf 16980599003) (lf 136351656640566)) (node (lf 98967590576290) (lf 1712209) (lf 3244331) (lf 98967590576290)) (node (lf 4228243495) (lf 140752589668512) (lf 3342701) (lf 4228243495))) (node (node (lf 42333143965709) (lf 1116998273120764072) (lf 141303419347153) (lf 12886237248)) (node (lf 8191210140627843104918) (lf 141300197695649) (lf 210014103650366) (lf 16643981379)) (node (lf 127005875364007) (lf 1522266157645053970) (lf 3506487) (lf 127005875364007)) (node (lf 62126769446953) (lf 13208364209916567371846) (lf 3449251) (lf 62126769446953))) (node (node (lf 7674638247921714299016) (lf 33538661785629) (lf 2023651) (lf 16912769148)) (node (lf 53330676293661) (lf 1630343) (lf 3162371) (lf 131956831289446)) (node (lf 101716168319113) (lf 16846119067) (lf 3195211) (lf 101716168319113)) (node (lf 3691421747) (lf 66527500754985) (lf 3506559) (lf 3691421747))) (node (node (lf 12282159251) (lf 139100905906333) (lf 16577781943) (lf 123157382692916)) (node (lf 417827) (lf 5436448781) (lf 3490073) (lf 417827)) (node (lf 1532067) (lf 15101321435) (lf 3375457) (lf 1532067)) (node (lf 12416622771) (lf 62129722662989) (lf 100066027552796) (lf 12416622771))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bde0648289055d 0x86e10d84610445 0xa64111c4950979 0x162e2e6858a8df3) (w 0x175c29b46fb8b4e 0x1bfe1bb86f88dfb 0x1604380c5cd0b95 0x1c1620984ba8e07)) (q (w 0xbe4021804f00bd 0x13e22b82108087 0xe0417c405f897a 0x77c1084707870e) (w 0x1c2e2eb85d48e13 0x12ac25e870d8b92 0xe0c16b83448e1f 0x1c4e38085a68e23))) (q (q (w 0x1a9238ac435094e 0x1aca38bc4c7098a 0x1c5e38b86cf09a6 0x16e238cc3a7077d) (w 0x152238dc5d50bae 0x8e4248471d8b9a 0x1c862e3855e8e3f 0x15fa391c3330735)) (q (w 0x116a392c5d50bae 0x123a2d8c4f30b62 0x175425e472788ee 0x14ba394c54709e6) (w 0xf6c21c452f8b7e 0x9616f80248e57 0x1cb627985d50971 0x14b22c1c5850b05)))) (q (q (q (w 0xb741a4472f8e3a 0x1cce24a84b88e63 0xaca39ac385068d 0xb7c1a247378a92) (w 0x1cee14584bc8e73 0x175c2a3473d892a 0x1d061eb86c28e7f 0xac23a1c33305d9)) (q (w 0x1d162ea84f30a8e 0x151a3a3c5d70b91 0xac410787498dfa 0x1d360e681828e97) (w 0x6860d181a1041d 0xe8a0d1c28b0561 0x77c0fc474f8666 0x1d4e1fd84b28ea3))) (q (q (w 0x7ce0fe845303e5 0x16540fec5d70b49 0x123a3abc4390eab 0x115c25d475988f6) (w 0x148c2be85628eb7 0x12323aec16f05e2 0xb7c005475f88f2 0x1d8e13a84b08ec3)) (q (w 0x14960b784ed0a49 0x1d9629685cd0b75 0x1be23b3c4590765 0x12fa392c3990e4a) (w 0x173429647698826 0x1db632d800a8ed7 0x17523b7c2df0691 0x1d1425f473f8e7e))))) (q (q (q (q (w 0x1dce39782b28ee3 0x152c3bac5bf0b79 0xac43bcc4850eef 0x1df61bf87388ef7) (w 0x16243bfc5d70b29 0x1e0e24d84bc8f03 0xd823c2c4570979 0x148c0b74787893e)) (q (w 0x7f60fe85d48a47 0x1e2620984bf0e56 0x5aa3c5c1fd0975 0x104425f478d827a) (w 0x1d163a287048f1f 0x8823c8c6150015 0x74c0b547938902 0x1e5e3a482ae8f2b))) (q (q (w 0x7dc297c52f0b9d 0x11cc1b582630956 0x173a3cdc4950f33 0x14bc255479d8b7e) (w 0x7ca3d0c1f30f3f 0x1dce08981bf0ee6 0x15243d1c28b055d 0x77c0fb852d09de)) (q (w 0x1e9e1b584aa8f4b 0xe623d4c4950955 0x125425440dd81ba 0xabc1cb84aa8f57) (w 0x14dc2eb85470b92 0x1eb624a828b041e 0x83a387c4950e1d 0x13cc29b87af8516)))) (q (q (q (w 0xa2c3cb820e89e7 0x1c7638e85ca8f63 0x16fc2a547b3855e 0x13cc2a347b58a2a) (w 0x1e7c0fa44f38346 0x1ede239826306d6 0x1ee6069828f0561 0x176c29dc5bf0a75)) (q (w 0x1ef625e820f0f77 0xc28f85b709c9 0x14562df85148f7f 0x77c0fa47c18b52) (w 0x1f1604c83608f87 0x83a3e3c459041d 0x9fc0c147c983be 0x13b4275427184e2))) (q (q (w 0x13ae15384da84ff 0x129a276c4930979 0xa2c3e447cb892a 0x1f3e14587bc8f9b) (w 0x7e23e8c49f08d1 0xff434e47d38216 0x1ecc25547d58d2a 0x1f6639782ae8faf)) (q (w 0x1c7425447db83ee 0x95c23982b30fbb 0x1f8621684a88fbf 0x182280c4f10a01) (w 0x1394001405780ae 0x7a410444e589ce 0x1466278851889cf 0x14d22a0c4f10a81)))))) (q (q (q (q (q (w 0x1efc0b744f189e2 0x147e28f816e8f7f 0xbc23f1c4550759 0x16b42d545618ac2) (w 0x1f962c585128b57 0x8523f3c4570e75 0x36430047e980f2 0x137c00147eb81ca)) (q (w 0xa643f444df89c2 0x145e2d6851689c3 0x152427785cb0f51 0x26417c47ed8f46) (w 0x1fbe14482148133 0x12aa3f8c1df0425 0x14b42e581f708ae 0x7b423444ef89de))) (q (q (w 0x14462eb85108a5b 0x1f640fa45378a6e 0x1f661fe84a68b97 0x1fce20282610951) (w 0x15e617887210af1 0x1c8625c81fd086d 0x1d2615887490429 0x30405f83190131)) (q (w 0xe141ce40998e0e 0x97406b82b2817f 0xc662eb85888183 0x7e4383c459075d) (w 0x16fc29a858d0feb 0x14d62e985cf0aa2 0x12e23c5c78b086d 0x2543ae47f78826)))) (q (q (q (w 0xc642ea47f98126 0x12e40fe84388633 0x17562df85da83fb 0xd0a3fdc79d0b19) (w 0xdfc1a147fd8706 0x120403f83488fff 0x9b413b81829003 0x12a43a3859484db)) (q (w 0x11c41d383fd0782 0x7ac08e820884ef 0x8c110474782ea 0xc5c21348038042) (w 0x106c20e875c900b 0x10dc2df85a8900f 0x16a61fe83c10b32 0x9de24a841304ed))) (q (q (w 0x16a61d384130b51 0x14f42608457042d 0x166c2df85ad0bb6 0x1bec21b42178b32) (w 0x202620983be8983 0xb24165829f04d9 0x203620984369017 0x163210bc2170781)) (q (w 0x16142c8458d8b7e 0x17562ea85988b23 0x166a0fec49503f9 0x203e1e1859b8b5a) (w 0xe82408c3850741 0x1652197c32f0706 0x11c3fc45118a22 0x11402387be8b2b))))) (q (q (q (q (w 0x2dc05c80930122 0xff42544045818e 0x163e2d6858e808f 0xa7414f81d10305) (w 0x16f2409c2c50596 0x6c1e745bd8f3a 0x205623e83d28f3b 0x1fe213fc27f0005)) (q (w 0x31c05580ad007a 0x205e1bf8344807b 0x20661f383e50da9 0x1820a0c1410441) (w 0xe9c1e0481b809a 0x207e17082ec903b 0xf0a2a7c5510a9d 0x124c2594821874e))) (q (q (w 0x1e041d9482387f6 0x16462c884fe904b 0x1662413c5d5097d 0x9bc0c145998b7e) (w 0x105c3fc45bf84f2 0x14362a8850c9053 0x17fa415c2e10e85 0x512416c6a104ba)) (q (w 0x41c0f74145820a 0x128e1fc84a283df 0x51a0a1c1050285 0xfd42134147820a) (w 0x103e1f9840e884f 0x47a08ec1030239 0x11e4244411f8206 0x20c623c848e905f)))) (q (q (q (w 0x102a402c3f51009 0x3f4098440b87d6 0x4ce07e81328263 0xb5219fc2cf067d) (w 0xfb420f42d5859a 0x1d462378750883f 0x1d623c6c0370f19 0x11d429a48338462)) (q (w 0x26607380988a6b 0x16a23a3c17f0e8d 0xf5413b45a987aa 0x201e1f6880684ef) (w 0xa274c4e90005 0x146c0b7400389c6 0x146e28e816e89c7 0x6920b7c52102dd))) (q (q (w 0x157417841a58a4e 0x14862af82f08a3b 0xbc2293c56305e1 0x159c18142f18aca) (w 0xcfe2b6833e8607 0x116a2aec5b308b5 0x175c284445b8b6a 0xc0e2e683028a13)) (q (w 0x6922aec5cd0ab9 0x161427f41a58b5a 0x142e2c2850a89ff 0x154a283c5510a0d) (w 0x171427145518b8a 0x14762e2851c89c7 0x146a001c5c70005 0x171c290451b8b8e))))))) (q (q (q (q (q (q (w 0x143e2db850e8a43 0x15c22a9c5b70aad 0x16dc19f45578b6e 0x5be2d0816e867f) (w 0x141227bc57d09ed 0x15f42ac45058afa 0x157e2be856a8ab3 0x13a22b1c57d0ae5)) (q (w 0x15f429344e98afa 0x13e62a284f88a4f 0x2a2a2c65305f1 0x4241d445658ca6) (w 0x159e07c800a8753 0x2a2b5c6510015 0x424005456d8c82 0x15ce319800a8ae3))) (q (q (w 0x2a2bec6490015 0x197c00545858c7e 0x16b632b800a8b43 0x2a2d9c63b0015) (w 0x191400545b58c9a 0x171631b800a8b6f 0x2a2e3c5e50015 0x44c3fa45cd8bf2)) (q (w 0x17963bc82b28baf 0x7d23fac113076d 0x1dea3b3c1130ece 0x7843df4835851e) (w 0x162c3b3483783c6 0xbe23b3c4750ed6 0x1c1c0fa48398dd6 0x174c2e784f10b1a)))) (q (q (q (w 0x44c1f183fd0952 0x11c4023470788e6 0x103c0ca84b0808f 0x12143b281f6832b) (w 0x1ddc157476583be 0x20ee1478777890a 0x20f634484130d05 0x1bda3bdc1c30ef5)) (q (w 0xf8436f483f8ef2 0x9742fe484187ae 0x654256484384ae 0x11ac23686d8832b) (w 0x11b42378680908b 0x2dc2ca80b8908f 0xf2a024c0b90092 0x1f0421d45958276))) (q (q (w 0x704017832502b6 0x14c42c783ae8f83 0xf8c38381f508aa 0x21261fe811308ea) (w 0xb22425c76b03f1 0x103c25a42c9853e 0x1c1c22b8848909b 0xf4c20884ba8e0f)) (q (w 0x1db2424c4630926 0x214603f884f810a 0x11a429c0630691 0x15242c587010fc6) (w 0xff423883e30566 0x1c43074855837e 0x1efa42cc36b10af 0x472092c1250256))))) (q (q (q (q (w 0x12c423282090326 0x7240c1411d896a 0x1dc272412b839e 0x104c09483c08393) (w 0x109c1e941cf874e 0x146028805305ba 0xbc2029c3730f05 0x12e23c1c3210646)) (q (w 0xffc21a485b8936 0x1e0c1b9885a90bb 0x1274292485b8862 0x14c21887830976) (w 0x2186094881c90bf 0x218e07e80fb02a9 0x1f1624f83890f89 0x196c375812b0be1))) (q (q (w 0x89c428821e8257 0xac13f486583d2 0x1dc1084867805a 0x48c292827f03ca) (w 0x56408a810f024e 0x79c108412782b6 0x219c093407780ee 0xa8410f412780ee)) (q (w 0x12040f482270106 0x1b5a433c69f0c5a 0x150a434c3e707c6 0x15c2134c26902de) (w 0xb741a4808100fa 0xd1a435c4690752 0x4a41e1486d8106 0xa641bb84be90df)))) (q (q (q (w 0x21ce037856c90e3 0x49a42bc0d910ad 0x17a093c5410a32 0xd0c1a4837100ea) (w 0x21de1c5883890eb 0x21e61c583891071 0x21ee2408083068e 0x14040ac820d0119)) (q (w 0x144370420d8a32 0x4ac090812900c2 0x77423381eb0426 0x17c407486eb10d6) (w 0x115c2ee84b880a3 0x4a40e782130b36 0x127c43b40618826 0x11f416e80510686))) (q (q (w 0x9c04580610dc2 0x10a414586b1041a 0x1462a086d710d2 0x73c030c47d0dc1) (w 0xb5c1c585990686 0xd4402988390bb6 0x21a402881270f06 0x1b5c35f86e90cb2)) (q (w 0x1461ca8325063e 0x2dc09380950f05 0x14431680790532 0x1ba432c88690a1a) (w 0x1c430786d70d7e 0x43c1d74051872a 0x113c22a849d0a4a 0x12f421584190f06)))))) (q (q (q (q (q (w 0x18b414c887100a6 0x11f416e834310f2 0x16742f081cf0dc2 0x21a41ca80510b26) (w 0x1b5c35f86e90cb2 0x3a603e800a80a3 0x196c1a1834705be 0x1d5c0e7412790f2)) (q (w 0xffc414412b8826 0x16ac21d84390802 0x21d405b81230bba 0x1d42a0850d09c2) (w 0xa641a183710692 0x10ec41184bc83d7 0xa640f585af0bc2 0x49c1a1862d06e2))) (q (q (w 0x4ac370847d05ba 0x1ba432c886900a2 0x183c42b86d70d7e 0x2194358405180e2) (w 0x49e2408283051e 0x1db409080850441 0x139c085806f02aa 0x146415886b1044e)) (q (w 0x7ae0f484810a9e 0x1b84106c3a71011 0xd22215c2d305ba 0x10ac2d7c801109e) (w 0x18b409381eb0b3a 0x14434f848110f6 0xd3442b86d710d2 0x73c030887480a3)))) (q (q (q (w 0x12042d740618516 0x1c2c21580610d3e 0xacc2a386fd0efe 0x1fac1a686d70d62) (w 0x144123827504fa 0x115c107405190d2 0x49e01a881a80c3 0x191a0f5c227043d)) (q (w 0x83e07d8101075e 0x182203dc07b0391 0xa4429241c985ba 0x8422d7c85b10be) (w 0x200c1a4475780f2 0x89c037876d010a 0x1ce23c1c48103d2 0x1bc3b687398102))) (q (q (w 0x20261bb862c9007 0x1fe240dc8791005 0x2e405b88710622 0x14fc29d850b0bb6) (w 0x13ea188c3770532 0x115c04684bd0e16 0xc442708211029e 0xddc14c807906d2)) (q (w 0x178428680b68623 0xc8419185af0ff2 0x17a190c3770532 0x161c2bf85410e16) (w 0xc8429dc39906d3 0x1e414c83770622 0x6e40d9881b0c5a 0x215c35f86e90cb2))))) (q (q (q (q (w 0x1c430787830d3e 0xd3402881bf0d62 0x16be1fe83ac80a3 0x1e0e16886b70d82) (w 0x129a40dc495008d 0x2043b7482387e2 0x49e093876c8edf 0x1f2a414c34d10ad)) (q (w 0x1f2a2c0c5810e02 0x1b5c427c47107fa 0x216e23e834290af 0x219c0e7842b0dc2) (w 0x217e037876c8857 0xddc215486585be 0x1c2c399442b86e2 0x1dfc21583990862))) (q (q (w 0x1b5c41488570b92 0x6fc358885910d2 0x16041a680510dea 0x1b5c23883fd10b2) (w 0x10ae028834d0dea 0x10c603e80810ed9 0x18b437f88510d3d 0x1b8423e83490862)) (q (w 0x16ac43284370826 0x213c2e485d10e16 0x1bd436b83fd10d2 0x21642158051069a) (w 0x146028834d0dea 0x10ae0cc819d0975 0x15a2172c2e505f1 0xd0a2b4c3270a3a)))) (q (q (q (w 0x102a2c0c47d05ba 0x11641e1440b8312 0x21403f85a09053 0x6640cb821490af) (w 0x208e1f5882290b3 0x219607e80fb02ad 0x102a433c58f0b81 0xe9c1d642fd85fa)) (q (w 0x89c13a84e68817 0xfc41f684b890d3 0x21de24e84bc90d7 0x66e0cc819b0171) (w 0x12a243ec2dd0791 0xaba43fc409030e 0x1f8c2544881850e 0x7ae0f481ea9107))) (q (q (w 0x56a442c0710be9 0x17fa08ac115005a 0x20c112488780e2 0x222e35682f89113) (w 0x84a446c49d0975 0x166c2e0488f80f2 0x224e2d1841e9123 0xf2a440c24d1101)) (q (w 0x56244ac423027e 0x20223dac2b10f6a 0x1db416f83450102 0xd22404c37100de) (w 0x120416f8897810a 0xaba42fc85f1133 0x178425e489b8a9e 0x227e25084b2913b)))))))) (q (q (q (q (q (q (q (w 0x22860d881b70621 0x228e21888790689 0xcdc452c03505d9 0x1ac40de85f1114f) (w 0x1c2c3f382109153 0xac42a387e78dfa 0x228c31680791152 0xa2c037876d05be)) (q (w 0x1ac4404885f0d3e 0x22a6028834d0de2 0x101c25387fb0759 0xd3440447fb88e2) (w 0x218418683c29013 0x22ae09483a707b2 0x7940f382950f7d 0xa5603c888f042a))) (q (q (w 0x43c0aa8189075d 0x162c447829508a6 0x16742cb85410a32 0xa5642f869e8313) (w 0x156c05c84f90095 0x107429f82d50a16 0x85c27088ab0786 0x1b841d381290312)) (q (w 0x200c31685810532 0x1afc37486590116 0xd3440482950dae 0x85e017802b005a) (w 0x1b8427cc2dd05d9 0x17c419b821707b2 0x1bc436b8027005e 0x60a10bc051069a)))) (q (q (q (w 0x12841e783c90356 0x12d4258840d08c6 0x14fc27f808c88c7 0x1b84094885f89c2) (w 0x200c316858100f2 0x85e1a68295042e 0x1bfa401c32b1071 0x22be27088ad8f76)) (q (w 0x155430780910005 0x142c16a8071016e 0x62429f88ab0786 0x21e4316829909c2) (w 0x1b841ec83a70252 0x22c2f8833709f2 0x9c016802b005e 0xe35f86e90cb2))) (q (q (w 0x1bfc2f085010119 0x9d426584628117 0x10c4316808b0dea 0x11f416e834900ea) (w 0x217a0c4c6eb0cb6 0x4a443c862d00f2 0xa5400181890dc2 0x1b5c4548809042e)) (q (w 0xe028834d0de2 0x1ac0eb8337024d 0x183c358862d0be2 0x36407280d101c6) (w 0xd3437880030186 0x1ecc3d4400380a2 0xac40a784e080a3 0xf42035c54f0a82))))) (q (q (q (q (w 0x9743eb40e38846 0x1f74157412786d6 0xdd41b98526829f 0xdd41b985608313) (w 0x108416c83d0842f 0x21943f283b2852b 0x49a1e1c0fb0202 0x222a231c471092a)) (q (w 0x60a2b0c3890716 0x8220e8c1d10396 0x17323d9c1070206 0xb5c17c47d780e2) (w 0x189416e88748fbb 0x1bf43bf870b039e 0x6fc14582b10a8e 0x49a3f2c62b07c6))) (q (q (w 0x202623884950516 0x22143f284c30c5e 0x11e430e86230c36 0x157c29147e58456) (w 0x101c204830b064e 0x208c253839903ca 0x1c042c182110172 0x17642ef85410a1a)) (q (w 0x1be407e81230bc2 0xddc2388495115e 0x22a193c29900f2 0x184437c85e100d6) (w 0xa6403c83770c02 0x130c443808b80e2 0x157e00187e50456 0x21d242fc6e705f1)))) (q (q (q (w 0x104c37e870b0392 0x6fc15887710a8e 0x18042ff860d0512 0x157c23c837700e2) (w 0x157e00187e50456 0x21d62a386fd0421 0x1a54350828f08c5 0xdac19344638d1e)) (q (w 0x1e4035808c864f 0x1f8c39d406b8532 0xbf403585930bc2 0xddc12585250b3e) (w 0xf640db81b1064e 0x168c184841f05fb 0x1b0445085250732 0x15fc19386ed0cba))) (q (q (w 0xac40d882590496 0x178439d844f10e2 0x13ec2a386f700d6 0xddc03c82990fce) (w 0x167c12e86d88b3f 0xddc3f385470dee 0x1aca2cfc29900f2 0x118c2cf86a7064e)) (q (w 0x2a193c4290986 0x43c3df459f80de 0x55404980910056 0x1d409080b70f6a) (w 0xb7408a834907a2 0x152c34b85090a2a 0x104420984190a8e 0xf8c0df87710562)))))) (q (q (q (q (q (w 0x1a6431c828f06ee 0x1a3c34a869d0d22 0x107c22782fc8057 0x168c438873b0612) (w 0x228429285e10732 0x92c12c806b0362 0x13ec2bf86f70562 0x19541bb87e70a8e)) (q (w 0x1e436a86bd0dca 0xddc3f3406b8512 0x6fc15885470512 0x1ae03c828900d6) (w 0x6e418883210731 0xddc14c83690366 0x5c4207409380f2 0xf4425981b1884e))) (q (q (w 0x4ac44586a906b6 0xbb400f831f065a 0xb7c01a83430692 0x11e403782030b0a) (w 0x24c35786a707c6 0x1a8c35585eb0d5e 0x136c015806b0c7a 0x1f941158479064e)) (q (w 0x1ae001855f071e 0xd12049c71d0565 0xe2c1a1412b85ba 0x1dbc2d9424b85ae) (w 0x8ac23c825980de 0x1f5a17ec06b0006 0x20242d0431180de 0xc8603785850afa)))) (q (q (q (w 0xc9e23c876f0622 0x2c08387d10a89 0x1426037841f8ae2 0x11e4125876f064e) (w 0x157e14587e6864f 0xf3c1e481ab0285 0x1ac19382fc8aff 0x130c015406b8006)) (q (w 0x186c23c888708c6 0xbb2015c0030456 0x22c44242fd8676 0xd6c1d484688117) (w 0xe341e881ff05ee 0x7c176832b087a 0xb7c1a18349002e 0xe3c261808b0642))) (q (q (w 0xc4c176408b88f2 0xea217ec34305fa 0xb5c284432187ee 0xbf21d4c03b05fa) (w 0xea416f8349002e 0x5241c7808b09b6 0xc015805908f2 0xc9c12c402b80d6)) (q (w 0xc115802b08f2 0xa3c1bb87708057 0x1ae094874880b3 0xc23c802b091d) (w 0x22e09485a88057 0x122212cc4950e89 0xae00184790056 0xac17ec235091d))))) (q (q (q (q (w 0x1faa015c00308f2 0xac17ec2fd00e2 0x172015c00308f2 0x8ac247404d809a) (w 0x22a193c47b00bb 0x80c258408b837e 0x1224248845d0753 0x142616982ec88c7)) (q (w 0x12322d1c2350921 0xc5421345eb898e 0x1e414482108ddb 0x1d2600a82d48e8b) (w 0x1efe03c82890171 0x13a403d812f0425 0xefa097c5230a3e 0x1fba3ebc309060a))) (q (q (w 0x134424847e380f2 0xe1c19483a08fcb 0x104c24a87148fcf 0x20262ae85d88fdf) (w 0x1c8620984950e41 0x1e2e1fe84950f15 0x9bc2df81d10591 0x11fc0a0426f9026)) (q (w 0xb262d584388283 0xe6200cc0190f39 0xf8433947038e06 0x98c387479d8cd6) (w 0x132c137470f86d6 0xa3c1bb876884df 0x122e23b848a9027 0x51a442c06f0ae5)))) (q (q (q (w 0x11c42d7488b803e 0x29c05b45af874e 0x22a62ea84ba9143 0x22ae1d383d5075d) (w 0x1c1a458c28b0421 0x12542ae48b384ae 0x143414c80b6916b 0x22de37f83770bc2)) (q (w 0x12ea45cc0650ad9 0x17642e482ad0fc2 0x95c2ae85b10a92 0x125416882cf03be) (w 0x22d42dd47e18516 0x22ee1a686b4916b 0xeb23d1c0df0f45 0x132439148bd90ce))) (q (q (w 0x22f424248bf86ba 0xb4423683e1117b 0x3bc19a839c9183 0x23061fe88c09187) (w 0xf2241fc25d107d 0x22d424248c585b2 0x231e1b88222916b 0x23261c183290739)) (q (w 0xe82465c47d10f9 0x11f41a443318662 0x162c2dd84848743 0x233e13d84b4919b) (w 0x21ba398c47d0e61 0x12c2468c2d1059a 0x230435e48d384f6 0x113c25d48d589aa))))))) (q (q (q (q (q (q (w 0x166c2dc85dd090a 0xf6c20983bf0efe 0xe141a3847d0d72 0x164a46bc2d1059a) (w 0xed40fc88d989e2 0x237616b834891b7 0x1d5a46fc479068d 0x11dc24448e183be)) (q (w 0x21d643a82ae91c7 0xdc424a88090e79 0x11cc0ef82d1059e 0x23962ea83be9013) (w 0xb4416684130e0a 0x104c47287f691cf 0x239624a82d1059a 0x165c46888e30d71))) (q (q (w 0x19f40ef84730aba 0x8e426982350cce 0x1b0424a82d1059e 0x30c18f839c91a3) (w 0x153c2d382b10876 0xff43c185930b16 0x23a636086b708e2 0xac406783850c3d)) (q (w 0x8dc2a78667037e 0x202439e867d0bc2 0x1b0446886a30516 0xa6447048d186e2) (w 0x23b6267882e91d7 0xd1a477c3d50d6d 0x123a010c3430042 0x11e401048f1846e)))) (q (q (q (w 0x23d6285853e91e7 0x33c47bc289016e 0x187a3f1c0790fc6 0x11e409487e30ede) (w 0x23dc3a247e386e2 0x23c433e48f780f2 0x199c23c880911e3 0x1f8e479808f0fc6)) (q (w 0x134435e83dd11c9 0x20c411c86670912 0xdc43f186a308f2 0x209c1df47e391e6) (w 0x1af435184130516 0x1224404c4c3098e 0x239623c82d1059a 0x122426188ef0d79))) (q (q (w 0x1a441b888e508f2 0xb44166880891cb 0x1f8c47286c09013 0x1f8e45c869111e6) (w 0xdc176831305f1 0xd7435b83e30cce 0x23cc35e82e70d76 0x7c23c834891cb)) (q (w 0x133c24448f985ce 0xd7405e838c91f7 0x23b423c88f30692 0x239447c83d10842) (w 0xe3205ec2e708f2 0x7c1ae83d10636 0x11e41a480210102 0x131446848e585ce))))) (q (q (q (q (w 0x122424780210d7a 0x2f423c88e511da 0x22e434887e30d72 0x1f8e00f8348817b) (w 0x1bee1d686fb0869 0x23a23f0c4730fc1 0xa2c35b83e311a2 0x11cc0fb48d1837e)) (q (w 0xd7c05048e583be 0xd3435f40a18942 0x3b41cf48e9817a 0x204172834a91f3) (w 0x12841af80a3070a 0x9ec258800508ba 0x27a051c4cd0d76 0x23e21a5c35d070a))) (q (q (w 0x914258435f899a 0x284266835f013a 0x28605180050696 0x27c04082e50689) (w 0x28e35d80050696 0x115c2ce85410e89 0xf6c20988e7077e 0x22fc23e86bd0d72)) (q (w 0x26c30f82890042 0x141a582d1059a 0x26e05086a30146 0x22fc14588d70d79) (w 0x20405086a30146 0x26e002809b013a 0x104c2428891077d 0x11f423786b907b6)))) (q (q (q (w 0x1af403880210cfa 0x1ad416882cd0992 0xb9622e80208147 0x28c1cf80b10961) (w 0x23a435a809b05ca 0x1a4445c80bd0d7e 0x115c2ef873a8137 0xa2405b88f70a16)) (q (w 0xe1430f8079019e 0x284351809b06e2 0x1ad434888b9011e 0x23d4108408f91d2) (w 0x113c242409b816e 0xaba050c28b0e0a 0x2bc30140b181ae 0x20ec199825d073a))) (q (q (w 0x33c46083d70d7a 0x1ae439c861f0d6e 0x11ac1ae802108fa 0x2382057c6bf0d82) (w 0x1c433e82570f2e 0x187c04f8289019e 0xd7e1c28738813f 0x2bc3608005013e)) (q (w 0x2f447486b5011e 0x7da04fc6911172 0xd741cf40af83be 0xd7446a86b686bb) (w 0x235439186bc86bb 0x141a586b71182 0x23c360809f0d46 0x1afc45c88e90d6a)))))) (q (q (q (q (q (w 0x232417c434b817a 0x3c41ae80f10d76 0x1b0404f86a30696 0x1afc47486b5011e) (w 0x33c157408f817a 0x121205ec289013f 0xd2e3bf82898b72 0xd76388877d05f1)) (q (w 0xb7c1ae801705d9 0xd7635d833310e6 0x110a2efc6bb05f1 0xdfc3c3477d87f6) (w 0x160410686b88f2f 0x1dfc3cb82f90706 0x230424286c10b72 0x11b404786bb059a))) (q (q (w 0xd7435e86b707c2 0xdfc1c185de86bb 0xb4416788b48f2f 0x224619485de90e7) (w 0xf5c43980a30d81 0x18c03986b70ada 0xe6c38885810d72 0xca423781df071e)) (q (w 0x177a051c3830cfa 0x1a441ae80a306fe 0x1e1e3c385de8adb 0x180c03682e50015) (w 0x16c429581f704c6 0xb3c32083610926 0x15b42ef846f05a2 0xd7433e81df0146)))) (q (q (q (w 0x1b022efc08f0d22 0x28c2b685df0f0e 0x28e348835d011e 0x1b0435e87e10d45) (w 0xd7626284cf09a6 0x22c22b6c0e70739 0xf5410645df83be 0x19063cb839a8c07)) (q (w 0x125435e88ef11cd 0x234433347e18d82 0x11dc35e848f046e 0x19f414587e10d72) (w 0x133c26986a306ba 0x1afc32084c50d22 0x234435146418146 0x1af4244848f09a6))) (q (q (w 0x28c35f86910666 0xd823f0c4a50c82 0x1f84047887388ba 0x1e1a3f0c6411122) (w 0x1904047889105e6 0x23e3cb87e10d82 0x190605184890d7d 0x1a44320835d11e1)) (q (w 0x23c33380a30d7e 0x23e05186bf08f2 0x1e0a051c25703e9 0x16c42c486b707c6) (w 0x19f424a81df08e6 0xb3c11c82350cce 0xd76252869105a2 0x1ad411b802b0ccd))))) (q (q (q (q (w 0x8dc4184641811e 0xeb423a867d0f07 0xb440df842d0cce 0x48407284f3085e) (w 0x12fc20883d10d6e 0x157c2a085890bc2 0xb7403a83710422 0x23c35a87310b02)) (q (w 0x1a8c14581df08f2 0x1e1e348882f098e 0x150446f80750421 0x834404859d06e2) (w 0x1a8c14582cd07aa 0x1e1c35c86b7098e 0x83634881df105e 0x20bc214808f09d6))) (q (q (w 0x1a8c1ae848e859b 0x8343608479059a 0xb36320848e841b 0x83623c820d0cfa) (w 0x7da166c4790599 0x95c239845b09e2 0x130c35186c1092a 0x19f40ef882f09a2)) (q (w 0x1a4416882cf059a 0x22ea106c20d0d7a 0x23e10686bf011e 0x892106c2d905d9) (w 0x120411242cd8506 0xb4612b82ae859f 0x1d321aec1a9084d 0xa5c3ae445b838e)))) (q (q (q (w 0x114c10844eb8522 0x60c138889e8c83 0x1a8e19482f88d23 0x7fe03381ff03dd) (w 0x1e9a35bc83703ed 0x12aa35cc49504c6 0x14dc43144ab84c2 0x6fc1f185378f5e)) (q (w 0x3fc07e84cf0caa 0x1b0401586428d83 0x8ac31c82350c7a 0x14da360c2370c62) (w 0x28a29bc655037e 0x28e23980fb01fe 0x159a219c4330731 0x20c309474d80c6))) (q (q (w 0x1e5e44c85668f0f 0x1e9e28b85c10909 0x88409c806f0acd 0x159a3f0c22903d2) (w 0x1f84404c063010a 0x32415747e18902 0x22461f28646906f 0x196244fc34d0cb1)) (q (w 0x1f8431883271122 0x22c61a686429123 0xb4c16e88210c95 0xbb4412882181fa) (w 0x2096236810101f6 0x196441283351161 0x2192412c891064e 0x159c40088210a22))))))))) (q (q (q (q (q (q (q (q (w 0x18c44128027006a 0xf0a288c8910fc2 0x11b428885e3005e 0x18c419386590c8e) (w 0x1d2a193c8910fc2 0x1eba288c0ff01fa 0xf023a5c0ff01fa 0x16023f0c53d0b36)) (q (w 0x192c39d882186e2 0x16e424280a1089e 0x1ebc2a085e10dfa 0x191a412c0fd01fe) (w 0x18f4412886587c2 0x132426686590caa 0x20961938639098a 0x19542b380371055))) (q (q (w 0xf8403786310c96 0x20ae32383e507ae 0x20ac323846d0765 0x3ec3a585390b16) (w 0x224619386390202 0xe1c2a0888f0c25 0x1a8c17c85930736 0xfec24f86470762)) (q (w 0x3fc07e84b50ec6 0x209408080fb0c9e 0x18f413a83270c72 0x118a1c3c82b1122) (w 0xe1e1c38659104a 0x118e32c83b19162 0x219432c4825905e 0x209426584c70caa)))) (q (q (q (w 0x219611b889e9057 0x11dc32583d50c8d 0x118c261848f0caa 0x20941c3864310ca) (w 0x6fc072851088c7 0x196426186550516 0x18f42318631069a 0x190c19386391056)) (q (w 0x18f2231c825070e 0x3f426384c30a6e 0xc9c31c889f01fe 0x118c41283870c86) (w 0x118e41383c0870f 0x18c41d887830cb1 0x1b043234387870e 0x12ea1d8c4790912))) (q (q (w 0xec441845118f76 0xe241c582f88763 0x15043a545378c9e 0x1b0619386390b86) (w 0x3f41b884950f9d 0x18e41c3865d01fe 0xf5c3234327864e 0x1604412c64b0f9f)) (q (w 0x11ac3608485064e 0xec432c83870cba 0x38e09b80e2864f 0x74c3c6874d0e61) (w 0x4de193863d0466 0xff42428867041d 0x1974235864707c2 0x19541d88659070e))))) (q (q (q (q (w 0xf0a09bc137064f 0xf943218743004e 0x18c419386470006 0x196423582dd026e) (w 0xe1c3865d0762 0x4de32383fd041d 0x12142dd858b0765 0x1974235810101f6)) (q (w 0x192c32383d7070e 0xe1d886590006 0x28e00180a30c69 0xc31a8473026d) (w 0x83e32383e1026f 0x28a193c4d111c5 0xf9c24243878ed6 0x1dac22781f88763))) (q (q (w 0x1ebc14585390f7a 0x18d407d80ff01fa 0x13c42ce43c38006 0x1d3611785ea8d83) (w 0xed61fd83b50c8d 0xaba3c6c3130745 0x1b43cb47bd851e 0x1eb43db86390bee)) (q (w 0x190c2398257092a 0x3f426184cf0cba 0xc31a80fb01fe 0x13444174797905e) (w 0x1e5e3cb863d0f5b 0x131c32e847303f1 0x18d407d80ff105e 0x14dc1a347b78006)))) (q (q (q (w 0xac414786130106 0x20bc262864301ca 0x11e443185170a9a 0x6fc0a480030476) (w 0x28c32e87970caa 0x191a29bc7b70c7a 0x195429b87b787c6 0x20ba29bc8310f2e)) (q (w 0x6fc31e8827898e 0x1972415c7970caa 0x1954431882b026e 0x14c42c785170f2e) (w 0x1e5c32a87b70a6e 0x159c1b888f2826f 0x9542fb806d0786 0x131432180e50f62))) (q (q (w 0x1f3429c83870cba 0xc31a80ff01fa 0x18f44198639105e 0x4dc31888310472) (w 0xe1e32782f8826f 0xf0e29e82d3101d 0x178c30983391021 0xabc06180db0192)) (q (w 0x326001863504aa 0x192c31882dd01c5 0xf5c1f284810caa 0x1d2c242863907c2) (w 0x14ac3b586fd0b76 0x9ec13881f50c7a 0x193c07c80ff048e 0x4dc32c846f01f6)))))) (q (q (q (q (q (w 0x36e32380030c6a 0x36c25a83fb11b5 0x40407d80ff0c8e 0x18d409b865908de) (w 0x214c03940db8006 0xc06d864f0fba 0x227a06dc49f08ba 0xed425640e3826e)) (q (w 0x7e4298858f0202 0x3fc09b865908de 0xc31a80db01f6 0x6bc22240db8cba) (w 0xfec25c82b30822 0x1ea42548391072e 0x18d412b846f092a 0x1524295870b0006))) (q (q (w 0x28c27885d30ed6 0x3e606d81370cb2 0x18d423787cf0909 0x28c3b585bb0006) (w 0xe5e06d81370cb2 0x32414787870e61 0xd5419f857706de 0x12a42d886390602)) (q (w 0x3fc24a874b0f52 0x95c23781010002 0x14ac37e80030c6a 0x13c42e9876b0a92) (w 0x36c09b86590146 0xe5c32580f90c86 0xe7c1bf83868003 0x28e0718643065e)))) (q (q (q (w 0x12e425484110ef9 0x1c2c1998371092a 0x7d427885d30a56 0x28c07885f704c6) (w 0x431e80e30c86 0x196423780fb01b6 0x3fc0018635026e 0x38c32183330736)) (q (w 0x28e27881f88003 0x11bc07d80ff0b86 0xc31a81370cb2 0x191c1f084848193) (w 0x1954001863508de 0x32409b86590002 0x197410786548003 0x14c426684d50b1e))) (q (q (w 0x3fc07181f90c86 0x1964000846f01f6 0x60018635026e 0x121440487311049) (w 0x1ebc31c876b0b76 0x11bc0fc852b0dfa 0x18d407e80ff01f6 0x18f409b86590006)) (q (w 0x11dc43e40018002 0x32624088968007 0x1fd206dc3dd039d 0x11c443f40e388ea) (w 0x3ee06787be81f3 0x49a07ec4730d71 0xbec3fd40ff81be 0x16606980588203))))) (q (q (q (q (w 0x175a050c3db0141 0x1174424412788ea 0x73e2388882826f 0x83e1e6845f07a1) (w 0x1d92180c3d910c1 0x11cc387432f88de 0x19d401c85f086ab 0x19d401b876c870f)) (q (w 0xed62408348872f 0xeca1e6c11b10d1 0xf461d3811308ea 0x144a051c1df0145) (w 0x44c0ef84751096 0x28c2c983b288bf 0x44c1d383d908ea 0x14de08c81f88147))) (q (q (w 0xeca2b3c4c30911 0x15de23a81f911b2 0x6642ebc7c70781 0x1b4c17c419d833a) (w 0xccc07883a28bc7 0x1e341cf43a389aa 0x49e2c581268bef 0xd12309c05b0731)) (q (w 0xd12318c01f0046 0x121231ac0170036 0xb743ff46398e36 0x11e42b3463d88fa) (w 0x11600080448c87 0xf2323c0010ff1 0x4403403d8002 0x49600081248c97)))) (q (q (q (w 0x9fa26fc00109bd 0x4272427f8002 0x13a600084e889cb 0x122291c0010a45) (w 0x429240498002 0x147e000851e8a4b 0x146a271c00109c5 0x40b7451b8002)) (q (w 0x193e000875c82df 0x1ea134c00104d1 0x4097407b8002 0x13ae00084ea825f) (w 0x27a000c0010d6d 0x1b42b9409f851e 0x123c23b86968cab 0x34c3ed46599066))) (q (q (w 0xddc25e844f0f0a 0xf5c34b465d851e 0x226c2f046b78d2a 0x34c147865d0d73) (w 0x104c1ea846281a7 0x137c27a4463874e 0x143c09840318062 0x1b2417c41318a3e)) (q (w 0xa5c28887c889bf 0xd1a27ac12d083a 0x7e232ec48100fe 0xc1c21a470f8226) (w 0x16e438584170972 0x139a3a5c5c10b56 0xadc24544e78452 0x74c338448b8572))))))) (q (q (q (q (q (q (w 0xf841f2875d8dce 0xfd419984428ecb 0xfe4257477d87e6 0x1d439844af87e6) (w 0x1c2c46385808f0f 0x11bc14184850b72 0x12bc377848b0dd6 0x1b4a3c6c2b9056a)) (q (w 0x122c375878d0eca 0x165623f85948917 0xfd41e580230791 0x1e36230876587ee) (w 0x11f41fb83f908d1 0x1a1c03785650f1a 0x4a43e4448b8916 0xf6c1ef875c8f1b))) (q (q (w 0x1e5e09487e88ebb 0x1c2c3d8c4950e09 0x1efe1a684de8f6f 0x12ba3e3c7750909) (w 0x1e2a15ac2b50572 0x1b9c2f1878b8826 0x1d741a686c90efa 0xa0c0d782b50dde)) (q (w 0xbdc24586dd0572 0x124437542b585ea 0xad615b82b9056a 0x484094821d0d35) (w 0x122e14c87b0856f 0x562202c4050c9d 0xb4c301477d8252 0xcd437387cf85da)))) (q (q (q (w 0x9c01785ef03ae 0xada3f4c6d30ce2 0x1a6a15bc48103d2 0x44c34382b70efa) (w 0x5661ec815b02b2 0x11b41ec834b0fd1 0x5623f4c6710da6 0xd3436487e90f4e)) (q (w 0x19c41ec82b5035e 0x1a1a0acc6d308da 0x56c34d8113044e 0x12142e185190efa) (w 0x19c41ec81af0fd2 0xbdc3df86d308da 0x5520acc15905ea 0x1a1c094811308be))) (q (q (w 0x6bc11782350d36 0x117e33886d307b2 0x1b9a257c4c7095d 0x12bc37783fd0fca) (w 0x222c10f44af848e 0x12bc0fa81dd043a 0x162c1d780a30d36 0xad40be85130ed6)) (q (w 0x11e41ec83a70772 0x44c0ac86eb08be 0x1c82257c6d30ce2 0x1bbc26f83fd06ee) (w 0x1d7c37384c709a6 0x18a401785ef03ae 0x4a434d821b0106 0x12bc0ad81550242))))) (q (q (q (q (w 0xf6415a81af0226 0xbd417b86710da6 0x75e0ac86eb08be 0xade09482b70d35) (w 0x131c37385a90ddd 0xade15b875f09a2 0xadc343847503ad 0x1b4c33882b5035e)) (q (w 0x5660ac86eb08be 0x1cac18f87cf0da5 0x16e42e0877f0b56 0x1d742378413090a) (w 0x58411c86870dd6 0x74c37381af0466 0x13343df416182b2 0x12b20ebc2f705ea))) (q (q (w 0x1bbc15ac3f307f2 0x12420ebc6ef03ae 0x75c37584c702c2 0xff436941d78dde) (w 0x17042d5880d056f 0xfe4240846885eb 0x121217bc1e907ee 0xf5436942f585ea)) (q (w 0x6bc23582f488bf 0x20c437542f58dce 0x5840eb845f05ea 0x5660ac81d30dce) (w 0x5861fb83f51195 0x13820acc1590dba 0xe141e986290242 0x75e1fb83f508fa)))) (q (q (q (w 0x18e217ac4b30ddd 0x2a1e9c22308d6 0x33c41a445f80ca 0x6bc1c28629095f) (w 0x1bba2d4c1590d5a 0xfd42ca472b84ae 0x33c158459587ee 0x95c17a475d851e)) (q (w 0xbd61f983f9048e 0xeba3afc28b0d35 0x1ab20c7c18b031e 0x1d7a3d3c1590516) (w 0x1794158824709ce 0x153c0ac86ad035e 0x182a273c4850b86 0x139c06b875f80e2))) (q (q (w 0x16ec2c583b30216 0xe9c0ac86ad090a 0x11b40b086dd07ae 0xf5c36944e78da6) (w 0x18a42d4886c8f7f 0xd3406784810d92 0x153c15687a70d36 0x1efc24285e50b86)) (q (w 0x58436e81af05ea 0x1ab4273868708de 0x1cbc15644e782b2 0x1cbe1ea878a8b53) (w 0x1e0e27387830dd5 0x1dc42a683950591 0x131436480e50562 0x104c0d784790912)))))) (q (q (q (q (q (w 0x56435681610dba 0x6bc39783d50dde 0x139c37581610dba 0x190c39581f68593) (w 0xe560ac86ad03be 0xe54395c8330d35 0x38415885490ed6 0xb2437381d50bde)) (q (w 0x139c37586ad035e 0x1e0c343847502b2 0xb26145872a83ab 0x1bac16481d50da5) (w 0x7560ac86ad09ce 0x1224267802b0d91 0x5f40bb81db0476 0x11e433881590416))) (q (q (w 0x78c09242c99062 0x7d408a815503c2 0x152c204876b0a2a 0x44c15987df0a92) (w 0x125412b847307b2 0x1b2437786d301ca 0x1aec1f484cf0986 0x58436e86ad035e)) (q (w 0x5640bb81db0ce2 0x122408ac68702fa 0x1a6c23d87590456 0x1eba092c1d50592) (w 0x170c2a081291052 0x156a164c5b90efe 0x79c18682d504fe 0x85425d8013001a)))) (q (q (q (w 0x1df43d782c902aa 0x150424a81290516 0x16e438585c30a32 0x361ef846b090a) (w 0x4e40088a70015 0x7b41c282a30449 0x6040be807f0cba 0x4c16f85650902)) (q (w 0x1bbc006869b0ca6 0x76419c84430992 0x5dc0ed83f507e6 0x49437586c902fa) (w 0x58436e81d50ce2 0x1aec0d781590d5a 0x86c0f4823e801b 0x11b43694013859e))) (q (q (w 0x1a6c041801282ab 0x39415882830516 0x170c2a787b90c52 0xf7c0d78155090a) (w 0x58436e81d50ce2 0x56435681250dd6 0x11b4242400d801a 0x49623082088027)) (q (w 0x139c0a388990289 0x51e006816102fa 0x512011c0230fc5 0x584006817d0eb2) (w 0x5560ea81470dd6 0x1bac0aa822b0229 0x5f40ea8145028e 0x122208ac161001a))))) (q (q (q (q (w 0x5f40ea814508f6 0x51c3758161001a 0x1d940a1400d822a 0x5f41fa84770796) (w 0x28c369411587ee 0x1a1c33881150dba 0x8bc34d82350472 0xac33841459062)) (q (w 0x13143648147846e 0x7fa0aac82f1062 0x14b42b241598302 0xfe4234876f02b2) (w 0x18a4418848707ee 0x51435682f501a6 0x131436481550d0e 0x95c0574155905e))) (q (q (w 0x1784278817788e6 0x1f320bec28b0f62 0x16541e5869b0242 0x20c20c0c3f707ea) (w 0xd8c3254147828e 0xe6415980f9080e 0x15242e983bf075e 0xa1c3bf858f0b06)) (q (w 0x14c4299876b09e2 0xb4c0fa85cb0a56 0xd241ec811306e2 0x8c4041867111be) (w 0x18a423481dd02b2 0x51c343825701a6 0x1aec1fc8471074e 0x1bbc24a8831090e)))) (q (q (q (w 0xc36e86ad01ca 0x136c223831f07ee 0x5144178155071e 0x1b4c1f983f5001a) (w 0x1b740df872e8007 0x1a6c08a86710516 0x514356822b046e 0x1b9c41881550dde)) (q (w 0x20bc00186c9099e 0x6040be86dc81f3 0x174c11885410d36 0x95c38380470ce2) (w 0x51435680f90d0e 0x1bbc24a8831090e 0x1b2426786e702aa 0xe369882f0006))) (q (q (w 0x1c1207cc7b70b11 0x177402384370552 0x1dfc2cd87010b4a 0x125420983fd0b2e) (w 0x10041ff864e822b 0x51e3dd87b0828b 0x5563d8873f0559 0x1bac0acc34d0d91)) (q (w 0x1ec28f41818006 0x1124199818080f7 0x341f983f50303 0x106c25c41d58dce) (w 0x13540ac41d986ea 0xc37586ad03aa 0xccc26c41d58dce 0x341f983f5088e)))))))) (q (q (q (q (q (q (q (w 0x1b9c00184a5054e 0xfcc1fa818103aa 0x5620eac6e7001a 0xc37586e70992) (w 0xfd40c081d50dde 0x566373800d07e6 0xfcc1fc827d0965 0xc1c20b84388303)) (q (w 0x182c0c0868683ab 0x17942dd80d70ece 0x1ab423681bf090a 0x12cc26686d3048e) (w 0xf9c1f983f9056a 0x60600186eb02b2 0x11c343825d0ebd 0x1c0424a86d31166))) (q (q (w 0x19c423583b10b76 0x1a6a0edc0030dd6 0xb742c082f703ae 0x203409386dd0d0e) (w 0x15041f386d307fa 0x16ac2dd85c309e2 0x1bbc23583b10b82 0x19c40ac86c90302)) (q (w 0x1b720ebc0030dd6 0xe741b881610fee 0x7042f780f3066a 0x1c2c0ed86ad03ae) (w 0x11ac1d884950b72 0x19c436481810dde 0xd3400186eb02b2 0x129a0b0c0030dd6)))) (q (q (q (w 0x12a20c0c49706a6 0x1b720e0c499049e 0x1bac1ed81d78b2a 0x76e0b081590006) (w 0xa3c31480830e69 0x79e145869b0902 0x7fe35684cd0569 0xab211fc6ef03ce)) (q (w 0x91c23683e10ef2 0xfcc1fc84b30da6 0x7fc0ac80030dd6 0x8fe37786c9047e) (w 0x27c06180bf0c51 0x12142e1854f055e 0x1b4c123846d07c2 0x17bc0f383350966))) (q (q (w 0x5641f983f90386 0x193a0f3c0030dd6 0x79c0ff4187830e 0x79e37786c9047e) (w 0x75a0ffc4950fed 0x12142dc870b0fee 0x79c2358161092a 0x76c00186eb02b2)) (q (w 0xf6c31c81fe83af 0x18a41c285810dba 0x79c23586c90532 0x1bac0eb869b02b2) (w 0x77423441d78006 0xfe41a380750422 0x6ec15641db87ee 0xf6c46586dc847f))))) (q (q (q (q (w 0x1bac13ec3f707ea 0x79c0eb83d30006 0x75e0ac80030dd6 0x79e001834d0dd5) (w 0xc375834d03ad 0x9fe07282d083af 0x1b42b280330099 0x18a430585ef0166)) (q (w 0x30c06780d701c2 0x1592026c161001a 0x2ce240865d0042 0x1dd423e80a10db9) (w 0x151c2a584690e16 0xa2c34382af0402 0x134059869b065e 0x12cc26682470d5a))) (q (q (w 0xfdc1f983f9056a 0xdc40ac80030dd6 0xd3436486ef03ae 0x1bac13e80030dd6) (w 0x10d2026c1590006 0x1c0420184a705f6 0x2ce2e085ab0b76 0x1ec40ed847d0db9)) (q (w 0xbdc34d828b03b7 0x1340ac81d706e2 0x91c02386d28403 0xa6431480ed0582) (w 0x12540ac800d0506 0x8cc2dd8701009a 0xbdc34d81db02c2 0x150438582010d5a)))) (q (q (q (w 0xdc424285c30b72 0x564026846b03ae 0x3636480030dd6 0x7da0b0c3fd0869) (w 0xc375804d08d6 0xa4c059864e8403 0x1aec1f484b70536 0xc375815908d6)) (q (w 0xde41bd804d092a 0x160436e42a383ae 0x20c31482a30f62 0x75c1b88481068e) (w 0x16e4385804d02b2 0x12dc15b84348547 0xc7c0ac804d03ae 0x182c078839d03b6))) (q (q (w 0x80412b82630d5a 0x1fcc151869b03be 0x13c4380870b0b56 0x16ec2dc85c10a82) (w 0xdc424a84850b86 0x564026846b03ae 0x1a1c36480030dd6 0xa1c291400d801a)) (q (w 0x79c006404d851a 0xc375815904fa 0x3626688ce8007 0x1fdc0acc4550781) (w 0x47c0b341d78826 0x149c087852283b7 0x79e070877a821f 0x4ca100c4090951)))))) (q (q (q (q (q (w 0x4ce0ab815b032e 0x9f613a84cd0239 0x150a146c28b0975 0x802133c26702de) (w 0x52c40e420184b6 0xa8e3c7820e8297 0xa7414f81050305 0x87e001821f0442)) (q (w 0xaa6182830d0869 0x147a156c29110ed 0x1a920d9c1b90366 0x87215ac4c90996) (w 0x7ca10ec107020a 0xf1215bc10d04be 0x132434442c18252 0xc0c142c98cfe))) (q (q (w 0x10e00180428307 0x9b2138c00304e1 0xc04c426d8006 0xb3e001880a8133) (w 0xbe2168c0030b7d 0xc0e842f58006 0x9be001826e83a3 0x116a17bc0030fb9)) (q (w 0xc35142f98006 0xe001869085f7 0xb2c162829d05f1 0x9241298522858b) (w 0xc1612e85fa85f3 0xeda183c3a70765 0xa740c1430d87fa 0x40c434865e853b)))) (q (q (q (w 0xa7614f829c8673 0x10da1a9c4190975 0x47c0b243958832 0xb1e0e882c68763) (w 0xb1416781c704d9 0xb1640283ca84db 0xe52167c713008d 0x4b41e043958856)) (q (w 0x100c20243b7882a 0xf2e2628490878b 0x9b21f4c5410c81 0x1044107426d81e2) (w 0x9b6116826c87e7 0xfd6081810502c9 0x1da21fbc5d50ed1 0x2a445043f9851e))) (q (q (w 0x10160c582668153 0x6ca20ac1f703f2 0x4ce099815b0a1e 0x56e11a822f0cf1) (w 0x12c2221c421041d 0x10842254447893e 0x19a41f286c28893 0x125e40c879c88b7)) (q (w 0x126636583e10d85 0xf9e33683e70dbd 0x75a25bc5e103ad 0xf20ebc77f0e16) (w 0xf3a01ec0ad007e 0x1f84109403f858a 0xa72162c45308a2 0x4d41d843cd879a))))) (q (q (q (q (w 0xf6c36843b1845a 0xb6422144d98daa 0x112619584488887 0x2312273c40d0305) (w 0x35c30244218842 0x145624f84b28a1f 0x12f425c82870c95 0x1466385873a850f)) (q (w 0x7d2260c4c11155 0x35c3b941f5821a 0xa2c2d481f68a4f 0xf641e8453383be) (w 0x150e23587ca87a3 0x2ba073c0e7017d 0x11fc44a40af88de 0x12ae23984aa8ab7))) (q (q (w 0x203229bc4750a6d 0xf5408a456587b6 0xc36238830c822b 0xf122c1c4710fb1) (w 0xfac0a243c587d6 0x676096819c828b 0x122260c3d50981 0x13144714049818e)) (q (w 0x12d425084e68b2b 0x9c613884e78962 0x109619584250895 0x238a2cbc4110601) (w 0x103c00145a98986 0xf6c1ef86728007 0x17be1c0839e8b7f 0x182e34083d70d05)))) (q (q (q (w 0x1932314c7410d89 0x1362329c64907ae 0xf8432444d99082 0x49a343c6570ce3) (w 0x131424441278ed6 0x1a6e24f81948d23 0x1ca351c22f0919 0x20e2296c49f0a5a)) (q (w 0x5c40ed46ad893e 0x1aee03685c483b7 0x2272364c06d0ed9 0x11d438746d38a82) (w 0x1b9e26388e28dbb 0x1f22375c1df0e89 0xbd2091c2970246 0x149444946ef862a))) (q (q (w 0x74c11982c28e1f 0x8cc08d82088e27 0x5c40ba82a48e57 0x1cbe29586dc854b) (w 0x117425882bb0e9d 0x1cd646c81f28577 0xbb2273c2d109cd 0x8cc10447418656)) (q (w 0x1d16081810704ea 0x1ca3afc3290735 0x1cac426476580c6 0x11960ca846504ea) (w 0x8ea351c47b0d45 0x11ec1d481950576 0x75a15dc3cb08ba 0x1ecc31b41d78252))))))) (q (q (q (q (q (q (w 0x836196820c8753 0x9d41e684cb0e25 0xf3612a8836865b 0x1ac21f4c3e90bc1) (w 0x14a2261c4c30996 0x198a389c1c509c6 0x1d9c39b47738516 0x1d9e12b814e8e6f)) (q (w 0x15aa2dec5bd0909 0x1a6432e84810042 0x33c14787668ef3 0x1df61bf82f48ecf) (w 0x1de63bc87838706 0x1e2e03f80850ad5 0x1e3e3bc834d0d8d 0x1aac3cec22f091d))) (q (q (w 0x1dc23d3c48101ca 0xa0c33786ab02a2 0x8841128231045e 0x16641e383bf0242) (w 0x19741b8886b0bb6 0x1b6c3c5856b03da 0xfb416982dd05be 0x5463d3848107de)) (q (w 0x54440088990ad5 0x1de4363878f0dd2 0x8bc3f241518d32 0xe061c0839c878f) (w 0xe6c24f83330329 0x15ae0bf809c87df 0x1aae083810908d1 0x12d22b5c0090ad5)))) (q (q (q (w 0xfba13cc40d04f2 0x1b6e26683ef86fe 0xd0a13ec22704f9 0x17dc2a2477985ae) (w 0x1334004807301e2 0xbdc400800a8f17 0x9f43c586db1132 0xe0c3af427d8db6)) (q (w 0xce419684648ebf 0xbd219cc4cd094a 0x9b4039865d0706 0x1b6c26683390f16) (w 0xe0c3bc426d84fa 0xcc219cc48104fb 0xe1404343318706 0x119623e87310686))) (q (q (w 0xfbc36dc75f05e9 0x11741a44779899a 0x21403f800a8f17 0x1e9e13180ae8f1f) (w 0xeba3dbc4dd0969 0x176c2c585990296 0x7fc20987210bb2 0x52e1fe8471074e)) (q (w 0x1f1a0fac26103e9 0x23340e7472188da 0x73e39085cf08da 0x1bf43ba86410909) (w 0x21722a5c5470a96 0x95406947218646 0x1efe12b80d28f73 0xf3a3e3c47b0e99))))) (q (q (q (q (w 0x11f416e81050212 0xb542a9851e8f97 0x22ac2b282a9030a 0x42408288148553) (w 0x125431c84ba85ab 0x15e41be456588d6 0xb5616e82d48af3 0x1c00482d7083d)) (q (w 0xe241c585448f9f 0x1f7629780fc8fb3 0x52a245c70b0915 0x9d41d447df87b2) (w 0x222430a47e18c6e 0x24145828f0b66 0xa0c0828007020e 0x1f9618886368fc7))) (q (q (w 0x180a3f4c34d0ed9 0xb4c1ea840b0f02 0xd6c2c083430b6a 0x5fc00380090946) (w 0x1aac32f83fd08e2 0xd3432d84790afa 0x162251c0070012 0x16d40df87818826)) (q (w 0x20cc1e485850ae6 0x1e44043831b0e9a 0xd0c24f87d90a8a 0x11e43e786ab0692) (w 0x128c08480070012 0x128e00380090fd2 0xf061e08749077d 0x70c0b380390b8d)))) (q (q (q (w 0x40c0038009035e 0x134c38f4749820a 0x238c05185b48e3f 0x171411785b309a6) (w 0x191438f8573046a 0x124400480070946 0x15f4251864509a6 0x2042248c0070012)) (q (w 0x10a401f471f81da 0x11dc0bc8109020a 0xea40388280807f 0x5fe31b817f02e6) (w 0x8ac2b9808b0b65 0xfc2da817f046e 0x1c00484910b0a 0x10da045c1f10cbe))) (q (q (w 0xf542098495059e 0xa0c446417f87fa 0x8c410e81310e16 0x6ec00a85c908f6) (w 0x1c6402385b3032e 0x12540be827702fe 0xf5432881150826 0x18cc12b803f0b6a)) (q (w 0x2424885851166 0x197c04585c5000e 0x1f9201fc0070012 0x22e003825704ba) (w 0x1a4201fc03f0c91 0x191401f84c50576 0x1d24299417d8946 0x5f423a82310b66)))))) (q (q (q (w 0x213412382030b8a 0x16140b984290afa 0xf2c00380090922 0x128c322803f098a) (w 0x17942368648807f 0x5fe123884c82fb 0x35c0b9842902fa 0xfc3b683db0b9a)) (q (w 0x21320cbc0070012 0x80c0b2421d82e6 0x874081c1050206 0x65c0d781bf0c66) (w 0xb7409b41978852 0x1f8c15785470e16 0x173406b81050d56 0x4de003800908fa))) (q (q (w 0x10a40cb864d02fe 0x1de431f417f82e6 0x5fe251864502fe 0x1c1425e88210c99) (w 0x12cc22e84930fc6 0x12142dc870b081e 0x10a42be868708da 0x161401f876d02e6)) (q (w 0x128c322817f099a 0x18ca0b9c009000e 0x5f40d781bf0206 0x91c09b85b507b6) (w 0x13342c280d702e6 0x1db4251864502fe 0x2400385cd007e 0x207))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,51177630859696522518938014279056539652),(1,9335133460876657705117),(6,1139540463197888669),(9,206716307046501),(12,1108012517093875847),(16,16510599303),(17,16510148743),(18,747680011046158471),(21,12147499049),(24,19948751844240868136501252),(30,386578382959305066761281567925472439017489),(31,16711442545),(33,539804727765074379426411643015),(34,389300641935207681905832873525591345864708),(35,14020088513050473963580),(36,389300641935232441916208542080267184160785),(38,1819512527936544812),(39,1396183508611162134),(40,37783211921949166332772384),(41,210013231210558),(43,4219251282054889275498432847478918),(44,495449289687171103),(46,136905707937973),(47,14094708639879789994006),(48,1396183508611162150),(53,255035295425001063863829135382),(59,170428463505427),(61,262463237744594295481530769412),(69,89618586804285),(71,1491011),(73,1715907196182986784),(76,8301931153959421190294),(77,232751467765222564116929134614),(79,175926223011871),(80,115466288269738199998799927),(81,463926290647785513),(84,708130115659372115451963482134),(87,1387175209710575669),(88,1441187619047702557),(89,933444573054567718107344601165),(94,1441187618913443871),(95,123709018079391),(96,1441220604597764125),(100,13289054343),(105,436884902009806879),(109,13208377720165559099433),(110,106389051217826614903808017),(113,13134568226422339837993),(115,123709018071197),(116,89071113396358),(124,1607853794032148542),(125,10551960984264655495182),(126,1711436584387518493),(127,37783433390982034291671069),(128,37783433336941040001228877),(129,1139510222467072113),(135,17614319690372888063741565640026431525),(138,13245325257006199382081),(142,9445872479811457687720),(143,12081004709),(145,1396146124611772457),(146,1112492474403037348),(147,15385071003414905135145),(149,15503966358),(151,421967749342159459622661963987299036446724),(152,262460819745340580137078677510),(153,402913099930024543022337191212044221743110),(160,8523224525002509566087),(161,819750800968704134),(162,279807395833728110513388732462),(163,1400688211173105726),(165,37783101295548812942360617),(167,309521886338974364513270726688),(168,876598),(170,37783101291024319976538160),(172,13208422760010325221414),(173,1121502422502916148),(176,111225787599531549473415248),(183,1806001728584532012),(187,1387177409069375541),(192,14020088509751603486811),(193,102266259734690),(195,2150158270771006118243477641109550),(196,14942340134597927993410),(199,107598678058756990325727277),(202,140754468946160),(205,86441664311034065799340054),(206,108210298305266000844955695),(208,1396146124410445839),(209,1441187618577842208),(210,128452426897000134244352014),(216,131957436293326),(217,14610330271413866733609),(224,14020088509751603191861),(228,109411876782108),(231,4612231013362907783228),(232,1085473625552068770),(234,13577312602189103489072),(235,124825760307802113051123753),(236,1720442134777831503),(237,6641620596288465977480),(243,36574286196931570010931217),(245,9076667383459068944534),(247,837769598330101906),(249,169328817643556),(250,93091900318791571029205033),(254,37783101322570959992520752),(255,1720443784716410974),(256,114852565098911131977130029),(262,127007485730952),(263,130857387475110),(267,14610298741271156064322),(269,855785096552431766),(271,74356059178275094828253334),(273,210015110283326),(287,11806425149670295044141),(293,16510476447),(300,37783101291024319976439840),(307,307041168638452088749129302044),(308,307041168527758110209454997532),(310,139103321989303),(311,76473450290564718738555040),(312,9445872508947844579485),(316,1153060609002578093),(318,16510623951),(319,11806479210458210877493),(323,7748182557097831983063236356874284),(324,226507516444776),(326,1720442135247331383),(330,1108018014988132518),(334,869299743725289634),(337,14094352912690812010558),(338,105015575683230),(340,275402812260123011133085732112412365508595191921360902),(342,210013029621815),(346,1157564208629153856),(347,1387137825308483613),(352,108202919607636518030991401),(354,35365138975855109248172054),(355,633898145016045481903791554720),(356,9482765963555997745204),(358,9076622340864584368191),(360,1139516821281816738),(362,15973802147),(370,16846143623),(376,15053020595190753755202),(378,1786062),(379,1786055),(380,14905446628856040955950),(381,15101280465),(382,1121531559292968993),(384,13208364209366676987945),(385,15385070996816426278924),(386,6198808639032118452264),(387,13134604255219493412900),(390,13134644792564009181220),(392,12147802140),(396,3137893),(400,1884387),(403,136905372786881),(406,76473450290564168848580770),(407,544992733543456821),(408,1153045213557817489),(412,15101190327),(415,218259098591250),(421,197370458308712),(425,1720442135448633391),(426,4612122919272450531357),(430,131957436039345),(431,15100797063),(436,1589822349669490710),(448,1013430326641557663),(451,1116968032187777040),(458,115465993126336620609208367),(459,1116972981131608104),(464,15503769750),(465,132506252222621),(472,58337423115481537070858409),(474,13289054358),(475,108203030288100962167349295),(480,108210888628098510292271182),(481,11474771087354705494054),(482,309519165997544756919495245870),(483,136905372475575),(486,11806208975238309601309),(488,1603338098971156521),(489,563016480854884414),(499,8855473075661977755750),(500,1724942982874325014),(503,140754468741339),(505,127006881923183),(506,101166882300067),(507,1616854395545960510),(508,14093821435703147896863),(514,307041168638452088749129244700),(517,13134604257418583793765),(519,16108069036),(522,51177793143744241923801632083303317532),(527,1139545959480574086),(528,1108018014988288207),(530,1153054009650970799),(531,131957436039342),(533,210014908588079),(536,136350113390712),(537,871543943833138935718927015968),(545,132506654990502),(547,140754468692156),(548,1153054011261837488),(557,1008898683628757088),(559,10872905862),(561,4169428086951623770150),(562,8523409180833837367430),(581,15237573616966830579743),(587,131952670613609),(588,1080987063992262752),(593,10939670625),(597,14020088513049064284205),(599,4464634540573453582367),(603,130577196896100666317717542),(608,287236245327382478658266857508),(609,1157564208629350464),(620,131956831363177),(623,123159933730912),(624,170427993604127),(625,1751958533056086060),(626,1787965337157812228),(627,9445872508949119746210),(628,1823994134176776196),(629,262470492037476332793527459884),(630,210023566000190),(631,15385147571205036277813),(632,3547445),(633,2398324455052759318560),(634,549495783079452719),(635,3318031),(636,15503851656),(639,3514649),(640,3547417),(642,3318043),(643,3547421),(644,13959757895),(645,3514655),(646,3547423),(647,1008892084880941089),(648,170982246301758),(650,139104060399804),(651,3481897),(652,1860053722622074935),(653,1769972931565568044),(654,14352044320389790793794),(655,1783483730447679532),(656,14499618272979467206722),(657,1819512527466643500),(658,1842030525603495980),(659,34155880939183128199897117),(662,76473634906643484990931100),(663,3121461),(666,14056905430107817418788),(667,1387164214124494853),(669,240188780772685948737334542358),(672,3547447),(673,1711436585998581852),(674,14631420067),(677,11843354688055209811990),(679,3547457),(680,3187015),(681,3252551),(683,3252569),(684,3318087),(685,1085494518957400239),(686,15385134060406556999730),(687,1860038327513047062),(688,122608432701504),(689,3318105),(690,563016481257619518),(691,139104933036273),(692,277330608654923736974124138512),(693,89620802142363),(694,1013431975908991133),(696,15234908294),(697,92368775725096),(699,3837377684773578096676),(700,262472306053458110236139733022),(702,9798991972),(703,74357461319984127709347974),(704,1892574),(705,14020088513050473963612),(706,105562915258432),(709,3416421),(710,3449189),(711,3481957),(712,2924825),(714,139104932913377),(715,13208945173718607781929),(716,3449191),(717,3481959),(719,12148031622),(720,138548264091772),(721,140754200043701),(724,139104932995303),(725,3481969),(726,131951194325104),(727,13134644792564009197669),(728,15237560107816880586802),(729,100065357119542),(730,126453636186214),(731,123155101302880),(734,209465086214248),(735,1080956277666685031),(738,98965845491764),(739,80274013601808),(741,287221736446443471758726299680),(742,85771705958428),(746,3137895),(747,886458763938104537795170590758),(751,1396151622304178198),(753,14631420004),(757,1139547611432755384),(759,1153045214363123871),(763,140752589545632),(769,1612350795918647366),(773,1035926878462746676),(777,871539107576435612249766371343),(788,1035951067718557792),(792,14899536007),(794,14899290247),(796,210564597842024),(798,15503991003),(800,1396180210076278806),(801,16980582641),(803,2150128559605231334346751075393563),(805,33551491928950896100589612),(807,262470492037476332793191841836),(809,126454776930409),(810,92369513922600),(812,1121497473627242550),(814,14899667091),(824,89618318762089),(835,131952335069289),(840,139104933036257),(845,140754468864219),(849,140754200043703),(854,1139548711078707320),(859,1035927977974374454),(860,1724914395572043808),(861,98966583689268),(864,2941237),(868,136349979033720),(873,170982246170686),(877,17181712602),(878,1387164214124494889),(883,139104932913345),(885,1396151622304178207),(886,131957436063918),(887,16040804561),(891,11806208974138932191261),(892,1720443783440949279),(893,287236245327382479208023081040),(894,3383607),(895,1720443783642275871),(896,3416445),(897,14056855885013754445856),(898,1720442135448969278),(899,4612194980714644938793),(900,1396149973036736534),(901,3383679),(902,3137917),(903,277332120402588641210264829996),(904,15101190294),(905,277330607474187983474303238160),(906,2535603292889062664220725840937040),(907,1157562001754161216),(908,13208364209916567396422),(909,3137913),(910,3121473),(911,1153045213625196703),(912,111225344864159682825822285),(913,140753663434974),(914,309514329740872984489537830943),(915,16711999672),(916,176479804309566),(917,7121289988699581685929),(918,227057339318366),(919,1855538575371026473),(920,1892502),(921,210015110414430),(922,196266852524068),(923,257522055946651341265842806816),(924,14899470471),(925,1720442134173589559),(926,1720443783441031223),(927,3137857),(928,132505044304008),(929,132506252263560),(930,1139516820744904867),(931,846779546632364200),(933,13909394532861196697679),(935,140753663434912),(936,1387175209375014948),(937,139104999669869),(938,3023207),(939,1396149973036711967),(940,16711614647),(941,210014103388211),(942,175926222913567),(943,17181712591),(944,13355991186),(945,1153060609606557877),(946,12080873623),(947,37783433390988081605550111),(948,1720437186975481918),(949,3416373),(950,136349240836216),(951,16510083207),(952,4058707070319363227680),(953,819747495520755752),(954,3449209),(955,36574286156377732686512160),(956,16980385985),(957,299616552525263421529548652561),(958,15101321422),(959,3383655),(960,4169428084750654242847),(961,1843423),(962,210013029646387),(963,1892375),(964,36574175471425634928410672),(965,16845947030),(966,11437445230550093045801),(967,12282249367),(968,86871217586206),(969,828762948696850582),(970,8892199939422498898056),(971,11437445230550092947487),(972,4612235510911798231069),(973,563003283292438557),(974,136905708019895),(975,11400650854583918886972),(976,37783433390979285176983588),(977,11806353092076122857501),(978,4279937392065435312160),(979,11363757365882650009629),(980,1711436585662906428),(981,1711436585663037500),(982,16712081601),(983,1396151622304153638),(984,1720443784716410942),(985,103366442524835),(986,257511175503540295367743766536),(987,76473708756679523212722364),(988,436884901539864605),(989,3137847),(990,1441187618913255455),(991,563003284097769503),(992,34156139369260885760835601),(993,11363716799950899028004),(994,139102919057565),(995,139104932602039),(996,1396149973036736550),(997,1892515),(998,1396151622304178214),(1000,1139545960823349426),(1001,1387199402724466738),(1002,1080963974516547638),(1003,13208337187768711651407),(1005,35061247124809994111172640),(1006,1391681010844213277),(1007,4612194981816908365865),(1008,1139516820946182196),(1009,135250869493823),(1011,1153045213557817503),(1013,105563586043937),(1014,37783211921949166198513696),(1015,309520072839564499570479824976),(1016,1396146124611698710),(1019,1720442135448969310),(1022,135255031406790),(1023,135255031505094),(1024,13289054355),(1025,1117025213370474616),(1033,14093821435703349223455),(1035,123709756588182),(1037,1711436585461653564),(1038,13208364209916567396390),(1039,127007552766087),(1040,1892447),(1041,1711436585663029340),(1043,16980582593),(1046,9297978754048064987190),(1047,2097401),(1048,2039992),(1049,16711606441),(1053,36574286156377732552065055),(1054,1080990366486618164),(1055,309521584107501446456997568541),(1057,810733703222796349),(1058,16912425077),(1059,12080586869),(1063,1711436585461653596),(1064,136351724003448),(1065,16510402707),(1066,37783101282017120587423776),(1067,138550747259004),(1068,1396146124343336982),(1069,15503966406),(1071,131956026753136),(1078,135254829883551),(1079,108202698242201285109932073),(1080,1720435537305067551),(1081,135804585992346),(1082,19647332235249081641074710),(1084,136354408423544),(1085,136351724068984),(1088,1441220604597854240),(1090,99517077700648),(1091,100067705274396),(1094,210014103388219),(1100,1499271),(1105,136352730701944),(1106,114362498031751),(1107,132504439890055),(1108,197370525368382),(1109,107598678099293235598630948),(1110,1400688210098970655),(1111,563003283426557983),(1115,37782510779023035134590998),(1118,4464634542775094517858),(1121,123709957578897),(1124,15101190304),(1125,15973802210),(1129,1153060609606557853),(1132,2924853),(1134,16510476438),(1135,16711925910),(1137,17181909223),(1138,1387177408733831221),(1141,170427993727007),(1142,16712081633),(1145,16711925895),(1149,136905708413153)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2652847,get4 s2652847 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2652847 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x91c24a80470c91 0x11ac24285bb0e02 0x10a408186870cbe 0x1c004803f0eda) (w 0x5ce16e8464826f 0x16e43bf80db0c91 0x1a1c32f846b090a 0x15cc0b985b50206)) (q (w 0x1ecc11385b30466 0x128c322803f0eda 0x2400381370852 0x15f41fe81ce826f) (w 0x1c004803f0eda 0x197c12e84290d0e 0x161401f876d0206 0x2400385cd026e))) (q (q (w 0x70c07082b28207 0xfc338876c826f 0x40a0b9c0070012 0x104c0b0410380e2) (w 0xc7c2c085b50afa 0x13c43d385f901ce 0x18541c285c10b56 0x12142e1854111d6)) (q (w 0x5cc08185c508de 0x128c322803f0eda 0x197a0b0c0070012 0x128c32281610ef2) (w 0x20c150822482c3 0x54154417d8902 0x1ec4301881d0536 0x109c16a85b50826)))) (q (q (q (w 0x162c32881791192 0x16ac2dc870b0efe 0x4140be87910b82 0x3c41fe81c1020e) (w 0x15f402382630bf2 0x11bc24285bb0e02 0xfc3b6849502e6 0x197c08185c50852)) (q (w 0x1c0b085b304da 0x41625186450012 0xe407788c900ad 0x17e42e38633066a) (w 0xf343bd81af037e 0x2d406784af051e 0x153c251864502f2 0x5cc2c284850b86))) (q (q (w 0x41408185c508de 0x1c004803f0eda 0xcd407580be80af 0x19140f385c7016b) (w 0x11bc0b985850946 0x1db408281030b8a 0x18540038009007e 0x12042d9403f80ae)) (q (w 0x1c004828b0fc6 0x1c0828585007e 0x11e41a1403f8012 0x2fe01f800a80af) (w 0x3be1ed84130ac9 0x40e0ef825710e9 0xf3c1e481ab084d 0x41e2a983c0820b))))) (q (q (q (q (w 0x12da0b0c3dd03ad 0x5ce29e85410b36 0x15fa0bcc4770209 0xe54327417d88ee) (w 0xdb41b2825104ca 0x65e1c1802082ff 0x12a20d5c37f0041 0x70629283c504ca)) (q (w 0x150c3a5817f008d 0x16ec38083fd092a 0x17042d585b90e16 0x73e09487f082ff) (w 0x172a0ebc389068d 0xd120f3c47304ae 0x1ff210ec3170636 0x15da115c47d05c6))) (q (q (w 0x98c0f94251874e 0x946089825084cb 0x21ca136c37f068d 0x196136837f00ca) (w 0x9de0ef80d70fb5 0xa0612e84730516 0x1963b2806500e5 0x1dc2150c3e30d01)) (q (w 0x70c07084110516 0xe40ae85e7041e 0x8c433c82390cf6 0x1bb2154c2dd1062) (w 0x7c107835d03b6 0xbb41898063017e 0x1a0c39882dd0552 0x10a41b8868107aa)))) (q (q (q (w 0x237c031800a8577 0xb5631b82cf91e6 0xb5415d82a10cc1 0x55614581548543) (w 0x14215dc8a90601 0x1c342c142e3851e 0x19e218bc4950df2 0x151c107855f0432)) (q (w 0xddc02c82b10822 0x1a3210cc075051e 0x126c3fb435d904e 0x15542a98521042e) (w 0xefc1698348842f 0x41e083851e872b 0x150409480610575 0xd22030c3010b3a))) (q (q (w 0xd1c1c482bb85ee 0x11ec1e5c0830753 0x86439843cd8476 0x1a342ca82dd0cfe) (w 0x1a4433f4219819e 0x1c2c10c86831026 0x33c14782b10a8e 0x1a240df83cd0c32)) (q (w 0x1a3411d847b0ace 0x20c41ae867b0cc2 0xc3c3238268879b 0x3ec05b860303ca) (w 0x166415787210eae 0x151c2d285410a1a 0x17842ed81bb036a 0x21c402c83770abe)))))) (q (q (q (q (q (w 0xa2c342867d00f2 0x1661ea841301ca 0x1dbc07dc07d0b89 0x59a134c4790752) (w 0x145409e840f0326 0xc4c1c680630016 0x86415482ed035e 0x1a0c16e85810e62)) (q (w 0x190c344863700b2 0x157c2a382af048e 0x9a430c807906ee 0x20c441986790516) (w 0x11e4348867f01ca 0xd7433d83cd0d1a 0x157c2a340598d02 0x4ac04080e88327))) (q (q (w 0x15042cc85d681d3 0x86614c87968257 0x9a623c827d05e9 0x15b430c42a98c7a) (w 0x153c06085fd0eba 0x7fc0fe85e1063e 0xf74214883d00b2 0x7f633081bf0d06)) (q (w 0x16ac21c831f0ad9 0xf74214883d0bba 0x186433081bf0d06 0x20c04c834486bb) (w 0x266141828b0cf2 0x16404c835d0f61 0x1ea204cc6190d06 0x1144201857906ca)))) (q (q (q (w 0x20c1ca843703aa 0x19e43bf87010b56 0x5542a385490a9a 0x2642fe88430182) (w 0xe3c342867d0c32 0x10a441e847900b2 0x19840df868307ba 0xa3c12c409983fa)) (q (w 0x1640df8099019e 0x122204cc6610d06 0x21b20aac47909a6 0xf5420541fd8902) (w 0xb74301868284b3 0x1344244435d85a6 0xd2404080fa86cb 0xf740a5868081f7))) (q (q (w 0x52e34180590d12 0x1a0418b80fb0c31 0x56c02c814b05ba 0xd9434482390cc2) (w 0x186207dc68b08f2 0x52e09488af0ede 0x11640a9814d0765 0x14042c58757011a)) (q (w 0x1bfc2f085d90a82 0x1864457829901a2 0x1a0403a808108e2 0x52c34182e70692) (w 0xdac2fe806d0b8a 0x3ea068c47900b2 0x8e433080d11042 0x176a0a5c68b02b6))))) (q (q (q (q (w 0x4ae25d85e10256 0x536162807511bd 0x13ac2d581b9086d 0x1fbc25383230ba2) (w 0xa4414b83c5029a 0x1a2441e83dd0256 0x52c341812906ca 0x3ec1b8837306ea)) (q (w 0x56c330847901a2 0x1254342867d0472 0x1a2a068c68b00b2 0xf02068c0d11062) (w 0x1dfc38580fb842e 0x3440aa867e8297 0x18f417a40d18d16 0x182c0a9c22b029b))) (q (q (w 0x6e61ad846882ab 0x19e0318067068e 0x5561a681550cfd 0x159210bc3770e49) (w 0xc9406e42c58532 0xc5e21f84b281bb 0x12fa192c6390ed1 0xbd21adc377051e)) (q (w 0xfba1b2c3890716 0x1a2a1b9c67f0592 0xdd6252805902aa 0x19fa1cac2d3077d) (w 0x12041a143b3869a 0x13e027828c879b 0x1c2c1e686790516 0xa241a280750dfa)))) (q (q (q (w 0x164345884706ea 0xd72144c371094a 0x1a041ba82890696 0x129402c868b108e) (w 0xd2e24083ca8513 0x1c2c25f828f0c32 0x211c1ba84850b72 0x129402c868b0512)) (q (w 0x121438d84be86bb 0xa241ae86790516 0x164345884706ea 0x1e1c2af4289894a) (w 0x16e433c8289107a 0x211c2148375090a 0xd7625280590d16 0xb741ae837110b5))) (q (q (w 0xd762148289107a 0x10a414487311079 0x1fc04280be8513 0xa261ae828906eb) (w 0xecc14487790cf5 0xa2625280590d16 0x1641aec34d0d15 0xdcc36d43b3894a)) (q (w 0xecc33f82890592 0xb2617383a08513 0x12040f6807f0441 0xb7c02b835c86e7) (w 0xa641b286188743 0xdc4345815507a6 0x1a341a4834508f2 0x226433c82df0512))))))) (q (q (q (q (q (q (w 0x19fc3a1883c8767 0xa640aa83a10aca 0x11e423e83410d16 0x19e416f82890d1a) (w 0x20430c80171132 0x5541e943a18766 0xd3c309804a82ab 0x158c04b82ef06ae)) (q (w 0x66c29184f70a0a 0x2e405b825d04b6 0xabc158888100ee 0x17842a385410a1a) (w 0x33c39e855f06d2 0xa640aa80d10cf6 0x3c144868d0d0a 0x186403a88990cf2))) (q (q (w 0x841b883b30102 0xa641e9404b8742 0x5563aa8434816f 0x120c06882a909b5) (w 0x66e02c84a5105e 0x84422c82a1077d 0x17842ed85410b32 0x20cc33c828b051a)) (q (w 0x237c04c82d300ea 0x1a2433d849500ae 0x20bc24180d109b6 0x1a0c41e8059094a) (w 0xdfc13440998336 0x120c06884db0132 0x2664178059094a 0xa3c07f86bb0bf9)))) (q (q (q (w 0x125402583650c32 0x19fc24180d10cf6 0x11c44178099099e 0xd7416a80590d02) (w 0x17f402586ba80b3 0x26600280728097 0x1c42068c45f06c1 0x16433f82f50eca)) (q (w 0x294032419b814a 0x12c02c867f0336 0x16623587aa8097 0x180a032c78f0e61) (w 0x16b20cdc3f90baa 0xfc32b4269817e 0x5060428140807f 0xf9a079c0f30661))) (q (q (w 0xe140fe42898b7e 0x9ce139872a83fb 0xf22150c7450659 0x132c27342d588ee) (w 0x7d623981f485df 0xec2196c3ed0e1d 0xf64128433182e2 0xd5e239876684a3)) (q (w 0xf20bfc3e102fd 0xf5c36c403d818e 0x6343e140c78dc6 0x13c4235826100b2) (w 0x6362dd87010b86 0xf140e0836f0a85 0x15d4178849508d6 0xf4436241c18a3a))))) (q (q (q (q (w 0xe1407442618d86 0x64e0c987bc81d3 0xbc6239826303ed 0x90e12182410421) (w 0x35c14586b90519 0xdbe11b872686bb 0xe8614787290f79 0x166c2a085dd009d)) (q (w 0xb3a1d8c28b0b3a 0x68a1d9c7830cbe 0x1820e1c0e10386 0x1c5c41740618826) (w 0x14e43b586dc877f 0xf2638b8488878b 0x1e4a1e6c1bd0f69 0xa6402f43e183d2))) (q (q (w 0xb6e16d82ec80bf 0x11b41eb83a71179 0x10240c7805887cf 0x22920c7c7010b16) (w 0x79443a43f985c2 0x24c100424d849a 0x24e238825b036e 0x6de26a80ed0e9d)) (q (w 0x742100c4cb058d 0xb1e0e982750e8e 0x2be2c984f1015d 0x168221ac2750095) (w 0x884011843980de 0x89c0f4848110ae 0x65c17a42218d42 0xcd417641978356)))) (q (q (q (w 0x234013802f0be6 0x1b8c3cb853f09fe 0x31414c819708fa 0xb7c308862f00f2) (w 0xd34367807106be 0x6ae21c86770442 0x1bd4110c2351061 0x1dac47241ab8356)) (q (w 0x95c2ef853908a3 0xe2c1c485e288bf 0x1246037858488cb 0xb2e13a82c70595) (w 0x1a8a110c2210095 0xdfc42f449b89a6 0x134c251c5f7073e 0x12de03682688953))) (q (q (w 0x1b7436a44cf8ede 0x139e339869d03be 0x1bf447584cf0c55 0x1e6430684e70a56) (w 0x8bc243869d03be 0x20c426386f3092a 0x88425486cb105e 0x121c11c8830890f)) (q (w 0x12a629a84a6890f 0x12aa243c7ad090d 0x23aa0fac1f50a5e 0x1f7413244ab915a) (w 0x8be117875884cb 0x11e441882bf0911 0xd7c13442bf890e 0x1834475862b00da)))))) (q (q (q (q (q (w 0xcbc2e182630a82 0xd34365846f090a 0xfbc3af885e890f 0x121c37944cf899a) (w 0x13641a686cb099e 0x139e39c84b6890f 0x1074096819d0349 0x217a0cec2970342)) (q (w 0x1bc20d0c3ef0bee 0x18aa0d2c2bf090e 0x14ac37e88eb01d2 0x3c425140e9807e) (w 0x1bcc07482f10c1a 0x1be2074c1df099e 0x18aa14bc8eb0f76 0x13343798297070a))) (q (q (w 0x3a6074858106e2 0x844121819f0809 0xd34365419f8426 0xafc37881a501d2) (w 0x68626681a081d3 0x3a4025806f04d1 0x4040208302834b 0x192c274836d080e)) (q (w 0xde436a818f0a46 0x4b41dd83bd03ca 0x1dc10886f90976 0x16e42a0870b09c2) (w 0x1af437285c30b76 0x125414c807908d6 0x10426c84848083 0x106235800f0dbe)))) (q (q (q (w 0x106020847d032d 0x1bcc31580710c1a 0x69402581a106be 0x40615f86f101d2) (w 0x1bcc037804104d1 0x3c4306804b099e 0x3a408080ed0c56 0x1bc2020c2bf0de2)) (q (w 0x3a636582bf069a 0x1fc13440418082 0x9b417b40f1810a 0x120407883b50203) (w 0x10602080e90d3a 0x98c02cc5bd00b1 0x9b417a40e988de 0x63e24083390f1e))) (q (q (w 0x120403f81011001 0x15141bf87228203 0x12040c781a184fa 0x4720c7c04109aa) (w 0x132c11382a104ea 0x18c04285b6823b 0x89c139821e834b 0xdc41a341e983d2)) (q (w 0x7a422d83d3043f 0x69424081eb0506 0x12c0c7834d0d9e 0x476020804b023a) (w 0x132c14e840d0969 0xd3432241a58082 0x7a416881a483d3 0x1020d2c18f053e))))) (q (q (q (q (w 0xcdc02a41eb85de 0x112c11280bb003a 0x4fc2248467035a 0x15623f855b0846) (w 0x226417b88530b6d 0x63c1a684810a5a 0x154190811d03e2 0x7ac0e5817b0402)) (q (w 0x15602084cb034a 0xd3403688990b6d 0x6961a686c28177 0x1560c780bb00a9) (w 0x7cc298858f04c1 0x6941a686690226 0xb7410740bb848e 0xb4405d8423027e))) (q (q (w 0x4740208055031e 0x15416881cb0662 0x7a4020811d03e2 0xecc3674055831e) (w 0xee411c86588177 0x186c208835a827f 0x2fc09e876f041e 0xb7427d870b10a6)) (q (w 0x14540d8820e834b 0x34c05f8247027a 0xbd41c4861b10a6 0x23401382ed0626) (w 0xb742c08075034a 0x11dc072869d0e62 0x12c09f868f0d26 0x136c4198727046e)))) (q (q (q (w 0xbd20d2c13f11c6 0xcd417682d90702 0x4dc2f480eb0072 0xd5c2e9861b0a9e) (w 0x1a541fe84951036 0x8dc02582570d3a 0x1654350813f0d1e 0x3ae3938833034a)) (q (w 0x17fc023871d0181 0x1b405f4047905a 0x13c40f186dc8183 0x38c0d9859309ca) (w 0x4cc18f802d0876 0x169c060800f07f2 0x49c2f485ff0a26 0x1c1c3e08263049e))) (q (q (w 0x1a6404783b90226 0x1a541fe866307c6 0x3c0ad84da801f 0x238c34e84a501d6) (w 0x1c4023400f871e 0x1a3c11d81bf092a 0x238c007869309a6 0x198c34e8695094a)) (q (w 0xac11d400f81d6 0x238c34984c7005b 0x1a8407586630b2a 0x204164400f801e) (w 0x3e0078726808f 0x192071c0710095 0x12a007c00f007e 0x95429340eb8056)))))))) (q (q (q (q (q (q (q (w 0x1a4c32280648267 0x17602e804a827f 0x3c23b88fb027d 0x56e19582f4827f) (w 0x110c0ae802d0cc5 0x4fc0ad84f905ea 0x3c2478429057e 0x221c025402d88ee)) (q (w 0x186c14787bf01fe 0x4fc2c0802d0712 0xafc347869508e2 0xb600784950852) (w 0x3c01685a90d41 0xb639f8222801f 0x3e00787cb00c9 0xc3209fc2390e4d))) (q (q (w 0x56e08986dd11b2 0xbb20d2c2850499 0x1cea0d8c20f0dde 0x177a0f1c371089e) (w 0xdc403a84bf0f76 0x7a614583430692 0x11dc16e820f0822 0x136c24441eb801e)) (q (w 0x6600c881e8403 0x10ec1d78323021d 0xab40a2844f08aa 0x162c2d580530e76) (w 0xfb420c84170e16 0x1dc42a385490a9a 0x6fc105808f0562 0xc1433b40538516)))) (q (q (q (w 0xbb400b8730821f 0x83a112c2e10447 0x11dc19d843d0046 0x229c42a86ca844f) (w 0x19a412e8225044e 0x114c279422585c2 0x162c10783ad0242 0x68c0b88549084e)) (q (w 0xf8c1d283fb081e 0x1b2c08284b3037e 0x89405d8567093e 0x1c436182e10c0a) (w 0x3c179800b0406 0x1a94322806f11c6 0x19a423b848f046a 0x5c0d8410586de))) (q (q (w 0x5c623b87310046 0x6c600b801f0361 0x1bc2db810502e1 0x35c0388604820b) (w 0x1a942db82e1020a 0x11dc247823500de 0x5c623b82fc820b 0x8d41b7802b0cc9)) (q (w 0x2a2101c477091e 0xe6437b85e10a1a 0x10441b48547097e 0x185c10787730abe) (w 0x1dbc011807506e2 0xac2fd87310b02 0x82c18f820300e2 0x11dc0b8836f001e))))) (q (q (q (q (w 0x5f2015c1050446 0xdbc037802b0ae2 0x54c16e800f0416 0x43c332402b8096) (w 0x43e12a8276820b 0x12fc01182e707e5 0x11dc16783710016 0x17840b8c5a9007e)) (q (w 0xa2c3d7817d8a82 0x1b4015800f03be 0x23ac14c817c8407 0x1abc06080470c3a) (w 0x16a4015800f0406 0x6a40ed417d80da 0xb84176820f0dda 0x1c9c11d8269006e))) (q (q (w 0x3c105817d0242 0x1b42d4802b03e2 0x1b9c3f5417d8dce 0x76e1e288ea8353) (w 0xe94216842f0759 0x484465858909e6 0x7ac1b884110abe 0x1cc42c081e900ea)) (q (w 0xa2c087860d0392 0x6a40ef84770772 0xac2d4847502fa 0x3740184203801e) (w 0x23405c80a90022 0x142c04881f70a6e 0x14fc04d876b09fe 0x1c241b4861d0a72)))) (q (q (q (w 0x1d41b885610292 0x1c9c39885810476 0x77c0f8820b011e 0x16a4357800f08ea) (w 0x158416740dd8056 0x180406e82990c3a 0x3c0d486e70406 0x3760be85a9007e)) (q (w 0x17840bec54111d5 0x11c0b886210353 0x43c30280c100da 0x131438b86cb0516) (w 0x3c23a80dd11c6 0x11e2d484a50056 0x37647184c50d85 0x21d406082550c0d))) (q (q (w 0x7ac11d8075027a 0x39414587270e62 0x77c10586d50d4e 0x3742d4802b03e2) (w 0x11e023800f0dce 0xf3c0ae843d05d9 0xc9c11d82dd05aa 0xac0f8800f0416)) (q (w 0x5e423b848f11c6 0x642bf40dd85ba 0x136c16a813f062a 0x238c06e842105b2) (w 0x11c007820b08ee 0xd0c1c480868033 0xa5c31040dd8e62 0x8c2f082a282e3)))))) (q (q (q (q (q (w 0xa64031800b0a82 0x3c1c4862f11d6 0xd0c1b880470056 0xf8c0ab417988ee) (w 0x19dc28b82bf0226 0x9c0ae853d0476 0x83c17688eb0242 0x92c18d83130c5e)) (q (w 0x82c36c817905ea 0x11c007802b03e2 0xb741a18731091e 0x214c043404788ee) (w 0x82c179824b0362 0x11dc16e8731001e 0x56e1f1815a82af 0x187409f82bf0c2e))) (q (q (w 0x2c311802303d6 0xbd41c4829700c6 0xd0c1b8804702ae 0x77c23b82dd0e62) (w 0x64084800f0056 0x8dc025400f8552 0xae12b80e28033 0x10dc2ac81850099)) (q (w 0x16ac1e087b11156 0x17443eb870b0b1a 0x213c38a85c90b9e 0xff42098115074e) (w 0x51a023c49507aa 0x40a026c8eb0532 0x4dc2f441038516 0xbec16d41098d3a)))) (q (q (q (w 0xe9c37d411585ea 0x1f541ea841308e2 0x4de34e86970d2a 0x1c542e483230295) (w 0x104c1fe83d50b06 0x3ea09fc495074e 0x4fc1b3839302aa 0xf541d381ff03b2)) (q (w 0x3ee20983fd092a 0x7fc2ec858b04b1 0x45c260413f87fa 0x15920a3c1bb0802) (w 0x127c068414b8512 0x1f9c2f782f482ab 0x1da2076c4d301da 0xa642d1804b0352))) (q (q (w 0x19cc007866d06e2 0x3b430b84d30f5a 0x134c1cd849b0cc6 0x122c2c441578652) (w 0x19dc1fe847104b2 0x55c17a866b0d36 0x1eb4339800f0cda 0x198c076861709a6)) (q (w 0xf542d740ed8936 0x3c336866b02af 0x3ec386884e82bb 0x162c0ae417988e2) (w 0x19ac23880fb0bb2 0x3c336866f0cce 0x1eb433980ed0cd2 0x3ee0d4887081db))))) (q (q (q (q (w 0x3b607688270ced 0x57626a877d0e45 0xb5c17686350075 0xccc0ae80f30706) (w 0xd34334403b89aa 0x3b433a803b01e7 0x3b41a686748077 0x2264080857282bb)) (q (w 0x17ea0c2c15d0cd2 0x125c009817f00da 0x19cc33786670cd6 0xec2b980ed0cea) (w 0x19b4209814a82ff 0x54c33980ed0cea 0xec1af86170532 0x614331815d0cd2))) (q (q (w 0x1de433b403b82fe 0x3b433a80f30076 0x4c2af85b88077 0x1e3c33584970cc6) (w 0xd0c1a4837100ea 0xec33284290c66 0x185c12380bc82a7 0x15cc1fd87390966)) (q (w 0x1994031866b07ce 0x1d41a0854b0076 0x19dc144866308ba 0x11f433684130296) (w 0x54c24087730852 0x19aa0a5c03b0cca 0x1da42ed87750026 0xa240a5834506e2)))) (q (q (q (w 0x120423e87730cda 0xec332842902a6 0x11e407883488297 0x3c60a586750852) (w 0xeb43b880a90865 0x2c406b86170cd2 0x65c1d383d50c82 0x150428685fb0ede)) (q (w 0x178403888850cd6 0x1da42a385890096 0x1dcc1b4855f03d2 0x1d420980f10cc6) (w 0x15c336834906e2 0x52c33a800f08f2 0xee01d866505a6 0x16e42a0870b009d))) (q (q (w 0x412027c28b0b86 0xae33284a50056 0xb2038c47309dd 0xe2430b809f051e) (w 0x237c46e837105ea 0x2a623c80ed0cca 0x27c14783770059 0x198c081804a805b)) (q (w 0x185c0408083110a 0x3940548075005a 0x19dc076802b0cca 0x95c23987ec8057) (w 0x27e2658278805b 0x5aa054c3e50025 0x12a058c167040a 0x7c40f740d78236))))))) (q (q (q (q (q (q (w 0x416104804a81e3 0x1ca08dc26b0095 0x1bc025407383e2 0x52e119804a80df) (w 0x8ea0a9c2290095 0x7c411e415d83e2 0x47e0f8811e82ff 0x12a0c2c2070095)) (q (w 0xc4402541a9910a 0x7be3b1804a83d7 0x12a101c59f0095 0x7c43b24125824a) (w 0x2660f88098840b 0x12a0f8c3e10095 0x124402542078596 0x88e21c804a8413))) (q (q (w 0x12a112c2c70095 0x2c402541ab8356 0xe9c20983c08097 0x84c091807a8163) (w 0xa44097407b83be 0x1f24148807a8247 0x13ca03dc111021a 0x61a086c12d036a)) (q (w 0x10dc0c082410856 0x16ec38080590e96 0x1ccc2b285c10b56 0x121405985b90e16) (w 0x702088c49508d6 0xdec2bc82930536 0x114018412d86f2 0x23405c825f0022)))) (q (q (q (w 0x3f2008c53703ee 0x79a018c36b0e06 0xa2c0ef814f0756 0x1aa412b849508e2) (w 0x1b4303404587ae 0x31c02286a70502 0xe740aa84d50186 0x2c1bf806f0e46)) (q (w 0x1adc32982df05ee 0x11619984f905da 0x1e430380e70c45 0x11ac145810f08be) (w 0x188c1b88296818f 0x1a9c26a871f0736 0x197434a80c7818e 0x192416786d700de))) (q (q (w 0x188c022883a825f 0x181c1af863504ba 0x1a5406380e30afa 0x1b5c422839d0186) (w 0x13543538649059e 0x1c8c26486d9025e 0x22642be40458666 0x132436c812f008a)) (q (w 0x178a022c3330e46 0x116022838306fe 0x40444c80bf031d 0x20ec045800a817f) (w 0x31e067847107ae 0x168426481a10015 0x9a4476876d018e 0x15f43c885b50b0a))))) (q (q (q (q (w 0x2fc44c848103fa 0x120413e814d0202 0x30c08186a8817f 0xccc391839d09aa) (w 0x2fc31e869706fe 0x72427386248187 0x150438480e90532 0x1b7c1fe80130b86)) (q (w 0x1d437180c309b2 0x1ffc1a3820302aa 0xb3c37086d1032e 0x18f434b837f0c9a) (w 0xdec0a240c3817e 0x7943c28353075a 0x1c2c108845708b2 0x16ec2dc85410b16))) (q (q (w 0x136436f80130b86 0x1d0c14c86d108da 0xb7c312834500ea 0x1174068835f0c6a) (w 0x193416786e10186 0xd4431e837f0d2e 0xbb2061c0bf011e 0xb5c03185b50c6a)) (q (w 0x1c4419483830456 0x31c06182f4818f 0x31e10283468187 0x1c4400480d105e9) (w 0x34622e820500e6 0x31e1af8371018e 0x88c145825d0eed 0x1324104846d07ae)))) (q (q (q (w 0x23b439181b70eda 0x171c13485b301aa 0x31c03781eb0afa 0x30c05f835f016a) (w 0x20fc11140c786e2 0x1bc0f587910412 0x40e16f88a68203 0x1db423683d70201)) (q (w 0x132407a81030b66 0x23b4391839d09aa 0x30c05f8333008a 0x11603780c706e2) (w 0x2c42a8856f069d 0x40620983d50762 0x1de437a80f902ad 0xdec14c81010d62))) (q (q (w 0x1b5c34f86f10c5a 0xb7c1a28075071e 0x2c207cc37104d2 0x16e4290877f0aaa) (w 0xf9c24283eb07fe 0x4061bd83790163 0x40431783fd07cd 0x1b6420982c48203)) (q (w 0x10442281010c46 0x4061dc84d90ef2 0x13c24283e90141 0x1a9c36a84130532) (w 0x2861dc84d90c46 0x91c12e84b30de5 0x1abc30680c50eee 0xdec1bc82990162)))))) (q (q (q (q (q (w 0x3161f383fb08da 0x18743158413009d 0x4040508013018a 0xd1403a82e5011e) (w 0x13641b8826905be 0x11b4058404f8772 0x1a7430d837b06f2 0x3e426c804f0d2a)) (q (w 0x1bc022803f059e 0x30c1dc80bf011e 0x21a01fc0c706e2 0x264068834700c6) (w 0x2fc1b880c7007e 0x21c13682ba807f 0xdfc1b04045832e 0x2c388856b0a8a))) (q (q (w 0x13e022845d010e 0xb7c388881705e9 0x135408180f4810f 0x2661998723073a) (w 0xe6c1cf833501e9 0x6bc3c440a189ae 0x18bc0d582990096 0x2dc36c404b827e)) (q (w 0x12e422804b0c46 0x136402581370d41 0x4fa025c0410772 0x12c36b86f508e2) (w 0x2841768041063e 0x5d4122840f0966 0xd8408a404b813a 0x5c00f80990096)))) (q (q (q (w 0x13c16f80870682 0x11422e847900e6 0x12e01f80c3017e 0xbd41bf80d1068d) (w 0x1403780630e22 0xa2c1e98222800b 0x6dc39182090992 0x15f413485b307ae)) (q (w 0x2fc23c80d10eda 0xe141af803f0186 0x1dda01fc0050096 0x8243f183d70116) (w 0x6dc06a84710eda 0x9a42e3822311da 0x7ac101841f0afa 0x9f405a835f0186))) (q (q (w 0x14025803f00e6 0x18ac0ab8266800b 0x90c0c586270c46 0x6743a888eb0bbe) (w 0x15042e081df065e 0x16ec2c585c309e2 0x136424285b90efe 0x42201fc46f0772)) (q (w 0x34259868f048e 0xf9c0ab83fb0d42 0x162c01f86950d3a 0x12142e185bb0a9e) (w 0xee426c846f014a 0x151c0e186b0801b 0x23ac37a86fd0ef2 0x1bc431685f1009a))))) (q (q (q (q (w 0x230c22e800d0d3e 0xd7c04380750682 0x30c00280e308f2 0x21c00b8743017e) (w 0x6bc1fa400d85be 0x9443c884af0c66 0xf5c073817f0b0a 0x11d419983a303be)) (q (w 0x9a42d9800b0eda 0x2fc23c800d0afa 0x1403680e30186 0x9a419980e6801b) (w 0x1b40068197008a 0x1aba002c0bf000a 0x15ec1be400d8082 0x16c425e8359067e))) (q (q (w 0x1c2c02f403f8e16 0x1062e185b90a82 0x1160ef825510e9 0x85a025c28b00c1) (w 0x166c0ac404d8196 0x104c027c53d0256 0x1e32030c28b0f9a 0x1bd2027c129009e)) (q (w 0x1407940638f36 0xd940aa82f4810f 0x11e4319824b0ede 0x17ea04cc0870cea) (w 0x199432a81a90f72 0x19a4043867501da 0x27604c8617000a 0x19cc01d819b0cd5)))) (q (q (q (w 0x1994007866d0ace 0xdc404c861701da 0x19d423c809d0042 0x14334403b810e) (w 0x21c33a803b0056 0xee23d805c8057 0xf0200ac0150261 0x12ec28d84550aaa)) (q (w 0x113c28c405d911a 0x6d400a40878a8e 0x2660b6802a802b 0xb0204ec4cb040d) (w 0x104c1ee81ff0baa 0x2c63b083488143 0xaa05ac1690055 0xe2426f40bf8f2a))) (q (q (w 0x55417b40c38716 0x1ab425840c585be 0x32e3698708818f 0x33e07280cf0c41) (w 0x17b2068c0e50a1d 0x101c1f340e781ca 0x3ce419802a81db 0xe3207ac0c50685)) (q (w 0x142db40f9888e 0x190c3b68101869a 0x28c075410384d2 0x3943d241098afa) (w 0x134400c863f04ae 0x20cc2d9882f1062 0x2c00285b704d2 0x18fc04581f2822b))))))))) (q (q (q (q (q (q (q (q (w 0x18ec2c983c709e2 0x3ac08483d10226 0x9a423881150056 0x16d42be80050b6e) (w 0x2c080865b001e 0x22c321865e8117 0x2c080865b04d2 0x40624082cc8117)) (q (w 0x30a081c1030b41 0x38407340c3870a 0x39e3f0822481c3 0x12a2084c475028d) (w 0x734015411588e2 0x35e06b802a8257 0xaa097c1c70055 0x8c4015413183a6))) (q (q (w 0x4fe11c802a826f 0xaa0a2c22d0055 0xe401541478296 0xce019802a8073) (w 0xaa01bc0370055 0x4d4015414b82a6 0x4f609e802a826b 0xaa09dc13b0055)) (q (w 0x4e4015414d82be 0x6600c802a8273 0xaa0a7c1650055 0x5ac015415382c6) (w 0xae0b3802a82ab 0x5720a1c1490285 0x1f8c00541498292 0x1fb2005c10300a2)))) (q (q (q (w 0x64247405184ae 0x56621587128207 0x5360a683730115 0x1aca05fc145017d) (w 0x57600682bf0c86 0x1c620afc49f11a5 0x226436441638836 0x23ac0b3c69f02cb)) (q (w 0x1ee430785e10a82 0x5ae036808a82d3 0x49a0b6c075043d 0x544096412787fa) (w 0x3bc0ff80b30532 0x1c2c2dd87010826 0x2ce24a84850b72 0xdc422a83950689))) (q (q (w 0x1c2419284bb00ea 0x1dfc2e185410532 0x11bc24285b90e16 0x94c11f40ef8826) (w 0x2004042808a825b 0x1bf42dc80a88303 0x61e03686048153 0xe42f680cd0119)) (q (w 0x13fc05482ed004e 0x1d431088eb0a7e 0x20404540a98d26 0x1b0c0c080a900fa) (w 0x170c27887508153 0x44c1f2846d090a 0x4f436240cd8d86 0x5fc1f3819102a6))))) (q (q (q (q (w 0x32401b83fb081e 0x1b43b080c10f6e 0x95412b86050d9e 0x91c3228483054e) (w 0xd120bfc34d0d96 0x23ac03a86210186 0x12142e18541033e 0x29406080c90d26)) (q (w 0x6061a686c708de 0xd1447580c30c41 0x12142e18541040a 0x22a0c5c34d08de) (w 0x62c34988991002 0x5fc24c86cb0302 0x3020bfc34d0216 0x1b14093820f027a))) (q (q (w 0x121420884130b76 0x1b1c35a846f0222 0xd34361834d07fa 0x49e1a684290932) (w 0x1e3c06181710d25 0x18a4398858106e2 0x18820c0c34d0c8a 0x30c349818b816e)) (q (w 0xdc439886450f1e 0x6e417b418f8b02 0x16dc1a4832103da 0x19143c78065068e) (w 0x1a4c0c8c8990902 0xfa0cec34d032f 0xfe36386b50246 0xfc03b833d09d5)))) (q (q (q (w 0x157447580ed02c6 0x1ad424a84f5031a 0x1d4408c834d0d8e 0x15040ef85b90efe) (w 0x16ec2e184f1074e 0x20c201fc46d090a 0x83a076c20b0292 0xd22091c2e1027a)) (q (w 0x28209ec2df002e 0x2041b8834905a6 0x1a92040c47911e6 0x11740f740a18442) (w 0xbcc195804282c7 0x1dbc07c80f7054a 0x22c0b180f5027a 0x274073806f0586))) (q (q (w 0x10e32280e3086a 0x843b783710315 0x27603785b68043 0x262010c6cf0042) (w 0x113417584450b2e 0x61402c81d107f6 0x1dfc23682470236 0xc1a02cc0130b72)) (q (w 0x8402c81250216 0x1b3c00985bb0b16 0xee431486450086 0x1b0c236811d0d26) (w 0x30c0c540598d96 0x8640a9409986e2 0x1ce431a86310c42 0x42c08282bd0132)))))) (q (q (q (q (q (w 0x15042c5809d060e 0x842e185bb08c2 0x16415a80130d9e 0x47434983b90c52) (w 0x1b2c361846d0d4a 0x16da010c0a10d9a 0x16639c834500fa 0x1884169807d8186)) (q (w 0x15043bf84e110de 0x18a400985c30b72 0x4a436183a70772 0x4743498021028e) (w 0x8605086cd0d4a 0x1504385875b0ead 0x39e14c85c30b72 0x121422785110c81))) (q (q (w 0x39e14c807901ce 0x30c32287390405 0xf6c20980e70c42 0x1b34010819701cf) (w 0xdd408e40218142 0x188402080128143 0x10a406186c30932 0x1cc403a800f0d9a)) (q (w 0x50a020c58106e2 0x110c22481b1034e 0x10c07c814705e6 0x160416e82b5086a) (w 0x28434980410d96 0x3c36686a50e62 0x372021c0210d8a 0x55426f803700de)))) (q (q (q (w 0x4c42708121052a 0x17841f28541028e 0x10c36786f9016e 0xb7423e80c30c42) (w 0x1b2c361858106e2 0x1cc405086930082 0x1b1400786cd0d4a 0x57c10240218042)) (q (w 0x12f424a86cf056a 0xa6447585410bc2 0xdc439886a50d26 0x63a021c6210b02) (w 0x10c02a86cf0302 0x2a419580c309be 0x1b3439882dd0b02 0x843528429057e))) (q (q (w 0x1b34105819c8087 0x188202ac429057e 0x4c02c85c302fa 0x164404640598132) (w 0xfec06a80750816 0x112c2268605043a 0x16436782b500da 0xdc01c85b70bda)) (q (w 0xbdc19582ed004e 0x4c4361847509be 0x18a402a8693019a 0xafc36680430d8a) (w 0x28601086a50852 0xfec12380af0815 0xad424f84ad0962 0xb4c02c40a988ea))))) (q (q (q (q (w 0x28405486cf007e 0x1b1431480550d26 0xafc36186cd0086 0xfe01086a50852) (w 0x139c27887a70c09 0x121404c86210b86 0x11bc35a83db0166 0x30c0b840438d96)) (q (w 0x10c362858106e2 0x12641fe80e88087 0xb7409386050d86 0x20c0eb40558d96) (w 0x1b141ed80b30c42 0x10c349848100aa 0x10e23786cb0d6a 0x18840bf80c30189))) (q (q (w 0x150427888eb03f2 0x170c0ef80cd065e 0x12640c880130d26 0x11bc02186cf0d86) (w 0x4fc24740138c8a 0x130412781b28087 0x11cc1fe81130e0e 0xf2402180558d86)) (q (w 0x11e42ab86c50826 0x4c366834f001e 0x1b2c01086a50d8e 0x155c02a4013807e) (w 0x1b141a780430826 0x156363800f0906 0x104c09382dd0d89 0xff407481110c0a)))) (q (q (q (w 0x1b1c35a86c30932 0x11e402a40598d96 0x15636580590d9a 0x1504385805f032d) (w 0x126424285c30b72 0x18841b8807508de 0x16612588dd0686 0xf6c077807d0c41)) (q (w 0x11f424086c50d26 0xbdc1df86cd00b2 0x1b2c009805509be 0x4e01086a5007e) (w 0x55405a812b023d 0xbdc3a040218276 0xfdc301403f89be 0xd2446f82d306e2))) (q (q (w 0x6fc035405588f2 0xcdc284886e80b3 0x6f429e85ed0b36 0x4a41ec806b042a) (w 0x1a4c145848f0032 0xe9c23c80130076 0x123202fc00f0d8a 0x1b2c26d80590032)) (q (w 0x3c36282a700be 0x4c01d86930516 0xf0c176405988f2 0x4a41ec8337042a) (w 0x123c244801909b6 0xa9c1d3805901c2 0x1a4c145800f0d8a 0x1b0c23c80130076))))))) (q (q (q (q (q (q (w 0x1b0c025810280b3 0x1b1402c86430d96 0x4c01d8693001e 0xfc365405988f2) (w 0x3c36280130096 0x1e431081d70d86 0xec349805900ea 0xf9a01dc4790206)) (q (w 0x91c01f849f0ea6 0x1b0c314846d0eee 0x34414580e70d96 0xee401d86cd0026) (w 0x127c18b80f88097 0x13e4123803f0656 0x1d436586210326 0x1cc402083710186))) (q (q (w 0x1a4c02586c50b02 0xfe00980d10322 0x18a404583e50245 0x1ddc208806f0d86) (w 0x1254235825d06ba 0x1814068803f0d9e 0x1b340c886930516 0xee07180130076)) (q (w 0x1c2c46f81e30fb5 0xabc43a854700ea 0xec0ef80130516 0xbe42b1834e807f) (w 0x1b3c32186cb021a 0x4c363803f04ae 0x3c362803b03be 0xedc02e403f8d9a)))) (q (q (q (w 0xaac36183d503aa 0x1da4227845503ee 0x1b2c209812d0e0a 0x17840bb86cf0c86) (w 0x1dac2cd85ab0a8e 0x14e429e86fd0a82 0x1b1401f80890e12 0xa2c36386cd001e)) (q (w 0xfe01d81df0026 0x1b3c3e282f700f9 0x22406780d108be 0x1212020c03b0026) (w 0x1c2437e85b90c52 0x1604062834500ea 0x11bc009828b0c8a 0x18a2025c03f0076))) (q (q (w 0x16dc20880cd0246 0x17840368485097e 0x157c2a086050b72 0x188403c86eb008a) (w 0xa2c02583710186 0xfc01d846f0026 0x6043bb404b8082 0x10402586cf04ae)) (q (w 0xec145803f08de 0xb3a01dc1970026 0xd2201fc6450186 0x1812020c47905d2) (w 0x1884147804502d6 0x1a4c00980cf00ea 0x16dc01f804100fe 0x11601d8479027a))))) (q (q (q (q (w 0x11a41b885e109d9 0x1e5c19080570a82 0x1a4c022810305d2 0xa3c020807f00d2) (w 0x4f42db803f0c42 0x4c00784790d8a 0x9540c3403f8076 0x33401c80e10f4a)) (q (w 0x11bc009803b0b6e 0x65c01f86cd013a 0x17b407083cc8073 0xdc01a812907be) (w 0x1b1406486930516 0xe400b82c90036 0x9c009803f0d9a 0x4ec0aa40178076))) (q (q (w 0xf7409480608037 0xdc09c80be806b 0x4e404281f08073 0x1c045403b8296) (w 0xd3400b40078012 0xfb414681508013 0x4d4168403f87e2 0x77408087848083)) (q (w 0x145421f80c6808b 0x91c025c8030656 0x1a7c23a87a505da 0x1b5c03683970ec2) (w 0x39402bc00702ca 0x1d41b880ca80b3 0x124c3c582e50516 0x1b40ca87610d3e)))) (q (q (q (w 0x1c37880c102ca 0xa9c02c805d89ba 0x17e3218059871e 0x3c40ba817b0005) (w 0xbb418982f50fa2 0x4f407982df0642 0x3c167816b00da 0x1c02c805f08f2)) (q (w 0x21e406288a28007 0x183c3dc862d00b3 0xbdc451405f800e 0x1b841ea86d680c3) (w 0x17e001805e80d3 0x237417a832100cd 0x1e92033c20500e6 0x1ae36a869d08ea))) (q (q (w 0x9543d180870f49 0x3c23c806680e7 0xe001805f00fb 0x39423982570f49) (w 0x1fe44c816a80bf 0xdac307805f02cd 0x80202fc0030dea 0xc153838f08f2)) (q (w 0x11442ec408380be 0x1dbc04540878e76 0x11e42ff861b00da 0x3cc1b880870113) (w 0x1c24a8257059e 0x21e02f836b0f7e 0x110429587d30055 0x8c03a82ed0abe)))))) (q (q (q (q (q (w 0x1d840458349027a 0x77c039861100da 0xdc436c86a108ea 0x11e4167882f01e6) (w 0x21c015c00701ca 0xe001805f0106 0x1a7c240806d0161 0x10c439886e10146)) (q (w 0x183c36b80d30c5a 0xf4202fc00704ae 0xa1a039c1130e6a 0x12541e880930632) (w 0x20e312861f0c46 0x20c125838905e9 0x3c16783710f7e 0x17c072800708f2))) (q (q (w 0xc1b5836706c6 0x77c2af872e80bf 0x1cc436b869f00ea 0x183c001837102ca) (w 0x20e37085810dc2 0x59436b80a30d3d 0x20e001860f0106 0x294043c2050e61)) (q (w 0x1b8403986d68127 0xc04182550126 0x394029869680e7 0xf8c00780c11132) (w 0x95406f873680a7 0x1b441f180530c12 0x1b7c0df82cf06e2 0xc029c007001e)))) (q (q (q (w 0x17c371864300e6 0x222041c073001e 0x6fc01a87811132 0x1b54051869c806b) (w 0x12dc01a88990113 0x1cc001807d014a 0x1c2c02240358106 0xf4404280230b12)) (q (w 0xdc404586a104a2 0x11e4167806d0146 0x1cc01a8643000e 0xe041800300be) (w 0x1cc01a86430db1 0x1cc03e800300be 0xd600280168007 0x1fc03e40038006))) (q (q (w 0x12ac3b7861c808b 0x11e435286b30d1e 0x1b40458045057e 0x190c001842900fa) (w 0x1a3c07d861c808b 0x1aa420988990ede 0x11e400786a50d5e 0xc03e816b104e)) (q (w 0x4fc2f5405f808a 0x162c0ab86a680e7 0xb3c1b887f70bb2 0x1acc35786a9092a) (w 0x20e003800f0006 0x21635087df0d29 0x1b7a049c899096d 0x20431140898112))))) (q (q (q (q (w 0x77c07d82510db2 0x56a040c413010a 0x1b8c368869703be 0x3c04980890102) (w 0x1f425b82cf06e2 0x4c022805f000e 0x20c23c80430006 0x19a009c04500be)) (q (w 0xa64065404580ca 0x1c240804480bf 0x18b403a805e808b 0x31c3b7831d004a) (w 0x1b24172813d0046 0x9ec0b2869f0722 0x1ac4469849308ba 0x1f1403040238006))) (q (q (w 0x1dac24e8414804b 0x3ec29c80cb0832 0x77c47580790532 0x18b41bb81650d3e) (w 0x29425286e9004a 0x1b3401184c30de2 0xe36b84750006 0x7da011c00700b1)) (q (w 0x14e404d876b014e 0x77c47580790532 0x116022869e804b 0x8c3168377004a) (w 0x11d4001860f01b2 0xe00986cd0dae 0x4ec0108373072d 0x9621887308043)))) (q (q (q (w 0xd1202cc62d0dc2 0x21e4003806d0ec2 0x12ac0b3405f8862 0x183c02f862d00c3) (w 0xc36686f506d6 0xb3a001c0050026 0x8c3164013800e 0x1b84378841301f6)) (q (w 0x21c366804500cf 0xc0bc86d68103 0x1bc437086bf0dd2 0x21c04086f50107) (w 0xedc08340818d9a 0x19e03386cc810b 0x7c107841101f5 0x1cc416e80c10c5a))) (q (q (w 0x1b3437880670046 0x18b2033c08102ce 0x1bd404184ab004a 0x20a043c6cd00ce) (w 0x21c34f81450042 0x8636680670dea 0x13fc28580910021 0x14e429f809b0ed6)) (q (w 0x36447583770532 0x18b403c847503be 0x1b5c35f86e90046 0x183c0ef80630023) (w 0x86c02082c280c7 0xa72020c007028a 0x130c0988041013e 0x1064288007054e)))))))) (q (q (q (q (q (q (w 0x25417f803d0ad1 0xa6c05580ad03b2 0xc41aa85070e16 0x12541bb85d30b92) (w 0x21ec316826301fa 0x18c34f80410dea 0x1afc37480030dc2 0x1b3406c80210852)) (q (w 0x9601280318c1e 0x53c07b80330299 0x51409d801b04de 0x1a7a019c0070262) (w 0x1b3401280330022 0x4601080310c1e 0x5340fd81dd0281 0x4ec00d814f0216))) (q (q (w 0x13c4472869f028a 0x11cc13180fd0ba6 0x183c01880110dea 0x4601081310d9a) (w 0x1c063842504e1 0x4413d82a70986 0x239200dc0210262 0x42012c4730f3e)) (q (w 0x12ac316403180be 0x6c37a86cd0062 0x1a7c01c816a8037 0x4601080110036) (w 0x1bd200dc05d0d61 0x1b5c23a801b00a2 0x4435880e50006 0x21ec34f40218d9a)))) (q (q (q (w 0x3943dc87a50c5a 0x954018c6d708ea 0x19402386e08067 0x6c01086f50d3e) (w 0xc37880330c1e 0x11d400886b10dd2 0x6e00386cd0dae 0x1ac412a80310d99)) (q (w 0x1b400540218022 0x1fb434f84811132 0x183c02b86f504ae 0x394001801b0042) (w 0x1b5c23a80110d62 0x36c02c400b8d9a 0x14ac37e877f11d6 0x1a7c36b81df0dba))) (q (q (w 0x2c04086f102ca 0x160405186e08023 0x21ec00dc8790d3e 0xf4419640218dae) (w 0xce03c80448063 0x12e414d83090061 0xe6422b81e10f0a 0x1c2c2c382b70dba)) (q (w 0x13ec280876b0b16 0x1b5c214800309fa 0x28c022403186ee 0x17c419b84f90dc2) (w 0xc40468027005e 0x2c010862d0066 0x183c36b86cd01b2 0x1fc00d40218022))))) (q (q (q (q (w 0x1124370401b8dae 0x9c405180c70396 0x594261827b0d3e 0x9e00386d70d62) (w 0x18b401380610de9 0x4400586cd0036 0x8c37a40118042 0xc03f869f005a)) (q (w 0x1e140ed869e8037 0xa3c1bb816902ca 0x39436b801b0c5a 0x8400586cd0022) (w 0x4600381828017 0x31200dc0070ec1 0x140054007800e 0x8636086dc8017))) (q (q (w 0x14ea011c01b1145 0xec4301402786ee 0x7a402a82d300ea 0xbe20984790516) (w 0x9612b84950049 0x18aa013c299004d 0x4a018c60d0f72 0x3ec30e80138ac2)) (q (w 0x1cc35486a50826 0x136a019c479001e 0xe623c882f0086 0x3cc34740338066) (w 0x1a5201ec47900e6 0x1060a8808f02f2 0x14019803d0071 0x1d418f80268067)))) (q (q (q (w 0xd241768625004f 0x1b400d80370ede 0x182423c800f02d6 0xa2c3688475021e) (w 0x2c019800f01ca 0x1194311403d8006 0xbc0f4800701f6 0x1e005841308f2)) (q (w 0x1dbc017c0c100f9 0x1c01e404388f2 0xe400b800b0066 0x92400a40078016) (w 0x34c3c0819b08c6 0x186c0848377051e 0x104c0a880430d2a 0x1a4c00780f30d2e))) (q (q (w 0xcc003800b01e6 0x18aa003c0050016 0x1dbc1a482ed004e 0x18340b582df006e) (w 0x2c23c806b04aa 0xc00680e50416 0x1a7200ac0070d96 0x2c003801501e6)) (q (w 0x841804007800a 0x12242638148802b 0x8623c820b091e 0x73a00ac1df0029) (w 0x9e37e816102da 0x1b8c20980150db1 0x2c0068021001e 0x1dbc0604015800e)))))) (q (q (w 0x1e6c25586090c4a 0x6240b9402183be 0x7e4291840300f6 0x14ac1488823094e) (w 0x13c0fa84f50b92 0x77c2098495004e 0x4a4239820b011e 0x11e4007802107ba)) (w 0x1c0058003001a 0x15802a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,51177630859696522518938014279056539652),(1,8053825589),(2,225),(3,131949448831016),(4,1835129),(5,16643981365),(6,16107044928),(7,2040039),(8,12483674284),(9,136902083862592),(10,8854977640666478600245),(11,1835104),(12,136901613223976),(13,1630354),(17,136350113349752),(18,563000535318716469),(21,623997044323991812427758346280),(22,4612100385330925314080),(23,136898191171637),(24,72541379050628163731726389),(26,96),(27,9195020328),(29,100614374064168),(31,25636462657),(32,55010736987447444089045046),(33,136899868893237),(36,389300641935232441916208542080267184160785),(37,9335169526509799440504),(38,37782510945682611237019677),(41,75264487167586539378483241),(52,1117019159479066729),(55,1204276),(56,1878069770264739893),(59,170428463505427),(66,487303127007551872742141232024685833019436),(69,1196166),(71,1491011),(81,463926290647785513),(93,138555176222816),(94,1441187618913443871),(96,10537189489),(99,9445872512798282973304),(103,123155906043937),(107,95118829191208),(113,1286196),(117,6509985833),(118,1121501864022941737),(121,16711606312),(127,37783433390982034291671069),(138,309521886043808464728630927396),(146,1112492474402897972),(149,106114751766568),(151,106114751782952),(153,4169419059958408093725),(155,136901614297128),(159,136902151184424),(163,106115287646248),(164,864792845494951977),(169,6789194543930004275240),(170,828759099600601128),(172,7748182559818357654923888069771280),(174,136897520074816),(181,1286278),(183,1806001728584532012),(188,309519165886922851918858125378),(205,34155954888307702462160927),(209,1441187618577842208),(210,4611978784842451255318),(225,1441214007528054801),(247,1153060609606557748),(262,127007485730952),(267,37782510945682611237027871),(279,16711688375),(289,1396149423549374486),(296,463926290513543209),(306,563003283292323869),(319,11806479210458210877493),(351,16711688304),(369,37783211921949166198325279),(370,16846143623),(421,1499295),(434,1826975),(451,1116968032187777040),(459,1116972981131608104),(464,4501428928088258117663),(468,16510083222),(472,1616852743728062486),(485,16510279839),(488,1603338098971156521),(519,16108069036),(536,136350113390712),(538,139101174472756),(597,563003283426680863),(625,1751958533056086060),(632,3547445),(646,3547423),(672,3547447),(687,1860038327513047062),(692,277330608654923736974124138512),(705,14020088513050473963612),(801,16980582641),(849,140754200043703),(895,1720443783642275871),(896,3416445),(901,3383679),(907,1157562001754161216),(918,227057339318366),(920,1892502),(924,14899470471),(948,1720437186975481918),(960,4169428084750654242847),(965,16845947030),(974,136905708019895),(976,37783433390979285176983588),(980,1711436585662906428),(988,436884901539864605),(991,563003284097769503),(995,139104932602039),(1048,2039992),(1068,1396146124343336982),(1088,1441220604597854240),(1100,1499271),(1115,37782510779023035134590998),(1142,16712081633)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2652847 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x1436280a30d85 0x134c0a44021801e 0x9e23c88310912 0x1c00580150041) (w 0x1aa41178696802b 0x1f1c3534021801e 0x1622019c6d90d2a 0x9441e884570e5a)) (q (w 0xba01cc61b06ee 0x104c02180391132 0xbe0108033001a 0xce08983fd0229) (w 0x11e4019879d0d4d 0x104019c49507ba 0x86017800d0042 0x1a92017c0050d25))) (q (q (w 0xbc3518039800a 0x1b12017c0210e2e 0x1a4a01ec00f000a 0x3401e8033004e) (w 0xc00a8021005e 0x3b2006c0070016 0x10c30d4015854e 0x1a7434b81bf0f02)) (q (w 0x10c311400f801e 0x10c06085f48043 0x1e0401081331132 0x540078053037e) (w 0xd2c0b580308043 0x5400780211132 0x1e006800b000e 0x11e424484c5002d)))) (q (q (q (w 0x3c00284da801f 0x1c15384790912 0x1872003c00b001a 0x1a4a006c13f0956) (w 0x23b409b80bb004a 0x32007c8310c86 0x3cc247868f0026 0x10a415f815d08f2)) (q (w 0x1802006c00b000e 0x44c44c826502d6 0x11e424786a70292 0x34214815d057e) (w 0xafc01c800b000e 0x3600580070852 0xea2009c6430055 0x4014808d00ea))) (q (q (w 0x46408b84f102b2 0xfc34a87a10ba6 0x9424a87a91102 0x176413f82b30332) (w 0x10a4038854909fa 0x11cc079808f01ca 0x623c801304ae 0x4c01687bf0c35)) (q (w 0x3c07280f30002 0x123c1e581488003 0x3e21482bf08f2 0x18bc3dc816b0c21) (w 0x44c3d040139132 0x11cc3df84950c46 0x524007801304ae 0xafc3218479091e))))) (q (q (q (q (w 0xb8a009c0010852 0x140078621019e 0x190c05d825708e6 0xc00680010026) (w 0x42000c00b000e 0xdc04540038256 0xe0978002800f 0x6000834d0069)) (q (w 0xe82005c4310c59 0x4071400d86ee 0x4e1b5804c801f 0x10d200ac00100dd) (w 0x407540218002 0x9e00081ee804b 0x62014c0010249 0x40a340198002))) (q (q (w 0xb600080d68057 0x1bd2000c0010075 0xd8c10b402f869a 0x140c0e2809700b6) (w 0x2e4271816f0a52 0x14340d1807710b2 0x178412d85470a82 0x3fc45b81a50abe)) (q (w 0x11c41bb86ff001a 0x1b5c316828b00f2 0x1254004869f0dd2 0x12c176400d81ca) (w 0x91c00a801b072e 0xddc2af8547017a 0x1a7c378862d00f2 0x36006802f0012)))) (q (q (q (w 0x32018c34d0d61 0x3600b8031004a 0x541b287390115 0x22a006c00d0067) (w 0x60008035802a 0x5c0068039804a 0x2e41878084801b 0x17842a0850d0486)) (q (w 0xe9c3b4819b0762 0x1ba437080690826 0x183a01dc28b0dae 0x3c24a847101fe) (w 0xec10680c7005e 0x9414586d7070e 0x68c0dd81c30be2 0x151c05e824701ca))) (q (q (w 0x1a7c03c83770abe 0x137400480330c5a 0x3600b800d0852 0x3600680310d49) (w 0x360068039002d 0x9c25984cb081d 0xa401680278042 0x5400d83490f16)) (q (w 0x6b200dc02b0042 0xe34008831b025e 0x9c24f84a105ca 0x4ac01681528023) (w 0xcc00840278056 0x6c00f8027003a 0x1e00a80070116 0x102420380490ad1)))))) (q (q (q (w 0x1c0405c84a70616 0x17842ec80950a1a 0xa6437f8013116e 0x11c424a837700f2) (w 0x8a008c36b01b2 0x183c008862d002a 0x1b5c37486bf001e 0x1b34000869f0dea)) (q (w 0x1cc437f800a8023 0x5e42e486e10e16 0x3c307836b0b06 0x1afc000869f0022) (w 0x1bd424a86d70dd2 0x1b3401280090d9a 0xae40aa40018012 0x2e01580210962))) (q (w 0x2c250800302a9 0x6c0038037003e 0x1b34012802b006a 0x600680010012) (w 0x9400080191061 0x5002e 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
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
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h28 h44 h59 h63 h64 h76 h100 h106 h107 h110 h116 h122
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u105 := (R u121 (R u107 (R u106 Z2093 106) 107) 121)
  have u98 := (R (R (R (R u106 (R Z2164 u105 105) 106) u108 108) u110 110) u122 122)
  have u74 := (R (R (R (R u106 (R Z2166 u105 105) 106) u108 108) u110 110) u122 122)
  have u66 := (R u98 (R u74 (R u65 Z70 65) 74) 98)
  have u10 := (R u74 Z459 74)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have u34 := (R u98 Z1712 98)
  have u102 := (R u106 (R u100 (R u98 Z1749 98) 100) 106)
  have u114 := (R u106 (R u100 (R u98 Z1752 98) 100) 106)
  have good : Claims4 f s2652847 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R u74 Z1320 74),Z2766,Z3946⟩,⟨(R u107 Z556 107),Z1550,(R u121 (R u107 Z3041 107) 121),(R Z4042 u114 114)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1913 37),Z3439,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u85 Z1073 85),Z2412,Z3759,(R u85 Z1073 85)⟩⟩,⟨⟨(R u65 Z129 65),Z1391,Z2838,Z3972⟩,⟨(R Z669 u69 69),Z1585,(R u121 Z3138 121),Z4063⟩,⟨Z936,Z2019,Z3522,Z936⟩,⟨(R u21 Z1141 21),(R Z2486 u108 108),Z3823,(R u21 Z1141 21)⟩⟩,⟨⟨Z265,(R u21 Z1449 21),Z2905,Z3991⟩,⟨Z775,Z1653,(R u63 (R Z3237 u59 59) 63),Z4099⟩,⟨Z982,(R u107 Z2215 107),Z3579,Z982⟩,⟨Z1201,(R Z2616 u59 59),Z3862,Z1201⟩⟩,⟨⟨Z404,Z1518,(R u121 Z2938 121),Z4017⟩,⟨(R u12 Z794 12),(R u100 Z1801 100),Z3318,Z4151⟩,⟨Z1032,(R (R Z2325 u105 105) u110 110),Z3665,Z1032⟩,⟨(R u57 Z1242 57),Z2658,Z3886,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1336 u122 122),Z2771,Z3954⟩,⟨(R u44 (R u12 Z572 12) 44),Z1559,(R (R (R Z3099 u108 108) u116 116) u122 122),Z4046⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1961 37),Z3460,(R u85 (R u65 Z875 65) 85)⟩,⟨(R u21 Z1080 21),(R u107 Z2421 107),Z3775,(R u21 Z1080 21)⟩⟩,⟨⟨(R u12 Z146 12),Z1422,Z2859,Z3976⟩,⟨Z687,Z1608,(R Z3180 u64 64),Z4072⟩,⟨Z945,(R u100 Z2042 100),Z3545,Z945⟩,⟨(R u85 Z1159 85),(R (R Z2537 u97 97) u114 114),Z3828,(R u85 Z1159 85)⟩⟩,⟨⟨Z309,Z1501,Z2909,(R Z4002 u114 114)⟩,⟨Z780,Z1657,Z3304,Z4136⟩,⟨Z989,(R (R u107 (R Z2220 u105 105) 107) u108 108),Z3615,Z989⟩,⟨Z1216,(R Z2641 u116 116),Z3873,Z1216⟩⟩,⟨⟨(R u65 Z446 65),Z1525,(R (R u121 (R Z2945 u105 105) 121) u122 122),Z4025⟩,⟨Z811,(R u100 (R u98 Z1848 98) 100),Z3325,Z4156⟩,⟨(R Z1039 u116 116),Z2344,Z3689,(R Z1039 u116 116)⟩,⟨(R u121 Z1265 121),Z2700,Z3902,(R u121 Z1265 121)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z1364 u28 28) u59 59),Z2806,Z3959⟩,⟨Z619,(R u63 Z1566 63),(R (R (R Z3104 u108 108) u116 116) u122 122),Z4051⟩,⟨Z897,(R u37 Z1974 37),Z3508,Z897⟩,⟨(R u85 Z1106 85),(R u44 Z2436 44),Z3782,(R u85 Z1106 85)⟩⟩,⟨⟨(R Z164 u36 36),Z1429,Z2869,Z3981⟩,⟨Z700,(R (R Z1631 u28 28) u64 64),(R (R Z3207 u110 110) u122 122),Z4076⟩,⟨Z957,Z2046,Z3568,Z957⟩,⟨Z1187,(R Z2564 u34 34),Z3833,Z1187⟩⟩,⟨⟨Z334,Z1510,(R u57 Z2916 57),Z4007⟩,⟨(R u12 Z784 12),(R u37 (R u1 Z1678 1) 37),Z3308,(R Z4141 u114 114)⟩,⟨Z996,Z2276,Z3620,Z996⟩,⟨Z1223,(R Z2645 u116 116),Z3877,Z1223⟩⟩,⟨⟨(R u106 (R u74 Z504 74) 106),Z1536,(R u57 Z2951 57),Z4029⟩,⟨Z819,(R u37 (R Z1888 u5 5) 37),Z3339,Z4162⟩,⟨(R u85 Z1060 85),Z2382,Z3727,(R u85 Z1060 85)⟩,⟨Z1288,(R u37 (R u21 Z2720 21) 37),Z3915,Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1375,(R u63 Z2815 63),Z3964⟩,⟨Z648,(R u63 Z1572 63),(R u57 Z3112 57),Z4059⟩,⟨Z903,(R u101 Z1997 101),Z3515,Z903⟩,⟨(R u21 Z1131 21),(R Z2459 u64 64),Z3787,(R u21 Z1131 21)⟩⟩,⟨⟨(R u100 Z186 100),Z1438,(R Z2884 u64 64),Z3985⟩,⟨Z749,Z1641,(R (R u63 (R Z3232 u59 59) 63) u64 64),Z4089⟩,⟨Z970,Z2057,Z3574,Z970⟩,⟨Z1195,Z2594,Z3858,Z1195⟩⟩,⟨⟨Z353,Z1514,(R u57 Z2927 57),Z4011⟩,⟨(R u12 Z790 12),(R u100 Z1797 100),(R Z3313 u127 127),(R Z4146 u114 114)⟩,⟨(R Z1014 u28 28),(R u37 Z2287 37),Z3649,(R Z1014 u28 28)⟩,⟨Z1229,Z2651,Z3882,Z1229⟩⟩,⟨⟨(R u12 Z518 12),Z1541,(R u121 (R u107 Z3028 107) 121),Z4034⟩,⟨Z830,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102),Z3390,Z830⟩,⟨(R u85 Z1065 85),(R u63 Z2398 63),Z3752,(R u85 Z1065 85)⟩,⟨(R (R Z1312 u10 10) u28 28),(R u101 (R u85 Z2746 85) 101),Z3942,(R (R Z1312 u10 10) u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u74 Z1326 74),Z2767,Z3947⟩,⟨(R u107 Z557 107),Z1553,Z3052,Z4043⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1931 u34 34),Z3446,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u107 Z2413 107),Z3762,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u65 Z130 65),Z1392,Z2839,(R Z3973 u114 114)⟩,⟨(R Z670 u69 69),(R Z1603 u127 127),(R Z3155 u127 127),Z4065⟩,⟨Z941,Z2025,Z3524,Z941⟩,⟨(R u21 Z1143 21),(R (R Z2487 u108 108) u110 110),Z3825,(R u21 Z1143 21)⟩⟩,⟨⟨(R (R (R Z298 u66 66) u69 69) u102 102),(R u21 Z1452 21),(R Z2906 u116 116),Z3999⟩,⟨Z777,Z1654,Z3301,(R Z4133 u114 114)⟩,⟨Z983,(R (R u107 (R Z2217 u105 105) 107) u108 108),Z3602,Z983⟩,⟨Z1202,(R Z2618 u59 59),Z3864,Z1202⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z1519,(R u121 Z2939 121),Z4018⟩,⟨(R u12 Z795 12),(R u107 Z1808 107),Z3319,Z4152⟩,⟨Z1036,Z2332,Z3668,Z1036⟩,⟨(R u57 Z1245 57),Z2660,Z3898,(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97),Z1341,Z2777,Z3956⟩,⟨(R u44 (R u12 Z574 12) 44),(R u63 Z1560 63),(R (R Z3100 u116 116) u122 122),Z4047⟩,⟨Z883,(R u37 Z1962 37),Z3465,Z883⟩,⟨(R u21 Z1081 21),(R u107 Z2426 107),Z3776,(R u21 Z1081 21)⟩⟩,⟨⟨(R u12 Z149 12),Z1424,Z2862,Z3977⟩,⟨(R Z694 u10 10),Z1620,(R Z3181 u64 64),Z4073⟩,⟨Z946,(R u100 Z2043 100),Z3563,Z946⟩,⟨(R u85 Z1168 85),Z2554,Z3829,(R u85 Z1168 85)⟩⟩,⟨⟨(R Z323 u5 5),Z1503,(R Z2910 u116 116),Z4003⟩,⟨Z781,Z1658,Z3305,Z4137⟩,⟨Z990,(R u107 (R Z2222 u105 105) 107),Z3616,Z990⟩,⟨Z1217,(R Z2642 u116 116),Z3874,Z1217⟩⟩,⟨⟨(R u74 Z491 74),Z1527,(R u57 Z2947 57),(R Z4026 u114 114)⟩,⟨Z812,(R u100 (R u98 Z1857 98) 100),Z3327,Z4157⟩,⟨(R Z1040 u116 116),Z2345,Z3694,(R Z1040 u116 116)⟩,⟨(R u121 Z1268 121),(R u37 (R u21 Z2710 21) 37),Z3903,(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z1365 u28 28) u59 59),(R u63 Z2811 63),Z3961⟩,⟨Z621,(R u63 Z1569 63),Z3105,Z4056⟩,⟨Z898,(R u101 Z1986 101),Z3509,Z898⟩,⟨(R u85 Z1109 85),Z2437,Z3783,(R u85 Z1109 85)⟩⟩,⟨⟨Z173,Z1431,Z2875,Z3982⟩,⟨(R u74 Z714 74),(R (R Z1632 u28 28) u64 64),(R (R Z3209 u110 110) u122 122),Z4077⟩,⟨Z962,(R u100 Z2054 100),Z3569,Z962⟩,⟨Z1189,(R Z2565 u34 34),Z3835,Z1189⟩⟩,⟨⟨Z335,Z1511,(R u57 Z2918 57),Z4008⟩,⟨Z787,Z1765,Z3309,(R Z4143 u114 114)⟩,⟨Z999,(R u37 Z2278 37),Z3642,Z999⟩,⟨Z1226,Z2646,Z3879,Z1226⟩⟩,⟨⟨(R (R u74 (R Z506 u66 66) 74) u76 76),Z1537,(R u57 Z2953 57),Z4030⟩,⟨Z823,(R u101 Z1895 101),Z3341,Z4163⟩,⟨(R u85 Z1061 85),(R u63 Z2385 63),Z3730,(R u85 Z1061 85)⟩,⟨(R (R Z1309 u10 10) u28 28),(R u101 (R u85 Z2736 85) 101),Z3916,(R (R Z1309 u10 10) u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1388,(R u63 Z2823 63),Z3965⟩,⟨Z660,(R u63 Z1573 63),(R u63 (R u57 Z3117 57) 63),Z4060⟩,⟨Z920,(R u101 Z1998 101),Z3517,Z920⟩,⟨(R u21 Z1132 21),(R (R Z2482 u108 108) u110 110),Z3789,(R u21 Z1132 21)⟩⟩,⟨⟨(R (R Z188 u66 66) u76 76),(R Z1441 u76 76),(R Z2885 u64 64),Z3986⟩,⟨Z755,Z1644,(R (R u63 (R Z3233 u59 59) 63) u64 64),Z4092⟩,⟨Z971,(R Z2061 u102 102),Z3575,Z971⟩,⟨Z1197,Z2601,Z3859,Z1197⟩⟩,⟨⟨Z363,Z1515,(R (R u57 Z2929 57) u59 59),Z4012⟩,⟨Z791,(R u100 Z1798 100),(R Z3314 u127 127),Z4148⟩,⟨(R Z1015 u28 28),(R u101 Z2316 101),Z3651,(R Z1015 u28 28)⟩,⟨Z1230,Z2652,Z3883,Z1230⟩⟩,⟨⟨(R u12 Z520 12),Z1542,(R u121 Z3029 121),Z4035⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1907 37),Z3432,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1066 85),(R u63 Z2402 63),Z3753,(R u85 Z1066 85)⟩,⟨(R Z1313 u10 10),Z2753,Z3943,(R Z1313 u10 10)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u74 Z1328 74),Z2768,Z3952⟩,⟨(R u107 Z558 107),Z1554,(R (R (R Z3074 u28 28) u59 59) u64 64),Z4044⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1959 37),Z3447,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u21 Z1077 21),(R u107 Z2415 107),Z3763,(R u21 Z1077 21)⟩⟩,⟨⟨Z139,Z1393,Z2842,Z3974⟩,⟨Z671,(R Z1605 u127 127),Z3158,Z4070⟩,⟨Z943,Z2031,Z3525,Z943⟩,⟨Z1154,Z2488,Z3826,Z1154⟩⟩,⟨⟨Z305,(R u85 Z1481 85),(R Z2907 u116 116),Z4000⟩,⟨(R u12 Z778 12),Z1655,Z3302,Z4134⟩,⟨Z984,(R (R u107 (R Z2218 u105 105) 107) u108 108),Z3613,Z984⟩,⟨Z1205,(R Z2619 u59 59),Z3866,Z1205⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z1520,(R u121 Z2941 121),Z4019⟩,⟨(R u12 Z796 12),(R u107 Z1809 107),Z3321,Z4154⟩,⟨(R Z1037 u116 116),Z2339,Z3670,(R Z1037 u116 116)⟩,⟨(R u57 Z1248 57),Z2662,Z3899,(R u57 Z1248 57)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1358,Z2794,Z3957⟩,⟨(R (R u12 (R Z586 u10 10) 12) u28 28),(R u63 Z1562 63),(R (R Z3101 u108 108) u122 122),Z4048⟩,⟨Z894,(R u37 Z1970 37),Z3467,Z894⟩,⟨(R u21 Z1083 21),(R Z2432 u127 127),Z3778,(R u21 Z1083 21)⟩⟩,⟨⟨(R u12 Z155 12),Z1425,Z2863,Z3978⟩,⟨(R Z697 u10 10),(R (R Z1628 u28 28) u64 64),(R (R Z3205 u110 110) u122 122),Z4074⟩,⟨Z954,(R u100 Z2044 100),Z3564,Z954⟩,⟨Z1180,(R Z2562 u34 34),Z3830,Z1180⟩⟩,⟨⟨Z331,Z1504,(R Z2911 u116 116),Z4004⟩,⟨(R u12 Z782 12),(R u37 (R u1 Z1672 1) 37),Z3306,Z4138⟩,⟨Z992,(R u44 (R u12 Z2242 12) 44),Z3617,Z992⟩,⟨Z1219,(R Z2643 u116 116),Z3875,Z1219⟩⟩,⟨⟨(R u106 (R u74 Z492 74) 106),Z1529,(R u57 Z2948 57),Z4027⟩,⟨Z813,(R (R (R u100 Z1869 100) u108 108) u116 116),Z3328,Z4158⟩,⟨(R Z1041 u116 116),Z2349,Z3701,(R Z1041 u116 116)⟩,⟨(R u121 Z1277 121),(R u37 (R u21 Z2716 21) 37),Z3909,(R u121 Z1277 121)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z1366 u28 28) u59 59),Z2813,Z3962⟩,⟨Z622,Z1570,(R u63 (R u57 Z3106 57) 63),(R Z4057 u114 114)⟩,⟨Z899,(R u101 Z1987 101),Z3510,Z899⟩,⟨(R u85 Z1111 85),(R u44 Z2440 44),Z3784,(R u85 Z1111 85)⟩⟩,⟨⟨(R u100 Z174 100),Z1433,(R Z2880 u64 64),Z3983⟩,⟨Z724,Z1634,(R (R Z3210 u110 110) u122 122),Z4085⟩,⟨Z967,(R u100 Z2055 100),Z3570,Z967⟩,⟨Z1191,(R Z2566 u34 34),Z3841,Z1191⟩⟩,⟨⟨(R Z348 u69 69),Z1512,(R u57 Z2923 57),Z4009⟩,⟨(R u12 Z788 12),(R (R Z1787 u36 36) u43 43),Z3310,(R Z4144 u114 114)⟩,⟨(R Z1011 u28 28),(R u37 Z2281 37),Z3644,(R Z1011 u28 28)⟩,⟨Z1227,Z2648,Z3880,Z1227⟩⟩,⟨⟨Z512,Z1539,(R u57 Z2955 57),Z4031⟩,⟨(R Z824 u76 76),(R u101 Z1896 101),Z3351,Z4165⟩,⟨(R u85 Z1062 85),(R u63 Z2390 63),Z3742,(R u85 Z1062 85)⟩,⟨(R Z1310 u28 28),(R u101 (R u85 Z2742 85) 101),Z3940,(R Z1310 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1389,(R u63 Z2824 63),Z3966⟩,⟨(R Z665 u69 69),Z1580,(R u63 (R u57 Z3118 57) 63),Z4061⟩,⟨(R (R Z932 u66 66) u114 114),(R u101 Z1999 101),Z3519,(R (R Z932 u66 66) u114 114)⟩,⟨(R u21 Z1133 21),(R (R Z2483 u108 108) u110 110),Z3792,(R u21 Z1133 21)⟩⟩,⟨⟨Z261,(R Z1443 u76 76),Z2893,Z3987⟩,⟨Z763,Z1647,(R (R u63 (R Z3234 u59 59) 63) u64 64),Z4095⟩,⟨Z972,(R u57 Z2083 57),Z3577,Z972⟩,⟨Z1199,Z2607,Z3860,Z1199⟩⟩,⟨⟨Z400,Z1516,(R u121 Z2935 121),Z4013⟩,⟨Z792,(R u107 (R u100 Z1799 100) 107),(R Z3315 u127 127),Z4149⟩,⟨Z1023,(R u101 Z2317 101),Z3661,Z1023⟩,⟨Z1235,Z2654,Z3884,Z1235⟩⟩,⟨⟨(R u107 Z551 107),Z1545,(R u121 (R u107 Z3039 107) 121),Z4036⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1908 37),Z3433,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1068 85),(R Z2404 u43 43),Z3756,(R u85 Z1068 85)⟩,⟨(R (R Z1314 u10 10) u28 28),Z2764,Z3944,(R (R Z1314 u10 10) u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u74 Z1331 74),Z2770,(R Z3953 u114 114)⟩,⟨(R Z559 u76 76),(R u63 Z1557 63),Z3085,Z4045⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1960 37),Z3458,(R u85 (R u65 Z873 65) 85)⟩,⟨(R u21 Z1078 21),Z2417,Z3764,(R u21 Z1078 21)⟩⟩,⟨⟨Z141,Z1421,(R Z2856 u127 127),Z3975⟩,⟨Z681,Z1606,(R Z3179 u64 64),(R Z4071 u114 114)⟩,⟨Z944,(R Z2034 u36 36),Z3540,Z944⟩,⟨(R u85 Z1156 85),(R u57 Z2490 57),Z3827,(R u85 Z1156 85)⟩⟩,⟨⟨Z308,Z1500,(R Z2908 u116 116),(R Z4001 u114 114)⟩,⟨Z779,Z1656,Z3303,Z4135⟩,⟨Z985,(R (R u107 (R Z2219 u105 105) 107) u108 108),Z3614,Z985⟩,⟨Z1213,(R Z2620 u59 59),Z3868,Z1213⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z1524,(R u121 Z2943 121),Z4020⟩,⟨Z807,(R u107 Z1811 107),Z3322,Z4155⟩,⟨(R Z1038 u116 116),Z2343,Z3672,(R Z1038 u116 116)⟩,⟨(R u57 Z1251 57),Z2665,Z3901,(R u57 Z1251 57)⟩⟩⟩,⟨⟨⟨Z88,(R (R Z1363 u28 28) u59 59),(R (R Z2802 u102 102) u114 114),Z3958⟩,⟨Z618,(R u63 Z1563 63),(R (R (R Z3102 u108 108) u116 116) u122 122),Z4050⟩,⟨Z896,(R u37 Z1971 37),Z3501,Z896⟩,⟨(R u21 Z1085 21),Z2435,Z3780,(R u21 Z1085 21)⟩⟩,⟨⟨(R u12 Z158 12),Z1427,Z2866,Z3979⟩,⟨(R u74 Z698 74),(R (R Z1629 u28 28) u64 64),(R Z3206 u122 122),Z4075⟩,⟨Z956,Z2045,Z3566,Z956⟩,⟨Z1182,Z2563,Z3832,Z1182⟩⟩,⟨⟨Z333,Z1507,(R u57 Z2915 57),Z4006⟩,⟨(R u12 Z783 12),(R u37 (R u1 Z1677 1) 37),Z3307,Z4139⟩,⟨Z995,(R u44 (R (R (R Z2244 u36 36) u42 42) u43 43) 44),Z3619,Z995⟩,⟨Z1222,(R Z2644 u116 116),Z3876,Z1222⟩⟩,⟨⟨(R u106 (R u74 Z495 74) 106),Z1530,(R u57 Z2950 57),Z4028⟩,⟨Z818,(R u37 Z1879 37),Z3331,Z4159⟩,⟨(R u21 (R Z1059 u5 5) 21),(R Z2351 u42 42),Z3725,(R u21 (R Z1059 u5 5) 21)⟩,⟨Z1282,(R u37 (R u21 Z2719 21) 37),Z3913,Z1282⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z1367 u59 59),(R u63 Z2814 63),Z3963⟩,⟨(R Z643 u5 5),(R u63 Z1571 63),(R u57 Z3111 57),Z4058⟩,⟨Z901,(R u101 Z1996 101),Z3512,Z901⟩,⟨(R u21 Z1130 21),(R u44 Z2448 44),Z3786,(R u21 Z1130 21)⟩⟩,⟨⟨(R u100 Z177 100),Z1435,(R Z2881 u64 64),Z3984⟩,⟨Z747,Z1637,(R u63 Z3231 63),(R Z4087 u114 114)⟩,⟨Z969,(R u100 Z2056 100),Z3572,Z969⟩,⟨Z1193,(R Z2567 u34 34),Z3854,Z1193⟩⟩,⟨⟨(R Z352 u69 69),Z1513,(R u57 Z2925 57),Z4010⟩,⟨(R u12 Z789 12),(R u107 (R u100 Z1796 100) 107),(R Z3312 u127 127),(R Z4145 u114 114)⟩,⟨(R Z1013 u28 28),(R u37 Z2285 37),Z3645,(R Z1013 u28 28)⟩,⟨Z1228,Z2649,Z3881,Z1228⟩⟩,⟨⟨(R u12 Z515 12),Z1540,(R u121 Z3027 121),Z4032⟩,⟨(R Z825 u76 76),(R u101 Z1901 101),Z3388,(R Z825 u76 76)⟩,⟨(R u85 Z1064 85),(R u63 Z2392 63),Z3745,(R u85 Z1064 85)⟩,⟨(R (R Z1311 u10 10) u28 28),(R u101 (R u85 Z2745 85) 101),Z3941,(R (R Z1311 u10 10) u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1390,Z2829,Z3967⟩,⟨(R Z666 u69 69),Z1584,(R u121 Z3137 121),Z4062⟩,⟨(R (R Z934 u66 66) u114 114),Z2011,Z3521,(R (R Z934 u66 66) u114 114)⟩,⟨(R u21 Z1140 21),(R (R Z2484 u108 108) u110 110),Z3817,(R u21 Z1140 21)⟩⟩,⟨⟨Z262,(R Z1446 u76 76),Z2899,Z3988⟩,⟨Z773,Z1651,(R (R u63 (R Z3236 u59 59) 63) u64 64),Z4097⟩,⟨Z980,(R (R Z2086 u42 42) u43 43),Z3578,Z980⟩,⟨Z1200,(R Z2615 u59 59),Z3861,Z1200⟩⟩,⟨⟨Z402,Z1517,(R u121 Z2936 121),Z4014⟩,⟨Z793,(R u107 (R u100 Z1800 100) 107),Z3317,Z4150⟩,⟨Z1029,(R u101 Z2322 101),Z3663,Z1029⟩,⟨(R u57 Z1239 57),Z2656,Z3885,(R u57 Z1239 57)⟩⟩,⟨⟨(R u107 Z554 107),Z1546,(R u121 Z3040 121),Z4041⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1909 37),Z3437,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u85 Z1069 85),(R u107 Z2409 107),Z3758,(R u85 Z1069 85)⟩,⟨(R u74 Z1317 74),Z2765,Z3945,(R u74 Z1317 74)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
