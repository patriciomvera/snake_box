import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2723809 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342687) (lf 57349) (lf 57349)) (lf 3288670247) (lf 954875284611965060) (lf 6913040483)) (node (node (lf 110511187435657) (lf 109962437656616) (lf 110511187435657) (lf 110511187435657)) (lf 35737416605737) (lf 14832738501) (lf 140203773452495)) (node (lf 30238247673863) (lf 9076653869361651925158) (lf 50583239802900) (lf 17114816731)) (node (lf 999903581216882830) (lf 69823216672815) (lf 12839366271999406669900) (lf 3293463))) (node (node (node (lf 9463472261) (lf 3285391) (lf 9463472261) (lf 9463472261)) (lf 828759099802173576) (lf 127007083520135) (lf 1099004218327990436)) (node (node (lf 1187857) (lf 138550545711156) (lf 1187857) (lf 1187857)) (lf 12953460905) (lf 16040730831) (lf 1153052362329948336)) (node (lf 118209782161559) (lf 864792845495992472) (lf 52232641372183) (lf 9445872513900345131228)) (node (lf 123708011454617) (lf 140200551866551) (lf 53332690034775) (lf 3195179))) (node (node (node (lf 10134560903) (lf 125353990062096) (lf 10134560903) (lf 10134560903)) (lf 7315365933) (lf 360328107062231048) (lf 843877)) (node (node (lf 10134659219) (lf 126456722931776) (lf 10134659219) (lf 10134659219)) (lf 1482805) (lf 123709085573321) (lf 2023651)) (node (lf 119307280507029) (lf 16845856923) (lf 119311441666201) (lf 9445881521099733975230)) (node (lf 125905424130181) (lf 141300197744829) (lf 140202833862863) (lf 3277119))) (node (node (node (lf 40133852209157) (lf 139648178307096) (lf 40133852209157) (lf 40133852209157)) (lf 7449468967) (lf 745551) (lf 16980484301)) (node (node (lf 10182836929063844724740) (lf 123159664394326) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 9002857884217955877012) (lf 5839167571) (lf 17114783975)) (node (lf 14698111123) (lf 106115557138605) (lf 14967087323) (lf 3187075)) (node (lf 96218610196615) (lf 46734412161093) (lf 53332622835744) (lf 3260747)))) (node (node (node (node (lf 1106053) (lf 3309923) (lf 1106053) (lf 1106053)) (lf 216195324652584968) (lf 47834058006599) (lf 1876069)) (node (node (lf 7379382255801213173892) (lf 125355600674856) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 106114751783081) (lf 1695823) (lf 17248936173)) (node (lf 47832446984199) (lf 9076653868811560468630) (lf 119311307530389) (lf 2072701)) (node (lf 53330676293657) (lf 11732696719620923899950) (lf 139103322218715) (lf 3326235))) (node (node (node (lf 11074117765) (lf 3187075) (lf 11074117765) (lf 11074117765)) (lf 483375) (lf 127008023044231) (lf 7449927751)) (node (node (lf 7674566190327676371080) (lf 116560447045686) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 3691421747) (lf 13893165199) (lf 1007699)) (node (lf 12282159239) (lf 4228358203) (lf 51682885550102) (lf 9335178535360133824700)) (node (lf 29139809902597) (lf 17114325175) (lf 69825498701903) (lf 3326251))) (node (node (node (lf 13355835527) (lf 1245208) (lf 13355835527) (lf 13355835527)) (lf 15906250925) (lf 119311039013063) (lf 843817)) (node (node (lf 10403111059) (lf 117661166649416) (lf 10403111059) (lf 10403111059)) (lf 32988906012708) (lf 14027448465) (lf 2056403)) (node (lf 119307280490633) (lf 68723839311931) (lf 123709622395033) (lf 17249067261)) (node (lf 810742502202318980) (lf 106115557171377) (lf 14967070935) (lf 3178821))) (node (node (node (lf 40134926082057) (lf 1572928) (lf 40134926082057) (lf 40134926082057)) (lf 11879702695) (lf 1794255) (lf 139104127590573)) (node (node (lf 117108257235091) (lf 139652339056726) (lf 117108257235091) (lf 117108257235091)) (lf 30239992635415) (lf 5839151123) (lf 16577781943)) (node (lf 10805797007) (lf 864795044787683500) (lf 14967070931) (lf 3260675)) (node (lf 127004935774343) (lf 55531042021381) (lf 123710025179297) (lf 3293521)))) (node (node (node (node (lf 1089541) (lf 3228009) (lf 1089541) (lf 1089541)) (lf 101716705222823) (lf 47834057990151) (lf 6778560549)) (node (node (lf 1216014783430647814) (lf 100067638165556) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 12953460911) (lf 6375989319) (lf 16040730801)) (node (lf 10268893331) (lf 106115288719529) (lf 8117540287063797563540) (lf 68727664902204)) (node (lf 1297089473536073744) (lf 140200686117051) (lf 139103322218701) (lf 3195173))) (node (node (node (lf 1105927) (lf 1179664) (lf 1105927) (lf 1105927)) (lf 1532079) (lf 1646665) (lf 495452590436827174)) (node (node (lf 7674638256168252833928) (lf 126456051843126) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3691405331) (lf 1712209) (lf 679987)) (node (lf 1253401) (lf 4228341787) (lf 9076770979996205891734) (lf 69826438225983)) (node (lf 55528894275589) (lf 35738356260897) (lf 12913288357932669026382) (lf 3277107))) (node (node (node (lf 7305658333200028598407) (lf 105563317338136) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12684992653) (lf 972891882211819716) (lf 1621351947657871400)) (node (node (lf 1220629) (lf 138551887888456) (lf 1220629) (lf 1220629)) (lf 103916265447589) (lf 15101206733) (lf 1728691)) (node (lf 7969822190145161576596) (lf 68723839311917) (lf 1008925627905540248) (lf 17249067201)) (node (lf 30239724216359) (lf 141300197728417) (lf 17114587351) (lf 3342661))) (node (node (node (lf 110511187370119) (lf 1835104) (lf 110511187370119) (lf 110511187370119)) (lf 11745419407) (lf 6241787981) (lf 69826438291503)) (node (node (lf 117110136316053) (lf 139653010145376) (lf 117110136316053) (lf 117110136316053)) (lf 34088551759894) (lf 14295916691) (lf 8389615707)) (node (lf 12819112087) (lf 1135012671898681516) (lf 1810525) (lf 3350935)) (node (lf 127005875298439) (lf 112713432342661) (lf 141302345441489) (lf 3342675)))) (node (node (node (node (lf 1409392645) (lf 3309933) (lf 1409392645) (lf 1409392645)) (lf 6789194545579406164104) (lf 127007486189767) (lf 130307497435301)) (node (node (lf 11745222791) (lf 117659824472116) (lf 11745222791) (lf 11745222791)) (lf 11879686313) (lf 7449731087) (lf 17248690353)) (node (lf 12282175639) (lf 106115288703129) (lf 9003002018649834291348) (lf 141304224768189)) (node (lf 12953329809) (lf 12953575599) (lf 1135030266232520908) (lf 3211559))) (node (node (node (lf 2617434119) (lf 109960827043856) (lf 2617434119) (lf 2617434119)) (lf 4094042157) (lf 44535120453641) (lf 1071983720075411622)) (node (node (lf 5570207763) (lf 116561118134336) (lf 5570207763) (lf 5570207763)) (lf 12148170899) (lf 44535388905489) (lf 2007267)) (node (lf 13745371906056) (lf 16845873339) (lf 119311441764553) (lf 69826371108926)) (node (lf 95119098552453) (lf 35738289045536) (lf 15101321435) (lf 3244349))) (node (node (node (lf 22541666164743) (lf 123155503644696) (lf 22541666164743) (lf 22541666164743)) (lf 4228259887) (lf 972891882211819656) (lf 1639370194458083372)) (node (node (lf 29138736029701) (lf 125358553464916) (lf 29138736029701) (lf 29138736029701)) (lf 6936804533563976614036) (lf 14027399313) (lf 16980549813)) (node (lf 155035032051730) (lf 11658900734477227950124) (lf 6241869907) (lf 141304224555201)) (node (lf 56628540203047) (lf 9445602264933595480224) (lf 53332690051105) (lf 3342663))) (node (node (node (lf 92919001325701) (lf 2080894) (lf 92919001325701) (lf 92919001325701)) (lf 8781505959783715618958) (lf 7315628109) (lf 16040911023)) (node (node (lf 954862087049461892) (lf 138553901154406) (lf 954862087049461892) (lf 954862087049461892)) (lf 135802102669479) (lf 981902380739747986) (lf 13946306041455445753914)) (node (lf 999887088542466190) (lf 35738356211759) (lf 53332555767885) (lf 3293461)) (node (lf 1384489) (lf 125908377247941) (lf 9445746397716005126304) (lf 3342685))))) (node (node (node (node (node (lf 155653) (lf 3162467) (lf 155653) (lf 155653)) (lf 2751782921) (lf 1026932878649892996) (lf 194620404039779)) (node (node (lf 110512261177481) (lf 116559507521576) (lf 110512261177481) (lf 110512261177481)) (lf 35737416605713) (lf 15906480325) (lf 140203773452463)) (node (lf 47830433718279) (lf 9076653869361651925142) (lf 46734747664404) (lf 17114816699)) (node (lf 1318945) (lf 11732417495893935570990) (lf 12839492374438441861196) (lf 3326231))) (node (node (node (lf 10000343173) (lf 3309935) (lf 10000343173) (lf 10000343173)) (lf 828759099802157192) (lf 127008023109831) (lf 9003074083391570215076)) (node (node (lf 44533509398537) (lf 139650057355316) (lf 44533509398537) (lf 44533509398537)) (lf 11879653521) (lf 14027448463) (lf 140753461969072)) (node (lf 12282159251) (lf 833265998702641304) (lf 51682885648454) (lf 9445872513900345131196)) (node (lf 123708011454609) (lf 17114325179) (lf 69825498701915) (lf 3244331))) (node (node (node (lf 11208302727) (lf 126453501706256) (lf 11208302727) (lf 11208302727)) (lf 11879686309) (lf 114912455614661) (lf 6913040457)) (node (node (lf 10403094675) (lf 138551351017536) (lf 10403094675) (lf 10403094675)) (lf 33538661834773) (lf 14027448521) (lf 2023635)) (node (lf 119307817394327) (lf 9224227824150620029082) (lf 123709622493385) (lf 9445881521099197104318)) (node (lf 99517413499013) (lf 106115691389105) (lf 15101321423) (lf 3309887))) (node (node (node (lf 22541666230281) (lf 1376296) (lf 22541666230281) (lf 22541666230281)) (lf 4228243471) (lf 181425459019852) (lf 16980484269)) (node (node (lf 10182981044251920580612) (lf 125358687682646) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 9002857885867424645268) (lf 6107603027) (lf 17114783959)) (node (lf 14698373275) (lf 139101174472885) (lf 14832853203) (lf 3195139)) (node (lf 127005338443943) (lf 55531042054213) (lf 53332488618016) (lf 3293515)))) (node (node (node (node (lf 1204357) (lf 3342691) (lf 1204357) (lf 1204357)) (lf 97318121824421) (lf 56630687899719) (lf 6778806341)) (node (node (lf 7379454313395251101828) (lf 126455112319016) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 97318524493969) (lf 5436465223) (lf 16040960209)) (node (lf 10256632912558071889926) (lf 106115288719541) (lf 121510599237781) (lf 68727731888189)) (node (lf 53330676293649) (lf 11732696719070832541742) (lf 139103053766869) (lf 3293473))) (node (node (node (lf 11074183301) (lf 3219847) (lf 11074183301) (lf 11074183301)) (lf 163831125229612) (lf 963883583378350214) (lf 6912794663)) (node (node (lf 7674638247921714299016) (lf 117659958689846) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3959857203) (lf 16040845519) (lf 1007667)) (node (lf 14429642887) (lf 4094124083) (lf 9076798002144061571270) (lf 9445872510601273245884)) (node (lf 55528894308389) (lf 17114325167) (lf 69825364451415) (lf 3178801))) (node (node (node (lf 11208417415) (lf 92369177608216) (lf 11208417415) (lf 11208417415)) (lf 12684992677) (lf 119310502125705) (lf 827465)) (node (node (lf 14161207443) (lf 123158724870216) (lf 14161207443) (lf 14161207443)) (lf 32988906012692) (lf 123709085556937) (lf 2056371)) (node (lf 119307817394313) (lf 68723570860085) (lf 1008925627905638600) (lf 141304359002337)) (node (lf 1026915284316102788) (lf 106115557171361) (lf 17114587355) (lf 3195205))) (node (node (node (lf 84122371432583) (lf 1638472) (lf 84122371432583) (lf 84122371432583)) (lf 12819243183) (lf 14631420108) (lf 1135037413527748780)) (node (node (lf 117110136283283) (lf 125359358771296) (lf 117110136283283) (lf 117110136283283)) (lf 34088551858214) (lf 12470404365078758055954) (lf 16577650871)) (node (lf 12819112091) (lf 1135012671898730676) (lf 14698569883) (lf 3293443)) (node (lf 100617059360903) (lf 11953940561512800755716) (lf 141302345490593) (lf 3162451)))) (node (node (node (node (lf 1409359877) (lf 3342697) (lf 1409359877) (lf 1409359877)) (lf 101716705222821) (lf 56630687883271) (lf 59930162274341)) (node (node (lf 9731956871) (lf 105565196386356) (lf 9731956871) (lf 9731956871)) (lf 11879702673) (lf 7449731143) (lf 17248919761)) (node (lf 100615582834835) (lf 106115288719513) (lf 9003002018649834406036) (lf 68727664771132)) (node (lf 10805780625) (lf 106115691372719) (lf 139103053717709) (lf 3227941))) (node (node (node (lf 1543577607) (lf 98965710602256) (lf 1543577607) (lf 1543577607)) (lf 12483674284) (lf 4899528773) (lf 131407143297191)) (node (node (lf 1204243) (lf 138550679928886) (lf 1204243) (lf 1204243)) (lf 11289668611578937106450) (lf 53331750412361) (lf 67076786634802)) (node (lf 18143619768341) (lf 4501284810151336230938) (lf 9076798002144061472918) (lf 69827176546398)) (node (lf 10773348923201055662084) (lf 35738221944865) (lf 12913288357382577635406) (lf 3309875))) (node (node (node (lf 1122313) (lf 109961363914776) (lf 1122313) (lf 1122313)) (lf 15906349229) (lf 7969930299079227113608) (lf 1941613)) (node (node (lf 29138736029715) (lf 139651399532616) (lf 29138736029715) (lf 29138736029715)) (lf 103916265447573) (lf 14027432081) (lf 9224480056518695862450)) (node (lf 7969822186296669536392) (lf 68723570810925) (lf 1008925627771322520) (lf 141304358772929)) (node (lf 30239321546759) (lf 7121298999747529801888) (lf 17114587343) (lf 3227975))) (node (node (node (lf 110512261111943) (lf 1867876) (lf 110512261111943) (lf 110512261111943)) (lf 16040452263) (lf 7315529805) (lf 1648378493358686254)) (node (node (lf 117110136283269) (lf 126459138850916) (lf 117110136283269) (lf 117110136283269)) (lf 101717107957927) (lf 14698602707) (lf 8389615675)) (node (lf 14966595735) (lf 1564735) (lf 53332555817045) (lf 3326223)) (node (lf 819750800968704134) (lf 125908377215173) (lf 9445746397716005191888) (lf 3178845)))) (node (node (node (node (lf 2483200005) (lf 3342701) (lf 2483200005) (lf 2483200005)) (lf 828759099802173604) (lf 113812943986823) (lf 1099008066820260036)) (node (node (lf 13892706439) (lf 123157382692916) (lf 13892706439) (lf 13892706439)) (lf 106114751766673) (lf 4058707078566841466894) (lf 140753462198480)) (node (lf 14429659287) (lf 101716973658265) (lf 1761367) (lf 141304224653501)) (node (lf 15100813457) (lf 140200686117039) (lf 1135028616763703500) (lf 3227943))) (node (node (node (lf 4764917767) (lf 116557896908816) (lf 4764917767) (lf 4764917767)) (lf 7315267629) (lf 5436416069) (lf 1108012517094375590)) (node (node (lf 3422740499) (lf 117660629778496) (lf 3422740499) (lf 3422740499)) (lf 12550856883) (lf 53331750395921) (lf 2007251)) (node (lf 17593863946248) (lf 12819325083) (lf 119311441764505) (lf 141304358887615)) (node (lf 125905692598437) (lf 35738154827808) (lf 123710025162959) (lf 3162431))) (node (node (node (lf 40133852209159) (lf 125354526933016) (lf 40133852209159) (lf 40133852209159)) (lf 7449485359) (lf 972891882211803272) (lf 16980484325)) (node (node (lf 46730922074117) (lf 126458065109076) (lf 46730922074117) (lf 46730922074117)) (lf 9002857885867424759972) (lf 15101206673) (lf 16443547861)) (node (lf 155037179535378) (lf 106115557187765) (lf 8255152219) (lf 17248821441)) (node (lf 56628540137479) (lf 9445602264933327044768) (lf 53332555735073) (lf 3162443))) (node (node (node (lf 110511187370117) (lf 98967321215016) (lf 110511187370117) (lf 110511187370117)) (lf 1450033) (lf 14027432133) (lf 17114718415)) (node (node (lf 1237015) (lf 139653412798566) (lf 1237015) (lf 1237015)) (lf 100617327796375) (lf 1744981) (lf 17114833147)) (node (lf 999903581619568790) (lf 69823350956087) (lf 68725987057749) (lf 3326229)) (node (lf 26940786663461) (lf 117111747289221) (lf 9445746397715736690848) (lf 3211615))))) (node (node (node (node (node (lf 155655) (lf 3195235) (lf 155655) (lf 155655)) (lf 26940786647049) (lf 1026937276964839556) (lf 15504023779)) (node (node (lf 110512261243017) (lf 117659019165736) (lf 110512261243017) (lf 110512261243017)) (lf 35737416572945) (lf 15906611405) (lf 131407143362735)) (node (lf 47832447000599) (lf 9076626847213796245654) (lf 50583239688212) (lf 16846119099)) (node (lf 35736342700049) (lf 11732696719620923932726) (lf 12839492372788973043788) (lf 3244315))) (node (node (node (lf 11074084997) (lf 3342703) (lf 11074084997) (lf 11074084997)) (lf 385069) (lf 118211393151111) (lf 1099008066820014244)) (node (node (lf 2951623176328392572936) (lf 105565330604086) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 12953460881) (lf 14966972615) (lf 140753327751344)) (node (lf 14429642899) (lf 864792845495894168) (lf 51682885648406) (lf 9445872513900345000124)) (node (lf 1351717) (lf 12819292335) (lf 53332690001999) (lf 3260715))) (node (node (node (lf 13355786375) (lf 138548129792016) (lf 13355786375) (lf 13355786375)) (lf 12685025453) (lf 119310502125765) (lf 6913040425)) (node (node (lf 12013707411) (lf 139650862661696) (lf 12013707411) (lf 12013707411)) (lf 29140480991253) (lf 114912858284177) (lf 2023603)) (node (lf 119307280507017) (lf 1548349) (lf 123709622493337) (lf 9445881518900173848766)) (node (lf 125906229502117) (lf 141300197744825) (lf 17114603743) (lf 3326271))) (node (node (node (lf 40133852274697) (lf 1474612) (lf 40133852274697) (lf 40133852274697)) (lf 7449600047) (lf 1695949) (lf 15906480301)) (node (node (lf 10182981059645083369476) (lf 126458199326806) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 1499191) (lf 5704933395) (lf 17114783927)) (node (lf 119859250946194) (lf 139101174472877) (lf 16846135515) (lf 3227907)) (node (lf 100616656707719) (lf 46734143692805) (lf 123710025212065) (lf 3342667)))) (node (node (node (node (lf 1204359) (lf 3178857) (lf 1204359) (lf 1204359)) (lf 101716168335525) (lf 47833655336967) (lf 55531981545509)) (node (node (lf 112711552868493) (lf 138549740404776) (lf 112711552868493) (lf 112711552868493)) (lf 11879702697) (lf 6376005711) (lf 16040960177)) (node (lf 10256777027746147745798) (lf 101717107974313) (lf 121510330671253) (lf 68726792364093)) (node (lf 1297071879269580816) (lf 106115691405495) (lf 123709890928845) (lf 3326241))) (node (node (node (lf 13221666949) (lf 3342715) (lf 13221666949) (lf 13221666949)) (lf 1433773) (lf 1035941177416278150) (lf 61029808365607)) (node (node (lf 7674638256168252850316) (lf 123157516910646) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3557187603) (lf 16040714383) (lf 811091)) (node (lf 14429905047) (lf 8254890043) (lf 8191327264458147414166) (lf 2089087)) (node (lf 29140078338053) (lf 9371810785588751548590) (lf 69825364418639) (lf 3211569))) (node (node (node (lf 13355901063) (lf 98966247473176) (lf 13355901063) (lf 13355901063)) (lf 11611185293) (lf 114912455598217) (lf 827433)) (node (node (lf 14161240211) (lf 125357748158536) (lf 14161240211) (lf 14161240211)) (lf 29140413874196) (lf 14027432137) (lf 1859795)) (node (lf 6789122479188201341064) (lf 35738221977645) (lf 1008925627905638552) (lf 141304359002305)) (node (lf 1026919682631049348) (lf 106115557105825) (lf 140202699579599) (lf 3227973))) (node (node (node (lf 92918464454791) (lf 1736788) (lf 92918464454791) (lf 92918464454791)) (lf 16040468655) (lf 1679437) (lf 1957999)) (node (node (lf 99516071190661) (lf 126458870415456) (lf 99516071190661) (lf 99516071190661)) (lf 34088551858198) (lf 14430150867) (lf 2056315)) (node (lf 14966595739) (lf 1135012671898730668) (lf 16846119067) (lf 3318163)) (node (lf 127005875364007) (lf 117111747322053) (lf 123709890961569) (lf 3227987)))) (node (node (node (node (lf 2483101701) (lf 3178861) (lf 2483101701) (lf 2483101701)) (lf 97318121808009) (lf 12027736546106405347334) (lf 486444291670442020)) (node (node (lf 11745239183) (lf 109963242962996) (lf 11745239183) (lf 11745239183)) (lf 106114751766697) (lf 5302181903) (lf 17248919729)) (node (lf 118207768879251) (lf 101717107875993) (lf 9002984002601856041108) (lf 68726725247036)) (node (lf 12953329817) (lf 12953575607) (lf 1008927827197329612) (lf 3309861))) (node (node (node (lf 2617319431) (lf 100065222246416) (lf 2617319431) (lf 2617319431)) (lf 1417261) (lf 40136939708425) (lf 1108016365720846534)) (node (node (lf 1543675923) (lf 139650191573046) (lf 1543675923) (lf 1543675923)) (lf 12282405043) (lf 53331750412305) (lf 2023669)) (node (lf 13745439023113) (lf 12819341499) (lf 9076798001593970114710) (lf 69827176546366)) (node (lf 10773348927599370608644) (lf 35738289143856) (lf 123710025195735) (lf 3326259))) (node (node (node (lf 13745036271623) (lf 116558433779736) (lf 13745036271623) (lf 13745036271623)) (lf 1433647) (lf 936859236700815496) (lf 68726792429645)) (node (node (lf 46730922074131) (lf 117661971955796) (lf 46730922074131) (lf 46730922074131)) (lf 101716973625493) (lf 15101206729) (lf 16980549861)) (node (lf 7969822190145161576584) (lf 11658630518499585720364) (lf 1794139) (lf 17249050849)) (node (lf 56628540153895) (lf 9445602264933595545776) (lf 9371954918371161194702) (lf 3260743))) (node (node (node (lf 84122371432581) (lf 1884262) (lf 84122371432581) (lf 84122371432581)) (lf 16040583343) (lf 6241755205) (lf 17114718439)) (node (node (lf 810731505810817156) (lf 138553766936676) (lf 810731505810817156) (lf 810731505810817156)) (lf 105015777091751) (lf 14430134419) (lf 8523833435)) (node (lf 14966841505) (lf 35738356244535) (lf 68725987057755) (lf 3178773)) (node (lf 1035923583082487942) (lf 117111478853765) (lf 8302034753247350751392) (lf 3244381)))) (node (node (node (node (lf 4630683653) (lf 3211631) (lf 4630683653) (lf 4630683653)) (lf 792726454291169416) (lf 127008023060679) (lf 1099008066820260004)) (node (node (lf 13892968591) (lf 125356405981236) (lf 13892968591) (lf 13892968591)) (lf 12953460909) (lf 14027448519) (lf 140753462198448)) (node (lf 100615582834823) (lf 106115288604825) (lf 52232641470487) (lf 141304224522429)) (node (lf 15101075617) (lf 17114341567) (lf 1135030266232471756) (lf 3309863))) (node (node (node (lf 4765048839) (lf 117657408552976) (lf 4765048839) (lf 4765048839)) (lf 4094009381) (lf 4899512329) (lf 1108016365720617126)) (node (node (lf 5570224147) (lf 123158187999296) (lf 5570224147) (lf 5570224147)) (lf 12282388627) (lf 53331750363153) (lf 2007219)) (node (lf 17593863929864) (lf 16845889723) (lf 123709622509769) (lf 9445881521099734106334)) (node (lf 99517145063557) (lf 106115691421881) (lf 140202833862871) (lf 3211583))) (node (node (node (lf 13745036271621) (lf 126454038577176) (lf 13745036271621) (lf 13745036271621)) (lf 4228243495) (lf 647245) (lf 15906676941)) (node (node (lf 46732801155093) (lf 138552693194836) (lf 46732801155093) (lf 46732801155093)) (lf 9002857885867424759956) (lf 8265082710607389065360) (lf 16443547829)) (node (lf 155037179789339) (lf 139101174472891) (lf 6376087635) (lf 1157564759124213952)) (node (lf 10847144907794660253702) (lf 9445602263833815416992) (lf 53332622934096) (lf 3195211))) (node (node (node (lf 110512261111941) (lf 100066832859176) (lf 110512261111941) (lf 110512261111941)) (lf 35737416622121) (lf 14832771277) (lf 17114718383)) (node (node (lf 30238247673875) (lf 139654889193596) (lf 30238247673875) (lf 30238247673875)) (lf 105015642742935) (lf 51132995510293) (lf 16980599003)) (node (lf 999903581619568782) (lf 69823350956079) (lf 68725987057741) (lf 3211543)) (node (lf 22542605918217) (lf 125907840311429) (lf 9445746396616225063072) (lf 3293535))))) (node (node (node (node (node (lf 141838207991812) (lf 3228003) (lf 141838207991812) (lf 141838207991812)) (lf 3288670217) (lf 1630279) (lf 15436906723)) (node (node (lf 6198790635083801870468) (lf 123156577386536) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11215841098488869093392) (lf 8707854109071898083468) (lf 1144045712428351662)) (node (lf 47832446984211) (lf 9076653869361651826838) (lf 121510599237843) (lf 1144052860663316666)) (node (lf 53328528744465) (lf 11732696719620923932718) (lf 123709890978005) (lf 3293467))) (node (node (node (lf 13221568645) (lf 3252619) (lf 13221568645) (lf 13221568645)) (lf 483373) (lf 127007486173319) (lf 1892455)) (node (node (lf 6493974569610265067656) (lf 109963377180726) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1466419) (lf 16040714439) (lf 1007715)) (node (lf 118209782145171) (lf 864792845361676440) (lf 47834259308566) (lf 9445872513899808129212)) (node (lf 29140078370853) (lf 140200551833775) (lf 69825498701911) (lf 3309867))) (node (node (node (lf 11208351879) (lf 139647641436176) (lf 11208351879) (lf 11208351879)) (lf 11879686285) (lf 110514274869385) (lf 843849)) (node (node (lf 14161191059) (lf 116561655005256) (lf 14161191059) (lf 14161191059)) (lf 33538661720085) (lf 15101206735) (lf 2056419)) (node (lf 119307817394325) (lf 35738222026805) (lf 119311307448473) (lf 9408965512754617893054)) (node (lf 125906229436549) (lf 106115691323553) (lf 140202699612375) (lf 3350935))) (node (node (node (lf 40134926016521) (lf 1490998) (lf 40134926016521) (lf 40134926016521)) (lf 4058562945784431820814) (lf 1794253) (lf 139104127590605)) (node (node (lf 99516071190675) (lf 138552827412566) (lf 99516071190675) (lf 99516071190675)) (lf 34638307680279) (lf 6107619411) (lf 16577781975)) (node (lf 10805797015) (lf 139100905971885) (lf 14832853147) (lf 3252619)) (node (lf 127005875314855) (lf 55531042086981) (lf 141302345490649) (lf 3211601)))) (node (node (node (node (lf 9798992004) (lf 3211625) (lf 9798992004) (lf 9798992004)) (lf 92919941079177) (lf 56630687948871) (lf 7315693637)) (node (node (lf 112161729912964) (lf 139649252048936) (lf 112161729912964) (lf 112161729912964)) (lf 106114751783057) (lf 7449747535) (lf 17248936113)) (node (lf 10256777044238822162438) (lf 101717107974297) (lf 9003002018649834406084) (lf 68727664902236)) (node (lf 1297089471455625232) (lf 12953575611) (lf 139103322218709) (lf 3178789))) (node (node (node (lf 13221798021) (lf 83572547584016) (lf 13221798021) (lf 13221798021)) (lf 1532077) (lf 1035945575865442438) (lf 61029808136231)) (node (node (lf 7674638256168252850312) (lf 125356540198966) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 3959873587) (lf 8781650092566125265038) (lf 811059)) (node (lf 118209782145159) (lf 4228341811) (lf 9076798002144061571222) (lf 69827243532351)) (node (lf 55528894341157) (lf 1581121) (lf 12913153249393756520526) (lf 3309873))) (node (node (node (lf 13356032135) (lf 100065759117336) (lf 13356032135) (lf 13356032135)) (lf 15906218149) (lf 119311039013001) (lf 598057)) (node (node (lf 7748434236364146507923) (lf 126457259802696) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 32988905898004) (lf 114912724066449) (lf 1859763)) (node (lf 7969714099905612644488) (lf 68723839311925) (lf 977398781112287384) (lf 17249067233)) (node (lf 1368103) (lf 141300197728433) (lf 14967038159) (lf 3293509))) (node (node (node (lf 92919001325703) (lf 1753174) (lf 92919001325703) (lf 92919001325703)) (lf 12819226791) (lf 5436448837) (lf 69826438291535)) (node (node (lf 117108257235077) (lf 138553498501216) (lf 117108257235077) (lf 117108257235077)) (lf 30239925518358) (lf 14698586323) (lf 8523849851)) (node (lf 10805764239) (lf 1135011022429913260) (lf 9224371956933029675162) (lf 3326211)) (node (lf 127005338427527) (lf 125907840344261) (lf 141302345474209) (lf 3277139)))) (node (node (node (node (lf 4630585349) (lf 3244397) (lf 4630585349) (lf 4630585349)) (lf 101716168319113) (lf 118211393167559) (lf 130307497681061)) (node (node (lf 13892722831) (lf 116560312827956) (lf 13892722831) (lf 13892722831)) (lf 97318390276241) (lf 7449862223) (lf 15906513073)) (node (lf 10268893319) (lf 106115288703145) (lf 9003002017000365523092) (lf 141304224768221)) (node (lf 15100813465) (lf 140200686117047) (lf 1135030266232520916) (lf 3162407))) (node (node (node (lf 4764803079) (lf 105562780467216) (lf 4764803079) (lf 4764803079)) (lf 3288703013) (lf 5436416071) (lf 1108016365720846502)) (node (node (lf 3422724115) (lf 109964048269376) (lf 3422724115) (lf 3422724115)) (lf 12550840499) (lf 53331750395977) (lf 2056437)) (node (lf 17593863946260) (lf 12685107355) (lf 123709622509781) (lf 69827176415294)) (node (lf 99517413531813) (lf 35738289143840) (lf 140202833862875) (lf 3178813))) (node (node (node (lf 22541129293831) (lf 117657945423896) (lf 22541129293831) (lf 22541129293831)) (lf 3288719399) (lf 972888033719779464) (lf 68726792429613)) (node (node (lf 46732801122323) (lf 123159530176596) (lf 46732801122323) (lf 46732801122323)) (lf 103915996881045) (lf 123709085524113) (lf 16980549845)) (node (lf 7969822190145161560200) (lf 11658900736126696767532) (lf 6376104027) (lf 17249050817)) (node (lf 30239724199943) (lf 9445602264933595545760) (lf 1843297) (lf 3293511))) (node (node (node (lf 110510650499205) (lf 2064508) (lf 110510650499205) (lf 110510650499205)) (lf 16040452239) (lf 7315497029) (lf 16040911055)) (node (node (lf 954846693886673028) (lf 139653278580836) (lf 954846693886673028) (lf 954846693886673028)) (lf 101717107859607) (lf 14698569875) (lf 8523833403)) (node (lf 855771900466610318) (lf 69823350956091) (lf 68725718605909) (lf 3227925)) (node (lf 1035927981531652230) (lf 125907571875973) (lf 9445746397716005191840) (lf 3293533)))) (node (node (node (node (lf 4630814725) (lf 3244399) (lf 4630814725) (lf 4630814725)) (lf 828755251310133384) (lf 118210990497927) (lf 1062975421309026468)) (node (node (lf 927837190414786694) (lf 126455917625396) (lf 927837190414786694) (lf 927837190414786694)) (lf 11879686289) (lf 14966989007) (lf 130857723101360)) (node (lf 118207768879239) (lf 864792845495992488) (lf 47834326425623) (lf 139104127525053)) (node (lf 106113677861009) (lf 12819325111) (lf 1826911) (lf 3162411))) (node (node (node (lf 9597689991) (lf 123154966773776) (lf 9597689991) (lf 9597689991)) (lf 7315234853) (lf 5436416009) (lf 9076870067985174806694)) (node (node (lf 3025491222364862709779) (lf 125357211287616) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 12550824083) (lf 12396576851988690042896) (lf 2056439)) (node (lf 88520954929301) (lf 12550824091) (lf 123709622509721) (lf 9445881521099734106302)) (node (lf 125906229469349) (lf 106115691421857) (lf 15101321431) (lf 3244351))) (node (node (node (lf 22541666164741) (lf 138548666662936) (lf 22541666164741) (lf 22541666164741)) (lf 3154436111) (lf 745549) (lf 15906676909)) (node (node (lf 46732801122309) (lf 139652204838996) (lf 46732801122309) (lf 46732801122309)) (lf 9002839869819446395028) (lf 1728595) (lf 16443416757)) (node (lf 12550627475) (lf 139100906021045) (lf 4501428942933745877018) (lf 3162371)) (node (lf 100617059377319) (lf 1613893) (lf 53332622934048) (lf 3244363))) (node (node (node (lf 92919001391241) (lf 105564391079976) (lf 92919001391241) (lf 92919001391241)) (lf 35737416622097) (lf 15906513101) (lf 16040714415)) (node (lf 47830433718291) (lf 7010591510958326464662) (lf 50583239802948) (lf 16980598971)) (node (lf 999903581619536014) (lf 69823216705591) (lf 68725718556749) (lf 3277079)) (node (lf 2751782949) (lf 125908377182341) (lf 1859683) (lf 3318163))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x148a47fc40b0a45 0xc1a480c40f0b4a 0x4da17fc2ff0d8a 0x1af4171430781ba) (w 0xad418142d985b2 0x241637787369207 0x13fa483c4e10a49 0x8ca484c70f0d52)) (q (w 0x1cda1c8c3910736 0x1adc393490b8d52 0x37416547278e56 0xb72486c2a90e57) (w 0x1ae4312490f8632 0x1b3c31b461f8c3e 0x4da488c6c50c4b 0xb42014913820a))) (q (q (w 0x1c8428785130cb6 0x245627786d70dfa 0x11aa48bc6ab05d9 0x149248cc5c30b72) (w 0x1aec288491b8d62 0x1b2428945118a32 0x247636b87210a33 0x1c8248fc2a905d9)) (q (w 0x1402490c6d70df6 0x1b8c297492389c2 0x1c4a493c11b124b 0x45c00749298dde) (w 0x1b0c299492b8222 0x16ec20b852d8a5a 0x3cc1fa85148a67 0xaf415d8164925b)))) (q (q (q (w 0x9bc17a81f6925f 0x228432d889c9263 0x237432d88d89267 0x23bc0ce88c2926b) (w 0x24e60cb8154926f 0x24ee18d831910fd 0xe3e1c783990465 0x1c9249ec19502a9)) (q (w 0x144a49fc6fb0e9a 0x20ac3ee494181e2 0x251637d87249287 0x8ca4a3c197029d) (w 0x151c46b49498756 0x1514463494b9196 0x23824a5c94b0a92 0x23224a6c8cb0a82))) (q (q (w 0x25364a6853f0a92 0xc0a4a7c3a905fd 0x186a4a8c6e50752 0x151c45c49538cb6) (w 0xc544524955916e 0xc7443e495790fe 0x21424abc9570626 0x255c427884b0622)) (q (w 0x2566375830292af 0x256e46289511149 0x1cca4aec41d0a61 0xaa4166495f8dde) (w 0x258e354873292c3 0xc5c42849658a46 0x143a4b3c93b1096 0x1bbc39a496987da))))) (q (q (q (q (w 0x25b637d872292d7 0x14b24a0c6df1281 0xdec39b496f883e 0x25ce3a5894492e3) (w 0x8ca4bac64111d5 0x3c44364977836e 0x1b1416e497990ca 0x25f63be810c92f7)) (q (w 0x218a4bfc2950465 0x260e4348981863a 0x97e131825f05d5 0xf72131c3ed0a21) (w 0x13542fe49858542 0x26261b983b8930f 0x262e435854910e1 0x1e024c6c65b0e4d))) (q (q (w 0x1b2c391476d8eda 0xc7443d47818d7a 0x225a49dc93b1126 0x1cda4c7c6d90dae) (w 0x1ffc3f149918dda 0x264e11584630f4e 0xd944cac67d0465 0xae416e499786ba)) (q (w 0x12644b2499981d6 0xa841ea4495892a 0x259620f800e8933 0xc0a4cdc67d0d39) (w 0xd8c392499d86e6 0xf6a4d0c6d9133f 0x1ea24d1c195073a 0x219a3d4c22b0ee2)))) (q (q (q (w 0x13b428949a592c2 0x26a63728302934f 0xbfa4d5c90b0a45 0x140a4d6c39503ca) (w 0x1bfc11949af89c2 0x249e2e889269363 0x26ce22b847b08b1 0x8ca3c1c7710f05)) (q (w 0x107c29849b58486 0x26e61bd83b8936f 0xbfa4ddc2bd001d 0xe8411949bd83be) (w 0x27062bd885e937f 0x88a4e1c3950605 0x16d44b749c58542 0x27262df852c938f))) (q (q (w 0x1a6a4e5c6f50e6d 0x1b4418249cd8cb6 0x1bf42b749cf8d86 0x274e0ca814c93a3) (w 0x1a724eac5910be5 0xa6411049d78cb6 0x276e372830493b3 0x8aa4eec6b10a05)) (q (w 0x17142fd47a78f4e 0x7a411049df832e 0x278e253868693c3 0x1ba421089bb0609) (w 0x120423549bb83ce 0x17f4252856113cb 0x6dc11149e78bf6 0xa841ed49e9852a)))))) (q (q (q (q (q (w 0x198c14c86a493d7 0x27be485852493db 0x3a4f8c6eb0609 0x8824f9c11d0226) (w 0x159436949f58542 0x12c4029845a93ef 0x27ee2b8871293f3 0x54a4fec37b05d5)) (q (w 0x18824ffc0fb01a2 0x1c143694a0187e6 0x281635882ca9407 0x281e23189431039) (w 0x282e1be8a098ce6 0x1cf2506c6ab12e1 0x19c4174a0f8df6 0x20be413876480cf))) (q (q (w 0x8ca508c0070f46 0x1f7a509c35f06ce 0x20be2318007105e 0x1f7a50ac2a90591) (w 0x169c2914a17904e 0x286e333861a9433 0xeb250ec2a905d5 0xeb60bf81790676)) (q (w 0x33a3b7c7710edd 0x92c11947718572 0x240c16f82dd073e 0xaec3694a1f856a) (w 0x13fc1ef861a9443 0x289615d82329447 0x1c3a513c4e10a45 0xdec50e4a298dde)))) (q (q (q (w 0x28b637e86d29457 0x1a7424e866508d5 0x92434d4a2f8d46 0x1a6c3358a318d46) (w 0x9a410881f29467 0x28d638182328423 0x13fa51bc1050a51 0x12c42f14a3987c6)) (q (w 0x28f635485009477 0x1d963b38765000d 0x1d9e137826907a9 0x28fe16686b10a01) (w 0x2906137826907b1 0x280a521c0630275 0xd3c3894a4589e6 0x29263d48824948f))) (q (q (w 0x1d8a525c0fb026d 0x19cc003881d1056 0x22bc1f188a6949b 0x294623b870e949f) (w 0x21aa529c27b0771 0xc0a52ac86300d2 0x29660f68a57944a 0xb6a52dc0d10a09)) (q (w 0xcf43694a5d856a 0x7b41198a590576 0x29860f1823294bf 0x2332531c0dd12c1) (w 0x8aa532c3e907ca 0x1aac1654a119422 0x291e523834f14cf 0x1e8c1154a6981ba))))) (q (q (q (q (w 0x1404354870e8f47 0x22040f388a694d7 0x29be0c1813c94db 0x8ca3efc7df08c5) (w 0x1aa43894a7186b6 0xb7253ac4ff14e7 0x3741664a778496 0x29ee06e886494f3)) (q (w 0x140a53ec6690c39 0x6244344a7f87be 0x2a0e35587369503 0x1a542c57909fd) (w 0x289a3afc7610ebe 0x3ec29447618b4e 0x2a262e58746950f 0x167c2ef4a8b8e02))) (q (q (w 0x2a3e1ef84fe951b 0xf4a548c1010275 0xaec1a14a938332 0x2a5e37d873e952b) (w 0x292254cc37305e1 0x1cdc132867306ee 0xaa41774a9b8e66 0x3442b88512953b)) (q (w 0x2a861ff8620953f 0x4f2551c6b10a4d 0x34c09b4aa581b2 0x22142d3888e954f) (w 0x13c415e86d29553 0x2ab61d187469557 0x2abe45281e710fd 0x5e2558c07f015d)))) (q (q (q (w 0x13b42974ab38186 0xd0419f86d2956b 0x118c4a187fa867f 0x2ab24a1c5b30683) (w 0xd845384aad8e06 0x2ade125836c94e3 0xdc2558c2a31561 0x14521b5c36b045e)) (q (w 0x11fc34e437189da 0xa3c5384ab98d46 0xe4255dc3db07ae 0x2af61eb83dd0536) (w 0x1c8c365824305b5 0x2540574abf8492 0x2b0e302863a9583 0x14aa562c6830465))) (q (q (w 0x14c2563c4f30b6a 0x2b26375812709ea 0x17a629a85e90a61 0x2b2e03480631071) (w 0xb6a3e5c82b0f95 0x2b3611782b70396 0x2b3e026804f0609 0x2b4633786711325)) (q (w 0x592569c6050c6d 0x10c0aa4ad58ace 0x55c01282de95af 0xa441ed4ad981da) (w 0x164426585fc95b7 0xf7414e838e95bb 0x16fc2fd4adf87ae 0x131c2dd85fa95c3))))))) (q (q (q (q (q (q (w 0x19b4203863e95c7 0x554011815095cb 0xb7419a8ab695cf 0x9a41ed4ab785be) (w 0x2ba61b08a71071e 0xf5c1ee829b071d 0x2bb604a827895d7 0x29c4574838f051e)) (q (w 0x8ca574caeb06c2 0xf741c68393053a 0x7b41804aef87ae 0x2bce336873295e3) (w 0x8ca57ac5711251 0xe5c1804af7871a 0x14dc55a4af98dca 0x8c01282d895f7))) (q (q (w 0x2bfe336863495fb 0x2c063278649119d 0x26d2581c65b0e45 0x11431d49b584d6) (w 0xb8c15b89b4960b 0x1452171c3dd05ba 0xf3c5604b0781e2 0x1ae436782da9613)) (q (w 0x1ae436782de9617 0x1b7c2768b06961b 0x2c4626a86a2961f 0x14b23b7c76f000d) (w 0x1b9c31d4b138b6a 0xa445384b158c0a 0x2c660f88304962f 0xf741ed839314e1)))) (q (q (q (w 0x26fe1d389be9637 0x2c7636e81c705bd 0xad4481826f0609 0x2c8626386a2963f) (w 0x248a591c6e91205 0x29dc16f4b258ae2 0x2c9e2de892494ef 0xbfa594c3390da5)) (q (w 0x1bb43944b2b84d2 0x287e58f8a1e965b 0x240a597c24f0e4d 0x1cfa598c3970dca) (w 0xfcc0e54b33946a 0x2cde26a8458966b 0x29e0218047014d 0x2ce60ce838f07b5))) (q (q (w 0x186a59dc58f0a25 0x8ca59ec65d07de 0x2bfa59fc36506ba 0x181431a4aff880e) (w 0xe4c59583da9683 0x2d0e01385149657 0x2cda5a2c39505fd 0x19f451a4b478842)) (q (w 0x1f325a4c7450e82 0x285e1f58463142e 0x2d2e15a811912a1 0x19d455689491691) (w 0x2c5c5774b4d8dc2 0xa741ee4b1b9636 0x1b1c3114b4f86c2 0x8cc1d1874096a3))))) (q (q (q (q (w 0xb8c1eb4b53946a 0x1afc3a242e386c6 0x14f429947438e86 0x1d161858b308a67) (w 0x2c3a598c30f1695 0x4a44d64b0f8a76 0x278603989e0935b 0x28024f4c31713d1)) (q (w 0x1b5453e4a018db6 0x2a8636d8aa094fb 0x2afa583c6df160d 0x1ba452c4abf86ce) (w 0x2bae0cc8aea94b3 0x2ba224ac5ad0929 0x1ba452f4ae98332 0x1dae3b5800694bf))) (q (q (w 0x1a3b1c763000d 0x1e7c11540078ed2 0x1e7e3d0822a8ed3 0xaca115c7a50455) (w 0x1ecc15947a18f62 0xace3da82b28f4b 0x118a3d8c7db08c5 0x1f8423147b38fba)) (q (w 0x1f6e3f184628f6b 0x13aa231c7e508c5 0x1fbc27547dd8fda 0x1f8e3f884ea8fc3) (w 0x180a275c7eb09d5 0x202c30147e5900e 0x1fb640286028fd7 0x180a3f7c8090c05)))) (q (q (q (w 0x20b437c46039006 0x1eee41487ba8df3 0x1da23cbc8290f2d 0x20a43d847699052) (w 0x13ae41484ea8f63 0x1e42301c8290c05 0x20ac3b147919056 0x1e7e415879e8ec7)) (q (w 0x1fb23d9c82b0f65 0x209c3bb47ed9056 0x1e4e41387928eef 0x1f323cdc8270f35) (w 0x209c3e947cd904e 0x1fc641388108fa7 0x1f923eec8270fb9 0x20843ea47e5904e))) (q (q (w 0x1e41080068fab 0x1ed2115c8210455 0x1ffc3bc47b59042 0x1e1e3ff87868ef3) (w 0x1f3a3c5c7ff0f15 0x1ffc3eb47cf8ffe 0x1fa63ff87e88faf 0x1ff23fbc7ff0fed)) (q (w 0x1ffc3b547fd8ffe 0x1f6e3ff87da8ed7 0x1dca3e2c7c70f89 0x1f1c3c447738f8e) (w 0x1dee3e3877a8f13 0xaca3c6c7c70f19 0xc444d642b38f8e 0x1ffe36c8abe8f8f)))))) (q (q (q (q (q (w 0x2452401ca5905fd 0x19ec235480588ce 0x20262e0846a900f 0x3a405c071168d) (w 0x1444278881187ea 0x208636b858f0a26 0x2332413c34f10ed 0x2842414c64f0c9a)) (q (w 0x6a4415c2ad0556 0x116a416c2cf0596 0x72a48ac4d507e6 0x26b616f8a77004a) (w 0x296626a83f708b5 0x79c55fc6e90c75 0x1bfc14c83689697 0x196c39387210d4a))) (q (q (w 0x197c1b64b558daa 0xb6416f861d056e 0x2d5e0df86dd161a 0x2d6632e84d10d35) (w 0x1c92404c5b71011 0x90c0e64b5b84a6 0x2d760f489e1043e 0x1c0c53b836d05b9)) (q (w 0xaa41654b5f8d96 0x6fc15c82de96c3 0x2d964df89a896c7 0x2d9e07480ef001d) (w 0x1d925b4c6750d39 0x149429484e9081a 0x2db608e800e96d7 0xad45b7c1bd05bd)))) (q (q (q (w 0x192c47b4b718db2 0x192c4534b7391a6 0x1adc5af4b75915e 0x2dde26385f296bf) (w 0x13c40074b798b82 0x2254325889c96f7 0x23d432588d096fb 0xc041d089b496ff)) (q (w 0x19d44888221043e 0x18da5c0c1e70dca 0x181433a8b8383ce 0xa6c57b4b858dca) (w 0x2bde1ee83d7051e 0xa3c5c3c39307b5 0x1c9257bcaf7167e 0x29c1824b898d7a))) (q (q (w 0x1cd2053c6eb025e 0x1b1c376863f0cda 0xadc01582da9717 0x9ac1198acd959a) (w 0xb8c1ee83d70ffe 0x1394271882e85c7 0x2e3e2cf8534971b 0x26c25c8c9dd0595)) (q (w 0x26c639387250492 0x1d025c9ca670e25 0x1b641714b958df6 0x93c0e542e386c6) (w 0x1b2c16d82dd0056 0xd625cbc7270e4a 0xb721acc7690f6e 0x8ca566c2b7159a))))) (q (q (q (q (w 0x1d9214dc29b051e 0xdcc1e94b9981fa 0x272e2d189ca9737 0x43a2afc6f50abd) (w 0xe2a087c0070efe 0x1dfa1c5c79f0f7a 0x4cc1764b9d800e 0x2e8623b8504973f)) (q (w 0x36c06a81010edd 0xbb25d1c13d0276 0x2e9e07e8ba58562 0xad4185812d1385) (w 0x60c52549c38dd6 0x15cc2d185de9753 0x2eb62e88b949757 0xe225d7c6e31729))) (q (q (w 0x22d21c2c3850452 0xbb21c4c395073a 0x1bfc3924bb18d62 0x2ed6092800e9767) (w 0x4ac0074bb78256 0x90c0e54bb98a5e 0x1ec43f985849777 0x2efe0178402977b)) (q (w 0x25a25e0c4850e49 0x1aac1754bc38b26 0x2f1e0e982ee978b 0x14025e4c74d1729) (w 0xe741ec4bcb8ae2 0x2f3e18583d2979b 0x2f3a5e8c30b0605 0xd8c4344bcf872a)))) (q (q (q (w 0x2e660808b9897a7 0x178a4b7c12b12dd 0x1edc1aa4bd58af6 0x8ac3e04bd78ed2) (w 0x2f6e1948bd9870e 0x26da5eec5390a25 0xabc35949b78256 0x2f862e7852c97bf)) (q (w 0x1e525f1c6f30e25 0x1b8c3a34be58ed6 0x24b636f892c97cf 0x2fa612c825b0e69) (w 0x2fae12c825b0e71 0xc925f6c74d12d9 0x2fbe16c82e1056a 0x1f9e25f87b30fcd))) (q (q (w 0x2fa25f8c38f07b1 0x2f1612c8257178a 0x1eaa5e6c7511799 0x10742954bf38ed2) (w 0x105c2354bf58dce 0xad418582dc97ef 0x1d7c3ba80e497f3 0x13b429c852e81cb)) (q (w 0x7b41d28aec97f7 0x1d245074bfd8cf2 0x30061d48b9497ff 0x2d22601c749175d) (w 0xc2c1cb83d506c2 0x49c0074c058ea2 0x95c1784c07825e 0x8e438a4c0984b2)))))))) (q (q (q (q (q (q (q (w 0x30361a48be29817 0x23125e6c1991799 0x36c09e4c0f8ba2 0xf9c5c64c1180be) (w 0x2fe2609c5010a0a 0x23f25fcc6d906c6 0x19d43514c158ba2 0x1b6450982e0982f)) (q (w 0xd8c52e4c199186 0xc2260dc30b0db2 0x2f7260ec6eb025a 0x198c1c74bdd89da) (w 0xb843658724983f 0x308e37b87369843 0x1d5c4624c2586ee 0x1d4447e4c278e92))) (q (q (w 0x3082614cc271186 0x19d43a14c218db2 0x30b620e86349857 0x13b428b4c2f8cea) (w 0x1b8c3a48bac9863 0x30ce1ba87a2975b 0x16a42f0848f0e65 0x30de1bb83b6986b)) (q (w 0x2f4261cc5d11169 0xbc0074bd1856a 0x30f6034813c9877 0x302a548c0591521) (w 0x19d43a34c0b8476 0x13b429c895c987f 0x310e0fe82ee9883 0x1cda622c0f3001d)))) (q (q (q (w 0x25bc0074c4786e6 0x312e40f86729893 0x1cd2626c5a90e6d 0x19ec5074c4f8dee) (w 0xd9c331896c98a3 0x1d4443c4c538db2 0x25163a4894498ab 0x11cc4844c578db2)) (q (w 0x206432c4c5988de 0x31762398c5b8fb6 0x21ca62fc8250ce5 0x15ec2ef4c618c9a) (w 0x3196239899298c7 0x319e1ec8c1f0d49 0x18da634c6f10e25 0xd2461b4c6b8cea))) (q (q (w 0x9f414087a6986f 0x31be1be83b898db 0x31c633c81ed0c6d 0x2d22639c74918a5) (w 0x1b941cb8c05053a 0xe541ea4c058ea2 0x18d263bc30b18eb 0x107433a85350d9a)) (q (w 0x31ee363874698f3 0x1bac20f812f0a61 0x314c4df874098fb 0x264a63fc6fb0e92) (w 0x138c27f4c81984a 0x32161cf82329907 0xbb2643c6ff0e51 0xe445a44a0d941a))))) (q (q (q (q (w 0xe445994c898ea2 0x2cce3a8829d0522 0x322e152819907b1 0xa9426c819918cd) (w 0x19d455c4c678eae 0x32363a886751666 0x323e29c84ed17e9 0x2ae058816f0155)) (q (w 0x18ec31a82730465 0x1c9433186c70dfe 0x107422c40b18e4e 0x145424084029923) (w 0x2c0758c938a26 0x325e2348598992b 0x1c3a64cc6ff0e45 0x177a64dc4ff0c1e))) (q (q (w 0x9d45a94c9d891a 0x2ebe6298baf141e 0x1c8a64fc6790c79 0x32861198a130cc6) (w 0x279628989e50a29 0x328e39e86c70c69 0x1f6a652c3ab1691 0x1f7a653c5a90b46)) (q (w 0x234a654c5a90b46 0x19b439c4cab8ba2 0x17242e7846a995b 0x32c62538746995f) (w 0x2ba455d827514e1 0x178a55dc19915d6 0xa441194ae98976 0x12f42f04cb3853a)))) (q (q (q (w 0x314e6298390996b 0x32de29a86cd0c75 0x20ea65cc57b1165 0x13b44964abb9576) (w 0x32f61a883ba9977 0x115a65fc41d0a59 0x3112660c9b3080a 0xdec5064c4581d6)) (q (w 0x18d413981f2941b 0x9c2284cc38c76 0x10142284cc588b2 0x33260758514998f) (w 0x114a665c04108a5 0x1de03b83f1099e 0xfc620f812f0a59 0x1cfa666c4f5001d))) (q (q (w 0xa4c51a82330746 0x19ec5194293853e 0x19842c98920999f 0x19f41d5873e99a3) (w 0x2bc61d28af099a7 0xee2149c2930d45 0x10e409d4c099812 0xa6414682328873)) (q (w 0x335e241840299ab 0x206266cc4070881 0x336e32c83eb0f9e 0x33762808241003a) (w 0x21d466fc64110e5 0x19541f3890899c3 0x327664e85e299c7 0xbaa672c0530439)))))) (q (q (q (q (q (w 0xbba673c37903b2 0x1e8c3b58b9903b6 0xa0c1dd4ce98f4e 0x33ae32088748507) (w 0x1412617c6e3185d 0x1c42676c3e901b6 0x161c2354cef869e 0x119c2cb4cf18b1a)) (q (w 0x205432c45978b3a 0x1dfc085459d8ed2 0x61c65a4007800e 0x2bc010808e8eff) (w 0x13042fd4021815a 0x10ba67ac5c319e7 0x12942174cf78952 0x33ee038800e99f3))) (q (q (w 0x33f603d80ed02ad 0x1c8267fc6e5152d 0x167c2914d018eaa 0x34162c785109a07) (w 0x2e1a683c65b0e41 0x2bbc1ae8b3f1966 0x2c663748b189a13 0x2cce37086751665)) (q (w 0x10b24fdc34513f5 0x14bc29885bb008a 0x2c160218b049a17 0x1a92686c65d0c3d) (w 0x4540074d0f8cba 0x344e090852e9a23 0x2cfc1ea868d17d9 0xbfa5f6ca970cfa)))) (q (q (q (w 0x1d3454b4d15809e 0x34263ab8d089a2f 0x55268cc07502ad 0x1ac0c98d1b822e) (w 0x3476088800e80d7 0x347e5a7839107ad 0x222a690c1831519 0x55a691c8810c8e)) (q (w 0x2cd2692c1510082 0x1bbc64d4b3587ea 0x1d7c3e483ea9937 0x34a633487289a4f) (w 0x1872695c3451251 0x24a2696c65f038a 0x137c5c74d2f8af6 0x34c6302861c971f))) (q (q (w 0x48c699c129001d 0x34de27685309a6b 0x2fb259acb350a21 0x12c0fa4bed98a6) (w 0x304025800e9a73 0x1dba69dc3030602 0x2dac69ec0ff0206 0x126a69fc7df08c6)) (q (w 0x13b42874495892a 0x150c1f9850e8937 0x2cd62a18b349a83 0x163c3934d4385be) (w 0x351e26a86a49a8b 0x141257bc1a315ed 0x16842ef4d4987c6 0x302c1dd4d4b8aea))))) (q (q (q (q (w 0x13542fd4d4d86a2 0x14026a8c53d1a9f 0x149a6a9c5570aba 0xc5c4c24d55820a) (w 0x355e30286d2930b 0x3566287802d0a25 0xb6416e82b91875 0x35760c481369ab7)) (q (w 0x1d0a6afc2a90d65 0x9dc0bf4d618cfa 0x25062a289409ac7 0x359626a853d0be5) (w 0x18d26b3c4db0bf1 0x1b843408d698832 0x35b604e817e9ad7 0x35be37086750e79))) (q (q (w 0x249a5efc32d17bd 0x30b26b8c4ed0a76 0x131c2354d738dce 0x19ec2e087429aeb) (w 0x277e3a789de9aef 0x2d8a251c4a302fd 0x1b9c2984b638dba 0x35ee12781c89af3)) (q (w 0x5426bec2a11345 0x6540ab4d7f832a 0x360e04281529b03 0xb624aec6e712b9) (w 0x145a6c2c1bf062e 0xfcc28a4d878c32 0x35b62e18d6c9b13 0x362e33d85d30e85)))) (q (q (q (w 0x2802663ccc5198d 0x1b5c59d4d8d8c0a 0x363e37d8cd29677 0x364629784a50a61) (w 0x5326c9c1890bbd 0x14526cac19300fe 0xee26cbc5130902 0x1bbc4b84d99850a)) (q (w 0x36762c685109b37 0x367e295804d0a5d 0x4ac212c4250a59 0x368e1a7890c9b43) (w 0x18726d2c12b0a69 0x19409d4da78cb6 0x36ae15186a29b53 0xb2a6d6c5a71b35))) (q (q (w 0xc741104daf81a2 0x1b6c6c44db180de 0x2f0e36b8bc29b13 0xbc26d9c4ed0a72) (w 0xe3c1e94db5839e 0x36e620f89b29b6f 0x341a6ddc42108ad 0x16fc4b74d078daa)) (q (w 0x132c1f784529b7b 0x370615086a49b7f 0x1a6a6e1c0d1135d 0x18c09e4dc584da) (w 0x37261f985109b8f 0x39c15c84f5019d 0x271c2354dcb822a 0x196c64c49c78a66))))))) (q (q (q (q (q (q (w 0x373613586a09933 0x2962212c11f0849 0x36fc4e34a5980f6 0x271e038811f083e) (w 0x18826dfc4f11b11 0x170c2fa4dcf8c0a 0x27462da89d09ba3 0x2c0a4cfc759133d)) (q (w 0xdec1da4b038daa 0x375636487209ba7 0x1b5c23d847f0a1e 0x1b9c20e863c9baf) (w 0x376e0d085fa9bb3 0xaa46eec37b05d9 0x37861a782c89bbf 0x26b26f1c4f512b9))) (q (q (w 0x130c35149ad810a 0x363e3a48d8e9bcb 0x186a5d7c749175d 0x37a61f98de78c0a) (w 0x27e609e89f90bc5 0x105c26183f308a1 0x37b60d2861e9bd7 0x14aa6f7c67f0d39)) (q (w 0x15ec27f4df1885a 0x3c429d89a69be7 0x126e1f9849a934f 0x14ba6fac4f30a5d) (w 0x186a6fbc4f30b92 0x35ec30d4df98d9a 0x35ee35d86cd0c42 0x87a6fdc4d508b5)))) (q (q (q (w 0x3a46df4dfd83ce 0x380603881549bff 0xea41844e03823a 0x381e3aa898c9c0b) (w 0x3422704c6eb0611 0x1d243904e0b8626 0x383636a86fb0cb6 0x116a707c39705fd)) (q (w 0x1b5c2874e11810a 0x79c1824e138b1e 0x3c436f82de9c2b 0x9c01681529c2f) (w 0x2ad63758ab49c33 0x1ca270dc59f0be9 0x1b7416f4e1d8ae2 0x39c16f4e1f856a))) (q (q (w 0x54a710c6dd037e 0x170462849ad935a 0x388e12681c898a3 0xb72702c6e51c09) (w 0x6fc70f4e25861a 0xd3c1db4e27861a 0x331424184049c53 0x131c6674e2b88a2)) (q (w 0xbba667c74f08ca 0x3b40074e2d9236 0x10a46664e2f81ce 0x3336373852d0a5e) (w 0x38c60df82b705b5 0x8824bfc28912fd 0xc02719c1e3051a 0x13842934e358dd2))))) (q (q (q (q (w 0x129c022842e9c6f 0x18d271cc45108b6 0x155c2314e3b8dc2 0x1b9c6204e3d88f2) (w 0x28863748a209883 0x38fe33a86e10c79 0x39061bf83811325 0x2d2a721c02f0391)) (q (w 0x37c3b74e458c0a 0x15ec53a4e4781ae 0x13c407587709c93 0x2ace0608ab29c97) (w 0x27462c484f313a1 0xe7c5098d290465 0xcec0b24d29874a 0x1304265846a9c9b))) (q (q (w 0x33fe4df8cfe9c9f 0x3946082891b05d9 0x1c8412983350465 0x46417f4e538e4a) (w 0x20ae41582ca9cab 0x5e224dc6db0935 0xd4c3894e579c9a 0x2b0e20e8ac29cb3)) (q (w 0x6ca4b4c58d12d1 0x1dac3c98109178e 0x1c5272dc7a70f46 0x39761a982c9047e) (w 0x424177803d0a4d 0x398624584149cbf 0x27be1bd85a713dd 0x2dbe36f80f316dd)))) (q (q (q (w 0x2dc265dc5391975 0x2bc25b8c30d01da 0x61c2f04af18dd2 0x2b4e0f68ad29cc7) (w 0x13fa732c7d3103d 0x258c2924e679c3a 0x39ae3028c2e9cd3 0x29f2736c6d105bd)) (q (w 0x6541eb4e6f838a 0x13b429c8d889ce3 0x19d43708a969ce7 0x30b63028c2c9ceb) (w 0x100273bc1830771 0x6841ed4e798906 0x1bbc2d387329cf7 0x248e2bd89229cfb))) (q (q (w 0x1d0273fc6590e21 0x78c64f4e818dc2 0x36de0ca8db6993f 0xc5c36e835b1c61) (w 0x29c41c88ada9d07 0x27aa56dcd1f169e 0x129c21549eb872e 0x4cc2944d1f8c6e)) (q (w 0x1b6c1f985169d0b 0x347e68f8b4a9d0f 0x18ea6f2c67b1bc9 0xc02744c1e90842) (w 0x15244c34e8b8576 0x534042854a930f 0xd141ea4e8d82a2 0x3a4636485169d1f)))))) (q (q (q (q (q (w 0x33a738c31d1ce1 0xa2c56040cf82be 0xa2e042814e82bf 0x177a749c49f0bf9) (w 0x11c42c24e958b4e 0x364e2d38d928b0b 0x3a5e26a85430bf9 0x30d424586a91431)) (q (w 0x2b4e3748ad29d33 0xeea74dc4b10bc1 0x4546f14e9d8312 0x1a9425086869bc7) (w 0xbc2004e9f8d3a 0x198426886a49d43 0x3a962a0895c9d47 0x36f2753c6530d35))) (q (q (w 0x1d2473a4dbd8a7a 0x126e29c849a9ceb 0x269a6ffc5471bfd 0x15046f149a78dbe) (w 0x24562a189149bc7 0x2de2405c5491015 0xa945e64b798e9e 0x350636d8d40979b)) (q (w 0x32626ebc47d1bad 0x152452c4c998daa 0x267e36c899e94b3 0x38c26f5c5391bd5) (w 0xc6c7104e318dba 0x20162c588049c43 0x2d7a410c5431041 0x1b8c63c4b5f8df6)))) (q (q (q (w 0x325636f8c9498f3 0x271a671c57f19c5 0xc2c58d49c78a82 0x2d760048b5c9637) (w 0x323263fc6e518fd 0x1b645cb4c8d8dc2 0x2b6e3a88ada972f 0x2bda629c75118a5)) (q (w 0x1afc5c54af78eb2 0x328636c8ca09717 0x30fa64bc465192d 0x1d445f64c3f8dc2) (w 0x350e53b8d4297db 0x18e631c86c10c79 0x325231ec2b91c41 0x1cc5ae4c9589e2))) (q (q (w 0x31662bf8c5896bb 0x2fb25d7c6e3175d 0x1b7c6a14bed8db2 0x115c0168cc09a87) (w 0x192432688f29c43 0x210432088429d53 0x3ab60d589609d57 0x118a757c1b71835)) (q (w 0x361a758c5730af2 0x1c943938c210d92 0x348e5808d229d67 0x19e565806710a5) (w 0x1aca565c12d1149 0x41c173876f0fd6 0x1494482840d0816 0x13841f183e50a46))))) (q (q (q (q (w 0xb3275ac4e109fe 0x1d2c5074eb78362 0x359e3a78d669d73 0xa7e331829f0d49) (w 0x206275dcbcb0e41 0x120c3934ebd8fd2 0x3b0626b85fc9d7f 0x153a761c4811d41)) (q (w 0x3b162fb85f909aa 0xbaa600c6e51801 0x3a763c3290656 0x41409c4ec980de) (w 0x1bec3a68e809d97 0x1bec37286d29d03 0x198c1b387269d9b 0x16242c8846a9d9f))) (q (q (w 0x13542a185f29da3 0x3b5607f85249da7 0x3b5e03781e5043d 0x223a688c11f1a21) (w 0x2407c4ed98c9a 0x103c4174edb801a 0x1ecc3fd85b09dbb 0x3b8622285129dbf)) (q (w 0x13fa771cc450a2e 0x1dbc69384630aee 0x41c15882ee9dcb 0x15fc52884fe9dcf) (w 0x1d7c3ba80e09dd3 0x34660768d189dd7 0x3bb608a80e702a1 0x55a777c1051c59)))) (q (q (q (w 0xf6a778c5450342 0x172c2354ef392fe 0x88a77bc5d31deb 0xadc0de8ef3079e) (w 0xb641b08b6f071e 0x3c403c8195037a 0x166428b43cf8632 0x3bee1e7892a9df3)) (q (w 0x18f4007806f13a5 0x3bec1e7831901e2 0xc6407889d29dfb 0x100c77c4eff9df6) (w 0x1a7c2ea8d629df3 0x121423e85d58ea2 0x358e232831907b6 0x145c241847b0ba9))) (q (q (w 0xf6c77c84651ac6 0x13c47258161071e 0x3bfc0a5806f001e 0x3bec77e8a7112fe) (w 0x1b7c1b0836306b6 0x151c1e7831901e2 0x1a0c3a3414b8a76 0x6dc1448db68bab)) (q (w 0xc64078814b05b2 0x392e08b814c9ac7 0xb7415b8d630465 0x52c18c82d9036e) (w 0x8620a5c6df01e2 0x36c40074d6383c2 0x8540ab4ef9879e 0x21464a4efb879a))))))))) (q (q (q (q (q (q (q (q (w 0x3bec0df82211df2 0x3be607883190296 0x1bc4bf8d630465 0xd841ad82b9001e) (w 0x3c436f82d905be 0x36026b1c3cf0632 0x52c18c80f1041e 0x6546924d819ac6)) (q (w 0x1b7c16e82b9001e 0x52c1e7831901e2 0x52e6b18d811df2 0x3baa1e7ce930bed) (w 0x358e08281070212 0x36062ac855d0bb9 0x1f82749c5371c25 0xad4712455d8aba))) (q (q (w 0x38961a887128fc3 0x432141c1850505 0x3bae17682eb0072 0x3be60758b631929) (w 0x3bee02080450a59 0x2c2df81251999 0x1b9c20e8ac69dfb 0x1bd42d58732958f)) (q (w 0x3c0648b87349dff 0x264a781c7d90829 0x1caa782c5ab0b5a 0x1d2c600472b8556) (w 0x1ae436685169e0f 0x178423885de9e13 0x1dac3ce81dc88e3 0x22bc32088b09e17)))) (q (q (q (w 0x217c18a88b29e1b 0x124c2068a4c9e1f 0xc1247fc8ff1432 0x18145c14a4d9222) (w 0x3c46343869e9707 0x3c4e12782430d3d 0x1ce25f2cbe50365 0x169c39c4f158b5a)) (q (w 0x1984266869a9e2f 0x7641c08a1c9e33 0x1bac093852e9e37 0x120475f4f1d89ea) (w 0x1c9c37e85949d7f 0x6ac1664f1f8e46 0x265e4cb8d169e43 0x3c8e11080250435))) (q (q (w 0xb2c792c0dd10d9 0x3ca653086389e4f 0x592795c30f163d 0x2ad2796c0cd0ad6) (w 0x1fcc2c04ab58242 0x10b429647f38f62 0x6c5f24f2f999a 0xf62798c2c90596)) (q (w 0x33f2799c2530492 0x10242914f358632 0x8c41b44f378b5a 0x6bc1644f39845a) (w 0x3cf61868a5c9e77 0x3cfe2d285a10fbd 0x28927a0c25b0ce5 0x3d0e17f8b6503be))))) (q (q (q (q (w 0x3d16076830f1639 0x20ba7a3c9bf0e8d 0x1ba470a482f87c2 0x3bc2a385109c2b) (w 0xc345b74f4987ea 0xaa408282ec9e97 0x2e0e3748b829e9b 0x24127a7c57b0a01)) (q (w 0x1142154f518b4e 0x356c3688b069ea7 0x1b7c0788d2505ba 0x18dc0278634960f) (w 0x3d5e0348eca9eab 0x3d663ef87d30829 0xc126d2c4291b49 0x169c75a4f5b8242))) (q (q (w 0x61c2f14f5d8dde 0x3d8606e81389ebf 0x34e61808d390605 0x2d827b1c0ef1de1) (w 0x1b8439f4f658696 0x3da620386389ecf 0x5fa7b5c4e901c9 0x1dbc7814f6d833a)) (q (w 0xc242038a869e07 0x3dbe374863f150f 0x35527b8c02d0801 0x186a7b9c2ef0d62) (w 0x14927bac61d1c86 0x1b8468b4f77820e 0x2b5e0258ad69a2f 0xeb27bcc12102a9)))) (q (q (q (w 0x1241d64f7b8306 0x30c00743ad809a 0x4145064f7d805a 0x2a0c1754f7f8b4e) (w 0x4145d88d549f03 0x3a4e2768e929763 0x163c36b84ed1ab1 0x1e6411e879e9f07)) (q (w 0x3e1e08c89389f0b 0x3e2e0428f898a92 0x395279dc34d1e75 0x15c427f4f8d862a) (w 0x3e4615a83009f1f 0x264a7c9c11b0299 0xd343d44f9584ca 0x1af41804f97868e))) (q (q (w 0x150404084589f33 0x25f63b1897c9f37 0xee27cec74f0d35 0x1e4c3d14f9f8312) (w 0x1bc42bb870e9f43 0x3e9608d852c9f47 0xb6a1d6ce770759 0x1a73bc6b50d8a)) (q (w 0x13c2164fa781ae 0x3eae105861e9f53 0x29a27d6c1a50591 0x1bbc3884faf8af6) (w 0x3ece2ba8ad09f63 0x17727dac1a5059d 0x3745c84fb78b4e 0x46c5738ccc9f73)))))) (q (q (q (q (q (w 0x1242164fbb832e 0x3efe1f185029f7b 0x1e8a7e0c3731e99 0xac0e44fc39732) (w 0x28de2d38a369f8b 0xbaa7e3c2ab0591 0x19bc3994fc9855e 0xf8c5c84fcb8b52)) (q (w 0x320a7e7c0dd1f9b 0x3741674fd18aee 0x3f562d684629fa7 0x313a5eec6d717b9) (w 0x74c3b24fd786ee 0x4144834fd98f46 0x1bcc1a587109fb7 0x3f7e18689029fbb))) (q (q (w 0x26ba7f0c04d0855 0x6247144fe387be 0xdc01a8f729c53 0xcc40ae4fe5820a) (w 0x1dbc5d382b1017e 0x1e6205fc4630f12 0x4b457d415d8f3e 0x5760ae81dc8663)) (q (w 0x1e9a198c6eb0661 0x3ba23c4c37d06ee 0x8dc1644fe789c2 0x1edc1ab4fe99e62) (w 0x15f45744feb8ed2 0x3fb6084876495d3 0xb227f7c0ef02a5 0xaa41da8a1d03f6)))) (q (q (q (w 0x2e765ce8eea83f7 0x36626c1c5411b05 0x1240bc4d998316 0x3fce2a0828a9fe3) (w 0x3fd61b981cf1439 0x4e27fbc0df0ec9 0x3c1a7fcc0590206 0xcac1da4f078b8a)) (q (w 0x21e27fdc7a5065e 0x257a7fec8671c0a 0x16b42918fff8926 0x12a4049842ea003) (w 0x1532801c455015e 0x153622b845509aa 0x1fe42c184610829 0x4e40818d3d0fb2))) (q (q (w 0x146c203854d00a6 0x398429150058262 0x359e2e28d66a00f 0x40261d4874f0e85) (w 0x21e4805c3a91ce9 0x31a62bb8c68a01b 0x1e92807c6570e21 0xac07b432f865e)) (q (w 0x3ac2808cbf91836 0x16409c50139a7a 0x405e3de8386a02b 0x40661b18759172d) (w 0x11d41f48fe5017d 0x14042818ecb1aa6 0x241c2708d550922 0xe7474040bf820a))))) (q (q (q (q (w 0x1ca437687329d03 0x20543798e7ea037 0x407e3798710a03b 0x40864528c011189) (w 0x118a811c1c7001d 0x10d469350258b56 0x10d450b5027802e 0x149c09c8491002e)) (q (w 0x40a600b813c886b 0x11d44838d530869 0x10d627085010a06 0x3c04815c62f05e1) (w 0x3c0c3fd85b106f6 0x228a3fdc4910ec6 0x1c34167502d92a2 0x1ba437288faa05f))) (q (q (w 0x11bc6935031860a 0xd340d782cea067 0x403e1a8900ea06b 0x1b8434183ab152d) (w 0x40e626a8450a06f 0x1a9281dc5b708d5 0x32b431c503d8cb6 0x276e18789da995b)) (q (w 0x383a80fc349203d 0xc0854e0f8626 0x11d47588a170f06 0x124c7ac410b8ae6) (w 0xc4c1cb8302a07f 0x410e0f8863aa083 0x1afc3768c470605 0xe341c98232a08b)))) (q (q (q (w 0x22ca824c303208f 0x276a825c85f061e 0xec00349db856a 0x69c1a682cea09b) (w 0x3e9e06f8fa6a09f 0x3212828c6f508c5 0x414e4018c85874a 0x33d482ac58908d5)) (q (w 0x152481c505795ba 0x308e1bf8c22a0b3 0x213a028c09300a1 0x1cda5fcc84d17f2) (w 0x38ea82dc6f70652 0x11aa82ec6750c0a 0x4186263905f89a2 0x1fba820c6e52081))) (q (q (w 0xc4c0a850638fb6 0x15fc2bb87dea0cb 0x41a632d861ea0cf 0x1a7e3c34b1f8d) (w 0x11d4693506b816a 0x1be2836c5010a06 0x25822adc55b065a 0x1c3a37cc0df0352)) (q (w 0x3834450506f8d56 0x224a838c8a3113a 0xc6416c4c199832 0x41d673085dca0e7) (w 0x265283bc04703e9 0x1b045a48a0f066a 0x1b54834861b0496 0x41e637d8b030cb6))))))) (q (q (q (q (q (q (w 0x11aa6a7c5491a9d 0x1d5c45e507b8dfa 0x131c83d507d8eaa 0xa4711507b89a2) (w 0x1b941cb8bc88053 0x388e3ac88f09793 0x41fe3a6874b1179 0x388e83f8e231189)) (q (w 0x3f5283fc6751ecd 0x18146354fd58b56 0xe5c3a050818dc2 0x1d5444d50838dca) (w 0xfac3e78794a10b 0x4226253869aa10f 0x186a845c6c70c35 0x1a0c75c508d8d82))) (q (q (w 0x41c5d24eb98dc2 0x423e33481c8974b 0x224c4518e81113d 0x274e18c89d29d03) (w 0x2162848cd1d02a1 0xbfa849c195033a 0x124476f50958252 0x42661bc87a6a12f)) (q (w 0x1c4284dce411dbd 0x3a04450509d8d56 0x21a40cc8830a13f 0x428e33e8a70a143) (w 0x397a852c3a91c69 0x42a672390a78552 0xf52855ca3911a5 0x2146fd50a3a146)))) (q (q (q (w 0x42be0ce8870a15b 0xe42858ca7b1091 0x1e400750b38cbe 0x6ec32f861ea16b) (w 0x25fc1cc83daa16f 0x42e67418d8514e2 0x2d2285dc3a91e85 0x21225a4c6e5137e)) (q (w 0x361443950bd81ba 0x1d346298498a17f 0xd8c4c24c5386c6 0xf5c1c6897ea183) (w 0x25fc5c350c387ba 0x2e1e861835d167e 0x3582669ccd316a5 0x431e50990c58756))) (q (q (w 0x1b140db8d8f16a5 0x432636c82dd05b2 0x45c04d8e5702fd 0x25ee35a897a8137) (w 0x1b2c15b89950e8d 0x224406e884e9caf 0xaec0b38342a197 0x42a27a1cf430466)) (q (w 0x3eb430f50a989c2 0x433638986530d56 0xb22867c34f0e29 0x152414550d18d56) (w 0x3cc411b83b48517 0xd343d350d38592 0x48c00750d5868e 0x216406e889aa1af))))) (q (q (q (q (w 0x436e8688712a1b3 0x21459b50dd8c26 0x61441850df8a92 0x438e333846aa1c3) (w 0x42b2872c40d0a4d 0x1d2483c50ad8a92 0x439e06e885aa0f3 0xeac2ea50e9913a)) (q (w 0x42487245d58dc2 0x43ae0cb8870a1cb 0x264a876c1931061 0x431c62b50ef869a) (w 0x13846aa4c578e92 0x43c605f8434a18f 0x373a879c2a30441 0x54a6e7c6dd037e))) (q (q (w 0x43c287ac0850a92 0x4ea878c10514f6 0x41421a50f780aa 0x1e3c0d940bf817e) (w 0x21f45e4887ea1f3 0x6fc79e50fb911a 0xa547a14f3d8dba 0x3d0e1cb83d50512)) (q (w 0x1c8c352826d1425 0x1b6433084cd1e32 0x335433e86a0a1fb 0x1c8c23e835f1426) (w 0x1b6437d86610e42 0x43fc77b8c56a1ff 0xdcc50e51018e92 0x38fc7fa8e74a207)))) (q (q (q (w 0x441e51889bea20b 0x442636c8a130e49 0x4402885c27b1311 0x7c83651018ae2) (w 0x3e9e06e8fa6a21b 0xaf470a510f8076 0x444e83384fea223 0x445633a82990d39)) (q (w 0x445e00f834d17c9 0x2d2a88cc2b51c29 0x77288dce150d9e 0x3b9c5d2911d84ba) (w 0x21445fc885ea23f 0x34f4245846297f3 0x36c2f08bab08e2 0x38d2890c5a70266))) (q (q (w 0x674456512383ce 0x43063ac90c0a24b 0x38e61508e391621 0x2e1a84ac1e52129) (w 0x88a893c759033a 0x44a60df8e8312fe 0xe3a725c06f1c95 0x39c673883dd052a)) (q (w 0x20ba701c5491c05 0x36c3b7482f87ca 0x8dc1dd512b81aa 0x3e366428f8ca25b) (w 0x44be06890eb0299 0x25aa898c23f0591 0x3d041da51338f12 0x131c2fc51358e6a)))))) (q (q (q (q (q (w 0x1d5446151378eaa 0x2fa41da51398eb6 0x44f664f8e52a277 0x341c32d86d52115) (w 0x45062e1846aa27f 0x450e3cf87bd0705 0x451642f913f10b5 0x451e79181cd0435)) (q (w 0x6ca4ddc9bb2235 0x452e1659149847a 0x38128a6ccb307b1 0x65c0a8514f81f6) (w 0x40c3b551518232 0x241c8908522a2a7 0x9045eb512189c2 0x284c55b515584ca))) (q (q (w 0x3d4c110515785ba 0x456e0dd8a7ca2b3 0x18da879c08321e5 0x10e42f1515d8cf2) (w 0x10e608281891aaa 0x8828afc28d0445 0x1d0a8b0c28d03c2 0x428e3a882a12146)) (q (w 0x1a8289bc5c3226d 0x284c38f828d0cfe 0x45962d38906a2c7 0x8ca8b3c7551a0d) (w 0x12042004a7d94fa 0x38c45858a7ca2d3 0x87c11182691426 0x38c62bd8f5c94fb)))) (q (q (q (w 0x18727aec0791d91 0x1d9479f516b9cf2 0x1cd43368636a2db 0x29f60df8a7ca2df) (w 0x39e28b8c03d1e05 0x39e6310861d005a 0x45ce36086c505be 0x327a8bac2550465)) (q (w 0x25da8bbce330896 0x25de16e82d9056e 0xf728bcc4071aa9 0x45ee0ce8b390496) (w 0x2d4a7f8c04d1fe1 0x131c8b14ca5994a 0x18f47ae8a7ca2c7 0x19741f7861e94fb))) (q (q (w 0x45f63028da69ebb 0x19f4110826f0e85 0x43241af8a1319aa 0xe8c66a50c98636) (w 0x46062b08594a2ff 0x36166c28b0b1cf1 0x45628c1c41b08d5 0xaec48884a719aa)) (q (w 0x446e0f38e152236 0x4e289dc37d2275 0x1274217515980b6 0x18e28c2c45708b6) (w 0xfdc30f51878cda 0x7c5c851898382 0x1ad43608620a317 0xbbc2489170a31b))))) (q (q (q (q (w 0x463e2708527120e 0x41d679f9075144d 0x7da8c8cacf001d 0x88c10f919384d2) (w 0x15fc2bb8992a32b 0x18363068502a32f 0x2f6a5cdc3451735 0x279c856519984ba)) (q (w 0x17728cdc4d521be 0xe941845007a00e 0x467e2638f52a33b 0x1a928d0c4d10bf9) (w 0x1e6c79f51a3899a 0x469e85783d6a34b 0x284276ec4131db9 0x101c8c351a983b6))) (q (q (w 0x41b400f8502a30f 0x2b1448851ab859a 0x285a562ce350576 0x140400191ad8af2) (w 0x6ca8d5d1ab0a06 0x46be16582cd069a 0x6ca8d6c0012359 0x445c53c4fa19f42)) (q (w 0x404a88bc0dd0596 0x1384281850107d2 0xc5408c912ea027 0x46c6215863ea25f) (w 0x3bca84cc3752131 0x39c41b2835d071e 0x1b1c6d34e71832a 0x8ca779c6d522ce)))) (q (q (q (w 0xc2436782bb22ba 0x2d528d9c6e9190a 0xb3a5aad16720f6 0x3faa83dcb91221a) (w 0x46d6194910d847a 0xa84331904707a9 0x1bec7a151b78622 0x400a7a1c311170e)) (q (w 0xe3c1eb50038106 0x3e167c281dca373 0x2e528ddc26b1361 0x46f637d873f0956) (w 0xd8c17185ed172d 0x290e0c38a428bdb 0xb3a6e3c1871b8d 0x6748dc51bf868a))) (q (q (w 0x470633b8638a373 0x46ca8e1c6630721 0x93405651c583da 0x47263088502a38f) (w 0x26fa0afc08302bd 0xf528e5ce750cc6 0x244a60fc723183e 0xdcc1eb91cd8306)) (q (w 0xaa41658f4d068a 0x470c4b651cf81ba 0x19dc35151d19cea 0x475633b869aa3a7) (w 0x390c20083651d7d 0x196c30d861d005e 0x2bba721c6050daa 0xfbc78f4aef832a)))))))) (q (q (q (q (q (q (q (w 0x53278fc6d50c36 0x423c31051d780e2 0x1a72847c6d50c36 0x2ccc33a8e752386) (w 0x181432d8f1ea387 0xfdc0e386209e3f 0x476e75f8400a3b3 0x19dc23551dd838e)) (q (w 0x2c0c34e86fd23bf 0x401c72387d8a3c3 0x18d2803c4e10a02 0x1c9434686b50d72) (w 0xdcc376818307b2 0x122c78a87330bc2 0x15cc3938f590926 0xec80385710af2))) (q (q (w 0x169c50c8907080e 0x193443151e389c2 0x351a8f3c87323cb 0x47a6475838f0cc6) (w 0xfbc23584c30d49 0x47ae30d86fd1966 0x181432d8b031932 0x20a28f6d1e70daa)) (q (w 0x47b48f7c8811c86 0x275a8f6c4fb0582 0x193459f88730cf2 0x193447549d790c6) (w 0x275a8f9c88723e3 0x23aa8f6d1ed0792 0x46e444351f5a372 0x32cc64c91f50c9a)))) (q (q (q (w 0x3c7c8f951b9853a 0x369a78fc3dd0342 0x46e478f51f38daa 0xb048f7884923c6) (w 0x275a8dcd1ed09f6 0x46e41ae89d79966 0x47b618e8e70a373 0x8828dcc8492372)) (q (w 0x1b1c8f551f592fe 0x196c36a8b031932 0x46e68dc8874a3d7 0x470c76cced911ed) (w 0x23da8f7d1ef23d6 0x19e4326869d0cb6 0x32cc8e18b3f111e 0x1a0c68b51f786ba))) (q (q (w 0x47be8fb91ee9a2f 0x47ba8fbc6830c6d 0x47e616084fb23da 0xd7459f8cb31335) (w 0x1bec754865b1606 0x46e48fc88749337 0x193442d51b99092 0x214c42591eb23f3)) (q (w 0x24ec326889ca3f7 0x193443d51fd8632 0x3c7c46551ff913a 0x32cc2b88e950342) (w 0xb8c5668b970306 0x13ec8fe91ff0db2 0x186c8ee8894972f 0x181432d91eb0c3a))))) (q (q (q (q (w 0x13ec8fd8b970daa 0x19e434e4b97a372 0x47fc59f865b1966 0x46e45cb835d06c6) (w 0x3a568f6884c972f 0x3a544b38e711091 0x2e5e5cb81f92372 0x3a5636e81bf22f9)) (q (w 0x222a78fd1eb1d51 0xc641b18f1f1ce2 0x2e5c42e88cf113e 0x193447b4b97a372) (w 0x470c469888f23d6 0x23ec4cd888a9ce3 0x47bc1b18e709337 0x2e5c42491ed1336))) (q (q (w 0xd8c8ee4b9789f6 0x196c721861d0c36 0x348c44486d50c0a 0x7048ed861a9e3f) (w 0x1b543028da70cb6 0x369c8f6885a9b4f 0x128426e517d89f6 0x1a740d0819f08fa)) (q (w 0x196c4c683dd0d4a 0x217447982a1063a 0x193c3258f1f22fa 0x10aa8bec4fb0862) (w 0x196c24e885b1b62 0x19e4351869d1e52 0xd9453082a1167e 0x46e628d8db186ba)))) (q (q (q (w 0x45f48dc91ed10b9 0x10c4327864b1e3e 0x2e5e3ab84fb172e 0x216a53fc0d114fd) (w 0x22228bec85323d6 0x47b48dcc88123d6 0x1924320875722fa 0x46459551db972e)) (q (w 0x260c42451dd832a 0x47d4139869ca3f7 0x25fc0428b3f0cb6 0xd74431886b10e6) (w 0x19248ed91fb1092 0x476e3ab8b970c82 0x2c0c2b886c71445 0x288e36a865b131a))) (q (q (w 0x2e5e5cb864723b5 0x79c75790471c69 0x24ba8edc317056a 0x5de0bf81770b72) (w 0x2cfc1b283911a2d 0x345e1889126925f 0x40f2757ceaf208d 0xab4836503d89aa)) (q (w 0x229c8f588aea24f 0x232c8f588eaa3f7 0x31848f5886aa3fb 0x48061c7914ca3ff) (w 0x275e1ae89d710e9 0x47fa8f7d1ef1335 0x275e0fc864913ae 0x47ea8f1d1e310e9)))))) (q (q (q (q (q (w 0x478c32091b9236e 0x241c2b881050e4e 0x448443284e10a02 0x44dc330846aa3c7) (w 0xd0c0b18b250e4e 0xf6465986ff0576 0x3f6c43e819d072a 0x2c9606e89d7110e)) (q (w 0xf6426a89ed071d 0x44de1509125115a 0x44dc63ac31118e9 0x2228ffcfdb0542) (w 0x446c1108f230082 0x2dd4465831115ee 0x3f6c8ff88cf14da 0xa84098851b0c12))) (q (q (w 0x47a40c183d894db 0x351c8db91fb1226 0x47f415080dd23d6 0x233c6d388cc95ef) (w 0x29b627d8a6d15ee 0x263435285891ae9 0x2bdc75188cd0cb6 0xa84536864123fa)) (q (w 0x2242536c9d7164a 0xa846a391b71fb6 0x29b443d88951136 0x2c2536c9d723c6) (w 0x21f420385710dd2 0x448405f8a190a02 0x13848dc86411116 0x15c44c889a08163)))) (q (q (q (w 0xdcc4c281830bbe 0x2646150831707aa 0x2c24d0cfdb23f5 0x2c6a058c6d91322) (w 0x221c7ed887d033a 0x26464eb8a6d0162 0x9d48ae8b1111d9 0x1b3c15b82330ece)) (q (w 0xb6416e886b036e 0xf5436c80d112f6 0x44923b3c3170542 0xf547578907020a) (w 0x264418b82a1130a 0x2c64eb8a6d0162 0x26464d790291a4d 0x29b618890af170d))) (q (q (w 0x46e473886411335 0x227c8e188a29337 0x22d48e188b095ef 0xc441c483d49637) (w 0xa843208fdb1636 0x23dc8f588d28713 0x2c947a189a0964b 0x24321c4c99b0712)) (q (w 0xe224d0ca632292 0x2b7a058c9d70162 0xe261918887033a 0x39c64b08611135d) (w 0x2c4476286771da1 0x225444f889b033a 0xb941c482a11ce2 0x29ec4eb813109f6))))) (q (q (q (q (w 0x146c058859f0b4e 0x2f2c2fc43898c82 0x220444384d5033a 0x40a62d3859f09c2) (w 0x31d4892d137114d 0x275c1c490290542 0xe2605885a714f6 0x16241c78d7513d9)) (q (w 0x3a8c0ce8ec507b2 0x31d68dc91fd0542 0x218c3b391cd1309 0xf523b3c6410b4e) (w 0xa8418b91251d5e 0x31d41c4876710c6 0x275c098851b09f6 0xe2605885a70b3e))) (q (q (w 0x473a3b3c0d1217d 0x21ec87d8bc90646 0x275c0988709111e 0x2e5c1c480b10b3e) (w 0x40a606e80be98eb 0x2c4384859f213e 0x2c63208b970712 0xa8458d831107a9)) (q (w 0x19040588b1b072a 0x2c663a8b970712 0x2c9284fd0f1172d 0x2c484f91fb1e86) (w 0x2c663a8b970712 0x266c18b8c5310f1 0x2e5c4eb83890162 0xe2633c8b108163)))) (q (q (q (w 0x21944d78611059d 0x22b41c488b09337 0x77c8a34b2596ea 0x29ec4cd4c538622) (w 0x31d662988ae9337 0x26bc1ef8bcb227d 0x42fe53d909f89c2 0x43c6453903d1159)) (q (w 0x42fe7ed90bf18e9 0x77c4de8f231a69 0x31d48788311208e 0x29ec85f85a7017e) (w 0x2cfc4cd886312fe 0xd8c1ae8365068a 0x190457b499b93ae 0x29ec4868b1a94f7))) (q (q (w 0x19048f7897f18a6 0x219253dc4fb0c12 0x2bde1a28363121a 0x223c43e867d19fd) (w 0x1a7433e88789637 0x2c6c4bf8c750cb6 0x275c59f8a7b15ee 0xd8c1ae8365068a)) (q (w 0x1d5c5cb80b11336 0x1a7433c8b3e8163 0xa844ebcda71337 0x1c245be889f1266) (w 0x22c432d89d69267 0x23ca4ebc2a1115e 0x4dc07d911b213e 0x275c1888b870306))))))) (q (q (q (q (q (q (w 0x3c7c323851b09f6 0x13ec218864b0c9e 0x3c7c49980dd2052 0x13ec327864b0c8e) (w 0x1d5c0588431172e 0x275e64c8cb29267 0x29ee18b81bf1b09 0x60c45787671225)) (q (w 0x29ec479898523b6 0x1b6421884fb1e3e 0x191c325864f06c6 0x2c45cb89330eae) (w 0x90c75f91e08163 0x18747ba861b0496 0x230436a865b0c0a 0x7e43268649117e))) (q (q (w 0x2c605888688ecf 0x46ca499c4192381 0x198c88a498581f6 0x8cc53091f694f7) (w 0xfbc50d4af78dc2 0x474a58dc46b1437 0x19843524b978986 0x31d60f8800e98a7)) (q (w 0x1c9c6c2c6630465 0x1c9436386ff18e2 0x198c122869c9b4f 0x29363748a4c9e3f) (w 0x1a726b4c6771ad1 0x130c235502984d2 0x42fe33f869aa13f 0x261a139c2732051)))) (q (q (q (w 0x1872814c19720ae 0x461a82bcf750486 0xe8c4a450f1839e 0x43ee63882329293) (w 0x41ea88ac6c70dfe 0x170c2f9512581fe 0x451e08c8154a26f 0x452603181850279)) (q (w 0x30028dcc76b21a9 0x46b42814c018b3e 0x4ea8d5d1ab0a02 0x2b7448c405980b2) (w 0x33d476891ad8bee 0x47361558992a383 0x46728e7c5711ca5 0x1a0c569519d83da))) (q (q (w 0x476e0d382c8a3a7 0xfdc0a7802b0c41 0x1ba48ce51e180f6 0x3342b584f8a33b) (w 0x33615d8a210686 0x46c21a1c54b02a1 0x9de04e809904ee 0x3d2a563c53d158d)) (q (w 0x1b9c6164f4b856a 0x2ad629d8ab4985b 0x3e0a7a2c2b51e89 0x1c2c2ad4f838a6e) (w 0x1c2e18691188ab7 0x314276bc3151dad 0x1d547514c518e96 0x359e0cd8d669d47))))) (q (q (q (q (w 0x47627c5c3151f15 0x1d5481e51198dba 0x31c63748c70a07b 0x3d1a5d7c5d1175d) (w 0x1b9c65b4f478dca 0x44a618b9128996f 0x27aa861c3112185 0x1d2487f49eb8ea2)) (q (w 0x2e1e1888b86a1ff 0x466a53ec31b14f9 0x1d448e1519b8a92 0x3b8e36f8ee2a363) (w 0x428a7ddc5bf1f75 0x1b1472b50a3862e 0x26e006809a9caf 0x46da8b9c6b522e5))) (q (q (w 0x9c413b51b78eae 0x34a636a8d2884ef 0x411275ac6ef1d69 0xc5c85c50458d96) (w 0x447e002911ea173 0x3d0a2f6c7590bd9 0x1d548b14f438e9a 0x40a62a49028a2c7)) (q (w 0x409a772cb8d1dc9 0xc444f55027806e 0x3eee29f8fba93d7 0x40a204dc4690135) (w 0x3ae472950298eaa 0xe8c6504b95972a 0x470e37d83ab1d73 0x47662dc85890be5)))) (q (q (q (w 0x1c9439386ff1b09 0x478e200861e9b0b 0x11528f4c37b1e99 0x6fc8f951ef8836) (w 0x614032813ca3ef 0x1afc3658308a3f7 0x37948bf8742a3fb 0x129c7f0517f8cf6)) (q (w 0x3f865c18e452236 0x27b4217804d2175 0x21426a90df1702 0x2e063728c510e96) (w 0x15c41ef908b0e51 0x39967328672a117 0x3afc34d86791425 0x186c0e3840109a2))) (q (q (w 0x1d5436c86051a62 0x3ae473a4ebf8cb6 0x3ae63a486fb206e 0xb325e0cbc112d9) (w 0x422421750378352 0x422659b84d50cb6 0x459285dc1891091 0x14c22a5165820a)) (q (w 0x4202901c13b23ff 0x15843a1520584de 0x43f434e859504d6 0x284c33e8d070cb6) (w 0x43f63a486fb1606 0x4146aa917105e1 0x45c65d284e101b6 0x18c20afc4d902bd)))))) (q (q (q (q (q (w 0x1e00380390826 0x284c66a81df0441 0x18c636c87e106be 0x22023f0ca1312ed) (w 0x190444552079052 0x1402904cea91112 0x422e27089af2116 0x482e443864911d9)) (q (w 0x4836425864910b9 0x218c907c64910e9 0x47e68fc884aa423 0x2222909c5a72241) (w 0x222641492070c96 0x481e447864911f5 0x1ce47d383b114cd 0x122c24985e10e66))) (q (q (w 0x169c2928a190076 0x15cc7ac4a6789c2 0x149401d90070af2 0x169c50c8a6709c2) (w 0x43c439c457389c2 0x401e2d38a191f02 0x2a6a8ecd1d908d5 0x169c50c901b0926)) (q (w 0x1ca437680b109c2 0x1b546b48b1aa037 0x35a42354b1b8c0a 0x485e35f86fd242b) (w 0x399e32d86d51ccd 0x110e221847b0801 0x1ccc3558fa72355 0x241c01d86291dfe)))) (q (q (q (w 0x13842d38a1914ce 0x284c33e869aa357 0x1d2487e8b0309aa 0x374287ec65b0df6) (w 0xdec8034dd18982 0x415c5b48878a433 0x479c302865b0daa 0x284c88a8e66a0af)) (q (w 0x1b5430d83df1cde 0x181463886e90cb6 0x21e43a49056a437 0x487635f915ca0af) (w 0x284c2b882731a0e 0x186c1ef8a2309fe 0x487e32d86d50c0a 0x21e2910c64f1195))) (q (q (w 0x415c90f92238e92 0x40ca912d1e709c2 0x148c2ee80b50076 0xf7c83c859f0a4a) (w 0x15c428084ff003a 0x482c90384311c1a 0x182427092251a46 0x2c6c9105033a3ce)) (q (w 0x406c35f86fd110e 0x189c11a824b1cce 0xf7c27f85711a62 0x196c36a86050c36) (w 0x2c6e81984e123ce 0x406e270921910cd 0x486c81988710162 0x1b543028b1b1eea))))) (q (q (q (q (w 0x2c6e27091e70cb6 0x40ce36086cf0605 0x484290dc64910c5 0x16444034b1b9636) (w 0x1354706869b0b12 0x1d5432d8d23240e 0x34042c491de900f 0xfbc26a92170d36)) (q (w 0x181482b861b1d7e 0x196c36a84fb100e 0x201e58d875523ce 0x1814698824b1ee9) (w 0x60c19b817ca0af 0xeec11984ab06e6 0x9b434384ad076a 0x40f434d827b048a))) (q (q (w 0x1b5482b8d2309aa 0xd1439687550cb6 0x13546e2903c866f 0xcdc90f8a131a46) (w 0x2c6c3aa88071446 0x2c427091e70cb6 0x138490c8572866f 0x15ce210800e895b)) (q (w 0x10d4403c5ad22e1 0x26fa58dcfdb020a 0x29ee3a48e7514f6 0x2bde66a8a2f15ed) (w 0x35bc1d18e3b0b96 0x1bec3a48e750cea 0x45c619b88791b8b 0x3354119866316d1)))) (q (q (q (w 0x1d2473a8d8f0746 0x45c4360833710f2 0x485e2038e36a2e3 0x79c8d98b4b01f6) (w 0x48860b1856ea43f 0x489647b864111f5 0x227644e8641113d 0x23b28b8d17119c1)) (q (w 0x65c8cd497592ea 0x148c69e8fd4a337 0x11d41f490051c6e 0x3744d7850107be) (w 0x3f5632584e109f6 0x2147c6831513b1 0x12b44658fd510b2 0x276632581e70c4e))) (q (q (w 0x19b418483730e71 0x3ec31d86390d9e 0x1ba450c8525080e 0x138444d90058b4e) (w 0x4014475522783ce 0x13840f3922713b2 0x13fc71e861493b3 0xb1c23186a707ce)) (q (w 0x3bfc39c8f150e6a 0x3c2c5e282611ba6 0x429c5d280df1c8e 0x22b41bd8a2b1ce2) (w 0x192c31384e1095a 0x224490c889a895b 0x23ac90c88ae8c2b 0x27642708615095a)))))))))) (q (q (q (q (q (q (q (w 0x45c419b81f90e12 0x42c47f144ad8162 0x3c203807d0a9a 0x3ec09181291c6e) (w 0x13547c589ed2366 0x79c3aa84fb0a36 0x12b4325886b066e 0x213c8588e708a9b)) (q (w 0xcdc3848fd52336 0x189c43587550bae 0x45c42a6864b095a 0x394440380be8d4f) (w 0x2244814837b109a 0x192c2a686a716fa 0x12b431380b122e2 0x153667584ad90e6))) (q (q (w 0x46ac50c862b1455 0x138447988eb0c8e 0x45c4256889d0a9a 0x167c54146a78162) (w 0x41ec0c183b11d8a 0x40c07f8991222e 0x140421a84750ae2 0x466c874885b135e)) (q (w 0x15344798647119a 0x7e427084fb0a36 0x45c4256889d066e 0x12b635387550162) (w 0xb243f5855b1abd 0x22d415490a909fe 0x189c27089af243e 0x286482685248a9b)))) (q (q (q (w 0x37443885a72432 0x15344d780d701be 0x456c30480b109c2 0x186c1ef8d31034a) (w 0x18146e286d50cb6 0x487c30a454d866e 0x13846e2854d1146 0xcdc302915b0162)) (q (w 0x82c5b4454d895a 0x1b5469887492102 0x26ec7f046158cb6 0x4752353c31513e6) (w 0x1644200846b09aa 0x15343aa8b550b12 0x1814698861b0382 0xcdc05883af09f6))) (q (q (w 0x1536256865b0daa 0x13fc2b88e0d10f1 0x1b54270861b07be 0x10f489249918cb6) (w 0x4f409b83450066 0x3740c489af2116 0x2c436a860909c2 0xc544a88878887b)) (q (w 0x1b3c21e88490232 0x21c419b865b1322 0x42a47584991895a 0x383447d88b51202) (w 0x13844d784ff0ae2 0x46e24ddc54d095a 0x339c16480d701be 0x22d41548961214e))))) (q (q (q (q (w 0x219a4ecc4e111f6 0x1d244b68345142a 0xf7c83481a513b2 0x12b432d86d51376) (w 0x47ca4ddc0b10a9a 0x26ec43849d99f5a 0x28ec35249919322 0x21924ddc3bb04f6)) (q (w 0x10cc08549919322 0xec7d385010a06 0x10f450c8a670a4a 0x2c430484e10b4e) (w 0x3fc1a2907a8217 0x37421a908b0206 0x10d636a860909c2 0xf7c16781a520d1))) (q (q (w 0x13848458503068a 0x148a21ec65b0daa 0x2148974a3b8c52 0x191c465843510b2) (w 0xcdc172810b11da 0x18ac1308f0a886b 0xec1bd8a2b0e72 0x169c50c810b141a)) (q (w 0x2c419b81f909c2 0x7648dc90d28217 0xdec51582a9214e 0x10d408588ed115a) (w 0x138421e80d701be 0x196c304833703f2 0x2c44c8854d095a 0x3144235410b90ca)))) (q (q (q (w 0x383437285890b22 0x2f2c5aa443591f6 0x1d5405883af09c2 0x264619b84ad0216) (w 0x2e02533c6fb1d75 0x21e443590b1062a 0x146c21a86471322 0x42c2a68337095a)) (q (w 0x11ac3608c50886b 0x16242c8834513b2 0x22c4706896d0552 0x1d5432d86d511f6) (w 0x196c36a8a669323 0x460c84449d98eaa 0x21ac4c590df010a 0x16242c889d92162))) (q (q (w 0x264432388791c1a 0xcdc270851b086a 0x1d542eb854d095a 0x27cc87a44358216) (w 0x212418a886b2312 0x34432d88750c8e 0xaa485390d29317 0xd144c5886706f6)) (q (w 0x10f406b80dd1446 0x7e405884e1086a 0x15342568609066e 0x42e432810b0eaa) (w 0x11aa21aca7b10f1 0x43fc67f84ab0ad2 0x3b34639874918fe 0xad421a8607244a)))))) (q (q (q (q (q (w 0x101c89e44358db2 0x138428085230ae2 0x39d408586d9066e 0x1d246b7859f0dc2) (w 0x3c0a21ec8790df6 0x355409d85a51fca 0x36c0c48fdb020a 0x1f82256c4e101aa)) (q (w 0x218418d80851c66 0x2dcc45a864b095a 0x10d436c88f711e2 0x189c05883370216) (w 0x1f8221ec43d01a2 0x3ae4085454d8db2 0x1904693443d887a 0x178c01b84ad08de))) (q (q (w 0x4146aa84390276 0x13fc00e80d50312 0x217221cc4e10a02 0x4322256c85b0c82) (w 0x62c2cf8eab00fe 0x1a8c25885e30bba 0xc6c2a6828d0cfa 0x14040688439095a)) (q (w 0x1d244ba8f0d2202 0x138421a843d244a 0x10f608583370162 0xcdc0f384e12009) (w 0x262e0c281368fc3 0x262c42c8b7113e5 0x192c46590f3107e 0x2c421e87e111d6)))) (q (q (q (w 0x1c2c07d81e7061a 0x327a3f0c10b066e 0x1f84068854d242e 0xc3438586e901f6) (w 0x11523f0c10b066e 0x278421089b10d32 0x153407680e7001e 0xc6c0428e331426)) (q (w 0x140405f857110b2 0x192c46589af07be 0x138480d88eb115a 0x10f408586d9066e) (w 0x213a41fc7e10162 0x262e27092192426 0x38cc042921916e9 0x13844c5831b0a9a))) (q (q (w 0x344058810b066e 0x201e4038fda9317 0x26460428e330a99 0x232c40388590636) (w 0x23ac456864b06f6 0x1f8441f80d11316 0x10f408583370c4e 0x122c809443d8162)) (q (w 0x4f450c85e1204e 0x4dc2ef80ff0af2 0x169c2708189135e 0x10f621e8ce08917) (w 0xb407b80c1163d 0xc3479e8e271426 0x284c6c7887881ef 0x41a41ef86c11cce))))) (q (q (q (q (w 0x13840df91f30d8e 0x1f8619b843d0216 0x219c43891651091 0x41a436080f70fc2) (w 0x10f453e81bf23e6 0x3de085833709f6 0x10d619b84350215 0x327c5c591cf0a01)) (q (w 0x1b642708e37080e 0x3ec37480f70eaa 0xad471a83730e16 0xcdc085830d03ce) (w 0x34464f854c887b 0x3ec71b843d080e 0x42c186870b0dd2 0x8ca21ac435066e))) (q (q (w 0x10f636c8a131766 0x233a21ac43519c1 0x23ca3f0c64b0c82 0x1f863f088cd0c8e) (w 0x2c921c4c28d0711 0xa3433c8f2922f2 0xcdc21e86270462 0x15c476784350bae)) (q (w 0x1d5408584e10a02 0xe24429483f81ee 0x20fc42d864b087a 0x138428085711d9e) (w 0x3dc3aa810b066e 0x35bc87f88088713 0x20263aa88790df6 0x219c325837b100d)))) (q (q (q (w 0x202431380b110e6 0x3dc1c48435066e 0x2c667088490216 0x19e47198f531e51) (w 0x2c448cf43898462 0x19e47198f290d46 0x3b3c21e8231051a 0x1d54270851b1796)) (q (w 0x2c4085831b01ee 0x1d548cd4435866e 0x19e45908388900f 0x3442a6822d051a) (w 0xc6c40387e1086a 0x42c19b851b0162 0x11aa058c0f70eaa 0x16443638b0322c6))) (q (q (w 0x6fc77991f30b12 0x42c07b87550162 0x1ae439240b1866e 0xd1c79840f78d8e) (w 0x3b6c87a410b844e 0x105221ac42f066f 0x30d450548078fae 0xb32404c90b0e66)) (q (w 0x1e241dc483f855a 0x39842ac85229317 0x14922acc7d70fb6 0x1e241db49d98206) (w 0x423c0158d0493c3 0x18141f98a010a86 0x196c82b8e069417 0x299e2c9846a9447))))))) (q (q (q (q (w 0x169c7404b1f8b16 0x2f245544b258b3e 0x169c8104aa98b3e 0x24bc49f4b698b3e) (w 0x2e0633c86a296e3 0x2e2e63382a5167e 0x2a845d9c02b0a21 0xf345c04bcb87fe)) (q (w 0x135474b8da7167e 0x31463ac858f0dd2 0x319e1ec828f1361 0x414a639d00b11bd) (w 0x162c2c991df1462 0x364c2f184b118e6 0x262a63fc0b10ae2 0x169c612898b98da))) (q (q (w 0x363e0588c730ed6 0x37161dd8205059d 0x4112719c6e91b4d 0xd147194e3d8b4e) (w 0x31fc6c786d71b8a 0x413c02f80fb01fe 0x31fe7fc813d026e 0x3ec26c829f20a5)) (q (w 0x31fc6e381371066 0x219c61e8c7f112a 0x177c600888e98ff 0x2d6c4904c019b26) (w 0x1c82490c6d70df6 0x223c71e872504a6 0x414c60085711242 0x21f436b813701f6)))) (w 0xebc1938c7f1106 0xb5b8162 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,2231320101671669092205642664525828),(16,62871669684270893737582734),(20,98967322140813),(40,7305658333200229924999),(44,184665178586136583),(51,900803498021822473),(53,972878684850626695),(59,7969916788280344584325),(77,999912927468396679),(83,4361173682034490242070852326752391),(85,7674638251220450508936),(88,16979255381),(95,391859900516605972),(102,41543324348218522390642658449754120375),(103,7748474781954932375699),(114,3099287203109908037636),(123,1153060608063275196),(133,247607655078599311672366743558),(135,3173083187703512612868),(165,8265100717857529208985),(174,30829748429675369062522886),(175,905319743711608977),(187,68009087940328049544970382),(253,2398355985748178935849),(264,833265998501306502),(277,220455974060076),(303,30239925592079),(305,8117540287063462060180),(313,140753327480999),(315,74357461319992925010387087),(321,292766964148019217),(325,68009493705636830541693076),(329,9445881518900173734033),(333,106115355779217),(335,1153060606787821713),(345,15089697890763104739346),(364,846777897163456660),(369,633901773084789919550507647136),(383,855785096552431766),(387,382835107532316694),(407,14905252968024146075666),(408,1013431976379195575),(411,4564067108153594494819781840126087),(415,9076897086833086128283),(416,192970331111500),(417,4543789653635236283676973828587668),(428,4575067281746565644332),(437,138551351550132),(440,9002984003701568995476),(450,1432213955031851062),(452,571992983282154449124866752681),(453,4648863265240792809516),(455,12953575596),(456,140200686117036),(470,42207492053861260425851385450760486960),(487,9445746396616225054880),(504,8191327264457543311495),(530,8191327264457945718919),(538,2564891987522399774068250443453176854044942486),(540,29319845718424221232062489),(542,9445872497403442348204),(545,954878033323925636),(561,224306412503116),(568,53332622811168),(581,38386973832974677137629204),(586,38387453479846891496267846),(588,9445602264933595545769),(589,1031445275377049801),(593,8191295734861366821014),(598,126459139260440),(629,14351972260597132320786),(648,990910679573102740),(652,9261364524272049627284),(662,999917878962077846),(665,1013428127551529110),(678,9334881263145949929620),(684,67294236325151776657194310137004228614),(685,1837537925454864445),(686,14757823148216879308818),(687,4685896383670841393178),(697,1040442028197036164),(706,12839492372788973043793),(715,138553499295956),(718,4021840609816753848364),(746,1148555359436914863),(756,74357239909522245437104278),(758,626466576952132673365574328488),(769,213861857525859),(774,3726688205987186515988),(778,1148557008704413865),(783,129757741613220),(786,1108016365720461478),(792,76471347316702669368885384),(796,130857387475110),(798,1031423831812808851),(851,69823915655401530727800964),(892,382836208453361669),(901,1040432131384615062),(915,1153060608667254972),(917,382838957635182617),(929,1153061708313116862),(930,1148524020133961878),(943,213856219611140),(944,572010484829167686),(945,216055242866692),(946,218254266122244),(947,9445872482010211549225),(948,213858904293420),(949,222652312633348),(950,3318039),(951,224851335888900),(952,7748447747163028619411),(953,3350799),(955,3252501),(956,3318037),(957,3350805),(959,436900845800595473),(960,1153060608666992819),(961,3350807),(963,3318043),(964,1819524072808636460),(965,3318049),(966,3350817),(968,3219749),(969,3252517),(971,3186983),(973,3252519),(975,216057927548972),(976,14757656497436332810258),(977,217707194990636),(978,14905230450026009223186),(979,222105241501740),(980,224854020571180),(984,213861052039244),(985,216060075294796),(986,220458121805900),(989,3187007),(994,3350847),(995,106115154387079),(997,3219781),(998,3252549),(999,3318085),(1001,3252551),(1002,3285319),(1003,3318087),(1005,222657145061452),(1006,14647120165776485146642),(1007,217709342736460),(1008,15436906696),(1009,15052948535398095282194),(1010,218259904036963),(1011,3320778767723590647824),(1012,3318097),(1013,224307217989731),(1014,216060880781411),(1015,222108194734179),(1016,3252585),(1017,3542193746401240399948),(1019,3318109),(1021,130684215305685465001065637476803345956868),(1022,3318111),(1023,9445872477612233072813),(1025,8523251547150365327510),(1026,9445872496856035664072),(1027,14942322109752514502662),(1028,21103969139626272919876144942207737888),(1029,1040455222470844551),(1032,959377234770149510),(1040,9335065928324669931654),(1043,138542827675701),(1044,15302459433),(1045,18135842856281024290144260),(1046,18135842856281025699545094),(1047,27203967239142594794635270),(1055,29139474219027),(1092,15302459560),(1102,126459139489844),(1151,21103746020740325405992516473046843396),(1152,463924093772251215),(1153,9076653869361651949718),(1154,69827377741886),(1155,51682885672982),(1156,563009333223923780),(1157,69825297276990),(1158,382838957366747161),(1159,73751596286481079238598804),(1160,130857387319462),(1161,391843406298685460),(1162,1031448024021803144),(1163,67624126308374),(1164,15101321420),(1165,51682885394454),(1166,77380587570808037050065044),(1167,34088551882774),(1168,9445881522747256512685),(1169,563003285574426644),(1170,9408839395470833500310),(1171,1148536666665402521),(1172,69827377725500),(1173,10268893316),(1174,7969952822025367494789),(1175,1148557008704118973),(1176,1035932930072174726),(1177,127007486189734),(1178,1067469668241670228),(1179,1134995625105686592),(1180,8302007711854148894856),(1181,833250047998459944),(1182,7969862735735947444360),(1183,9408979022452780179644),(1184,8302025742199402438809),(1185,4649007398023202455628),(1186,1148557009576755388),(1187,8302007694811517321352),(1188,17114325164),(1189,977365238222061640),(1190,977365238222078024),(1191,1148519072331514006),(1192,1148519072331612310),(1193,1139544861513105604),(1194,8006751703236677795904),(1195,833201119059836952),(1196,7932955736791659724950),(1197,58035228545044531001163830),(1198,8523368657784919367830),(1199,69827377872990),(1200,30240126828564),(1201,69826371108947),(1202,968384434159108228),(1203,833265441161150488),(1204,73752777004220180550230217),(1205,69827377872958),(1206,9445881522748867313852),(1207,999917878962102407),(1208,572024229194113079),(1209,9408979022453115945148),(1210,126459139850336),(1211,73751411801025943365296276),(1212,84122639433780),(1213,1112492474403037332),(1214,3172948079714691497988),(1215,106115355779241),(1216,106115288473640),(1217,101715093749800),(1218,1040432130780610583),(1219,9445746396615218036889),(1220,105007722922016),(1221,122106193546838133440847904),(1222,1153060608197492924),(1223,139104663273524),(1224,626467482760905043413617025172),(1225,3320765255823988736044),(1226,140203773083820),(1227,9408979023550479843517),(1228,9002970478057333629075),(1229,77380587570814082820317360),(1230,9076626847213796114495),(1231,9335178524913699397813),(1232,722987209224346665920328048644),(1233,9445881489759491457177),(1234,100059115192340),(1235,990910129817165977),(1236,9408695262688423854230),(1237,572008835561603134),(1238,40546078795680418987359757708767182996),(1239,47834460618772),(1240,77380587606836832189685934),(1241,972890232944377992),(1242,105015844151461),(1243,9076770979996205916295),(1244,571992890495336480),(1245,77379959755438803841941536),(1246,7010591510958125162646),(1247,140200551833772),(1248,9297843613625530097688),(1249,118210453495989),(1250,869295894495002760),(1251,8449622213886123122823),(1252,1013428677844189334),(1253,69825498669118),(1254,1153060608801546448),(1255,950360688727212182),(1256,1139534415481462938),(1257,7121258448107148050568),(1258,77380587521269540660576461),(1259,9445872502352050094257),(1260,423386199231766535),(1261,9408663735840623763606),(1262,46733808001044),(1263,1148541614534819993),(1264,14905541204448148553760),(1265,1144045712428294318),(1266,73752518749803148616515732),(1267,77379554463061318557016224),(1268,869294245496037512),(1269,1148524020133863584),(1270,1153060606787821737),(1271,4685909891719199383574),(1272,7932928714643804045462),(1273,100615582834820),(1274,869295894495019144),(1275,74357940935342691024781490),(1276,534850852725280490510132387860),(1277,121508719468666),(1278,571992890495352870),(1279,7969822186295728988181),(1280,1031448573777617060),(1281,74357940935341590908985522),(1282,45633759518740),(1283,201766424133708),(1284,4095636601008770613294),(1285,626467483794107376720407855272),(1286,572008834085085206),(1287,9445881522749001547998),(1288,2140029502323630850052),(1289,139100905971886),(1290,32989040255012),(1291,30226466255621554296102916),(1292,572010484829143110),(1293,9335151505515361181897),(1294,34088551882790),(1295,74357940746170613403664532),(1296,75566866777478066511241399),(1297,626471412876826121556918173864),(1298,100617327853740),(1299,51682885673030),(1300,69827377856604),(1301,571992890495377446),(1302,76473634987712128990462130),(1303,9445804942310728138925),(1304,140753461969069),(1305,9445868003702574022860),(1306,140204578291884),(1307,4685909891719534927897),(1308,454914145604223049),(1309,499956189795901522),(1310,67626139820052),(1311,414377898519330836),(1312,9445602263833211363488),(1313,436871705521209361),(1314,74357940935341591244529842),(1315,563000535318700052),(1316,201764276387884),(1317,83015275585556),(1318,8781690611767021191318),(1319,8412616117598292582454),(1320,563017029805252677),(1321,97311141642272),(1322,109962437271561),(1323,74355948497810652302508182),(1324,1031448023216103557),(1325,81919790981188),(1326,9002857885867559002276),(1327,4949479939901214698630587385962646),(1328,1040433780048076967),(1329,382836208453320729),(1330,1026930671908069381),(1331,1139532216391082190),(1332,4612100396326712680473),(1333,563009333223923732),(1334,9445872482560169549920),(1335,88512363921416),(1336,106115557138606),(1337,68725651431484),(1338,563000536661000252),(1339,9002839869819446468756),(1340,382835108740366361),(1341,1148557008704037033),(1342,1139536611954204825),(1343,108311895253074),(1344,105559626096665),(1345,69825297104947),(1346,436895898602676292),(1347,609126650398519927660924878935),(1348,9408965512754617868478),(1349,1148553160883396798),(1350,122602056810528),(1351,108308070047826),(1352,247720521641435143),(1353,7121298999747529801873),(1354,9224227824150620070042),(1355,9445881522749001547966),(1356,105007051751446),(1357,38387896237737305700835372),(1358,30240126844950),(1359,9002984002601855197205),(1360,1031448573777313925),(1361,47833453846550),(1362,238708374114467845),(1363,238708374114582547),(1364,626462344531019265308986433576),(1365,75566940623001156706558099),(1366,1148553160883421371),(1367,8523260544995784310824),(1368,7674606730971398152334),(1369,999887088206897294),(1370,999917329071923353),(1371,623995531359238163929329189012),(1372,140753461944496),(1373,77379074744119415330734096),(1374,77380661164111953577377937),(1375,1040455772025577638),(1376,7674638264415596716168),(1377,9076838541687533412518),(1378,77077544251979760252846246),(1379,1040455223679312073),(1380,972895730301067411),(1381,968379483134885942),(1382,73752887558569537844977832),(1383,9076694401758298259591),(1384,38387490413869084560539692),(1385,1071983720276615343),(1386,121508518387858),(1387,7969822193993922060423),(1388,604180027954741832651149353093),(1389,1148524020201070752),(1390,77380587521266241387438240),(1391,1153027620096901280),(1392,9445746394417134698656),(1393,9445746394417134690464),(1394,9076838540034976899143),(1395,7969822190145161576581),(1396,563003284902903825),(1397,1153027620096901265),(1398,8781505959783715618961),(1399,9445602263833815474329),(1400,1040432681274720431),(1401,131400163344478),(1402,121504558719036),(1403,5192928279894472853236560499785897),(1404,9408708773487305965734),(1405,9076811516241478590614),(1406,846777897163235461),(1407,1108012517093662791),(1408,15436677161),(1409,1153060609606852796),(1410,1108012517093875847),(1411,65289853418943272866545817),(1412,636364051456599911014700556424),(1413,1022420481855627428),(1414,1022418282630906004),(1415,968391031027835033),(1416,1153052361591693488),(1417,8302021240249378193558),(1418,1040457422433992870),(1419,106115557138609),(1420,8523224525002509566087),(1421,2576118589658131968097490070593561),(1422,8449437547608159715461),(1423,139103053717710),(1424,1153052361591742640),(1425,8523251547150365401238),(1426,626452065303857769845063417908),(1427,9408852906269715611798),(1428,74357940935336641697374386),(1429,77378373727311667563593878),(1430,9335151509363249086587),(1431,9445872497403912102053),(1432,140200014946457),(1433,140203236270257),(1434,557139516457718221803860828308),(1435,1013428676904665224),(1436,9445746381770670342316),(1437,9335065929974743187604),(1438,1099004218328064201),(1439,139101174472878),(1440,1108016365720871110),(1441,73752444949314401467441285),(1442,869295895434543254),(1443,8523409190730717003911),(1444,1153061707239055532),(1445,1040455772025577641),(1446,1153061707843354796),(1447,9445602261634590810272),(1448,9261364533069014925476),(1449,9445881518899099713708),(1450,633901773121827542677950202025),(1451,76170776109299692654108820),(1452,1153052361860325581),(1453,23386847556012878887759838944205029971990801489940),(1454,69823878703367138647023751),(1455,9408969986663807099028),(1456,32989040254996),(1457,8449437547607555735699),(1458,9408668240540568223894),(1459,117108257235078),(1460,633901771756191951744615841846),(1461,14647138180724011745284),(1462,824242854582960260),(1463,7859141737249454235781),(1464,9408979022453518598337),(1465,139653279187070),(1466,125357748830262),(1467,9445746397716005191887),(1468,1148541614803321039),(1469,117112149426308),(1470,125357748813876),(1471,138553767559292),(1472,1153048512159940783),(1473,1071983720276615337),(1474,1148544913941913769),(1475,9445872482560169549984),(1476,9445872513898734125235),(1477,77380587548283440836649105),(1478,3136320334185749331972),(1479,9076766467046702309459),(1480,382843355748802580),(1481,563000534983155732),(1482,42540468506039465927905355483297071324),(1483,1153048512093036720),(1484,1787959290313760772),(1485,7121271971551084273725),(1486,212944427136656475319624056836),(1487,2287643990609495269397),(1488,490942942623146004),(1489,15089819488501457166344),(1490,47832917008403),(1491,34088551653395),(1492,88520819679252),(1493,572010485097603104),(1494,140204712845502),(1495,140204712845493),(1496,391851654649405465),(1497,8117540287062857785477),(1498,118207634522244),(1499,14429642884),(1500,74357129233564152391417988),(1501,1026918033095172228),(1502,4575211414528975290444),(1503,1026932878649893029),(1504,77380661434362020106969276),(1505,9335025395928628043977),(1506,69822679752751),(1507,247725470047715335),(1508,1148557008100139191),(1509,8449626720235536687237),(1510,140200686092433),(1511,7121289989799294664864),(1512,9076667383459068944534),(1513,139100905971776),(1514,563003285440167968),(1515,2361457992901419450412),(1516,4648867771589467684908),(1517,4648867771589669011500),(1518,9335043411426850447508),(1519,441397847553171511),(1520,972895730905170070),(1521,68725651243067),(1522,30224768984008543076139012),(1523,9408965508355497582782),(1524,69827176046639),(1525,69825296998447),(1526,9408979023550479794357),(1527,604172774547398091968487817364),(1528,9445602263833278513312),(1529,167679415926828),(1530,8523395679932775022793),(1531,981902929958609095),(1532,45944641940083268456448024),(1533,9076798001594171465878),(1534,1040432131049119889),(1535,1148557009711120606),(1537,1148557008100319422),(1538,1148539963723669685),(1539,118209782145156),(1540,2398355982998862823446),(1541,68725651152941),(1542,68725651284027),(1543,1004420927289540672),(1544,382828510462550021),(1545,30528771529027799841030148),(1546,1135029716073300092),(1547,1153061707843240112),(1548,475422778704764485921533329460),(1549,1139516820879220900),(1550,968378385771675814),(1551,633901773896676347322996031664),(1552,77380587498732848476881044),(1553,69825297080375),(1554,69825297129531),(1555,141304223744064),(1556,141295700901952),(1557,1153061707843354814),(1558,1071983720276877513),(1559,1148544913740849353),(1560,9003002018100078477460),(1561,14610114074992051601452),(1562,572024229395554336),(1563,572025876515348512),(1564,1004420926618452022),(1565,108312969494662),(1566,328785314934104084),(1567,1148555359436914878),(1568,1040449725718405270),(1569,2029367050631890780169),(1570,117110136283270),(1571,105011884277854),(1572,8191327264457543008388),(1573,1783486482179801134),(1574,572024229395554366),(1575,69826370846779),(1576,626471412876808100560063963319),(1577,1153060606788083888),(1578,17248559230),(1579,1148557008100360373),(1580,68725181653069),(1581,4021840617514677665836),(1582,4021840617514879008812),(1583,1837529677708247086),(1584,1867817),(1585,563003286044188704),(1586,32946549363266367393218604),(1587,5192923329947298464133601450786961),(1588,68725584339004),(1589,1148553160413692070),(1590,1819489987478298665),(1591,571992890025566240),(1592,127008761110703),(1593,9335092949371470200916),(1594,1040432130444902532),(1595,9445602263833748349104),(1596,9408879931166014644374),(1597,9408947493957323702462),(1598,7969961829224622252167),(1600,314465183056012789434441646124),(1601,50583642480708),(1602,12819292332),(1603,9335151509363249086651),(1604,1148553159809441964),(1605,1153027620231151761),(1606,140203236368577),(1607,1040453574143418569),(1608,8523368657784785150088),(1609,604183655912936430039030988932),(1610,8412688192242479177875),(1611,138553499295951),(1612,1153060608197230779),(1613,4686036000207159337042),(1614,53332488609824),(1615,1108012515215138985),(1616,9445872513896452366510),(1617,77380661402830224773333190),(1618,1153061708849987756),(1619,1824027674583752780),(1620,1783495277937418316),(1621,1004420927826411592),(1622,8523287566048020906046),(1623,14967038156),(1624,77078245480477032680317118),(1625,12953534641),(1626,436900845800652817),(1627,8523395679381877997718),(1628,9297978721614351212598),(1629,968391031363379333),(1630,562985690770808864),(1631,8523395679932774949014),(1632,68916741666347340694356100),(1633,74357461319984127709347974),(1634,972891882211819653),(1635,68916741666351189388239046),(1636,73752444949314404689027219),(1637,65289669010057028514799751),(1638,8523395679932774531204),(1639,1148556458747240655),(1640,1153061709319676109),(1641,9445881521099733975212),(1642,12483698857),(1643,1067478469435760772),(1644,896260311211343880),(1645,32946918275626545650696196),(1646,2211030262614319319231187575676989),(1647,1867879),(1648,1884388),(1649,68726255427661),(1650,792726454291169289),(1651,463906499438460975),(1652,2089231806845254059076751080964100),(1653,1884261),(1654,454914145603756037),(1655,563017030878896181),(1656,123709890928846),(1657,77379554490087314904653984),(1658,9445746394416597770400),(1659,1035945575395221638),(1660,1035950524204638342),(1661,905307647540011140),(1662,65289410679069454651039877),(1663,9445881522748464226476),(1664,9335178535360133865692),(1665,122601385640006),(1666,9335065929974743072916),(1667,1153060609606852828),(1668,1139516820946346144),(1669,4990042282926429514369593045598345),(1670,125907840303268),(1671,1153047412648550576),(1672,118207768879236),(1673,74357129233564152391721113),(1674,7342659926432953843847),(1675,1139534413736370345),(1676,65288783476248604302254213),(1677,7969822190145161461895),(1678,84122774061188),(1679,4990044759108665685488665401540742),(1680,122606351818844),(1681,15436677288),(1682,7969822190145161560199),(1683,30225949719762040749342724),(1684,76473782494107423842164917),(1685,103912372674652),(1686,1099004218327867565),(1687,572025878663045180),(1688,1099008066954502308),(1689,100615448576132),(1690,12282159236),(1691,9076770979996407218326),(1692,609136019573626447386241253544),(1693,74355948497810652570755204),(1694,1842020078028251140),(1695,232759931426677612220204130308),(1696,8449622216635707965641),(1697,4564086918821627727067571132104852),(1698,9445872506202488479932),(1699,1153051262080065712),(1700,454914145604149268),(1701,563003285842878496),(1702,563000535318634528),(1703,9445746397714729664665),(1704,9445746397715669524640),(1705,52232909922324),(1706,391858252256043033),(1707,75566940623003906559590578),(1708,9003002018649834406021),(1709,73751743860435318383739014),(1710,436884899660742676),(1711,549493036112338997),(1712,1153061707239112879),(1713,3209981195393813356548),(1714,9445746397716005183689),(1715,140202833838225),(1716,1108012517094449353),(1717,1148544913740783817),(1718,8301967182757513920662),(1719,1153061709118496990),(1720,140202162692249),(1721,1071983720075550921),(1722,123709689569484),(1723,1153061707440578750),(1724,8523368657784919343254),(1725,8449559153044570308740),(1726,9445881489759491399833),(1727,7969862735735947444372),(1728,53332421533776),(1729,64987179224159199817810068),(1730,9445872510600199241902),(1731,604186376475677435718452682900),(1732,8449581680390569533588),(1733,140754602811582),(1734,1040457422299799716),(1735,23112570664955187888037163528036811994811198390276),(1736,9076770979996205965462),(1737,4685909894469454929945),(1738,6789163011584847675537),(1739,9002984002601856114836),(1740,436884902143926289),(1741,572025878461554743),(1742,8302007727800557535380),(1743,9076798002144061571207),(1744,999917878962151559),(1745,4612068860133533720601),(1746,9076838537839242788999),(1747,633901773749102415626188062903),(1748,328780366661992465),(1749,1153052360450580625),(1750,4686035998007800373303),(1751,81917643235378),(1752,42540427886740014866301082374882754584),(1753,1139528917520589001),(1754,91813382119446),(1755,7121289990348714901657),(1756,7969961826475842797703),(1757,8523368650087397916807),(1758,123709488177287),(1759,8449581680389965119635),(1760,1153051260939149481),(1761,81919455436868),(1762,19647258416739891621822473),(1763,436871705521192977),(1764,8449599696438547783828),(1765,968373436022988947),(1766,9445804952206936891567),(1767,1040457421158785193),(1768,8302025743848468717728),(1769,571992890830938160),(1770,9445872510601273245907),(1771,9445872495206566863053),(1772,1071983719337238694),(1773,77379554490087314971697305),(1774,571992890495352854),(1775,571992890495377430),(1776,562985691106394148),(1777,1040449724912705683),(1778,1153061706232570032),(1779,1099008066954502340),(1780,9003074084491283308745),(1781,1031442526463713481),(1782,129757741613093),(1783,1153051260871901359),(1784,4990042282019735149658621567631494),(1785,563003285440184388),(1786,9076798003793396162710),(1787,1108005919353659542),(1788,1099008066820137156),(1789,1013428676904648840),(1790,8523224525001905701000),(1791,1031441426146336915),(1792,65289410679057909309161607),(1793,68009493773203469805756551),(1794,1148518522240155798),(1795,1139536614907412668),(1796,7932955736241568268438),(1797,1139516820879048857),(1798,140204712960220),(1799,9408708772936409096342),(1800,7969930299079092674713),(1801,9335065929974743187652),(1802,8523224525002509721750),(1803,7859141737249454194841),(1804,7969880750134456926341),(1805,8302025743848535490655),(1806,9335178535360133562461),(1807,8449437548707872800916),(1808,68916741666347340694462600),(1809,1157564200911634496),(1810,563017029805154349),(1811,1031424932129874068),(1812,4612122903329531928601),(1813,71637267500358471861739718),(1814,423386197419933718),(1815,99516071190662),(1816,38388006895679902000422967),(1817,77380587606842881651212471),(1818,8523251547150365376678),(1819,47834460635158),(1820,42539961376464455385942970261061509289),(1821,1148548762367180998),(1822,75866884406878309532311639),(1823,140203236311206),(1824,38386715538020300621275180),(1825,5192923326018621677353274218807464),(1826,1040457421293019305),(1827,1842018980395655174),(1828,563003285440069692),(1829,6789163015433339699335),(1830,119859586490514),(1831,123709689569481),(1832,423386197889835033),(1833,77380587633871626241040558),(1834,855785096552431769),(1835,9408839381174900383916),(1836,563017029805056045),(1837,16617114660564635238629881849370001412),(1838,563000534513369133),(1839,391858251249369095),(1841,436900846270357521),(1842,1472738107891236910),(1844,572017632124526614),(1845,1148544913942175945),(1846,9002961468658854166676),(1847,1139536614974202029),(1849,1031442526463664276),(1850,140204712976574),(1851,1112492474403037348),(1852,73752924623208216073109653),(1853,77379554359468630516039833),(1854,572025879535558743),(1855,110016861820443817507520556),(1857,1031430430090764457),(1858,3468379737510098706453),(1859,8449599694789079015572),(1860,9076838540037326184583),(1861,9076653871010986516646),(1862,4543789653634645920312620712378516),(1863,9445602264933327044669),(1864,9261364524271848161428),(1865,1139534415213011140),(1866,1139537714687156393),(1867,9445746396616023679136),(1868,4685909891720273322016),(1869,114905475432480),(1870,436884902009765913),(1871,9445877009802451091630),(1872,954875284611965093),(1873,139103322087600),(1874,8523364151435908554902),(1875,140753461969005),(1876,15436906537),(1877,126459139194896),(1878,454893802491289620),(1879,9334921801040758481065),(1880,1837521980522930254),(1881,5192923329947630627136762545610900),(1882,314474552378751811843661570103),(1883,454892702778163205),(1884,140204712976565),(1886,2990417),(1887,76473081517835373067698357),(1888,77379554481080115246923921),(1889,995412079304810661),(1891,33539064520742),(1892,761192459464155268),(1893,391843405828882440),(1895,1153060607593193645),(1896,139103322218702),(1897,9445746397716005167305),(1898,423386199231766547),(1899,824251651548455047),(1900,139653278924926),(1901,116560313360519),(1902,31133160660864922755940356),(1903,4649011904371877331020),(1904,604181237950603220591673122964),(1905,66498779337646440900370566),(1906,2535548814156867580247910194921476),(1907,47832447107091),(1908,563017029335531597),(1909,84023517582450822507331602),(1910,65289927187903518518485139),(1911,423386197419933721),(1912,68009936535594184767340680),(1913,1139536614907412644),(1914,140202699505868),(1915,17114587340),(1916,65289853472986468395065491),(1917,999917878961578119),(1918,1040455223477985427),(1919,69826371084375),(1920,572017629976780822),(1921,30830486416546749686530052),(1922,38386900045993434027507756),(1923,140204712927415),(1924,1022438075987951764),(1925,30829305680793252013326340),(1926,126459139506230),(1927,9297992271997732044824),(1928,76775497444674020832575662),(1929,130855843766437),(1931,572017632325853246),(1932,1153060608801349833),(1933,572013781216305199),(1934,999917878961954963),(1935,1153060608801218733),(1936,454892702778335252),(1937,828759099802173573),(1938,116551789518869),(1939,954796109908557849),(1941,9076622342514455814294),(1942,14161494171),(1943,549710667369995835210221011076),(1945,9445800424966601416864),(1946,65289410719601851297374341),(1947,572004986935435337),(1948,105565801316527),(1949,454899300049502253),(1950,1031427681043259561),(1951,1783478785128718412),(1952,1648378493358686257),(1953,9408978994413086105769),(1954,1031424932129742981),(1955,9408965508355497320620),(1956,990909029500002437),(1957,959367338091946117),(1958,391847256133115929),(1959,563003285440184340),(1960,572025878663061566),(1961,963883583378350217),(1962,1108016365720846471),(1963,3210062261837581459476),(1964,30830929165428868883472390),(1965,74356870835014338048475289),(1966,125907840344228),(1967,436899746758729745),(1968,382835107062530056),(1969,68009936535594184767242373),(1970,562982392705753108),(1971,9445881521099197178046),(1972,130857387212871),(1973,26297236003449925537939460),(1974,8302034738402198470798),(1975,4827785482278566801817606686490711),(1976,954875284611965077),(1977,3210048751038498021398),(1978,73753182891143742128226472),(1979,423386199232012307),(1980,65289927187904618030112904),(1981,628940642424331266672179658785),(1982,108312298430598),(1983,4685909891719199383577),(1984,572008833883758630),(1985,1139534415213011077),(1986,252558206272996199300352745478),(1987,8302007711856162185352),(1988,8301940157861751627912),(1990,824253301151547545),(1991,121501739794500),(1992,9076653869361651949734),(1993,7932928701997742456968),(1994,33551012259561783922475052),(1995,1842007985816510510),(1996,9076901570639759335590),(1997,7933036810931807658129),(1998,1148548762702717136),(1999,436884902143983641),(2000,30225285519868054475153412),(2001,68726725238869),(2002,999917878962077849),(2004,1035941177416278183),(2005,8707894634869595381927),(2007,4612122914324849532953),(2008,69827377856572),(2009,2576175538225075449395465706487852),(2010,90713736257556),(2011,572010485164728400),(2012,382843355748802585),(2013,1040455223410622617),(2014,1035941177416278159),(2015,454910297112125460),(2016,860235361274994713),(2017,17531453733450004876681220),(2018,810742502202318997),(2019,68723436593188),(2020,34088820334630),(2021,572024229798355023),(2022,3726625148993857298452),(2023,3726625148993857298457),(2024,68725584339012),(2025,382838957232390169),(2027,69826370871355),(2028,143617668984422448746939432964),(2029,423386199433338905),(2030,68726724976693),(2031,9076653868811761819798),(2032,69823915655410877583515817),(2033,108307734503444),(2034,391843405828792327),(2035,563017029469773901),(2036,247606143699950353152745816070),(2037,4575080794195117850668),(2038,14647106637931078631428),(2039,65289853400911829846261893),(2040,999908529421893767),(2041,64987179156600257604927636),(2042,105014568083509),(2043,14647097629632178044934),(2044,391835709247488007),(2045,122103906101030099490308114),(2046,801732003204415542),(2047,572025878461669447),(2048,572025877991931983),(2049,4665484110048257434146168275992721),(2050,69822218338743176177311826),(2051,69820151992636555179573303),(2052,1148548761964495031),(2054,139103724560510),(2055,563017030409134125),(2056,76472380379407893694447762),(2058,184661330094096391),(2059,14462814842529937571886),(2060,626466576952146184164456439976),(2062,117270416639039205540323372),(2063,68726725025851),(2065,1031423831544316038),(2066,15053115173532311601228),(2067,3689691127350883926025),(2069,4095641094161963606038),(2070,55617340021349719261298740),(2071,4612176961917619044372),(2072,55617340012335922936791142),(2073,1022421581367271574),(2074,454899300049461268),(2075,238718270792957957),(2076,1013428676904665284),(2077,1148541615004565708),(2078,1139536614907257008),(2079,33551455035462749084246022),(2080,9408708772937214402710),(2081,9076838540037124972679),(2083,106115691372716),(2084,74356059178275094828253334),(2085,9297992278594801811480),(2087,292763115857453076),(2088,1837538475210555468),(2089,1040432681274671254),(2090,1139534415615606988),(2092,1013420430366113945),(2093,69825297096763),(2094,140203236565190),(2095,123709689569486),(2096,15101280465),(2097,3763586205431351590988),(2098,65289115526649130328965268),(2099,1783494178157273166),(2100,139103590449316),(2101,1992356458997481521156),(2102,247613700556333164107648778244),(2103,68726725247027),(2104,8117378109642684268596),(2105,7121289988698641997972),(2106,65803398109453214013232656589188038662),(2107,1035923583082487951),(2108,1148557008570138820),(2110,141304223498304),(2111,1153061709118496958),(2112,140203236565158),(2113,9445881521098123124919),(2114,1157564204535513140),(2115,10810242428942808555524),(2118,1112523264218669252),(2120,65288783381669163501142148),(2121,106113677393944),(2122,855785096552456327),(2123,4649011904371877314631),(2124,1819489987813892140),(2125,237713202851774116047855476780),(2126,68726724984883),(2127,119860794851529),(2128,10805051408),(2129,9408839382824771821737),(2130,9408879910273146044582),(2131,391858251249393671),(2132,15089828512194930057237),(2133,76774168810667520975085650),(2134,1013420430231675033),(2135,12953329760),(2136,98966247743509),(2137,1148548212476879039),(2138,761192459464155270),(2139,125907236135081),(2140,77379701933416271383363732),(2141,83569393803297),(2142,83568588398613),(2143,1153051260939264175),(2144,9335065917328211648672),(2145,9445602263833748250784),(2146,140754602934447),(2147,391859901523484697),(2149,6715425574331791884309),(2150,69218234859624297375694901),(2151,563009333223759925),(2152,67623992074276),(2153,2028401911310838193864330094723078),(2154,1819489987679658030),(2155,100615448477828),(2156,8264952076524132671509),(2157,563000534983155748),(2158,37782953708079374922121269),(2159,1013420430365892761),(2160,79169199546393),(2161,1139541013222342862),(2162,391858252457369607),(2163,8412399899736201928725),(2165,10805780576),(2166,10805780496),(2167,222852783929048801469377454126),(2168,127001042673703),(2171,144128933447737351),(2172,14315123785353289572356),(2173,9076838540036319666348),(2174,9408979014205906165941),(2177,105007051874342),(2178,9408979015304477073461),(2179,9445881514500113817783),(2180,9445872513898734067886),(2181,105015239254048),(2182,4575080794195117850661),(2183,3136266277794537988117),(2184,8523224525001905586323),(2185,14610384303066133938244),(2186,9335183040058936975532),(2188,1031448572972146821),(2189,69823362190029475353534614),(2190,10847144917140509089798),(2191,10847144930335655264275),(2192,38386973864500975383027733),(2193,8523251547150365376681),(2195,2028451434957481429006789376000004),(2196,1031430429688012936),(2197,1842018978516606982),(2198,292766964148117536),(2200,490925348289396781),(2201,14905541237436853002284),(2202,906210496653136089734894305340),(2203,9445746396616225063119),(2204,141302344679488),(2205,572024227247915055),(2207,1153060608197492932),(2208,123710025187532),(2209,2361467000100808409132),(2210,77379369905517797554552856),(2211,7969822202790015082632),(2212,292756517445337105),(2213,722987208043732520057752944644),(2214,9445602264933595562144),(2215,1148518522240155671),(2216,8302007711856162185364),(2217,14942254526617757040644),(2218,33551713172779043142451252),(2219,604172774658092074357392523412),(2220,328776518169952263),(2221,1139536614974136489),(2222,1108012517094187174),(2223,828758550046343304),(2224,828758550046113927),(2226,4685909891720541560857),(2227,1139548160047980764),(2228,995412079304810628),(2229,604183958513321706073128992900),(2230,29319956398883712532529156),(2231,74357461319966531831939134),(2233,74659618924862195027583140),(2234,12483657775),(2235,74357461279453380464730281),(2237,9445746381770670342309),(2238,633901771793495298795079532568),(2239,9445881505703953768617),(2240,1008928926910283980),(2242,69521204585161854402232454),(2243,127004733988935),(2245,3136216737647807332357),(2246,135805055565988),(2247,2069021206831636285093404989341700),(2248,74356280539203979342659716),(2249,1035927981732978822),(2250,69520023849408354581545094),(2251,37782363340203724858834988),(2252,4648867771589668995111),(2254,1040432131183337622),(2256,9445746396616225038496),(2257,1153051260737888432),(2258,1328615222764298316),(2259,9445602264933595545696),(2260,255033179546521786635035754500),(2262,77380587521268441148891296),(2263,722987208486467894123423760388),(2264,140204712976577),(2265,1040432130780610710),(2266,4575080795294830805029),(2267,9335119960524209971369),(2268,19647295310230786880356356),(2269,77380587606836832391102641),(2270,9445881522749001294014),(2271,103907405889556),(2272,9445872500154570449056),(2273,1153061709319495861),(2274,1040432130981986454),(2275,62870636653088118829883534),(2276,454910297111830548),(2277,1148557009107083447),(2278,27203708975707367282163756),(2280,77380661434358720699572412),(2281,1148544913941913775),(2283,60755311558114304230326407),(2284,77380587521266241588805836),(2285,270245118056177705),(2286,9445602261634725044377),(2287,131407143452876),(2288,4949474988141278994586920310456453),(2289,71335072920924164893999236),(2290,1376357),(2291,1867944),(2292,4685864843627626668057),(2293,9445872502352587006140),(2294,1153060605781155993),(2295,7674777890300112208007),(2296,125359358738473),(2297,139103590695076),(2298,7121280983148990349448),(2299,1139536614974202025),(2300,125355601100824),(2301,328798508603834385),(2302,1130507972356915350),(2303,936859236700815369),(2304,9445602263833949601952),(2305,62871559102898828831039510),(2306,1148544913941979311),(2307,139653413142654),(2308,15436906664),(2309,126458870956128),(2310,126455112728600),(2311,1884201),(2312,1884328),(2313,4685909891720541315093),(2314,9076838540038467322057),(2317,1376359),(2318,1130530515231039654),(2320,9224371956933029675195),(2321,17249050750),(2322,139653413634174)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2723809,get4 s2723809 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2723809 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x211a5b4cb690bbd 0x12c45e488d31716 0x177c2f1859f0b4e 0x2da65b48c3d1b8e) (w 0x234c42384d91715 0x2f2663986d716e2 0x2bca41dcb8b1075 0xf2416586a30d56)) (q (w 0x20ec36b8e33068a 0x20ee5608b3e8793 0xc0c71e83651711 0x2c41ca83c91006) (w 0x319a1e4c5a70dd2 0xe5415281991076 0x20ee46388390dae 0x20ec1e48b8b1065))) (q (q (w 0x2f242d385e10962 0x4f409b805301f6 0x1d9c61e80b11b8e 0xf265ad8b690ae2) (w 0x38cc1b291c5167d 0x4dc2ef80fb0ae2 0x220c43f86d71552 0x2d6c058851b0792)) (q (w 0x2ff459f43c990ce 0xe5441882a507b2 0x61c0c18a811077 0x31ca1e4c3c910ce) (w 0x2aa605888b91b26 0x167c1d486810e8d 0x11ac6c985df10f2 0x164c2c586e910d2)))) (q (q (q (w 0x1c5e2b887171552 0x225c45c904f1b1d 0x3fc09e805f1ff2 0x31b2554c0b1026e) (w 0xedc7cf876b068e 0x1b2c71e895b205a 0x1dac4f0495b86e6 0x1d2416588931146)) (q (w 0x198c394834513c3 0x1ba418182a70d96 0x1cda560c2350dae 0x278461486ab0b4e) (w 0x198c3948345076e 0x8d4560837312b6 0xf24384871720a6 0x3fc09e805f1ff2))) (q (q (w 0x4dc07d8aa90dae 0xf243ab8863064e 0xa9c184471790ce 0xf243ab8a8092b7) (w 0x124c7ca43c98e2e 0x14a473484e71216 0x169c61284710a4a 0x411c0f6895a8e2f)) (q (w 0xd141b28b3f0596 0xf2442449e18dd2 0x2aa613e8c6e8793 0x371478390d511be) (w 0x2b0646b88b90ed6 0xee25adc58f10e1 0x1b2c1818373040e 0x37141a286e90e4a))))) (q (q (q (q (w 0x2b0436b8b5b0ece 0x3ec19380b100be 0x218c09e810301fe 0x21e44b98870840f) (w 0x262a4b9cb5b0dae 0x413c6e2876b068e 0x2c4560897320fa 0x6ac50588be92e7)) (q (w 0x371416788bd116e 0x17c5608973068a 0x40c07f80b1187a 0x221a07fc207027a) (w 0xf2410380ff0eaa 0x66c84291c081ff 0x150c09e80631066 0x21ec44d8c3d112a))) (q (q (w 0xf2405880ff112e 0x297a07fc13710ce 0x1b2436583050cc6 0x1ba46a280f70e4a) (w 0x20aa0cdc58f0dae 0xc0c1b983b504fa 0xb2c16782a70352 0x413c438819b068a)) (q (w 0xc9c43687670dd2 0x81e3aa88708337 0x2c47fc83c90336 0x21b20cdc86501f6) (w 0x150c76047678162 0x149c2488f0292e7 0x262e35882ad1236 0x6ac4358a0b10e5)))) (q (q (q (w 0x1d9c438898b059a 0x17c0348ff90792 0x2b06313819b0272 0x246429284df1785) (w 0x150c26b85f50b3e 0x226c44a88330b1e 0x1a40318ac1112e 0x2c41e4819b0272)) (q (w 0x219c43180ff0306 0x26c40f691fc81ff 0x21c20cdc3d90e4a 0x27840cd43c98792) (w 0x163c36b80fb072a 0x1b5c63349198eb2 0x21024d8c7590b1e 0x411a033c0671416))) (q (q (w 0x25cc4d888cd0cd2 0x6ac1a28d4500ce 0x17c4c582cd0596 0x246409c806900c6) (w 0x3fe43ac858f0c4e 0x24662a191c080cf 0x4674367817704ee 0x3ec1ca819b167e)) (q (w 0x163c36b86e90a36 0x25cc41941778eb2 0x4e40348063112a 0x1d642c7806702ee) (w 0x1d9c1e4819d10c6 0x46ec1ee406781fe 0x19c43340ff87ae 0x9ac11940679092)))))) (q (q (q (q (q (w 0x3a5c0b98ed282ef 0x79c3748d1e8337 0x1c8c127821a84d7 0xbfc36583c7208e) (w 0x2e1c0f383111c2a 0x30d41be90ee878f 0x1aa4273890b0596 0x401461284710d62)) (q (w 0x364c43c43c98b4e 0x369c3b3c57110e2 0x177a4b9ca7b0dd2 0x369c2d385711502) (w 0x1ba44b988bd118a 0x9ec672497394f6 0x21c24c5c3bb027a 0xb3c0d2898b0312))) (q (q (w 0x292c8d949b183ce 0x169c2f084b113da 0x26c444d88a30312 0x40124d8ca7b03ce) (w 0x224c45e88c5140a 0x29ec4b983451362 0xf2443c497383ce 0x262a4d8c1e70312)) (q (w 0x26c4438498b9f6a 0x139c40449b18e92 0x169c23890050d52 0x26c444d88a30312) (w 0x20260f386270e92 0x26c630281c11541 0x2026033880912e5 0x19b431c8911150d)))) (q (q (q (w 0x1aa4485873306e6 0x27b637485a7200a 0x202445e81e7184e 0x237a404c06712e6) (w 0x6241e48137229e 0x1b5c4c788d71172 0x79c05888090d7a 0x163c6d343c980ce)) (q (w 0x21b2404c6e910da 0x1d5440449738b1e 0x79c058898b068a 0x202605888089317) (w 0x237a505c6c71ca5 0x129c7a987351d2e 0x282c31b8b4b0cda 0xdcc1da827b043a))) (q (q (w 0x79c3748309233a 0x17e434886389417 0x14c2cf8407043a 0x1ac409c891b0a4e) (w 0x292c07d8a0a9497 0xb3c15386ab034a 0x146c40483450596 0x1d5405881e712e6)) (q (w 0x2194783898b0306 0xf261e4806710d2 0x2c41e486d710d9 0x16ac273855e8793) (w 0x202623d84028abf 0x38544f086bd078d 0x60c188813701f6 0x3d0a1e3c757170e))))) (q (q (q (q (w 0x27b4451498b925e 0x345c0f383c71136 0x19e03383c91316 0x34021e3c5931ded) (w 0xf263308bc30d92 0x1b843a585c51729 0x19c433498b8df6 0x2786094919c80cf)) (q (w 0xb2a033c0671091 0x1b3c71a4a0b8556 0x101c33683730c7e 0x14942948e691216) (w 0x3f947c24a4b8dd2 0x3b2c5b0838106fe 0xaa44b082ed05de 0x3da45d84a87820a))) (q (q (w 0x36d40828f010cda 0x2d6e1bd8ac1820a 0x189c5438b699126 0x16c7c24a8783f2) (w 0x3b2c5b0832904ba 0xaa44b082ed05de 0x25cc4c54b89820a 0x263c0828d5d1136)) (q (w 0x224c451898b8162 0x73c029821e9717 0x25840d282ef1d96 0x2a1c5c581050552) (w 0x2a1e03382e50642 0x21925c5c4e91e15 0x7e403386271712 0x8f4194815c9713)))) (q (q (q (w 0x3b2c5b0825d1fca 0xaa44b08f4d05de 0x1d6448c4b95820a 0x2f268788e689233) (w 0x2c945feca371c5a 0x4dc0c189191136 0x225c1d781050c4e 0x225454389198162)) (q (w 0x189c03381f9172a 0xe748de4b259712 0x2dc42c5859308d6 0x2c94451874d0dc2) (w 0x2a1c5ca8897131e 0x19c31380b103f2 0x25846218b94931f 0x2832543c1050552))) (q (q (w 0x228c2a184d71c36 0x35744c5889b12e6 0x225c08281370306 0x246444a44d78162) (w 0x189c7658a871126 0x1d344978abc912f 0x135c44988971146 0x3d5c03188951066)) (q (w 0x4dc0c18a8710f6 0x189c4c783231d96 0x19e033810505ca 0x38b429283811715) (w 0x39a226bc1051ca2 0x44b41674897a30e 0x4145fe489b869a 0x19c42449198b4e))))))) (q (q (q (q (q (q (w 0x169c485900680cf 0x263e01e85289317 0x219a506c10905de 0x1bb48b74a8783ce) (w 0x21aa55ec6bf0d8e 0x163c2cf864b1da6 0x2dc624e846a964b 0x2d562c78b5510e5)) (q (w 0x2d525c4c5431b91 0x3dba592c871164a 0x1b1c36586ed15e6 0x14a25aac6ed188e) (w 0x198c8d980fb112e 0x2a1c4338b550e42 0x2c9443886d70b1e 0x2a1e327886a912f))) (q (q (w 0xfe42354b2590c6 0x5d40f882fe96ab 0x3b4c74b88210336 0xc9c2c78867164a) (w 0x225c438806701a2 0x27b20cdc0b110da 0x2e2e433889783ce 0x454c38b4bfd8336)) (q (w 0xd141dd828118da 0x2a043b38c251c66 0x1cb4433886310d2 0x2ff42d386d70bae) (w 0x66c03380d301b2 0x312a0cdc0b110da 0x14a47348b6b0926 0x66e103819a8e2f)))) (q (q (q (w 0x39a424980371e05 0x34c06c81350a52 0xdf447f42078b4e 0x34fc2738eff1396) (w 0x21ac2f084710966 0x3642d388691502 0x1e247cf48ff81a6 0x414c3b5823518da)) (q (w 0x309409d80fb0206 0x169c43188691502 0x189c47f8431040e 0x2e2c43380d301b2) (w 0x19c0cd8b8b064e 0x81e53688668337 0x25cc6288a231051 0x1b5c058886310e2))) (q (q (w 0x81e433819b040e 0x38cc4f681ed167d 0x61c41d48ff8dae 0x23fc2b885df0306) (w 0x66c10385a710ce 0x66c3ab80b110da 0x40c02c419b90ca 0x1494132890a80b3)) (q (w 0x21a2103c7171cd2 0x262a38bc1051bbe 0x1c5c5b4483b86f6 0x110443547178336) (w 0x1b5c28b854307be 0x17e42fb84b110da 0x167c438875912e6 0x4ec51b85290306))))) (q (q (q (q (w 0x429c01a803d09be 0xbbc05881f91e16 0x3d341c082a9020a 0x6ac0d38e5a91ff) (w 0xd14164886312e7 0x1d648d34a6d8552 0x3c0a5b5c8710bae 0x39a45068493040e)) (q (w 0x29b45b585a7146e 0xe041bf88ff0646 0x4140688f4d06e6 0x34c06c82a905ca) (w 0x19c0cd87170c4e 0x38b44c784d680cf 0x19c432419b820a 0xedc1bb8c6c80cf))) (q (q (w 0xaa44b944d78776 0x23fe03388788e2f 0xbbc1bc8fe51e15 0x3f0443349738276) (w 0x19e033900c931f 0x19c47f898f1ce9 0x23fe424806790ca 0x16ac4c7c4e70a49)) (q (w 0x1d7c3ba80e294db 0x2e2e2748f7696d7 0x2dac83584e90a49 0x73c8c38a1897fb) (w 0x169c4fe890b0e72 0x74450e4c0186f6 0x11b42354c278702 0x2b965728522987b)))) (q (q (q (w 0x310e18a81132221 0x1ce2623c31302a9 0x3fa572c90b15ca 0x128423540ff8eb2) (w 0x2f1e0848bc69897 0x417a628c31d1c95 0x319e2fe83cf100a 0x1d542a2858f130e)) (q (w 0x8ca4c3c8ff032e 0x1ea462f4c73a33a 0x31fe823880298bf 0x1c9c37f86632401) (w 0x261c4384ce58e4a 0x34fe2018e129a3f 0x347e0588d1f10d9 0x2bba0c7c78d031d))) (q (q (w 0x1b54698478d8626 0x1b2c37f8c7295df 0x31ce39387250cd2 0xf6c1ee826f167d) (w 0x369e07485129b1f 0xf543528663208d 0xfcc6fc8d889b6b 0x143a6e2c6d70cb6)) (q (w 0x372636b858b09de 0x3a4a7c119129d 0x24bc8e84df981d2 0x11ac2c5893e925f) (w 0x1b5c33e867b167e 0x24fc77b8742927f 0x11aa49fccd1073a 0x58c1b44e158b16)))))) (q (q (q (q (q (w 0x162c2b789210e4a 0x362c3a0846b0d86 0x1bec6688ef70dae 0x19ec78f896c86d3) (w 0x162c119846b0cc6 0x43141b48e530746 0xb0436b893f1dee 0x27d2490ccd10df6)) (q (w 0xc0270dc31d010a 0xf52719c6c30da2 0x290a71ec2a1062e 0x6dc16d4e4b820a) (w 0x307c1c786cb062e 0xd8c15083171c7a 0x11ac1d18d8a983f 0xe444cb43a39942))) (q (q (w 0x914350439186ca 0x394a24fc49f0cc6 0x28624cbc6fb0756 0x1b1c5814ca18d62) (w 0x44fc37e8b549cc3 0x3a5c6334e679a0e 0x283a1e5c58f0796 0x19ec3728cff093e)) (q (w 0x319e2db8d6e893f 0x33fe1b9859f1ca1 0xb7a487c0f1121d 0x1b443308d43177e) (w 0x1b5c59d891d1a0a 0x2cfc6c2491d8b1e 0xa842618db4977f 0x36161ce8d8a9a87)))) (q (q (q (w 0x8ca6dac4c308b1 0x1bfc8ad8cd51bde 0x2cfa728c65b0d8e 0x207a6f7c2a11bde) (w 0x356469f4e718f36 0x399a69fc58f0dae 0x151c5e14e519ca2 0x7bc213863e9787)) (q (w 0x30407a44278d0a 0x3aee0ef8b3e9d03 0x1c9428983451b5d 0x1b2469f4daf8dae) (w 0xf2c6a287250cc2 0x44da1e5c58f0dae 0x37547094ec1898e 0x163c36b8b5521c6))) (q (q (w 0x384e0d08e0a9bab 0x390a762cecf0879 0xa4459f4e439d7e 0x3b361bf87a69d7f) (w 0x315c862858b0745 0x334437d889f1dee 0x162c2e58c568747 0x315e8e18d8b08d6)) (q (w 0x21aa6c5c19f1c15 0x13c467d4e0b8c96 0x315a783c513029e 0x3d247834c5799a2) (w 0x3c1e7a4892b0a8e 0x105278ac4ef08d5 0x18bc13084931cca 0x1ce454182eb1432))))) (q (q (q (q (w 0x27bc1bd81091216 0x25e47834e658b4e 0x2b412880209e3f 0xd941b18f748043) (w 0x196c683898d0d8e 0x3cc618991dc9e53 0x21927a1c1871061 0x2e2c5b54f6997a6)) (q (w 0x25e04b817c9edf 0x143a5a2c1191689 0x38d27bbc3f30a8e 0x109c2354f8583e2) (w 0x3ac0798f8b801e 0x3ace36b8eb29f2b 0x10f435f86fd1f29 0x181436b87251d66))) (q (q (w 0xa9c07d89a89f2b 0x3eb63ab88689f4f 0x2a92583c319160d 0x3a642f0405f80be) (w 0x3ed62d388789d33 0x19ca7e0c5a71d31 0x242c7eac73304ca 0xec7ac50058d52)) (q (w 0x401201dc5230a4a 0x480a803c7db1046 0x11aa290c4070a42 0x37a443544c98992) (w 0x218c324864f10ea 0x37a68f3865b0dae 0x15c43518679177d 0x1d5c2f085df0962)))) (q (q (q (w 0x40363ab91eca017 0x1d5c49f50139bd2 0x39d2810c8792037 0x265e43c8875132e) (w 0x21a2490c9211189 0x1c245de86f512e2 0x139c80349718162 0x294e84c8a52a00f)) (q (w 0x3652814c9f302a5 0x365643388310232 0x228a6e0c7571b81 0xfcc708502d9076) (w 0x196c6e088b712aa 0xfcc2a3845aa08b 0xfcc2a38e10a09b 0x383473288d29c23))) (q (q (w 0x37a470880b1208a 0x3724262846aa09f 0xfcc2a38e11099e 0x22fa262c86b1062) (w 0x52c45b44cf8296 0x41c7f65053912a 0xde41ba815c9fdb 0x248282bc91f05de)) (q (w 0x41ae2d387091852 0x2c0c2b883451375 0x196c37d8e0d0e92 0x1d246b788749377) (w 0x1b1c31f507b8df6 0x42263668a1aa10b 0xda2845c31b10c9 0x24fc4288f4d06e6)))))))) (q (q (q (q (q (q (q (w 0xb0439687091852 0x364069876e86d3 0x423e3a4917e927f 0x2e5260fc757183d) (w 0x124c3178f0301b2 0x39a443c4f03807a 0x2e2c6f481f91e06 0x1e72781c1050a52)) (q (w 0x1f5e20a879d8fae 0x3daa862c3f308a9 0x14942948013006e 0x19ca01bc13b026e) (w 0x3dae4e58eff06fa 0xd8c75787571c79 0x45142668e149c7b 0x196c1f98dc11bde))) (q (q (w 0x404c256885322fa 0x190431387090eae 0x11aa6f7cde90c8e 0xfcc26184cd1b92) (w 0x255445f88b7208a 0x37a40588def10a2 0x21724aac6470c82 0x3abe8068def91fe)) (q (w 0x15cc22b50459bd2 0x151c0428dff07e6 0x255482245739362 0x411632588be92ab) (w 0x248639687491241 0x11c42ef8e9912e1 0x229449088c50b4e 0x38b2490c9551126)))) (q (q (q (w 0x41432389559e06 0x1a8c3368efe92e3 0x177c23884b1177a 0x3a662d38e990bc2) (w 0x1c24150875710f2 0x3c0e80d8de90162 0x2294835836912e1 0x19c78188931182)) (q (w 0xeea1b4c9210262 0xaa45c58a0d1fd2 0x38344a28f0d068a 0x190431385df0ae2) (w 0x162c2778dae9243 0x151c4a2d08f08d6 0x334431386fb0fc2 0x26ec78682a90e92))) (q (q (w 0x7e436b89210b3e 0x248631383691bd2 0x22542c5909f1c21 0x1c24490889d20e2) (w 0x1904313872d1bd2 0x24863a48cd10c8e 0xda449089bb0959 0x3bdc4a249218c4e)) (q (w 0xaa44dd87e10a8e 0xda46f488b1113e 0x25163a48cd10df6 0xee413d8e9b0d45) (w 0x39d46b783730b3e 0xda43a489450cea 0x13c46d349458df6 0x3d2422c8421001e))))) (q (q (q (q (w 0x24844a28dee92e3 0x48947328f0c9243 0x229a4a2c6470c4e 0x12c42b88e11209e) (w 0x3ed46f485e10bbe 0x369e3238369128a 0x369c4278e6510c1 0x369e49083690c8e)) (q (w 0x23ec3f084311cc9 0x300443c4daf9162 0x15c44b84f038552 0x2142f085df0962) (w 0x22d45ba85a70a8e 0x37a436b8daf1e06 0xda46d38def1242 0x178421b89aa92e3))) (q (q (w 0x23ec2d38e6506f6 0x401c29149ab9162 0x3f042f08471086e 0x3c0c45a88a70b4e) (w 0x37a44b889ab0ae6 0x369c6f7892106d2 0x228c41d889e886f 0x24841b484371122)) (q (w 0x26ec43944379b4e 0x186a490c64106d2 0x1d9c1f980d11e12 0x3dfc08288d31aba) (w 0x28624b8c5d70dae 0x2ef42738eff0c52 0x169c7e08d9308e2 0x251432d8971116a)))) (q (q (q (w 0x10dc1b480b10e12 0x25ca490c9210c8e 0x2e5448f80d901a6 0x22c444f81050552) (w 0x10dc09880671242 0xda66f481f906d2 0x216a21bc74918ad 0xd8c58544cf899e)) (q (w 0x29f40df91f710a2 0x133e0fc8967099e 0x214c490c3f320d1 0x34724b8ca7d037e) (w 0x54c8af9161037a 0xc6c2a380850a9a 0x25c442d87e101e2 0x191c32086271bd2))) (q (q (w 0x25ce60f88be92e3 0x41a41f98c1f116d 0x37a436b8973037e 0x234a4b9c6470c82) (w 0x6fc83483f313de 0x191c6f48105128a 0xda421b897112e6 0x229c0df8920928b)) (q (w 0x189c32389451e1a 0x2302490c3691bd2 0x214a4a2c85d0296 0x3c44c84971a0a6) (w 0xa842d3900a9323 0x25c44c888489377 0x133c4b3864b128a 0xb046f481f90bae)))))) (q (q (q (q (q (w 0x23024a2c92106d2 0x40844624bbd983e 0x37a436b8bbd1232 0x22d44dd88b098af) (w 0x10dc4a28c57114a 0x24841b48de90dae 0xe8e3a483a2928b 0xe8a4c8c31b1321)) (q (w 0x2dca4ddc2c11d72 0x20ec4304c579076 0x3a546f48c571322 0xda46f489bb1356) (w 0x2dd24d5c9451242 0x213c4588a7d1322 0x24841b48de91356 0xe8e16083a29357))) (q (q (w 0x4141d189ef11f5 0x39d467f8d6e8747 0x35524ddc6fb0e92 0x394274911f0fae) (w 0xdc0098fe50b4a 0x41432581370276 0x1f5c74a88f68faf 0x2c41d189bb1232)) (q (w 0xe8e1608de903f2 0x26ac1d18eb91161 0x1f5e4908369128a 0x208c8028f6b0075) (w 0x178423881030ab2 0x169c3258d93006e 0x3a5445740379f82 0x22c43eb88b5006e)))) (q (q (q (w 0x24844a289ab0746 0xda41608de90162 0x38b43158528806f 0xc746c78e1a86d3) (w 0x22fa1d1c2a10eae 0x1f5e46085598c82 0x12b42d3810512a9 0x1f5c80d83a3244a)) (q (w 0x37a444e87e10862 0x22dc8068852913b 0x2302490cde90c8e 0x427a4a2cde91d5e) (w 0x151c7088bc31b92 0x186c366884907e6 0x1b5c4a2892107e6 0x37a40c1889d0cb6))) (q (q (w 0x370426c88309243 0xa8c26c9002928b 0x21ac1f98945106e 0x24840c388750c8e) (w 0x37a428d889d0cb6 0x25cc5de489d8306 0xdc6f486d7113a 0x192c45b489d90ce)) (q (w 0x25168098921917e 0x23fc4a283a310d1 0x227401b81831bd2 0x25c44c888488747) (w 0x175c16084cf0c96 0xc746d883dc899f 0x182443482a10eae 0x60c28d83a30ae6))))) (q (q (q (q (w 0x37a401b84cf11fe 0x307c45243a3913a 0x19c21b88791232 0x1b5c44e83a30262) (w 0x12467b40679bd2 0x21426c8ab108b2 0x1f842568eab0a8e 0x21242628de88093)) (q (w 0x62c02488750c8e 0x37a401b81830312 0x265a024c0670a36 0x2dcc3a4907b078e) (w 0x1b5c5be82a91802 0x136414943a38c4e 0x21e441886e10cea 0xe8c2188e652446))) (q (q (w 0x3c0c81642938316 0x219c6f482930c2a 0xa4e024803700ce 0x21ac1d1c64b10e5) (w 0x212474a8991078f 0x19c0c480490526 0x2f0a01bc0371bd2 0x115c24e846b2112)) (q (w 0x151c0428e111b92 0x1a72024c3f30dae 0x2cfc8db8d430d0e 0xa843ab901b03be) (w 0x1f843eb808513ea 0x19e01b8de9062a 0x1284733859309b9 0x1d5c6e08d8b0d3a)))) (q (q (q (w 0x22da149c65b0542 0x127646084378c8e 0x175c03380490526 0x3a62033c0371bd2) (w 0x406c68492250306 0x1f5c18882a10eae 0xdc6f480b10e12 0x20146eb8c4a8527)) (q (w 0xa843ab8dc10d3a 0x12862a8849d0cb6 0x411c1808ebb23d5 0x1b3c43483110eae) (w 0xfcc85b861b0d82 0x19c149865b0942 0x37a42eb86d70a36 0xa844904067806e))) (q (q (w 0x446c08e800f1e46 0xa4e18a8c4303ce 0x30ec7a48dc914cd 0x24cc6fe8b5d001e) (w 0xa4c2a380851322 0xa4e0f383151886 0x1286762828d1701 0x23fc71e88971189)) (q (w 0x19c53d851b0526 0x23fa149cde9006e 0x13164d88e950d4e 0x37a428d80670526) (w 0x191c4694067806e 0x191c43a429391f6 0x127c23544cf90d6 0x21743238852893f))))))) (q (q (q (q (q (q (w 0x33442c5849e89bb 0x1b5c3a48e0d12da 0x834184449f8cb6 0x164e36786c12066) (w 0x3c2439480d1237d 0x212230ac6c70dae 0x21942eb86150ece 0x41a430d81a5093e)) (q (w 0x1b5c26783f30092 0x338432d8067006e 0x77c10d40499bd2 0x3cf41af8a1319aa) (w 0x3384024830d037e 0x2dca024c0371bd2 0x6e47c64067912e 0x2d74042800f1bfa))) (q (q (w 0x23fc18a8c4300ce 0xdc0248a7b03ce 0x310c5b640679bd2 0x1a9e699870a893f) (w 0x3d2c18685511df2 0x327c22385148ecf 0x3ac318854d22ee 0x1ba436b86a709e2)) (q (w 0x127c3b38f4b061a 0x146c0338f4b0e16 0x37a401b80490bae 0x37a428d8049098a) (w 0x69430a4037806e 0x15cc0df88fe8093 0xdc90540679b1a 0x1b246a08d22893f)))) (q (q (q (w 0x196c24f858f1a02 0x21c224fc6d72412 0x67443f44c5806e 0x163c36b83c88a9b) (w 0x3b048ec43c98a86 0xf262a184d50792 0x15ce22d804508a1 0xc2230ac75910d1)) (q (w 0x67474b46318252 0xf262c783c88d4f 0x1d642a1819d2359 0x1d541e447678b1e) (w 0x130c266846a8793 0x25d41e487e0900b 0x104c29443c9806e 0x13a476a489d8206))) (q (q (w 0x163c728916689d3 0xaac08549338eaa 0xf2449984c48217 0xe3454a43c9893e) (w 0x13144c383c8871b 0x1b343618e88893f 0xc240b78278928b 0x212452a8eca82df)) (q (w 0xad41698af092ab 0x284c597843c85a7 0x30846388a1292e3 0x247459a86cd064a) (w 0x163c76785431676 0x7c4318491d8eaa 0x25ce1188ec48c63 0x261e3aa84d50941))))) (q (q (q (q (w 0xe247a982d10439 0x335433c84c70c72 0x1b5c3928ec50942 0x163c767897314c2) (w 0x457421e43898eaa 0x29841c486bf0d8e 0x1d542c78ecf12e6 0x127c26283c90a36)) (q (w 0xc343748f908713 0x163c4c344a183ce 0xe261c4888892e7 0x3d244058df91041) (w 0x108462248218b1e 0x247435182690c72 0x1354762819d0cf2 0x163c41087551d2e))) (q (q (w 0x13141c4849f12e6 0x2d45b543898792 0x1b446c387289043 0x243c16c891d8d96) (w 0x25ce1b186d70632 0x261e394861905c1 0xe241e486d71445 0x186439449918b1e)) (q (w 0x11ac2138a131832 0x13bc1fc83ff001e 0x1b0c36486d109e2 0x3c44a089731a0a) (w 0x181436b87090a8a 0xb7230cc2c10b1e 0x3aca48ecbef123a 0x26442c78bd30c2a)))) (q (q (q (w 0x21424b9c389098a 0x3e524cbc87f1eae 0xd8c39386670cd2 0x25cc06889970eb2) (w 0x13144c886190b1e 0x5f24b9c3c90712 0x137c79685250b3e 0x3c0c183ff0a2e)) (q (w 0x3ec09181290276 0xad413b919d074a 0x21fc45280690dd2 0x3acc1b1835f1426) (w 0x163c30286d70a36 0xf241c4861917f2 0x264416089730e12 0xffc3114277898a))) (q (q (w 0x131430a82768a2f 0x34ec1c9897084ef 0x1ba415a8c1b0616 0x8ca30ac87f10fa) (w 0x1bf433386691f16 0x267c39386bf0dfe 0x31ca311c60506c6 0x4e407d919d1426)) (q (w 0x21444528069056a 0x185606886150c46 0xc241b98abd1a51 0x1ba415a81f10252) (w 0x1d6471188a5001e 0x9dc07580f30c2a 0x18642c780370dae 0xf241c484c51322)))))) (q (q (q (q (q (w 0x109c21e403792e6 0x199c334800f08d6 0x1afc37e80eb01e6 0xd8c4cf8eb30e4e) (w 0x264401b88b70eb2 0x163c1e483890c0a 0x109c5094037898a 0xffc5aa8987001e)) (q (w 0x1b2436884f109de 0x3c44a08d050d86 0x163c30286d70a8a 0x196c139921c84ef) (w 0x1d54213c60522ce 0x163c1c483c91426 0xc9448e84c5093e 0x9dc2c786d705ca))) (q (q (w 0x131401b83af093e 0x109a01bc3c90712 0x284c1e483890b1e 0x145a213c4c5093e) (w 0x2784007443d838e 0x219c37482b51556 0x109c38d8719087a 0x127c30286d71426)) (q (w 0x381c01b83c90712 0xde1c484c50b1e 0xf241c4827712a9 0x131424f803701a2) (w 0x284c169886684ef 0x9dc703849f0792 0xe24262858f006e 0xde26283891266)))) (q (q (q (w 0x2c14488826d0439 0xadc0078a610466 0x114213bc6c50572 0x3ac0078e4f0842) (w 0x163c2a18b351b92 0x19a424f81c7098a 0x36341f9861b00ce 0xf241c48605006e)) (q (w 0x2fcc14340378dae 0xb4e0c58cb480cf 0xb221c4c18b1061 0x1e640d8879f068e) (w 0x42479d81dd1e16 0xaa450e8ba505da 0x18d45178232884f 0x1b1c380870318e2))) (q (q (w 0x1d4433a8b331ece 0xc3410d443d872e 0x13167d482fe893f 0x2c7228bc07b1fdd) (w 0x15ec389461581e6 0x13b429b852a8c33 0x199e27a8d0a8c47 0x14aa38cc6771681)) (q (w 0x3314007471b8d76 0x24ce5028500923b 0x119426686871e25 0x197c0e44941845a) (w 0x25c60e88fd892ab 0x2daa4b9c65319dd 0x17d24c3c76520ce 0x17d24c8c5b90b0e))))) (q (q (q (q (w 0x1962251c5c30946 0x13c0f9499788ee 0x2ce24cfc6370c6a 0x26ae5a78adf162e) (w 0x2c44ddc03710d9 0x162426a85f293c3 0x3ea413c823293df 0x11a46fa852d0dce)) (q (w 0x27bc34b868b10de 0x58c0b3816b02d2 0x94c2f985f713c2 0x1bf42c487210e4a) (w 0x5a44e8886e82d3 0x14bc437416993c2 0x1ad435d856f02ce 0x17dc37e89e102d2))) (q (q (w 0xc444de41698b12 0x9e64dd886e82d7 0x21b24f7d19d1f51 0x9e60b482790a6e) (w 0x2c40b4853f10dd 0x2c44374a0584f2 0x2df252ac2791447 0xf8c4394a679f72)) (q (w 0x3f3442d43e394ce 0x21ac85883e3109a 0xd14331872687c7 0x5a429e858907c6) (w 0x8cc6838a0504f2 0x58c2c486fd2212 0xc221f1ca5513a2 0x14f4096853513de)))) (q (q (q (w 0x1af435d86b5074a 0x9c47b6832693a3 0xe94184830303be 0x11a44e8886e93df) (w 0xf8c13c80b102d2 0x2956096886e93a3 0x341c3034a678162 0x9c40c0856b0da6)) (q (w 0xe9415a8309233a 0x9e41f189d114ce 0x22622b5c6fd0b12 0x457421648998596) (w 0x26444c853d0a6a 0x674595817f05e6 0x1b3c36890b11e72 0x11a42b589ef054e))) (q (q (w 0x1c941a283a50162 0x28141f189d114ce 0x1bf42c4816904f2 0x264375886e8133) (w 0xc2204cc2790162 0xd9439343e3809e 0x16d404c456b8cc6 0x1ad47cc40998eb2)) (q (w 0x27462db90829133 0x21ba13cc5b904f1 0x2c413c40998132 0xb8a04cc7590132) (w 0xf52171cb870616 0x1d640e2904713ae 0x27be1858c1b06c6 0x179446a8f1d2021))))))))) (q (q (q (q (q (q (q (q (w 0xb8c80c85ed0b1e 0x26ec3ac830b13de 0x220c32688d885c7 0x35146208cd68bcb) (w 0xd940fa85e51d26 0x49c8248305045a 0x3400587590dd6 0x17b64dd886f057a)) (q (w 0x2cea441c4170a55 0x13b429b8f8301ea 0x26ec2f685e510de 0x2b2400742e385c6) (w 0xf2c6d98c7d17ee 0x1d6427685371f06 0xb8c436886f0132 0x3c745dc42e39376))) (q (q (w 0x14dc7c18dd50b76 0x26443786eb09da 0x26ec171886d0eb2 0x26f459f42e39a2e) (w 0xb8a1dfc311077e 0x14f444143cb9446 0xf3439345e58b76 0xfc478e891c879b)) (q (w 0x16ec29e84c1082e 0x17b668b88888983 0x17b43ac8e431a45 0xb8e1718d1709f6) (w 0x17b629e85bb19e5 0x2b7433083cd1d45 0x1d64260846b0b22 0xf2c171853d0132)))) (q (q (q (w 0x221432688e28133 0x266709809885c7 0x1d642fd8b711f49 0x14fc2c885890342) (w 0xf2c2dd846a8797 0x17da1e5c5890b22 0x14fc0d083cb0b7e 0x2c4c23543cb8eb2)) (q (w 0x5a62da8168879b 0x14ca260c6b50e35 0x38ea2f6c5ed1752 0x148a38dc6810846) (w 0x4da441c95f230e 0x3c1248ec13b0026 0x1e8a4ddc3510692 0x304a4decd4d181a))) (q (q (w 0x33b409b813d0066 0x28161b2838e93df 0x42024acc39512b1 0x476a533d05d009e) (w 0x3dbc5fe4a7b86a6 0x2ac6329871494fb 0x2e3255ec57508c5 0x14142808033002e)) (q (w 0x2842578c137027a 0x247409d82af006a 0x2e9c60482ed05e2 0x16ac2d687f29423) (w 0x22ac05888a89627 0x2cae2cf895e962f 0x69435589730c3d 0x25ce1a782cf0596))))) (q (q (q (q (w 0x79c10f8ed72169 0x235a597cc43062a 0x25da599c0b1006e 0x2bba4bbc31714e2) (w 0x11e43f94aef8cb6 0xd061a085ae8fe7 0x251a2d7c37b1e01 0x1d24581494781a2)) (q (w 0xd3c6974b358df6 0x35c06f8b9c9677 0x3fcc18f4b418552 0x35c7fb4b4f82a2) (w 0x2dae272850096bb 0x313a5b6c16502f1 0x15ec5354b7d86fe 0x2e761b98e289703))) (q (q (w 0x2b825d4c5bd15f5 0x11f42fb4bb9833a 0x2f0e2c385f6977b 0x194c5144bd38b6a) (w 0x2fce0968e0497df 0x1dac27385ab13b1 0x36406e80d30b02 0x46c4e449d98fee)) (q (w 0x174429a49c98a7e 0x35406d876a97f3 0x300636f850e97fb 0x26e2e181970135) (w 0x367a60cc5bb1b3d 0x2bdc71d4c1b8b6a 0x19d436387010e06 0x149a57bc74f1ade)))) (q (q (q (w 0xe6c1b64c1f8d52 0x1452610c335045a 0x12c57c4c4381de 0x312e15a830b0e8a) (w 0x2e2a62bc0d30ec5 0x23f2639d11f234a 0x327e0588c7d8af6 0x12de25b857d0bc5)) (q (w 0x2eca38cc4230e31 0xfcc6bd4bb3805e 0x335632e861a996b 0x378265accb51b11) (w 0x28948244cf38552 0x33fe2e4846a99ef 0x4ea2d9c5b30bb9 0x3322682c05b0072))) (q (q (w 0x16348d04cc98dbe 0x342c5e9846a9a17 0x8ec1dd4ae395c6 0x181455f4bd38482) (w 0x33262788cc89a2f 0x364694c34b12e1 0x258450a8a7b01a6 0xa1a697c2a905de)) (q (w 0x1dac3d6810321ee 0xedc12c87a70f3e 0x123425f47ad8776 0x37d269dc5e30bbe) (w 0x184447b4d438b6a 0x26bc1ef82cf12e6 0x86a6a2c34f01ba 0x40e26c3c3170542)))))) (q (q (q (q (q (w 0xfd46214d8b883a 0x13c407585129887 0x3140074d8f8dbe 0x16fc79740c58056) (w 0x36be3a78c169b4f 0x36c62bd8c590bc5 0x14c26e4c6652345 0xfe46ce4dd7822a)) (q (w 0x17245fb85309b3b 0x4b42768db317f6 0x134e2698c5297f7 0x3d25dbcbb71999) (w 0x17641dc4c538012 0x15e45c64ccd8e72 0x2b8e29b8ae2971b 0x37a61bf838117ad))) (q (q (w 0x8426f7c66d12bd 0x84631a8637009e 0xcfc369856d0e0d 0x257c57f85228adb) (w 0x2bfe2668d0e8e0f 0x275e1488b3f13ad 0x379a38cc6e70e31 0x11ac5aa8d0f8cba)) (q (w 0x113436d84029bfb 0x1136288851308f6 0x344a702c1c11401 0x299c2154d138dd6) (w 0x1b946444e07a0ba 0x13944b882ee9c23 0x1d446b74e138d62 0x37a61bd8de89c37)))) (q (q (q (w 0x4f2711c37b0e69 0x6602e80a50032 0x1c92052c65f1bcd 0x275a71dc7290d12) (w 0x7450b49d78eae 0x66404a80209c7b 0x38f42804021851e 0x1ec67d428f89fe)) (q (w 0x2ffe3718bfe9c7b 0x2ffa6d5c4d91b55 0x2a12721c67b0b9a 0x3f5439b4a8587c2) (w 0x16a425985dc9ca3 0x1c3c8aa895e9ccb 0x1bbc48289290652 0x35e62148d789ccf))) (q (q (w 0xc12744c1891ccd 0x3a5637582bd024e 0x3a5e039841b2189 0x1bbc113905b1cfd) (w 0x3be0778b429cff 0x177a5a1c6e70a5d 0xd441c14e899d12 0x257c132905b1326)) (q (w 0x1f6c3e186ef0e6e 0x314e0068c529d33 0x3aae2878f7d0add 0x36a2757c6b70add) (w 0x1d446154da9830e 0x284611c8a109857 0x283a668c74919a1 0x1bec3a08e5304ea))))) (q (q (q (q (w 0x3d1a729c6d70e92 0xdec6cc4995932a 0xfd46038c409d67 0xc740ca8e8c9d73) (w 0x315e06c8c569d1b 0x5da75dc11b1279 0x31aa0bbc335048a 0xcda635c6b90d6a)) (q (w 0x544b04337809a 0x2922552caa501b2 0x2414728905b04ca 0x3b0637785ab1dfe) (w 0x32c621584a51961 0x108637484212085 0x18724fbc4f713ed 0x18146964ec58cbe))) (q (q (w 0x13dc5014ecf8dba 0xb7417b87709407 0x9d41844771856a 0x9d637481ed15a6) (w 0x3b562358b3d0855 0x1b743028abf094e 0x3c0e27b84f5001a 0xad419a82f505b9)) (q (w 0x120c90a840085eb 0x2c8c16886210c3a 0x1b7430286e9019a 0x13d427886c90016) (w 0x18da005c4f70196 0x31c00582f51e06 0x2e36e86050dd2 0xc2425381271da9)))) (q (q (q (w 0x1c140068abf0c6e 0xad400586d3067a 0x31e36e86e90c0a 0x188430e84832429) (w 0x30459182d51cf2 0xcf4063877101d6 0x1b4c19f83390e0a 0xad430286e90016)) (q (w 0x34b4119400b8dba 0x2c36e860503da 0x8cc16a8ec4818f 0xad40608275060a) (w 0x1814063800b0dba 0x94c17040c78dd2 0x32e36e81c50c3a 0x32c119812304e9))) (q (q (w 0xad4302800b018e 0x446473c8b1c8017 0x18ea063c6dd038e 0x1ba4063919118ea) (w 0x2c15a8605019b 0x8cc27c8b28824f 0x39e432f846905c2 0x71c88c861d0856)) (q (w 0x186a168c6dd0012 0x196c88a8e3b22d2 0x18dc02682751426 0x1ba421081f1157e) (w 0x181473786dd056a 0x234a17ac00b001e 0x3a19fc88f0c9e 0xe541858f85018e))))))) (q (q (q (q (q (q (w 0x31e00582b50c0a 0x13de2109119001d 0x39f4443864f1196 0x1dc6186800b0c0a) (w 0xd44443cdb11325 0xdf438985a30b52 0x25ac2bd8c6306ee 0x235445d88e10312)) (q (w 0x31c377877110ae 0x13dc4694771861e 0xc343b8888f0c9e 0x49e093800b0c0a) (w 0x2b4c342842b157d 0x39e41708a1303da 0xbd400481c72232 0xbd636e82b50c0a))) (q (q (w 0x169c82591210915 0x239c46188ef019a 0x49c17a88fd11ba 0xad430282e5018e) (w 0xb4400740c78016 0x18dc31a8ad303e2 0x2c15a86050dd2 0x3a093c675019b)) (q (w 0x18840168e790842 0xad430281c50196 0x17ca065c00b0dba 0x100430d86890d16) (w 0x13e42b4856308ce 0x153c063833d0da6 0x2b3c026830f0612 0x1ba421081f1157e)))) (q (q (q (w 0x2c36e82b50c0a 0x2c00780cd0cda 0xb4606581270466 0x11ac2b485630be5) (w 0x19dc344868b0da6 0xb84063854f0672 0x188430e8e7907fa 0xb447a281c72232)) (q (w 0x18143748233024e 0x33433686dd056a 0x446421540c78196 0x9d455f804d001e) (w 0x181406381ed0d0a 0x31e066800b056a 0x11aa066c6dd1a59 0x1b4c2778b5519aa))) (q (q (w 0x10ac0268309067a 0x8cc36e82b50c66 0x31c3028c71019a 0x408a093c6770dd2) (w 0x2a84007427583e2 0x9d60f8827505a3 0x181400581270c76 0xb42093c6e9018e)) (q (w 0x18da168c00f038e 0x31c005860504ea 0x13dc09340c78dd2 0x31e0058605018e) (w 0x49e302800b05a1 0x9d637484292085 0xb4600783fd23bd 0x291416890230c41))))) (q (q (q (q (w 0x18d40f680cb0466 0x1b7415a86e90c76 0x31c13a81270016 0x291487d42d18c0a) (w 0x71c31083fd08d6 0xad437480cb001e 0x9d4093800b0dba 0x31c16884230c0a)) (q (w 0x31e279846a8017 0x3a065c4f31459 0xe5471a41279d2a 0xbd6374863085a3) (w 0x21a219eca2310d9 0x265a27bc2c9104e 0x2d5430d44f99036 0xa4243454f8db6))) (q (q (w 0x13bc6298514890f 0x118c0c78bd28ac7 0x79c441418f9326 0x148c4af862910ba) (w 0x8ec1da456989c2 0x1cd424b87368c53 0x18a432c88150f62 0x15fc2bb834f0dde)) (q (w 0x24a4314c34f1f62 0x155c5044631869e 0x1cdc39a825b092e 0x1bbc6778479076a) (w 0x26d212dc34f1252 0x151c28b46338576 0x1b6c1f980a48a2f 0x1a160cb8990814b)))) (q (q (q (w 0xfb43b8c4cd08b5 0x1c5412c8c649323 0x353460683bb076e 0x10543ce911c9447) (w 0x379c7618aee8f3b 0x39e45ab4a2d8cb6 0xc6c30286dd037e 0x44d423c8a06957f)) (q (w 0x155c37789290e22 0x241424b86ef0e26 0x18ac1784a0792d6 0x355a567c1051762) (w 0x1b8c5d44ad38db6 0xbb488e82ee963b 0x10b621685309647 0x14c67a08bc51491))) (q (q (w 0xd441da823b0e21 0x2ca6132895e9493 0x9c40f94b57920a 0x18e425786e9008e) (w 0x46462342718c6a 0x311e3a88d849753 0x26621e4c6270791 0x16fc19849998dbe)) (q (w 0x5ae1c9816a8663 0x243a1c9c6d51435 0x654628490f8dbe 0x314636d8f769437) (w 0x27424b4c54312d1 0x4b44ac49d18e02 0x306e2798c1a92b3 0x362a632c4f51bad)))))) (q (q (q (q (q (w 0x6545d44c758a7a 0x1d363a6892e9753 0x2efa497c75723d5 0x1b9421e4bbf8eae) (w 0x1e7601e879c887b 0x3ca266ac6bf2229 0x1d6c4d54d2d8eae 0x20fe069883e9357)) (q (w 0x2d3a604c3791811 0x191c47c4b4f8a82 0x190447a4d5791a2 0x3b5c0074d8591f2) (w 0x18f67a2863d037e 0x22c26c5c4d51b5d 0x38da6ebc8a70c8e 0x140423a8139204e))) (q (q (w 0x228271dc9af09c2 0x2e52737c85f01ba 0xaa4177896103fe 0x25ca761c10501ba) (w 0x3b5606e8ec59fc6 0xf7c27e90cd219d 0x2d6c47e44fd869e 0x13fc83388c31166)) (q (w 0x38dc203841120ba 0x34f418b84e10162 0x34406d912b05be 0x7e432887f11026) (w 0x2c31384310c12 0x181488c80cd04ee 0x1b740df8dcf07be 0x3a0c5308d868823)))) (q (q (q (w 0x361e30280cd037e 0x373c1ef8411135d 0x36bc37082108823 0x84618d88610cea) (w 0x370e1ef8dc305bd 0x34417083451f61 0xc6c108885f135e 0x9dc32984111b86)) (q (w 0x33488c8d3107be 0x1b740df8dcf0016 0x84630284d50162 0x213413bd0a9135d) (w 0x65c145431b909e 0x26bc71b80d101f6 0x437c856840707be 0x21343778d5e8517))) (q (q (w 0x2c4145885f109e 0x16b43d9441189c2 0x15a47f385551b87 0x217c20c86ef08d6) (w 0x2c42088b2f1c8a 0x7e4328880f0fda 0x10c410886270c12 0x35ac81d4e839eba)) (q (w 0x3c0e4308ed795ee 0x22d2794c5b715ed 0x11ac79488a304ee 0x42b4597841907be) (w 0x3d747418f0321be 0x7e432888130c0a 0x10c410886270c12 0x15a47f38dc284ef))))) (q (q (q (q (w 0x217c43086ef0822 0x16ac2b44b2f8162 0x217c4308b2f0822 0x4202208c0b10516) (w 0x1044105cdaf0416 0x203c3f684d504ee 0x182421881f90ca2 0x22d213bc2110c4e)) (q (w 0x219a208c8a31d86 0x3740fc8569972a 0x3f9c2d58dc2965f 0x228444886ef1fb6) (w 0x104459788a18162 0x7e4328880f03ce 0x84431384310c12 0x2cbe26a820b04ee))) (q (q (w 0x28fc83385ad1105 0x228406e8a631166 0x448a6e1c4e10162 0x38da741d0470622) (w 0x370c7228407130a 0x7e432887f1101e 0x261631384310c12 0x231411982bb1d05)) (q (w 0x23f42088d4518e2 0x82c59789851146 0x135405881a50376 0x9dc10886050c4e) (w 0xa84188821a8417 0x228c47e8d45118a 0x26160588b8503ce 0x189c4c28ed70821)))) (q (q (q (w 0x3d7413b82110c0a 0x3742b4420b8416 0x203c108820b1142 0x10c430481f90ca2) (w 0x1aca208c2770c4e 0x38dc1b980fb12b6 0x15a627086ef12d6 0xf7c07d90b72365)) (q (w 0x101c0f389af1c6e 0x15a473788a19c8a 0x1ba45c184070cda 0x82c2088e4503ce) (w 0x1fb410882770262 0x2c40fc8651101e 0x82e31386090862 0x1bbc2b48fe720c5))) (q (q (w 0x138429185ad1dfe 0x182405888770423 0x19b468b84070c4e 0x9de37486050c6e) (w 0x104632e84871eb9 0x17e2243c0b110ed 0x1fb62eb875b215e 0x21ec4268c11142d)) (q (w 0x21a485889af1d8a 0x17e42a48183101f 0x1fb430484310be6 0x43ac407495b89aa) (w 0x203e30485d70306 0x3d0407d899d12d5 0x3d6410482a71c6e 0x7c00b86510d66)))))))) (q (q (q (q (q (q (w 0x20343f2881d0002 0x1ec43ef87b3142e 0x26163778fe709c2 0xdf41048057031d) (w 0x21443148fb118da 0xaac72382c3058a 0x1f6c23185d701ba 0x3fec7a08fd6831f)) (q (w 0x2dc0c788930f42 0x20744d786510d66 0x1f6c4c2880d0fca 0x1ec43da87df0f66) (w 0x203c2fa8549064e 0x16b414785710fda 0x3f9c383859f0b56 0x9dc0e784870dde))) (q (q (w 0x1384172800b0dd2 0x189c30484d50862 0x2da20c7c20b0c0a 0x1524865831b0552) (w 0x1f9440786b30bea 0xec23190670b3e 0x189c30484d50862 0x63c3778fe70416)) (q (w 0x13fc2bb8571135e 0x194c6f3427789c2 0xec35a8fa30587 0x400430286270e0e) (w 0x25546f342c589c2 0x82218dc6b5231a 0x9540e787a90472 0x3ec44cf86370656)))) (q (q (q (w 0x2292314c6530d12 0x19b44b582e70f12 0x187c0e482351e26 0x3d6471b831b0c52) (w 0x5c4ad86510d66 0x1f940088001003e 0x1f6c50b8571101a 0xa3c3d884630fbe)) (q (w 0xf7c162859f0b56 0x182426a843104ee 0x3f9c10586050c4e 0x1384800818f0dde) (w 0xa3c2b887ec84ef 0xb9e270859f0b56 0xec1628577151d 0x3f9c800827705ce))) (q (q (w 0x135421884e10dde 0x2c443b86270c12 0x9c620c827084ef 0xb1626a86770b86) (w 0x21a218dc3ef1a1d 0x26ba314c84916b6 0x1c1e00180b7142e 0xcbe197832b2269)) (q (w 0x207435987070f42 0x1ed43d987db0fca 0x18a445287a18fbe 0x3f9c80085550c4e) (w 0x18a627084310dde 0x20362a490eb0be9 0xec2cf82e70c52 0x175c2aa828f0ae2))))) (q (q (q (q (w 0x3f9c31384d50862 0x18a627090010dde 0x9c2406c5d71019 0xec2cf846b0cee) (w 0x3f9c31384d50862 0x9c627090010dde 0x31a47d182411d81 0x121c800862904e2)) (q (w 0x9dc16086dd0636 0x189c30484e1031e 0x320a0c7c20b0c0a 0x15dc6348fa319ba) (w 0x11aa138c4e108be 0x9de1058605058a 0x1a7c31b8269133d 0xb1433a8878858b))) (q (q (w 0x9dc32e831b0d6a 0x63c105860509aa 0x21e433a8f9c8417 0x1ba46b4846b0cba) (w 0x63c30284d50416 0x1d3c3808c668417 0x63c105887904ef 0x1aac72f912a831f)) (q (w 0x15fc77488010a02 0x38dc2488edf0b62 0x23f427085d71fb6 0x82e45a81050162) (w 0x251c4d745b190c2 0x42b421783df009a 0x146c2a4808521be 0x15c42dc880c8c53)))) (q (q (q (w 0x1bbc7f39001051e 0x155426a843109c2 0x223432488f89003 0x2c442486291002) (w 0x18a6234818f0c12 0x20062b8859f1019 0x230c89c89372171 0x2fc1bd80d11cde)) (q (w 0x23e4324888d159e 0x4c40c780b10bae 0x2fc209912a901f 0x2c6a449c8c108c6) (w 0x224c49bc37b159e 0x38dc7f385ad05ce 0x41440786ef1fb6 0x10c443c862910ce))) (q (q (w 0x15540c7860909aa 0x203e3558ee88c53 0x2304315889305de 0x41471b849109c2) (w 0x36c71d48939fb6 0x18ac2098ee70ff6 0x1fee0828e371fb6 0x182421885d710ea)) (q (w 0x42c24a3c555031e 0x2fc43183732146 0x224c43a8649159e 0x16dc2aa818f128e) (w 0x353a4a3c1310c52 0x1d3c2eb884921d6 0x21dc31489470b6e 0x1d9488946298162)))))) (q (q (q (q (q (w 0x18a63148866928f 0xee40c18f8f0bf1 0x2304324887e92ab 0x187c1ef895512b7) (w 0x351c13d82990486 0x1d041b989bf0cbe 0x1b944e887010b6e 0x261626a89558e9e)) (q (w 0x18f486f89f30869 0x192452c888d1e1e 0x10d617288f910be 0xc5486f8337085d) (w 0x13ec28d88490c7a 0x218c0c7862908d2 0x15c440643378c92 0xec400828e8c7b))) (q (q (w 0x23ec3778fe72002 0x261421a833710ba 0x138405884fb0a36 0x63c30484d50862) (w 0xcde314855508d2 0x3b54383832f0565 0x1f9440e88c10d66 0x1f7c3d987db05ce)) (q (w 0x3f9c800803b08c6 0x10c427088fb0dde 0x15540c7860909aa 0xace19b862905ca) (w 0x1ec456889bb2039 0xcbe3ed91330ce2 0x6fc7138a7f0c3d 0xa8c0af8f10886b)))) (q (q (q (w 0x60c43184351066 0xa0c7d8865317a6 0x182476a832f06a2 0x40043778fe70c92) (w 0x194c7d8480189c2 0x3cf421a880d868a 0xb9c4008868886b 0x18a4234818f09aa)) (q (w 0x3f9c80083370566 0x10c430485550dde 0x28ec4af433789c2 0xacc27083371003) (w 0x2554058887710f2 0x63c26a84e10c52 0xcde4df8e8a8567 0x18a60688e271cdd))) (q (q (w 0x431c4268cf310a1 0x224476288a49067 0x115420388332196 0x6941f782a1042a) (w 0x16c2419cf5d037e 0x1824218874f04e2 0x379423545b1890e 0x2bfc159887912ab)) (q (w 0x25564aa8860930b 0x22924c2c5b11309 0x419c4de48939126 0x19440c287f11812) (w 0x35543fd84911086 0x9c427081051fb6 0x6144c487428ff7 0x11ac41a867b0b82))))) (q (q (q (q (w 0x175c43c88930ff6 0x121c13882b3031e 0x45fa0c2c4310c12 0x614430846b0b82) (w 0x9ec15082a31066 0x121c15984d5130a 0x203c76e41858b62 0x18ac06d80d505de)) (q (w 0x13841388e37017e 0x212c2d8c88b020a 0x1824218818510fa 0x21f20c2c487031e) (w 0x37bc58845b18b62 0x10c43ad82a105ce 0x24dc43347fb89aa 0x63c2d887fb1126))) (q (q (w 0x3f9c218860904e2 0x138424390010dde 0xdec524832e8b63 0x212c3fd88511b36) (w 0x40042d8884f10ba 0x61437782711fce 0x63c304843109c2 0x6160c7920f090e)) (q (w 0x19ec1218f5d08d5 0x135432f8a311a8e 0xacc43c85c51692 0x1d3c43c45b1830a) (w 0x3b5443245b18b62 0x121c2d88185086a 0x1a3fdc86909c2 0x104c6f08e370d5e)))) (q (q (w 0x391c06f80d7047e 0x18c47628cef0e62 0x1fec428884d065e 0x4004172880108c6) (w 0x10c430482711fce 0x1bbc2708185086a 0x227a003c4870b62 0x1c42e88c11daa)) (q (w 0x6140c784e1086a 0x1e82003c4870b62 0x1824138885d1daa 0x138480086ef1fce) (w 0x63c003895b2436 0x10c42d8818505ca 0x7890e 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,69219305113099777969152085),(5,127008962437301),(12,2951623180726640427013),(16,7674764375102714142865),(20,98967322140813),(27,16980287575),(29,252568181091784311385539313736),(36,626468994877572400713565511733),(40,7305658333200229924999),(44,391835709717291015),(47,238713322386694149),(51,2140043014223769698320),(53,972878684850626695),(59,7969916788280344584325),(75,8191286718314249928849),(76,139103321989303),(77,123708950913159),(82,1040457422299799725),(83,4361173682034490242070852326752391),(85,7674638251220450508936),(88,16979255381),(95,391859900516605972),(98,98417364869254),(99,118211661643980),(101,76473634987712128990503090),(102,125909249466541),(103,7748474781954932375699),(114,3099287203109908037636),(119,73752444949314401802985605),(123,1153060608063275196),(127,626471412655424642681423724704),(133,30225543832836829366861830),(135,3173083187703512612868),(147,7932928714642998476932),(165,8265100717857529208985),(174,30829748429675369062522886),(175,905319743711608977),(180,9445872500154771898583),(181,869295345141883030),(183,4990062079387739507065241734529185),(187,12819341489),(199,8523427210077028409429),(205,314467601055266492132563820548),(253,2398355985748178935849),(259,38387158331941711673212932),(261,628941548749508848407020216345),(264,334868258507801496757699671339953147256902),(277,220455974060076),(301,4686036000755103023157),(303,30239925592079),(305,8117540287063462060180),(309,69823804974946435258982534),(312,4612136428423743184968),(313,140753327480999),(314,1040455773166428295),(315,140203236532443),(316,1153060607929049172),(321,292766964148019217),(325,8301940149613400612949),(327,247615816471723975772100722760),(329,139653413404798),(333,106115355779217),(335,1153060606787821713),(345,8449622216085145837653),(353,1099005318040944749),(354,609138439122577824249869156520),(360,8523265057949247488166),(361,436900845800923153),(364,846777897163456660),(369,125358688239702),(371,306288694071554545431134287683438798012488),(378,1040435979809603719),(383,855785096552431766),(387,382835107532316694),(397,1099005318041018569),(408,123709488275639),(411,77078097640791172657283238),(414,16980295892),(415,139651399876734),(416,3542202753600629358668),(417,4543789653635236283676973828587668),(428,4575067281746565644332),(436,463922444504588310),(437,138551351550132),(440,9002984003701568995476),(450,1432213955031851062),(452,79171347292193),(453,4648863265240792809516),(454,9224241334949502181530),(455,12953575596),(456,1148557009710751933),(457,1139536614974398665),(465,1867849),(470,42207492053861260425851385450760486960),(479,76471679385118693416771734),(483,1867976),(484,139102515945559),(485,1139534415212847257),(486,68010047315149916877668502),(487,9445746396616225054880),(497,74356280566225577106915463),(504,8191327264457543311495),(520,567043036587551853609265561768),(528,1040455772226904199),(530,8191327264457945718919),(531,2069055869756940962659333069717544),(534,4990042280206309504228332823298182),(539,109964048523328),(540,29319845718424221232062489),(542,140203236270263),(545,954878033323925636),(550,544758907139085357161963921540),(561,224306412503116),(568,53332622811168),(579,8322211925),(581,38386973832974677137629204),(586,38387453479846891496267846),(588,9445602264933595545769),(589,1031445275377049801),(590,126457260539968),(591,6752323579278615953572),(592,1040435979809628329),(593,68010194893606654997430422),(598,126459139260440),(603,563003284903239712),(608,1103503968993730758),(610,569514685130579030131716055190),(612,119860794851473),(615,1884360),(617,1153060606586519697),(619,14905541204448148529184),(622,126457260212248),(628,51682885181459),(629,14351972260597132320786),(635,1135012662770810916),(636,1837528578062327852),(638,69215615241799853479993365),(648,990910679573102740),(651,7859218300090709098629),(652,9261364524272049627284),(656,515043812096705396166329892889),(662,999917878962077846),(664,314470321433467999481187672108),(665,1013428127551529110),(678,1013402285940146216),(679,8707894651365021622478),(684,125357211312192),(685,1837537925454864445),(686,14757823148216879308818),(687,572007736318550042),(689,604180935829842289425464361095),(692,40877472962378112397180133461719687238),(693,1153060607593291949),(694,628949711360505988119847649435),(697,972891882211803271),(706,12839492372788973043793),(713,8375677594009993519254),(715,138553499295956),(718,4021840609816753848364),(727,572017630178107414),(728,69219305113077785991766101),(729,866596112242166784197556568142),(746,1148555359436914863),(754,9076811512392852299977),(756,74357239909522245437104278),(758,77379554458557169306640404),(769,213861857525859),(774,3726688205987186515988),(778,8449568153646822473861),(780,563017030140862524),(783,129757741613220),(785,9076811516241478590662),(786,1108016365720461478),(788,623990997555274118955337949205),(793,860288146155643045),(796,130857387475110),(798,8302034746649273901149),(819,4990042282926429514364092131991689),(834,8302021240249244057753),(851,9445746396616023679169),(892,382836208453361669),(899,2028463815869511285277479353606163),(901,1040432131384615062),(907,1764713253186938012756388855562244),(908,127008962699471),(909,1148544913740849359),(915,1153060608667254972),(917,382838957635182617),(929,1153061708313116862),(930,1148524020133961878),(934,1148557009576845505),(943,213856219611140),(944,572010484829167686),(945,216055242866692),(946,218254266122244),(947,1139534415078695105),(948,213858904293420),(949,222652312633348),(950,3318039),(951,224851335888900),(952,972890232944361608),(953,3350799),(955,3252501),(956,3318037),(957,3350805),(959,436900845800595473),(960,1153060608666992819),(961,3350807),(963,3318043),(964,1819524072808636460),(965,3318049),(966,1153027620096893081),(968,3219749),(969,3252517),(971,3186983),(973,3252519),(974,30830486416546752706707495),(975,216057927548972),(977,217707194990636),(978,14905230450026009223186),(979,222105241501740),(980,224854020571180),(982,14456672959355533238530143528209760260),(984,213861052039244),(985,216060075294796),(986,220458121805900),(989,3187007),(994,3350847),(995,106115154387079),(997,3219781),(998,3252549),(999,3318085),(1001,3252551),(1002,3285319),(1003,126459139588160),(1005,222657145061452),(1006,14647120165776485146642),(1007,217709342736460),(1008,15436906696),(1009,15052948535398095282194),(1010,218259904036963),(1011,3320778767723590647824),(1012,3318097),(1013,224307217989731),(1014,1013431976714698945),(1015,222108194734179),(1016,3252585),(1017,4021822604766240997454),(1019,3318109),(1022,3318111),(1023,9445872477612233072813),(1024,4686036001306805198930),(1025,8523251547150365327510),(1026,14631444681),(1027,14942322109752514502662),(1028,1026935627428962436),(1029,1040455222470844551),(1030,130304812507261),(1032,959377234770149510),(1040,3099161103420054618116),(1043,138542827675701),(1044,15302459433),(1045,18135842856281024290144260),(1046,18135842856281025699545094),(1047,27203967239142594794635270),(1053,8522967772538641850423),(1055,29139474259987),(1089,69821590973803184872153170),(1091,2535541388028047405901083754987552),(1092,15302459560),(1099,8523220013702877814871),(1100,1103486374659940518),(1101,292763115857379348),(1102,463922444504342535),(1104,69823915515782240194437140),(1151,1139537711398584407),(1152,463924093772251215),(1153,9076653869361651949718),(1154,69827377741886),(1155,51682885672982),(1156,563009333223923780),(1157,69825297276990),(1158,382838957366747161),(1159,7859182273494592667801),(1160,130857387319462),(1161,391843406298685460),(1162,1031448024021803144),(1163,67624126308374),(1164,8522967772538641768473),(1165,51682885394454),(1166,17593863946245),(1167,34088551882774),(1168,125357748912192),(1169,563003285574426644),(1170,9408839395470833500310),(1171,1148536666665402521),(1172,69827377725500),(1173,10268893316),(1174,7969952822025367494789),(1175,1139536613296578748),(1176,1035932930072174726),(1177,414377898989232148),(1178,1067469668241670228),(1179,314466996334093269934314807321),(1180,8302007711854148894856),(1181,833250047998459944),(1182,7969862735735947444360),(1183,1842001386330562566),(1184,9371981930072179581093),(1185,4649007398023202455628),(1186,1040447525889581191),(1187,309510702520629225838648279044),(1188,17114325164),(1189,977365238222061640),(1190,977365238222078024),(1191,1148519072331514009),(1192,1148519072331612310),(1193,1139544861513105604),(1194,633891194098460600404196442136),(1195,833201119059836952),(1196,968380035106267314),(1198,8523368657784919367830),(1199,69827377872990),(1200,30240126828564),(1201,69826371108947),(1202,968384434159108228),(1203,833265441161150488),(1204,9003024534998502449353),(1205,69827377872958),(1206,9445881522748867313852),(1207,999917878962102407),(1208,17531453724441157293981700),(1209,8449491560009778503700),(1210,126459139850336),(1211,9002880402215824334996),(1212,84122639433780),(1213,1112492474403037332),(1214,3172948079714691497988),(1215,106115355779241),(1216,106115288473640),(1217,101715093749800),(1219,309513120224451282288920018948),(1221,8522967772538641825847),(1222,1153060608197492924),(1223,51683154124822),(1224,972894631259349128),(1225,3320765255823988736044),(1226,9408965499556988379308),(1227,1639370194458026028),(1228,959370087072440467),(1229,77380587570814082820317360),(1230,9076626847213796114495),(1231,74357719596934550942761128),(1232,722987209224346665920328048644),(1233,9445881489759491457177),(1234,100059115192340),(1235,990910129817165977),(1236,9408695262688423854230),(1237,1013416031379955872),(1238,40546078795680418987359757708767182996),(1239,47834460618772),(1240,1040457422299537541),(1241,972890232944377992),(1242,105015844151461),(1243,9076770979996205916295),(1244,571992890495336480),(1247,140200551833772),(1248,9297843613625530097688),(1249,118210453495989),(1250,869295894495002760),(1251,8449622213886123122823),(1252,123709488152729),(1253,69825498669118),(1254,1153060608801546448),(1255,950360688727212182),(1257,7121258448107148050568),(1258,77380587521269540660576461),(1259,139103590424753),(1260,8214690355266556165292223898001429),(1261,9408663735840623763606),(1262,46733808001044),(1263,1148541614534819993),(1264,2072663),(1265,1144045712428294318),(1266,73752518749803148616515732),(1267,77379554463061318557016224),(1268,869294245496037512),(1269,1148524020133863584),(1270,8523220012053610373207),(1271,30528771529027800646492180),(1272,7932928714643804045462),(1273,100615582834820),(1274,869295894495019144),(1275,74357940935342691024519315),(1276,534850852725280490510132387860),(1277,121508719468666),(1278,571992890495352870),(1279,7969822186295728988181),(1280,1031448573777617060),(1281,74357940935341589365407891),(1282,139101174489277),(1283,4686036000755103023164),(1284,4095636601008770613294),(1285,32989308690452),(1286,423386197420032007),(1287,9445881522749001547998),(1288,160950945708053964401347338262),(1289,139100905971886),(1290,32989040255012),(1291,30226466255621554296102916),(1292,572010484829143110),(1293,869287647083921543),(1294,34088551882790),(1295,74357940746170613403664532),(1296,75566866777478066511241399),(1297,309512818435974972918651650080),(1298,100617327853740),(1299,51682885673030),(1300,69827377856604),(1301,571992890495377446),(1302,76473561142190688398115016),(1303,9445804942310728138925),(1304,140753461969069),(1305,9445868003702574022860),(1306,140204578291884),(1307,4685909891719534927897),(1308,454914145604223049),(1310,67626139820052),(1311,414377898519330836),(1312,9445602263833211363488),(1313,436871705521209361),(1314,74357940935341591244529842),(1315,563000535318700052),(1316,563017027993190445),(1317,571983915489803958286568579094),(1318,8781690611767021191318),(1319,8412616117598292582454),(1320,563017029805252677),(1321,14905766384429181534240),(1322,12282159190),(1323,74355948497810652302508182),(1324,1031448023216103557),(1325,81919790981188),(1326,9002857885867559002276),(1327,4949479939901214698630587385962646),(1328,1040433780048076967),(1329,382836208453320729),(1330,1026930671908069381),(1331,140203236565127),(1332,4612100396326712680473),(1333,563009333223923732),(1334,69825095983126),(1335,88512363921416),(1336,106115557138606),(1337,68725651431484),(1338,563000536661000252),(1339,9002839869819446468756),(1340,382835108740366361),(1341,562979093835259945),(1342,28412966872728175315566596),(1344,105559626096665),(1345,69825297104947),(1346,436895898602676297),(1347,1638441),(1348,9408965512754617868478),(1349,1148553160883396798),(1350,122602056810528),(1352,247720521641435143),(1353,7121298999747529801873),(1354,9224227824150620070042),(1355,9445881522749001547966),(1356,105007051751446),(1357,38387896237737305700835372),(1358,30240126844950),(1359,9002984002601855197205),(1360,1031448573777313925),(1361,47833453846550),(1362,247727118711201797),(1363,238708374114582547),(1364,571992889958408224),(1365,75566940623001156706558099),(1366,1148553160883421371),(1367,8523260544995784310824),(1368,130300517253180),(1369,999887088206897294),(1370,999917329071923353),(1371,623995531359238163929329189012),(1372,140753461944496),(1373,77379074744119415330734096),(1374,15053106167432971141196),(1375,5111739217637196285771974559735961),(1376,8522967767039405907993),(1377,9076838541687533412518),(1378,77077544251979760252846246),(1379,1040455223679312073),(1380,972895730301067411),(1381,968379483134885942),(1382,73752887558569537844977832),(1385,75566940564456010818404530),(1386,121508518387858),(1387,7969822193993922060423),(1388,604180027954741832651149353093),(1389,1148524020201070752),(1390,77380587521266241387438240),(1391,1153027620096901280),(1392,9445746394417134698656),(1393,1153045214095122592),(1394,609136323133165828765366542398),(1395,7969822190145161576581),(1396,563003284902903825),(1397,1153027620096901265),(1398,8781505959783715618961),(1399,139103724937380),(1400,27808430148951556166459412),(1401,131400163344478),(1402,121504558719036),(1403,1148544913673797801),(1404,9408708773487305965734),(1405,9076811516241478590614),(1406,846777897163235461),(1407,1153047412447191216),(1408,15436677161),(1409,1153060609606852796),(1410,1108012517093875847),(1411,65289853441463470026653849),(1412,636364051456599911014700556424),(1413,1022420481855627428),(1414,1022418282630906004),(1415,968391031027835033),(1416,1153052361591693488),(1417,38386936975519726260879436),(1418,1040457422433992870),(1419,1139528367697477686),(1420,8523224525002509566087),(1422,1148541614467752086),(1423,139103053717710),(1424,1153052361591742640),(1425,88859811125191751070040070),(1426,1638568),(1427,9408852906269715611798),(1428,572025878461538351),(1429,122604070346862),(1430,9335151509363249086587),(1432,140200014946457),(1433,139103254085719),(1434,140204712960188),(1435,1013428676904665224),(1436,9445746381770670342316),(1437,4686035998007666155573),(1438,1099004218328064201),(1439,139101174472878),(1440,212951378718396210410770571270),(1441,8523395679932775022742),(1442,869295895434543257),(1443,8523409190730717003911),(1444,1153061707239055532),(1445,1040455772025577641),(1446,1153061707843354796),(1447,4361215774716056631100103262912660),(1448,9261364533069014925476),(1449,9445881518899099713708),(1450,1031444175731146949),(1451,69827377741871),(1452,1153052361860325581),(1453,8522967767039607234585),(1454,1787975784867209222),(1455,9408969986663807099028),(1456,32989040254996),(1457,8449437547607555735699),(1458,9408668240540568223894),(1459,117108257235078),(1461,50583239294995),(1462,67103426606785558249357454),(1463,7859141737249454235781),(1464,119860794851527),(1465,139653279187070),(1466,125357748830262),(1467,9445746397716005191887),(1468,1148541614803321039),(1469,117112149426308),(1470,69826370822199),(1471,138553767559292),(1472,563009333559468052),(1473,1071983720276615337),(1474,1148544913941913769),(1475,9445872482560169549984),(1476,8449622216635707891860),(1477,51682885427219),(1478,29319882602904070756810756),(1479,9076766467046702309459),(1480,382843355748802580),(1481,563000534983155732),(1482,30830818381368988665061396),(1483,1153048512093036720),(1484,1787959290313760772),(1485,7121271971551084273725),(1486,7047219239441146486809),(1487,2287643990609495269397),(1488,490942942623146004),(1489,15089819488501457166344),(1490,47832917008403),(1491,34088551653395),(1492,972883634666283144),(1493,572010485097603104),(1494,140204712845502),(1495,140204712845493),(1496,391851654649405465),(1497,990910679572848773),(1498,118207634522244),(1499,1040453574210543748),(1500,9445746394417134698689),(1501,1026918033095172228),(1502,77379554490087315038904480),(1503,1139544860908855470),(1504,77380661434362020106969276),(1505,77379554490088964776173728),(1506,69822679752751),(1507,391843407506776071),(1508,69820151979125755559075862),(1509,8449626720235536687237),(1510,140200686092433),(1511,7121289989799294664864),(1512,9076667383459068944534),(1513,59927746158624),(1514,563003285440167968),(1515,2361457992901419450412),(1516,4648867771589467684908),(1517,4648867771589669011500),(1518,9335043411426850447508),(1519,441397847553171511),(1520,972895730905170070),(1521,68725651243067),(1522,30224768984008543076139012),(1523,9408965508355497582782),(1524,69827176046639),(1525,69825296998447),(1526,9408979023550479794357),(1527,130300651741276),(1528,9445602263833278513312),(1529,1148536114761842854),(1530,8523395679932775022793),(1531,981902929958609095),(1532,9408947481311798935702),(1533,76473634861605291707408567),(1534,1824004580007124998),(1535,1148557009174118615),(1536,8117540287063797563573),(1537,1148557008100319422),(1538,1148539963723669685),(1539,118209782145156),(1541,68725651152941),(1542,68725651284027),(1543,1004420927289540672),(1544,382828510462550021),(1545,30528771529027799841030148),(1546,1135029716073300092),(1547,1153061707843240112),(1548,74357239914028594649227399),(1549,9076811514592278274183),(1550,968378385771675814),(1551,67625804152854),(1552,1148556456263917743),(1553,69825297080375),(1554,69825297129531),(1555,571987392802971689),(1556,141295700901952),(1557,1148544913472233662),(1558,1071983720276877513),(1559,1148544913740849353),(1560,9003002018100078477460),(1561,14610114074992051601452),(1562,572024229395554336),(1563,572025876515348512),(1564,1004420926618452022),(1565,108312969494662),(1566,14631419981),(1567,1148555359436914878),(1568,1040449725718405270),(1569,73752444949314405024342149),(1570,117110136283270),(1571,17114456257),(1572,8191327264457543008388),(1573,1148524020133961863),(1574,572024229395554366),(1575,69826370846779),(1576,8449599694789079015577),(1577,98966248267911),(1578,17248559230),(1579,1769943792292634630),(1580,68725181653069),(1581,4021840617514677665836),(1582,4021840617514879008812),(1583,4095636594410358423596),(1584,1867817),(1585,563003286044188704),(1586,9076770979995400216723),(1588,68725584339004),(1589,140204176105638),(1590,1819489987478298665),(1591,571992890025566240),(1592,127008761110703),(1593,30831187460378296322424851),(1594,1040455223410761924),(1595,9445602263833748349104),(1596,9408879931166014644374),(1597,9408947493957323702462),(1598,9372080965826292457557),(1599,8523265057949247438998),(1600,314465183056012789434441646124),(1601,50583642480708),(1602,12819292332),(1603,9335151509363249086651),(1604,1148553159809441964),(1605,1153027620231151761),(1606,140203236368577),(1607,1040453574143418569),(1608,8523368657784785150088),(1609,604183655912936430039030988932),(1610,8412688192242479177875),(1611,138553499295951),(1612,1153060608197230779),(1613,4686036000207159337042),(1614,53332488609824),(1615,9371513496330056687701),(1616,572010484829044787),(1617,77380661402830224773333190),(1618,1153061708849987756),(1619,1824027674583752780),(1620,1783495277937418316),(1621,1004420927826411592),(1622,8523287566048020906046),(1623,14967038156),(1624,631424986976031819071848169606),(1625,12953534641),(1626,567041827846181653771925487748),(1627,8523395679381877997718),(1628,9297978721614351212598),(1629,968391031363379333),(1630,562985690770808864),(1631,8523395679932774949014),(1632,68916741666347340694356100),(1633,74357461319984127709347974),(1634,972891882211819653),(1635,68916741666351189388239046),(1636,972894630655205523),(1637,65289669010057028514799751),(1638,38387453493360987906490416),(1639,1148556458747240655),(1640,140204712829133),(1641,9445881521099733975212),(1642,1139548709937668268),(1643,1067478469435760772),(1644,896260311211343880),(1645,32946918275626545650696196),(1647,1867879),(1648,1884388),(1649,68726255427661),(1650,77380587606836832525320352),(1651,463906499438460975),(1652,2089231806845254059076751080964100),(1653,1884261),(1654,454914145603756037),(1655,563017030878896181),(1656,123709890928846),(1657,562985691240636452),(1658,9445746394416597770400),(1659,74356059178275094559817878),(1660,1035950524204638342),(1661,905307647540011140),(1662,65289410679069454651039877),(1663,122609976590540),(1664,9335178535360133865692),(1665,122601385640006),(1666,328784215422476295),(1667,1153060609606852828),(1668,1139516820946346144),(1669,9445746394417000456352),(1670,125907840303268),(1672,118207768879236),(1673,8191327264458147291289),(1674,7342659926432953843847),(1675,1040457421293019302),(1676,65288783476248604302254213),(1677,7969822190145161461895),(1678,84122774061188),(1679,1139537711398125655),(1680,122606351818844),(1681,15436677288),(1682,7969822190145161560199),(1683,30225949719762040749342724),(1684,2535452245765937192140834678652932),(1685,103912372674652),(1686,9335151505514958430376),(1687,37780961243518592415375382),(1688,1099008066954502308),(1689,100615448576132),(1690,12282159236),(1691,9076770979996407218326),(1692,609136019573626447386241253544),(1693,101553347930352102320373776),(1694,1842020078028251140),(1695,626466576952128180762808254664),(1696,8449622216635707965641),(1697,9076811514592278274198),(1698,628911625732368918796334178329),(1700,454914145604149268),(1701,563003285842878496),(1702,563000535318634528),(1704,9445746397715669524640),(1705,52232909922324),(1706,391858252256043033),(1707,138553901777020),(1708,9003002018649834406021),(1709,73751743860435318383739014),(1710,436884899660742676),(1711,549493036112338997),(1712,1153061707239112879),(1713,3209981195393813356548),(1714,9445746397716005183689),(1715,140202833838225),(1716,1108012517094449353),(1717,1148544913740783817),(1718,8301967182757513920662),(1719,1153061709118496990),(1720,140202162692249),(1721,1071983720075550921),(1722,123709689569484),(1723,1153061707440578750),(1724,8523368657784918950023),(1725,8449559153044570308740),(1726,9445881489759491399833),(1727,7969862735735947444372),(1728,53332421533776),(1729,64987179224159199817810068),(1730,138553902006396),(1731,1040457420957458601),(1732,8449581680390569533588),(1733,1148544913673625776),(1734,1040457422299799716),(1735,990910679572979859),(1736,9076770979996205965462),(1737,4685909894469454929945),(1738,6789163011584712687632),(1739,9002984002601856114836),(1740,436884902143926289),(1741,572025878461554743),(1742,8449622214436684669076),(1743,9076798002144061571207),(1744,999917878962151559),(1745,4612068860133533720601),(1746,9076838537839242788999),(1747,557138307605708116859615756420),(1748,436889297707253777),(1749,1153052359980818577),(1750,4686035998007800373303),(1751,1148544913673683120),(1752,563003285440143392),(1753,1139528917520589001),(1754,972891332456005768),(1755,7121289990348714901657),(1756,7969961826475842797703),(1757,8523368650087397916807),(1758,123709488177287),(1759,8449581680389965119635),(1760,1139540462057037993),(1762,9335083944373252595860),(1763,436871705521192977),(1764,1153034218039017645),(1765,968373436022988947),(1766,9445804952206936891567),(1767,1040457421158785193),(1768,8302025743848468717728),(1769,571992890830938160),(1770,633901773121827541580049457358),(1771,126457260458038),(1772,1071983719337238694),(1773,77379554490087314971697305),(1774,571992890495352854),(1775,571992890495377430),(1776,562985691106394148),(1777,1040449724912705683),(1778,1153061706232570032),(1779,1099008066954502340),(1780,4685756755037546512428),(1781,1031442526463713481),(1782,129757741613093),(1784,4990042282019735149658621567631494),(1785,563003285440184388),(1786,9076798003793396162710),(1787,1108005919353659542),(1788,959350843269759108),(1789,1013428676904648840),(1790,9003051565392896630990),(1791,1031441426146336915),(1792,65289410679057909309161607),(1793,68009493773203469805756551),(1794,8449626716386238996613),(1795,9408879935014238273736),(1796,7932955736241568268438),(1797,1638501),(1798,140204712960220),(1799,9408708772936409096342),(1800,1148539963723669676),(1801,210474894029341685010047090692),(1802,1139532216055480524),(1803,7859141737249454194841),(1804,7969880750134456926341),(1805,1148555359436914881),(1806,9335178535360133562461),(1807,8449437548707872800916),(1808,68916741666347340694462600),(1809,572024230267854903),(1810,563017029805154349),(1811,1031424932129874068),(1812,4612122903329531928601),(1813,71637267500358471861739718),(1814,423386197419933718),(1815,99516071190662),(1816,38388006895679902000422967),(1817,950363987329343654),(1818,8523251547150365376678),(1819,47834460635158),(1820,42539961376464455385942970261061509289),(1822,110511187443849),(1823,140203236311206),(1824,38386715538020300621275180),(1825,140204712845519),(1826,1040457421293019305),(1827,1842018980395655174),(1828,563003285440069692),(1829,3579060193706555678737),(1830,119859586490514),(1831,123709689569481),(1832,13503588686185123004494),(1833,9408979023552426246357),(1834,855785096552431769),(1835,9408839381174900383916),(1836,563017029805056045),(1837,16617114660564635238629881849370001412),(1838,563000534513369133),(1839,391858251249369095),(1840,1153060608197550268),(1841,436900846270357521),(1842,572010485164662857),(1843,4686035996358868467764),(1844,572017632124526614),(1845,1148544913942175945),(1846,9002961468658854166676),(1848,3006759),(1849,1031442526463664276),(1850,140204712976574),(1851,1112492474403037348),(1852,73752924623208216073109653),(1853,77379554359468630516039833),(1854,572025879535558743),(1855,110016935620930912435929147),(1856,810731505945059460),(1858,3468379737510098706453),(1859,8449599694789079015572),(1860,38388006895683750760710169),(1862,554661822953488520715588255892),(1863,9445602264933327044669),(1864,9261364524271848161428),(1865,1139534415213011140),(1866,968375087236694163),(1867,69218862422775455957721223),(1868,314474552378742799696000426038),(1869,114905475432480),(1870,436884902009765913),(1871,9445877009802451091630),(1872,954875284611965093),(1873,139103322087600),(1874,8523364151435908554902),(1875,140753461969005),(1876,15436906537),(1877,41543324325933788479261859339272626310),(1878,454893802491289620),(1879,9039904516195934159002),(1880,1837521980522930254),(1881,4685909879623900274705),(1882,314474552378751811843661570103),(1883,454892702778163205),(1884,8523364153085176357047),(1885,7969961819877632319624),(1886,2990417),(1887,139101174472881),(1890,69215615250815848827756564),(1891,33539064520742),(1892,761192459464155268),(1893,391843405828882440),(1894,14905541203348301398060),(1895,127008962420909),(1896,139103322218702),(1897,9445746397716005167305),(1900,139653278924926),(1901,116560313360519),(1902,31133160660864922755940356),(1904,604181237950603220591673122964),(1905,66498779337646440900370566),(1906,2535548814156867580247910194921476),(1907,47832447107091),(1908,563017029335531597),(1909,84023517582450822507331602),(1910,65289927187903518518485139),(1911,423386197419933721),(1912,68009936535594184767340680),(1913,1139536614907412644),(1914,140202699505868),(1915,17114587340),(1916,65289853472986468395065491),(1917,999917878961578119),(1918,1040455223477985427),(1920,572017629976780822),(1922,38386900045993434027507756),(1923,73752592523262044146966676),(1924,1022438075987951764),(1925,30829305680793252013326340),(1926,126459139506230),(1929,130855843766437),(1930,117112150016204),(1931,572017632325853246),(1932,1153060608801349833),(1933,572013781216305199),(1934,999917878961954963),(1935,604181237950562665651950485556),(1936,454892702778335252),(1937,828759099802173573),(1938,116551789518869),(1939,954796109908557849),(1941,9076622342514455814294),(1943,549710667369995835210221011076),(1944,1153027619761283225),(1945,9445800424966601416864),(1946,65289410719601851297374341),(1947,572004986935435337),(1949,454899300049502253),(1950,1031427681043259561),(1951,1783478785128718412),(1952,1648378493358686257),(1953,79171347030041),(1954,1031424932129742981),(1955,9408965508355497320620),(1956,990909029500002437),(1957,959367338091946117),(1958,391847256133115929),(1959,563003285440184340),(1960,572025878663061566),(1961,963883583378350217),(1962,1108016365720846471),(1964,30830929165428868883472390),(1965,74356870835014338048475289),(1966,125907840344228),(1967,436899746758729745),(1968,382835107062530056),(1969,68009936535594184767242373),(1970,562982392705753108),(1971,9445881521099197178046),(1972,139100905013300),(1976,954875284611965077),(1977,3210048751038498021398),(1978,73753182891143742128226472),(1980,65289927187904618030112904),(1981,628940642424331266672179658785),(1983,4685909891719199383577),(1984,572008833883758630),(1985,1139534415213011077),(1987,8302007711856162185352),(1988,8301940157861751627912),(1993,7932928701997742456968),(1995,1842007985816510510),(1997,7933036810931807658129),(1999,436884902143983641),(2000,30225285519868054475153412),(2001,68726725238869),(2002,999917878962077849),(2003,9408695262688422813719),(2005,8707894634869595381927),(2006,17249050688),(2007,4612122914324849532953),(2008,69827377856572),(2009,2576175538225075449395465706487852),(2010,139644487065687),(2011,572010485164728400),(2013,1040455223410622617),(2014,1035941177416278159),(2015,454910297112125460),(2016,572010484829118496),(2017,17531453733450004876681220),(2018,810742502202318997),(2019,68723436593188),(2020,34088820334630),(2021,572024229798355023),(2023,3726625148993857298457),(2024,68725584339012),(2025,382838957232390169),(2029,423386199433338905),(2030,68726724976693),(2031,9076653868811761819798),(2032,69823915655410877583515817),(2034,391843405828792327),(2035,563017029469773901),(2037,4575080794195117850668),(2038,1787976884513071108),(2040,999908529421893767),(2042,105014568083509),(2044,391835709247488007),(2045,122103906101030099490308114),(2046,801732003204415542),(2047,572025878461669447),(2048,572025877991931983),(2049,4665484110048257434146168275992721),(2050,13503588675189469765710),(2052,1148548761964495031),(2055,563017030409134125),(2058,184661330094096391),(2059,14462814842529937571886),(2063,68726725025851),(2066,15053115173532311601228),(2068,65288783485251954930679940),(2069,4095641094161963606038),(2071,4612176961917619044372),(2072,55617340012335922936791142),(2074,454899300049461268),(2075,238718270792957957),(2076,1013428676904665284),(2077,1148541615004565708),(2078,1139536614907257008),(2079,33551455035462749084246022),(2080,9408708772937214402710),(2082,125357211066432),(2083,106115691372716),(2086,8449568166842303979656),(2088,1837538475210555468),(2090,1139534415615606988),(2091,2068966728402263082455494190874630),(2092,1013420430366113945),(2094,140203236565190),(2095,123709689569486),(2096,15101280465),(2097,3763586205431351590988),(2098,65289115526649130328965268),(2099,1783494178157273166),(2100,139103590449316),(2102,247613700556333164107648778244),(2103,68726725247027),(2105,7121289988698641997972),(2106,65803398109453214013232656589188038662),(2107,1035923583082487951),(2108,1148557008570138820),(2110,141304223498304),(2111,1153061709118496958),(2112,140203236565158),(2113,9445881521098123124919),(2114,9261373541367915528358),(2115,10810242428942808555524),(2117,101716168220724),(2118,1112523264218669252),(2120,65288783381669163501142148),(2121,106113677393944),(2122,855785096552456327),(2123,4649011904371877314631),(2124,1819489987813892140),(2125,237713202851774116047855476780),(2126,68726724984883),(2128,10805051408),(2130,9408879910273146044582),(2131,391858251249393671),(2132,15089828512194930057237),(2133,76774168810667520975085650),(2134,1013420430231675033),(2135,12953329760),(2136,98966247743509),(2137,1148548212476879039),(2139,125907236135081),(2141,83569393803297),(2142,83568588398613),(2143,1153051260939264175),(2144,9335065917328211648672),(2145,9445602263833748250784),(2151,563009333223759925),(2152,67623992074276),(2153,2028401911310838193864330094723078),(2154,1819489987679658030),(2155,100615448477828),(2156,8264952076524132671509),(2157,563000534983155748),(2158,37782953708079374922121269),(2159,1013420430365892761),(2160,79169199546393),(2162,391858252457369607),(2163,8412399899736201928725),(2166,10805780496),(2172,14315123785353289572356),(2174,9408979014205906165941),(2177,105007051874342),(2178,9408979015304477073461),(2179,9445881514500113817783),(2181,105015239254048),(2182,4575080794195117850661),(2183,3136266277794537988117),(2188,1031448572972146821),(2191,10847144930335655264275),(2195,2028451434957481429006789376000004),(2196,1031430429688012936),(2197,1842018978516606982),(2200,490925348289396781),(2205,572024227247915055),(2208,123710025187532),(2209,2361467000100808409132),(2211,7969822202790015082632),(2212,292756517445337105),(2213,722987208043732520057752944644),(2214,9445602264933595562144),(2216,8302007711856162185364),(2219,604172774658092074357392523412),(2220,328776518169952263),(2222,1108012517094187174),(2226,4685909891720541560857),(2229,604183958513321706073128992900),(2230,29319956398883712532529156),(2233,74659618924862195027583140),(2234,12483657775),(2237,9445746381770670342309),(2240,1008928926910283980),(2242,69521204585161854402232454),(2245,3136216737647807332357),(2246,135805055565988),(2247,2069021206831636285093404989341700),(2248,74356280539203979342659716),(2249,1035927981732978822),(2250,69520023849408354581545094),(2251,37782363340203724858834988),(2252,4648867771589668995111),(2260,255033179546521786635035754500),(2263,722987208486467894123423760388),(2264,140204712976577),(2265,1040432130780610710),(2266,4575080795294830805029),(2268,19647295310230786880356356),(2275,62870636653088118829883534),(2276,454910297111830548),(2277,1148557009107083447),(2278,27203708975707367282163756),(2281,1148544913941913775),(2283,60755311558114304230326407),(2288,4949474988141278994586920310456453),(2289,71335072920924164893999236),(2290,1376357),(2291,1867944),(2292,4685864843627626668057),(2295,7674777890300112208007),(2296,125359358738473),(2297,139103590695076),(2298,7121280983148990349448),(2300,125355601100824),(2301,328798508603834385),(2303,936859236700815369),(2306,1148544913941979311),(2307,139653413142654),(2308,15436906664),(2310,126455112728600),(2311,1884201),(2312,1884328),(2313,4685909891720541315093),(2314,9076838540038467322057),(2320,9224371956933029675195),(2322,139653413634174)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2723809 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c17388010075 0x1bbc1388fe72002 0x135421884e10b62 0x2de2003c4870c12) (w 0xfbc27f846b0ae2 0x437c82c920707be 0x13842918801080e 0x152424382b3031e)) (q (w 0x135431e4185800e 0x481a159c59f000e 0xa3c77486ef13be 0x37ec038842f0912) (w 0x13fc1ef90ad20b2 0x146c13881850566 0x182426a843109c2 0x1c2a48487031e))) (q (q (w 0x1c0c78874800f 0x6167f3828e800f 0x47fa0c7c00719c1 0x101c4d7813907be) (w 0x34f423142b39c6e 0x9c43078c82865f 0x1e22209c5771f46 0x1bbc12d8cef0cae)) (q (w 0xa2e1458848886b 0x15c42d8cc9b051d 0xec2cf81970bea 0x104c37790011fce) (w 0x189c26a843109c2 0x2232318c549031e 0x17ca31ec8f50c9a 0x38ac24284071a06)))) (q (q (q (w 0x19d43a78a330d36 0x152431e86311db2 0x2c427d828b23f2 0x63c00384d509c2) (w 0xa846d788788517 0x22ca2f9c18f09aa 0x3ccc1b98ac112d6 0x21da129c2532186)) (q (w 0x19ac24287ed1656 0x1a9400380b104a6 0x19b4857818f09aa 0xa2c3ad82a11622) (w 0x15c464d42538bae 0xec2cf82e70fda 0x104c37790011fce 0x138405882530c7a))) (q (q (w 0x189c00384d50862 0xd243d24253831e 0xb9e3778fb119de 0x8ec11f8fd31ff5) (w 0x1c1c173870d0cb2 0x1f6c3f288150d66 0x22fc49b90670f62 0x40043778fe70b62)) (q (w 0xaca173c4e10826 0x2de7fd80b70176 0x2c431e91e505cd 0x63c31380070862) (w 0x219a159c2530516 0xcbc71b84071696 0x17fc30589af01b6 0x138467190010d66))))) (q (q (q (q (w 0x25aa197c6ef16b6 0x10d43c480b71e82 0x104c3d987db103a 0x338c27090010862) (w 0x2d6c19786ef201e 0x21a421884130c4e 0x94c145818f09aa 0x2de05888770566)) (q (w 0x94c05b82e711e9 0x189c00384310162 0x18da05bc28b031e 0x1b843638a3504d2) (w 0x26fc7ed88ae84a7 0x94c6b78f670b3e 0x19d43a78daf1462 0xa2c00384d511ee))) (q (q (w 0x35ba159c18f016e 0x1d3c6d782530b8a 0xb9e0c784d50cea 0x104c1458c850415) (w 0x2c405b82e711fa 0x425c6aa420b8862 0x13842eb88b51fb6 0x338c21884130516)) (q (w 0xacc05880b711fa 0x35142f988c48567 0x82c15984a11146 0x2c41738ed911fa) (w 0x2dc145818f000e 0xb9e05b85f28417 0x351445181b7093d 0xa640f382e7118a)))) (q (q (q (w 0x2c476c88fd0566 0x2dc145818f000e 0x1d3c51840078416 0x63c10580070cea) (w 0x4184518400789aa 0x2de3a7867504ee 0x7dc49882f90e81 0x1c042db821d0446)) (q (w 0x1004004846b004e 0x6ec35284c709a2 0x1f8414c865f216e 0x1d3c11680b71a46) (w 0x22249028a34816f 0x19d457b8d6f0e86 0x13ec05b84cf0e9e 0x157a05bc0070b8a))) (q (q (w 0x418c359415982b2 0x373c0df916a831f 0x15a20fbc6050dba 0x2e0c37484070cda) (w 0x391c4d7420b9c8a 0x82c4538463105e 0x220c7f390010b56 0xab435786ab09c2)) (q (w 0xa2e31488a08417 0x82c4598fe1062a 0x7a401880b10a36 0x23146a288608417) (w 0x22d47f08311062a 0xace058851b11fa 0x19b418a82110515 0x2e0c7f086e9080e)))))) (q (q (q (q (q (w 0x189c058851b1c8a 0x16ac3ed42118c12 0x1fbc79b88830517 0x22cc3778fe70d66) (w 0xacc1058211114e 0x182431384e10162 0x4004145420b83d2 0x3f9c35987ef1106)) (q (w 0x121c31384e10dde 0x82c15481e90c12 0x2dc43c8007016e 0x1c27d81f710ca) (w 0x9541d6420b8012 0x19b462f85310c72 0x189c1bd8e231492 0x22da108c6ef05ca))) (q (q (w 0xace43f828b8c9e 0x16ac0c782af0421 0x220c8008fe70b3e 0x84631384e10dde) (w 0xb9e468864f1119 0x2c417382110565 0x26ac18c88528423 0x21947ac819d1aaa)) (q (w 0x1c01884e10c9e 0x26ac895896685f3 0xbe443d854d08c6 0x63c1548211075e) (w 0x189c05b88830b56 0x1bbc7f386090062 0x82c17384e12002 0x212a108c0b1000e)))) (q (q (q (w 0xaa4895887b13a6 0xcbe068818f08c6 0xcbc2bb85ab1d69 0xcbe37784e11102) (w 0x9c477280df05f1 0x3f9c018832f0c9e 0xb9c27090010dde 0xee2138c0b1000e)) (q (w 0x167c15785311ef6 0x366c7118a4913fa 0x3b9c13882b306f6 0x10c025804703de) (w 0x189c05b8211039e 0x138480086ef0c12 0x1c10582e705ca 0x20bc44041ef8162))) (q (q (w 0x31b417482088423 0x1f6c71b801f002e 0xbe47ac8ee50566 0xabc15882110c9e) (w 0x14042bb818f0552 0xc431381ef135e 0x40043778fe70c12 0x2c4003820b05ce)) (q (w 0x2c44a41ef89c2 0x2c43d4271914e 0x9c6138864f10fa 0x193c453839505e9) (w 0x3b1415682b30422 0x14042bb818f054e 0x18240188627135e 0xb9c80086ef1fce))))) (q (q (q (q (w 0x84613884e10162 0xace41290251ca1 0x7bc13882111c8e 0x13843778fe72002) (w 0x82c17380310c4e 0x82c19f80b1000e 0x21ac1d180b7000e 0x1c43541ef800e)) (q (w 0x28a472c86588417 0x35c72389871036 0x82a108c6ef01be 0x2ec41742e78746) (w 0x10cc2bb8e37031e 0x3f9c27089af0a02 0x9ac43340bb8c96 0x18140f780070a36))) (q (q (w 0x4394327886305ce 0x63e003886b09c2 0x138480086ef0175 0x2ec89582b28177) (w 0x3f9c27090010c4e 0xba6105818f0dde 0x10cc06d80d5128d 0x22d46aa80bf0812)) (q (w 0x193c174888f04d6 0x1c270851b0416 0xb9c30281ef016e 0x2dc43c40d5831e) (w 0x2ec1088864816f 0x2c427d8abf0417 0x138480086090c4e 0x7da174c6ef1fce)))) (q (q (q (w 0x2e94426876f0022 0x21441bd82b304b6 0x400431384fb05d2 0x218c3778fe709c2) (w 0x2afc44841f78c9e 0x844138826b109e 0x13ec28d81f70176 0x181430486270162)) (q (w 0x1bbc7f384e12002 0x189c6c3820a83ef 0x3f9c27090010c12 0x63c06a81f70dde) (w 0x2dc00381ef05ce 0x21ec49d89aa8417 0x82c42580bb0422 0x3f9c0fb83af2126))) (q (q (w 0x193c05b86ef2002 0x7bc31384e10bae 0xb9c06a818f0c12 0x2de003886b000e) (w 0x21da05dd0510565 0x1c26780b1016e 0x3ec411f8a14800f 0xa8444440b786a6)) (q (w 0x2b1c1f7846a81ab 0x1c4a0c7cc750e32 0x2ee20f7c6f10aae 0x2c446c41f79c9e) (w 0xc2c82383008417 0x22e400388ba8423 0xcac19482ec84d7 0xace3738ac284e3))))))) (q (q (q (q (q (q (w 0x2c0a173c0ed20e5 0x1b543ab865b16a2 0x1b8c2de8d9e85d3 0x6fc22182c485eb) (w 0x18143738635038e 0xbe636e8de71a62 0x2b82195c62b231d 0x369a197c5bf177a)) (q (w 0x65c5738155008a 0xcfe08d89c90a7e 0xe8e058803711b5 0xd021d6c6eb1161) (w 0xe8c47244099aa6 0x110e2488ffe886b 0x1216247848d12bd 0x21da247c5a718c5))) (q (q (w 0x2f0a1e4c86d0792 0x1204663449f8b72 0x279c6fd44a188a2 0x13bc2c38d408a63) (w 0x155e0c388448a9b 0x32fa2afc62f1cd1 0x174408d85698a82 0x1e745428c728b63)) (q (w 0x3b9c5d28e370c56 0x1d022dbc4e1020e 0x305a2dcc7010b96 0x10747cd45f38ea2) (w 0x3a1c7718fc48c17 0x18ae7278cc48c53 0x947364631958e 0x3be36f80f101de)))) (q (q (q (w 0xad407680e72321 0x19ae35d8e6c8c7b 0x140427184e5105d 0x16fc77d46f18a0a) (w 0x3802383c53f02aa 0x27c2398c11f0a82 0x3bb4007479d856a 0x13d459347a18e62)) (q (w 0x3baa3d2c53f022a 0x13942318e410f06 0x32f23c1c6b109c6 0x14f45dc47b18502) (w 0x2d5a3d9c75b09aa 0x1d3c76947ed8b4e 0x1fee2e8873c8fdf 0xbb2407c18917a9))) (q (q (w 0xfec28848259546 0x20be8cb870e87f7 0x1b346bd80251401 0x13e63d484f89067) (w 0x3e8a425c4b30bc1 0x206e40d84630cb2 0x34c2426cbd31f61 0x1d6c353487b8db6)) (q (w 0x8cc51a8a208d4f 0x250485681c890fb 0x21fe7ae83ef14b2 0x2c7a440ca230bc5) (w 0x1c3a441ce531c86 0x22262be85dd08e6 0x3a3a445c7572299 0x1bb4381871312fe))))) (q (q (q (q (w 0x38da448c3972106 0xde43b448939ac6 0x227e2dc846a912b 0x25ac3368ea71451) (w 0x228e08091589143 0x29c2498c4a91f79 0x2b3465949379612 0xa841b186d913ae)) (q (w 0x3d144f989029277 0x256e3aa89cc928f 0x186c22b847f16e1 0x219418c8ada88ff) (w 0x19d4302899e92bf 0x29c443249678dc2 0x261e73a88e4930b 0x21924c4c4d51c71))) (q (q (w 0x11d4528499f86c6 0x26ee2c38d74935f 0x2bea4dec03710ed 0x3f467449cd8b7e) (w 0x306c60c846a93a3 0x39677380e493a7 0x40224efc67915d9 0x1d544ea49e78cea)) (q (w 0x54403f831e93ab 0xde461949f1829e 0x1e4c3bc80e3174a 0x1de600d81b30f2a) (w 0x82a510ca0d14f9 0x1b6c6fe420b806e 0x219400588be9447 0x28ee6bc800e9467)))) (q (q (q (w 0x35e21fdc58d07f5 0x2d7c4324a51823e 0x29f66ac800e94e3 0xee2d390010075) (w 0x347453fc0711a35 0xd8c49d83dc950b 0x2a8e06e8922951f 0x13641ec90b30d49)) (q (w 0x197c74f4abf854a 0xf0e1e1838f0732 0x99a560cdbd001d 0x97c33881d9178a) (w 0x3d941c3425f8702 0x1f6c76e87c301b2 0x1aa4273840f1112 0x3d3429284e90a52))) (q (q (w 0xaa408282ef03b2 0x99e1a58be283b3 0xbb4138825d2219 0x11dc66d4ac385de) (w 0x436c38a8613159b 0x1aa406f84ff1cba 0xaa42bd86191726 0x2b468428746959f)) (q (w 0x141400f861319b5 0x2572576c96114d6 0x9748d44af78236 0x2c26154891f05de) (w 0x2c4612f8fcb1325 0x2c6e37185c71be9 0x1e82131c58d04c5 0x49429947a199fa)))))) (q (q (q (q (q (w 0x106e20d8450964f 0x6f47468a1b1a39 0x6543d04a1ba0e6 0x27ba3d0c3190a82) (w 0x356c1b849ef993a 0x4546c14b2b8dbe 0x14e45fd411581ce 0x2d2e1858864965f)) (q (w 0x132c1fd802308b5 0x2d221fdc3f50a7a 0xa746e44b518b7a 0x2d7e003886c96af) (w 0x2de63d98b6990de 0x2de65bc858d0d4d 0x28fa5c1c4192071 0x1c46f4a3f81ba))) (q (q (w 0xf7c6f64bb991d2 0x1d6c67a4bbd8ca6 0x10417f4bc38a86 0x6745e14be38086) (w 0x1a9a5e1cb6908d6 0x1a9e5b48bc30b0e 0x1a9a5e1cd4308d5 0x150c13146a78f66)) (q (w 0x239400388da84c7 0x27d618889f497f7 0x1a9e4358b790d4d 0x316a5bcc44318bd) (w 0x138e28289af09c6 0x1262604c9c310c9 0x1b6c6184c178622 0x306e11f82ce9833)))) (q (q (q (w 0x2242618c3531f62 0xc443a889eb1a42 0x12fc75e86589123 0x270c437447388e6) (w 0xebc73344bf8b4e 0x219425f8e8893d7 0x25dc091816a897f 0x1b7c5b78c45001e)) (q (w 0xad418587c710da 0x206473f838282d7 0x1fb47e587db0f86 0x2c4378875120a) (w 0xb941d791e70c12 0x270c2ba857d0dde 0x219425f857b02d6 0x12fe2d3886e82d7))) (q (q (w 0x21dc43289c302d6 0x70e0e182e682d7 0x24a24bbc57b10d9 0x25da5b7c9051736) (w 0x6542b8857b1e3e 0xe545e886b513d6 0x12fc43588651092 0x24a24e1c8651386)) (q (w 0x4644e149eb92ee 0x5ae0b588771092 0x21c24e1c5711d0d 0x1d120b5c6a702d6) (w 0xc2c56d8c0502e6 0x5ae432816b10f2 0x1d5c1b1893b18ed 0x5ae432830b02d6))))) (q (q (q (q (w 0x2382185c023001d 0x1bac59743639666 0xe5460b92088e8b 0x24ee435892f0eae) (w 0xe323c6c7570f19 0xa74659880302ce 0x200e3ab8d0907aa 0x23fc3468d7305c5)) (q (w 0x5b429a4b2f8582 0xb8c20e863b05ee 0x3dc35d8b2f07b2 0x1d5c60b8bbf0e4e) (w 0xb0447f86e9125e 0x16520b6c78d1006 0x1402171c6610ace 0x21b48588ed912c6))) (q (q (w 0x19b417b85350b3e 0x1ae435d8d730c76 0x10743a282e30e46 0x1d5c60b892f0582) (w 0x15c43c688030dd2 0x23fc1c6816d10de 0x6020b6c2c10f1a 0x16548c0856714aa)) (q (w 0x1b5c26c8421013e 0x1c9c39186a50d72 0x8cc5cb866316ae 0x1e3447f816d1966) (w 0x11aa04fc7570582 0x1bf466a8d6916ae 0x24ec374809f0d8e 0x1d5c1ca816b0d4e)))) (q (q (q (w 0x1b3c0b7409f90d6 0x1ba4638867903da 0xa44118888b2412 0x1d5c1ca8c17013e) (w 0x21ba04fc86b125e 0x7b447f8639083a 0xb0409892090cf2 0x3a6c350416d967e)) (q (w 0x7b610588e282df 0x21ac0b68f311091 0x5ac04f8b3f0eae 0x82e4f0886e82db) (w 0x3dd413986cf183a 0xb040b686d50cb6 0xd941ca875702d6 0x435a0b6c09f167e))) (q (q (w 0x77c8fa8f2300e6 0x5b41888b87077e 0x27c59f835d0522 0x3eca04fc75710d6) (w 0x3744235416d8afa 0xb8e7d7884e84e7 0xbde55490d509ad 0x11aa1c6ca0308d5)) (q (w 0x1aac67743bf87fa 0x135e0958d7887fb 0xb2a2cac3510f51 0x301c51d43fd87fa) (w 0x3c0f889ce8f1b 0x135429841f18f1a 0x19dc21186388a63 0x200e603895c8f1b)))))))) (q (q (q (q (q (q (q (w 0x222e058892310ed 0x38a491c5a1131d 0x95c213493ba23e 0x263e2e88bb692c7) (w 0xb344e7c0391681 0xaa41bd8ddf1456 0xbb44e782ea9407 0x73c65b49cf8552)) (q (w 0x28ee6ef8a2b01f6 0x34a252acb2b10c9 0x46c5f04b2b86a6 0x35c06f8b2a965f) (w 0x1ac68c90909657 0xeac0be406b8326 0x91c04743ab812a 0x22ea047c0af0152))) (q (q (w 0x2b4a054c8b90162 0x17f2057c4ef0dfa 0x67419742479da2 0xafe15f838c8bfb) (w 0x1bc21c6cb99123d 0xd3c5b04b338b52 0x2e1e0e78e3e96af 0x2e5e1a991310e21)) (q (w 0x20dc6d5815f0d0d 0x37ca0afc183030e 0xdd444a4b9b89c2 0x2f461fa9184912b) (w 0x2f8627985c92441 0x10ba602cb550a1d 0x46c6bf4c179fe2 0x319e72e91989867)))) (q (q (q (w 0x3f9c387860f051d 0xcac177428f89c2 0x38dc00e828f0d56 0x15ec5cd888b0b6e) (w 0x18406c81388657 0x183e35b8e908b6f 0x2cbe20b8541165d 0xf5a5dacbb50a59)) (q (w 0x1412639c3db1d7e 0x390474c4c758c26 0x183453c4c77920a 0x183606e86af0d5a) (w 0x1e22356ca2d1a59 0x13444ea46af909a 0x19f46e6873e909b 0x326e2e88ca49907))) (q (q (w 0x2192425c5a51095 0x473416542b98572 0xedc1dd82591136 0x32962ba85de993b) (w 0x21922b5c7570ad5 0x8dc86843198632 0xd345e983bb19de 0x2c1e583886497a7)) (q (w 0x219265bc11f1881 0xb6c43241b7836e 0xb7e16f886485b7 0x2192481c90310c9) (w 0xd6c43242dd85ba 0xd861b0886486b7 0x2192078c0f110c9 0xb6443242e185c2))))) (q (q (q (q (w 0x3d616080f485b3 0x219207cc2c101f1 0x3ac43240e781ce 0x3b6076886481d7) (w 0x2192079c0f310c9 0x1b6443242d585aa 0x1b7e36f88648db3 0x219236ec6dd10c9)) (q (w 0x6f44324317862e 0xc361868864837b 0x2192187c30f10c9 0xb041b742b5856a) (w 0xade15b886486df 0x21921afc35f10c9 0x71443241bf837e 0x71e0e38864838b))) (q (q (w 0xc8a193c2c1064d 0xb0419043238582 0xc7e160831e8643 0x7320e4c2c10391) (w 0xb041b541cd8582 0xb5e16b886486d7 0x21921b3c36710c9 0x297443249e993d2)) (q (w 0x287e50f886494bb 0x219257ecafd10c9 0x2c3c4324b319662 0x1ffe3ff8864961f) (w 0x219253bca7710c9 0x284c4324ab7956e 0x2b6656c88649427 0x2192585cb0b10c9)))) (q (q (q (w 0x2d8c4324b0d961a 0x2ebe5d7886496c7 0x219264acc9510c9 0x2f3c432492d925a) (w 0x31166228864979f 0x219255dcabb10c9 0x2b6c4324bed97da 0x32f66e5886495b7)) (q (w 0x219265fce2f10c9 0x26b44324cc59c2e 0x33561608d7a935b 0x219265dccbb10c9) (w 0x387c4324cdd9c4e 0x269e4d3886499eb 0x21920a5c14b10c9 0x3be44324cfd9dda))) (q (q (w 0x34261608eda9a07 0x2192687cf3510c9 0x39dc4324d199e96 0x347679588649a37) (w 0x2192690cf4510c9 0x276c4324d239fbe 0x34a616090d893b7 0x2192696ce5710c9)) (q (w 0x1c2c4324d3da252 0x35066e788648e17 0x21926a2d15710c9 0x43044324d479e7a) (w 0x25ee4bd88649a9f 0x21926add17310c9 0x243c4324d7ba232 0x35fe87e8864921f)))))) (q (q (q (q (q (w 0x219268fc2c11a3d 0xb0447f49ab9356 0x360e1608e8091ff 0x2d3a6c3d07310c9) (w 0x363c4324b4f8582 0x300660088649b1f 0x2192664ccc910c9 0xb0401449999332)) (q (w 0x312e62588648053 0x2192208c2c10821 0xb042b140cd819a 0x314e1608c528ac7) (w 0x219230ac61510c9 0x844432400b8016 0x21fe160887e8423 0x219217cc2f910c9))) (q (q (w 0xb04419479d8f3a 0x19ae33588649067 0x2192173c2e710c9 0x3bc432463d8c7a) (w 0x251e4a3886481df 0x219250dca1b10c9 0x1e844324a8f951e 0x24de49b88648f43)) (q (w 0x21924f8c2c113e1 0xb0465a41c38386 0x45608a88648583 0x219265acecf10c9) (w 0x277475b406b80d6 0x1ac453c43e987d2 0x5c00a88658a06 0x13c44a2800e93bb)))) (q (q (q (w 0x369e0809014928b 0x1cd448284970681 0x2e6409c43418dde 0x37c8c582ce9b87) (w 0xbbc6138fc29b97 0x11ec30f4dcd8552 0x40da6e7c65d0d4a 0xdfc6e64dd181b2)) (q (w 0x37360d481a7143a 0x1c0e38182b70da5 0x3542648c53d1921 0x1b6c6024d518b7a) (w 0x2612602c53709da 0xd242ca40218042 0x37b62e88fa48b2b 0x240a687c1a11a1d))) (q (q (w 0x332c69b4def861e 0xfec0074ccb883e 0x1ad466582630182 0x132c1f684ed12d2) (w 0x25a435a89cd0a7a 0x3abc23543fb89da 0x2bec6c181671ab2 0xfec276853d0bca)) (q (w 0x14cc755846a82cf 0x1ad435f8d591b06 0x132e1fd84ed0a7a 0x59e0b384d50be9) (w 0x107c29e85330799 0x16d42658df4879b 0x363c060853308d6 0x132e1fd853d001a))))) (q (q (q (q (w 0x13b429e86b514f9 0x3112265c4cb1b7a 0x16fc26581671b7a 0x47c1e641678a7a) (w 0xfec7a480e9001e 0x2044288416782ce 0x59c28986b513a6 0xf3629e83fb09da)) (q (w 0x16d46fa80c90add 0x1adc2f283cd08d6 0xfec0b385130d6a 0x11aa064c4ed0a7a) (w 0x3242c68587164e 0x114c77d830a82cf 0xfd4560430b8a1a 0x16ec260830b0a2a))) (q (q (w 0x14f42358e4f17ee 0x3242c6858709da 0x16445fb40c982ce 0x2f2429441678b12) (w 0x39044b5430b9c5a 0x67e0cf895e879b 0x1b8c38085c70e79 0x1b2c7b882e087f7)) (q (w 0x2c0c49782e90902 0x1b744cf8757131a 0x114e0058c6085d3 0x13063258a23117d) (w 0xb7a265c275001d 0x2bb22e3c6b50d8a 0x11aa2f2ca6b1742 0x1e0a2facbf71b6a)))) (q (q (q (w 0x1afe280850508ee 0xa1c04884bb0031 0x434c1a6815c8033 0x11e432c40918216) (w 0x42e1a7871319de 0x187a3c1cc351325 0x336c7d14969837e 0xa441ea445f88be)) (q (w 0x281456f42918ea2 0xb7a4e6c75718e6 0x225487c49d3854e 0x37c4e78a15140b) (w 0x2a5c0bb869c9447 0xd3c27e8e4894fb 0x287227ec57b148e 0xb72132c26104ca))) (q (q (w 0x321417f4a978572 0x2b7e380846a9583 0x1a8c41e84b11cc5 0x6744d54aed9b56) (w 0x2bee0ea88749357 0x4132581c03710dd 0x11fa593cdff1c7a 0x1b342a383f30db6)) (q (w 0x2c9c6ff8e3d09de 0x2c9e67d845a88ff 0x21c42f18183182d 0x15842b3841f1743) (w 0x1c42358dbb08ae 0x314423e84b10ae2 0x310c59384c309aa 0x151c23f8dff0db6))))))) (q (q (q (q (q (q (w 0x11fc621800f07e6 0x107e36d8dff0a8e 0x11fe4248f5f1061 0x12c426a84d910e2) (w 0x15c420f83f308a2 0x2b4c37489a4964f 0x15946c480d1018a 0xc6c0d2859909de)) (q (w 0xdc64b842f1b1a 0x175c59386db0a36 0x28a44b088b2934b 0x360c58d8f1d10f2) (w 0xac437856101ea 0x194c32d859901a2 0x186c59e8d89034a 0x1b6c36086c3231a))) (q (q (w 0x175c2b8841f07e6 0xc444a081c89793 0x219c6fb89590b32 0x69401589611b06) (w 0x194c30d861f0d9e 0x15c436d872d1452 0x3444b988690bae 0x2c7c43b841f1ce6)) (q (w 0x20c24acc3f31bd6 0x27e40c18187157e 0xd144ac88790ea2 0x21dc4b98b9310d2) (w 0x107c1f98849163e 0x39cc0688deb0ae2 0x26945e4886f083a 0x163c1b14959964e)))) (q (q (q (w 0x27e64ac8870934b 0x1a8c2f7c5ef02f1 0x85425284a9094e 0x360c0e480c308d6) (w 0x3624012824f01ea 0x1b04361918d0c36 0x135420f83f30db6 0x2afe48a858d0a9a)) (q (w 0x21a4c4c75b1311 0x20cc0d18d890046 0xfcc67c89890bf6 0x1d6c48a84d5083e) (w 0x68e3029214810f 0x13542f78a6f0bf5 0x30c06080d100a6 0x12a467c800f1b7e))) (q (q (w 0x163455f81a3085e 0x2c9c4fc89150a9a 0x8c4198d888347 0x21422f7c3f300fa) (w 0x3445c1808712e6 0x68c6df846b10be 0x15342c685ef001e 0xfcc4d289f9122a)) (q (w 0x21e4ac8b27083e 0x256404380c910e1 0x119418d842e810f 0x2cf448a85988347) (w 0x371416086cd00e6 0x2462985631b12 0x107c1f986db010e 0x13c45e580f4810f))))) (q (q (q (q (w 0x21c28785110d9a 0x21e20f83f30db6 0x335400784c31d2d 0x3d61f984f108d6) (w 0xb0623584c30835 0xfcc0438cc9001d 0xb0426685728837 0x35ec366892c8583)) (q (w 0xfcc160841a88cb 0x2e82160c08708ca 0x15c42a684690962 0x367c30285730ace) (w 0x3324232800f0d82 0xfcc0438c010ac2 0x5e220dc2c109de 0x107c424813d0306))) (q (q (w 0x30042b0856701a2 0x10402984ef1b12 0x3c20d8457007e 0x21c66484650582) (w 0xf74540403f87e6 0x212443885e30306 0xb5416b86970d26 0x12c401f8a010c36)) (q (w 0x362460085710ae6 0xb042a684ef001e 0x1b6c0438cc908ca 0x212201fc41f07e6) (w 0x107c23f4087883e 0xb5e7a180868583 0x18c418441b89b2 0x3a1c0688863027a)))) (q (q (q (w 0x106c424857109de 0x107c25884d90582 0x18e26184cd08d6 0xf740688961155d) (w 0x33bc2b883451d0e 0x6943778a291f62 0x246445942c19b1a 0x22aa20dc8e710be)) (q (w 0x178406885a712c2 0xb042b881831d0e 0x18e4106841b1452 0x1a5c3458693128a) (w 0x69443c86530cb6 0x41746f38e451362 0xfcc36d8d411b1a 0x11242588539083e))) (q (q (w 0x83603181f9007e 0x60c1ee815f10a1 0x130c25884bf0bc2 0x33bc34986970e5a) (w 0x194c7d883450dde 0x2bb48008c768583 0x22ac18888ba8837 0xb34358841b0b4e)) (q (w 0x3444b082c112ae 0x15f42ba83531d0e 0x28a47d88cef0ae2 0x14e410681f9083e) (w 0x18c0df81a5007e 0x1a2c34b86530dde 0x30c40b642c18d26 0x3c240c380d11086)))))) (q (q (q (q (q (w 0x169c73e85710bc2 0x21247e3886f1f6e 0x107c36d82c10c36 0xfcc26c84b10a72) (w 0x6fc0d2803f041a 0x1a2c84642c180c6 0x106e3a887431912 0x61c42181d91069)) (q (w 0xc4420d859f0bc2 0x21a485b84b1073a 0x270a0ecc6db10de 0x25cc20dd0db01a2) (w 0x21240ec8449869e 0x8341f984d9083e 0x6fc0d2803f0a72 0x766160887900c6))) (q (q (w 0xb3a224c3f30891 0xe7424c441b8836 0x106c1a288690ea2 0x18c0df81a50892) (w 0x7660ec82c110f2 0x1cf42cf82d70bc1 0x21bc48988668583 0x3a1c16b80d11092)) (q (w 0x21e216bc539083e 0xb5c2b8841b9452 0x15c423f42d7861a 0x211c0c3886088cb) (w 0x20d223fca290bc6 0x12665768eef030e 0x1bbc61882a91621 0x126442e8861109e)))) (q (q (q (w 0x21ba24cc57d0bb2 0x57c4ab44bf9f6a 0x178424c82e50622 0x34423f84bf12e6) (w 0xb5c7ee84651d0e 0x87411181cf0582 0x1a5c34586930aaa 0x187c363846b0ca6)) (q (w 0x107c0ec918d1402 0x130c26684d90962 0xfcc03181f9089e 0x57e01f8539041a) (w 0x20f20ecc55710bd 0x76401b8857030e 0x25a4024861a841b 0xfcc36d865b20d2))) (q (q (w 0x12c42f1857110ee 0x13640af820d00c6 0x21c420f803f0a72 0x150c26684c31e2a) (w 0x150c4384049807e 0x1cc8f74063807e 0x3d1c190919482bf 0x57c22a84a51912)) (q (w 0x1d4457f415f8cf6 0x1a24544420d8542 0x10418442c18b72 0x8ca16bc4550086) (w 0x174c2578aad013a 0x2cf423543098cf6 0x11963638701089f 0x187a026c04d07c5))))) (q (q (q (q (w 0x28221f1c65f038a 0x28dc73484430c5e 0xe042be85751dde 0x4142d38f511452) (w 0xfc29c886e88ff 0x107c23f88488933 0x11fe03184990ca6 0x28dc734862f11f1)) (q (w 0x217c08289191dde 0x196c24c85a708fe 0x66a23fc063083e 0x4147778a370abe) (w 0x12be06c819b8b4e 0x7e4437803710be 0x239478d8ce88a1f 0x66e15480d90336))) (q (q (w 0x139c7e5888918ed 0x66c42b885d0b4e 0x2dc7e386b30172 0x2584164850f0dde) (w 0x107c0fc89690552 0x379c031803f0a72 0x69436d861b0bfe 0x2e61f9847f0c3e)) (q (w 0x66e442864911c9 0x248c73481d3207d 0x1bbc7168889146e 0x4142d3864911f2) (w 0x212401b843110c6 0x11fc6f380b90336 0x14e420f83f30db6 0x39205cc063007e)))) (q (q (q (w 0x16448e813b0406 0x16608281891aba 0x2f341528aff0041 0x34bc02c88c10ea2) (w 0x218c72586491086 0x48340828877240e 0x2e4031804909f6 0x1482010c037083e)) (q (w 0x1ac48378d550bb2 0x1660828eef05de 0x252466986890e8d 0x2bec072c88f1dee) (w 0x483443b865300b2 0x280430f86c70cbe 0x840d2918d1eba 0x18c024841f07e6))) (q (q (w 0x1b4a010c0370172 0x378437685611a5a 0x41bc387885108d6 0x9bc2b885f300b2) (w 0x3c5431481cf04d2 0x41744b386e12102 0x21e43298d6b14ce 0x379c0528877034a)) (q (w 0x843028d8d0636 0x18c02483f30db6 0xdc20f82e50172 0x1a6c2558e148043) (w 0x334483c87491c1a 0x31ea02cc3f30cb6 0x8424c41d38d82 0x69467981be8043))))))))) (q (q (q (q (q (q (q (q (w 0x19ec2e981d28407 0x8485b894884d3 0x11aa134c26907e6 0x3d7430f82690582) (w 0x42dc4a486c70d82 0x319a134c3f30042 0xaa40d282c90406 0xf2447c4203837e)) (q (w 0x181454e891f0406 0x15c44248105037e 0x6fc4b080d11e12 0x107c27d8269034a) (w 0xdc01083f30172 0x2e443c42698932 0x13bc07a426984d2 0xd3462b901681eb))) (q (q (w 0x80c47c8ce903b6 0x73c8408e870ae2 0x2a74164825d0652 0x34406980d91e9a) (w 0x21e40d2803712c2 0x6fc07a82a90172 0x2cf40108e051402 0x126408286db04d2)) (q (w 0x2a52010c41f1092 0x159c708899506d6 0x80e4df87010ac2 0x694134cab10c3d) (w 0x15c41f98449069e 0x215c01b885f0a0e 0xa9620f803f0a72 0x80c3a8820d12a9)))) (q (q (q (w 0xfcc85b841f0e5a 0x60c5b7431b8542 0xc6c43085a70bbe 0xa9442889570542) (w 0x215c427803710be 0x18c01f8539083e 0xa960fc85710042 0x1a7c3368e7d10dd)) (q (w 0xc6e1508a290ca6 0x177c0c1900303b1 0x239c45985a7112e 0x107c43c82a10636) (w 0x18c024803f0a72 0x219a0ecc3f30042 0x80c235431b9122 0x8346f2831b1166))) (q (q (w 0x8403181d90ea2 0xa841f990b70ae2 0x76432d8dc083b3 0x14e458141d98092) (w 0x278c22a420d807e 0x1a9434d8215051a 0x1124452431b8eba 0x84c180436b9166)) (q (w 0x1548b642139f56 0x24742ef848d0fce 0x248c41f85e30276 0x11ac236886f1502) (w 0x164c34f80fb0cf6 0xdac4df82030426 0x1b0436781a50636 0x10c430d8de70c3e))))) (q (q (q (q (w 0x1242a185390db6 0x42dc28385710042 0x18c10682a507e6 0x166202ac03f03b2) (w 0xa9c27b42138aca 0x84c30b86db0da6 0x15432e8507034a 0xfc2a1820d03b2)) (q (w 0x239c6c988c28427 0x84c37288791452 0x15c4010853906d6 0x834152803f0a0e) (w 0x15432981d900c6 0x112c1844213834a 0x1b1c101846b02be 0x2a0425f85de82bf))) (q (q (w 0x57e2b8853902be 0x57c45990cf1149 0x84c8c68d8d1402 0x83402a86530cba) (w 0xfcc85b82a503b2 0x18c024803f083e 0x3d1a02ac5710042 0x80c235867b0ba6)) (q (w 0x15c451488790d8e 0x194c32f886710ee 0x3d748348a010c3e 0x325a0afc02107e6) (w 0x297a0ecc03f0a86 0x1ba456982f305f6 0x1594437860513da 0x21e40ec846b085e)))) (q (q (q (w 0x11540d1850700c6 0x14e402483f3004a 0x57c0e48009007e 0x21120ecc6db00aa) (w 0x2ac387888d1486 0xc0c329869501f6 0xc9c36586ed0c36 0x38445a4874703a6)) (q (w 0x80c23584a7094a 0x68c0ec89bf0dca 0x724004802508aa 0x12429c83f30db6) (w 0xfc20f857100c6 0x21c02a815f0052 0x1cec1938d388053 0x325c34340878ea2))) (q (q (w 0x1a9436086cf010e 0x197c1218f130c36 0x1b6c014822d014a 0x107c024854307e6) (w 0x2c0c02a815f007e 0x84433803f0a72 0x337400592108053 0x219c01f80290a16)) (q (w 0x8443340298042 0x1563e388688043 0x12a409180c30301 0x154217800f19f2) (w 0x2aca02ac3a9170a 0x3c67c84a92142 0x394026846b1b8e 0x187c36386cf0582)))))) (q (q (q (q (q (w 0x1540e48d8d1402 0x18c29c83f312e6 0x1b94396803f01a2 0x21da02ac0210752) (w 0x212402a804900b2 0x58c4ca4055883e 0x16638085cb0ade 0x12402a830908d5)) (q (w 0xa401f850900b2 0x34ca02ac0210dca 0x3d7420885930182 0xfcc36d8055167a) (w 0x841d480290092 0x33e433d81d280ab 0x3d74500845508d6 0x2401580231b1a))) (q (q (w 0x14e41f9805900aa 0xfc28480290092 0x1a9202ac0210752 0x1b3c1218f13010e) (w 0x29432f861b0c3e 0xfcc36d822d216e 0x843728049083e 0x13416b405580aa)) (q (w 0x21e65082cc80b3 0x2b02052c86f080e 0x29422a8217041e 0x14e406880490182) (w 0x15443c81a5007e 0x186c32f81c900c6 0x84500802b07e6 0x2804015800f0db6)))) (q (q (q (w 0x11244fa88ba814b 0x1154203808711ce 0x72405281e500e6 0xac43c865b0cbe) (w 0x1b6c500861b034a 0x84031804907e6 0x14e402a850901a2 0x164c0e44087807e)) (q (w 0x19b41b980fb1e26 0x169c39987371236 0x12416686ab0932 0x69404380d10042) (w 0x18c02a88790056 0x30c40b68e7c8057 0x3f7443c88751452 0x162052c86f10ee))) (q (q (w 0x292055c00f190a 0xac834861f0ca6 0x34402a80870c0a 0x18c01f853907e6) (w 0x21e450c819a8057 0x101c67c84a71e8e 0x35a4004802508aa 0x3c5407a81c10cbe)) (q (w 0x2cf436186c909be 0x3c247438a010c36 0x14e41f986db0056 0xa40318049007e) (w 0x13c4055402b8042 0x3c247438d7b0d86 0xfcc1f180290092 0xa6010802b056a))))) (q (q (q (q (w 0x14c16a8d1508a9 0x4a402c813d231a 0xfcc1f18049190a 0x18c54080d1056a) (w 0xa4010843102d6 0x107c42f8c450056 0x320202ac0290056 0x1fb42d38fcb06a2)) (q (w 0x15f4437887510d2 0x1bbc5148fb10aea 0x1b9430d88790ca6 0x16462240878d82) (w 0x12436d8c85010e 0x2c15a83f307c6 0x5ac03180290a72 0xfc01084310056))) (q (q (w 0x284a010c20d00aa 0x3a014c71d217e 0xae7398cbb01d6 0x35da01fc6af076d) (w 0x17143f740498e9e 0x1494082838280ab 0x282405d84e70f8a 0x8ec61b878280b3)) (q (w 0x44ec1dd857d0aea 0xd3c4948cef0312 0x168c65240638dde 0x329c59489ca810f) (w 0x205440c8c5b0ed2 0x29638686591cca 0x292055c2650e69 0x28a444483290482)))) (q (q (q (w 0x1bbc48286190af6 0x2ee11b8a14814b 0x344a061c48d1035 0x40bc51f40e58a7e) (w 0x69443240f581ba 0x37430d861d07be 0x58e06e89ce82bf 0x2f5a0c0c67112d5)) (q (w 0x40413882f103ae 0x287401c891e8337 0xaa472e8a228073 0x39720d1c34f148e) (w 0x36c50b41d78d56 0x76627f850108de 0x80e282846f15e1 0x612106ca5b05c1))) (q (q (w 0x39220c2c48709c2 0x15ec1a790cf21ba 0x84e06f83e8841f 0x358c48385a50655) (w 0x11aa116c4871116 0x16442c486f10912 0x5a40fb42378ae2 0x2da20fbc7590a7a)) (q (w 0x2754235423b89f6 0x16f40b484d51c86 0x7dc5b442658a7a 0x6741e741f78ece) (w 0x2c0a138c7590b1e 0x2da2138c2710a6e 0x212413882a58796 0x5f409281648583))))))) (q (q (q (q (q (q (w 0xd7459f809d1ada 0x16ec234875907b2 0x496138886c813b 0x2720bec0dd046d) (w 0x19a437f838f12fe 0x3fc39387250646 0xb2c1a288a302fa 0x4c4154875905ca)) (q (w 0xb0409280dd0476 0x2c8204ec19d0daa 0x2743f080d50cee 0x7dc43581f70eb2) (w 0x3563ac85fc813b 0x3fe79290bd10a9 0x1984393834516c2 0x11aa092c7590b22))) (q (q (w 0x1a5c5f8417d84f2 0x41542b587270bf2 0x24341a2819d0b7e 0x8ec424809d0eb2) (w 0x2743ac812502fa 0x35469f4125854a 0x13b429b81691baa 0x1d64092803710de)) (q (w 0x353a04ec09d03ee 0x218a04ec09d033a 0x7dc435809d0c9e 0x3565818b68813b) (w 0xaa400280b520ad 0x2ae1c080aa800b 0xbda092ce31090d 0x12520bec05f0ed6)))) (q (q (q (w 0x7de242866f0b5a 0x4bc0f583a51c11 0x8de011837083d7 0x214a138d01f105d) (w 0x1c4a13cc85b0c96 0x351c43142a5953e 0xb561bd825a8583 0x1d7a16bc33d10ed)) (q (w 0x2c8a179c0fd0202 0xbcc54e8f61006a 0xbee4d0878f0f2e 0xc261c080b71d99) (w 0x271218dccb91151 0x25dc43b431d863a 0x237c05888e88647 0xdae6428c1c8657))) (q (q (w 0x22b445480071155 0x11ac1df8d0c86e3 0xbee15482fa8707 0xa6e14d819907b5) (w 0xfc2ca8be918dd 0x2ba404387db08c6 0x30ca01fc6ef0316 0xefe07883190a76)) (q (w 0x15844bd899f0b31 0x6840228efb1a6e 0xc6408f8d2502a6 0x2c3c240853b01e2) (w 0x88c43143cb934e 0xfa665983da879f 0x3b4438853f1865 0x3a208c86f0632))))) (q (q (q (q (w 0x14fc18c81a119fa 0x1046437841110e2 0x112635c86cf05b9 0x2c0222ac1bf10c5) (w 0x1c1a234c829162a 0x104408f88710342 0x1002208c86f0632 0x188432e8027077e)) (q (w 0x2c0436e86051a62 0x378c00743bf9052 0x39c15c82de8803 0x482400786dd08db) (w 0xefc03d80710802 0x32f21dfc8630632 0x67c15c84f50ada 0x1b9c582808b001e))) (q (q (w 0x20a458086dd0c0a 0x21bc1df80250f42 0x70a0cfc70910c6 0x150475d41c386c2) (w 0x67c4378319077f 0x2c0436e8de688df 0x194c28283df1052 0x3c44bb80d114d6)) (q (w 0x11bc43189790822 0x11bc0ca8f9288df 0x67e4378319033e 0xb9a237c757151d) (w 0xf2c52a42e7838e 0xf2e18c80f10a76 0x1e8441486ad1601 0x267c1e586d910c6)))) (q (q (q (w 0x67e437819f10ee 0x6f41e5c9651981 0x1504042831d1a7a 0x35f208ac319022a) (w 0xc760cf87510632 0x29cc47b90ab11bd 0xd146db447f9252 0x12564bb831908fe)) (q (w 0x1f84530835b1b6d 0x27a41118221037e 0x21bc08a82a10632 0x10442eb819f0296) (w 0x361c0db8494837f 0x175c0a581150542 0x88e18c80e716c6 0x2d8c11183610929))) (q (q (w 0x52c08a82a10632 0x3c07388770bae 0x1bc4378411063a 0x11bc0cf81bf00f2) (w 0x2a5a08ac319032a 0x48468e419f81ce 0x1ec335842c837f 0x3b40048153004a)) (q (w 0xc7600d82088447 0x475a208cb9b090d 0x3c692854b022e 0x18fc476442d8a36) (w 0x190c33681cf008a 0x45c4b582eb029a 0x252c45688eb001e 0x13ec58388791ea2)))))) (q (q (q (q (q (w 0x25ec15382b9085a 0x70c5e781150892 0x6541e98373038a 0x21dc6c383191b6e) (w 0x2eec216890f006e 0x361c18c8115032a 0x146c0a58a1a822f 0xadc659442d822a)) (q (w 0x1b740e282dd1b6e 0x10b46c38319022e 0x26640888342822f 0x2f3c66192088687) (w 0x5340a88bbb0896 0x67c08883430dba 0x146c0ca8117001a 0x11244bd8d87022a))) (q (q (w 0x482208bc42d0632 0x1a643478695058a 0x4640ca831907ae 0x2bf41c78db7029a) (w 0x65408b81c305ce 0x10b418c844912f6 0x70e0ca895e822f 0x2c1a162cb5f0229)) (q (w 0xb160ca82c50a8a 0x23dc4668125115d 0xb1408b42e791d6 0x2a140a841178386) (w 0x152418c81a11a1e 0xb1618c806a8387 0x151405080071575 0x28608a8319058a)))) (q (q (q (w 0x15140778d250115 0x2da40d083191de2 0x146c0e180a10117 0x146c04540a1822a) (w 0x24da045c1c3022a 0x17c42f3817f028a 0x68418c806b012a 0x22c08b89850782)) (q (w 0x3bc764406b8142 0xc6477885451a06 0x70c08a851b16d2 0xe3c1f4406b80d6) (w 0x45c1ad83610632 0x2e4465408b832a 0x28647888ad11ae 0x1ac1a2814b13d5))) (q (q (w 0x2e608b899f10ee 0x25dc36f8f07150d 0x2e44318d2b0ae2 0x22c1e8899f10ee) (w 0x315404540b9822e 0x1ae03588710172 0x21c2045c19514fd 0x1c03580d11116)) (q (w 0x1bc43140b9822a 0x1ac05c897880df 0x2e61528b6080d7 0x3be457841f114d) (w 0x386a08ac21f10c5 0x45e2e6871b0d8e 0x18dc20381cf1ee5 0x2e1a0a2c1050c6a))))) (q (q (q (q (w 0x2ec4178814b880e 0x4140a281d306e6 0x28720e1c6e10cea 0x192c465421f92c6) (w 0x442c55c42a591d6 0xca462742c58e7e 0x1bec37187fa8633 0xddc14087a88687)) (q (w 0x2aa47cb83b70776 0xf0624b8c5e86b7 0x1aac54183d19c46 0xfa600d882087af) (w 0xd02216c91f0072 0x2122224c5770afe 0x25483b444b9662 0x17141d4817f1a46))) (q (q (w 0xad417290e11ffa 0x112c372872d0306 0x256225818910e2 0x1714372874f16a5) (w 0x11ac0b2809682ff 0x8bc5b4858d0b0e 0x8c456a83aa812f 0x59404b817e82cb)) (q (w 0x48c6b383a90b8a 0x25443890e1025a 0x2560c1844b0312 0x25e04a85c513cd) (w 0x2cc40b2d0bb10e1 0x3c45b44097812e 0xc1435a8d4502ff 0xad45f18043074a)))) (q (q (q (w 0x60c701833f0232 0x8c6187809b075e 0xcfc118817f0299 0xc3c0c1809b1c06) (w 0x14fc5b4409b8232 0x26c65f91510a8a 0xe24438409b861e 0x60c076814d00ea)) (q (w 0x1d608c809b061e 0x21c2053c24d014d 0x26d4053409b8136 0x284c642839f14ba) (w 0xcf437581eb1206 0x2412053c2b50db2 0x240c43583731666 0xc406886eb0e62))) (q (q (w 0x21ba018c979061e 0x25e406880311116 0x3c05388770646 0x3c4073838910f2) (w 0x46418780970306 0x204592403180ea 0x62c17283891b2a 0x26c0188183029a)) (q (w 0x2972018c30f0232 0x23436f80ad136a 0x170c2df846b16d2 0x4a40068e4d02f2) (w 0x36049839f190a 0xc1468d8243238d 0x34233808f0086 0x32140948009056a)))))))) (q (q (q (q (q (q (q (w 0x944056400d8126 0x24c26d800d048a 0x32140b2818321c2 0x3601888490062) (w 0x2c6400690952421 0x3a006c2b50252 0x4b40918b691a32 0x3c067836c80eb)) (q (w 0x311468c8a7712f6 0x1ad436186eb16d2 0x1d615a80751206 0x114c1d787092422) (w 0xebc384807510c6 0x1d6006803102ca 0x354375812d1205 0xc40b2807510ee))) (q (q (w 0x6dc0e291e680eb 0x20636c8a1314ba 0x236431845303e9 0x19c413886530d3d) (w 0x1c2c14b887509b6 0x24143368497011a 0x20443b86ef12d6 0xdcc198879d10da)) (q (w 0x2066428235074a 0x35436f8c45156d 0x4b4040408d96d2 0x438443c8075011a) (w 0x59404b83af056a 0xc4424800d0062 0x19242298874801b 0x36006830d10c6)))) (q (q (q (w 0x2f02018c4d512b5 0xdc58b40758df6 0x1b544a940819156 0x30d40438c80811b) (w 0x39241a2820c810f 0x46c5fc408f8af6 0x1ac42440938dc6 0x26e622886c812f)) (q (w 0x3682053c70517c1 0x121c1e440ad8b9e 0x48e5518486819f 0xa42094c48f090d) (w 0x318c24341798736 0x62e7f3848682ff 0x28b20f5c0211afd 0xad410842318daa))) (q (q (w 0x916187863c8423 0x2d42126c30f128d 0x1b8c64d42518e9e 0xa46209848684e3) (w 0x7c214bc34f07f9 0x1bbc89d41f1980e 0xe6e3a48a7c867b 0x7da014c71f0051)) (q (w 0x6a438b41f7881e 0x36e06d89dc8353 0x218a1cfc0dd1681 0xa644314295852a) (w 0x6e60dc88628533 0x218a0dbc1b710c5 0xa8443142898512 0xc4618888628543))))) (q (q (q (q (w 0x218a18bc31710c5 0xa3443142a38546 0x85610a8862851b 0x218a03fc07f10c5) (w 0x21443140838106 0x1e603c8862810b 0x218a036c06d10c5 0x6f4431407380e6)) (q (w 0xc5618a8862837b 0x218a186c30d10c5 0x78443141df83be 0x78e0f1886283c3) (w 0x218a0f4c1e910c5 0x6ec43141e783ce 0x7060e088628377 0x218a03ec07d10c5))) (q (q (w 0x7944314217842e 0xe96845886283cb 0x218a10dc21b10c5 0x88443142198432) (w 0x87610e88628443 0x7d20f9c1f903e5 0x7e40e541f583f2 0x7260fc81c88397)) (q (w 0xc9a192c1f90649 0x7e418f432783f2 0xc7e07e8aa683f3 0xeda147c28f090d) (w 0x11421d5c3b91422 0x41ba1e4c53d1c9e 0x115431043fd8ca6 0x93c0e4440f8dba)))) (q (q (q (w 0x882209c6210c36 0x79c31d444b8542 0x11be042845688cf 0x794007448f8a82) (w 0xdba24cc8a5092b 0x9bc0f94335866a 0xdbe374846684df 0xe540f3831105fd)) (q (w 0x12a6618914288cf 0xf5a033cbe900cd 0xbb417882af04c2 0x12340f7888087af) (w 0x124c02c44ab8bc6 0x39f451b88891846 0x169c6d68f510fda 0x403c1eb44938dde))) (q (q (w 0xf5e377837b1c46 0xf420585b71e15 0x4e400a82cc807b 0x79c10e413981b2) (w 0x6ec10e440b8546 0x86a25fd1b30532 0xc441508c7f0376 0x9410b812689b7)) (q (w 0xc5403c8126804b 0x85e188844a824f 0xfaa225c6b1224d 0x452277c50308ea) (w 0x411a27bc315010a 0xc4408a8e350372 0x1bac18a8f5a8a0f 0xb8636f82e08a13)))))) (q (q (q (q (q (w 0x142e5fe8b6b0ed5 0x111629a84450a5d 0x8ca287c31707a9 0x6ca290c299051a) (w 0x1da4086878f0006 0x43541a3834d0eda 0xbb40ed82cb059a 0x43615482eb02c6)) (q (w 0x2122a5c57b219d 0x15360a8814f03f2 0x26004854717a1 0x2be22aac08508b1) (w 0x41922abc1e70622 0x1e47b140e981d2 0x3a608980e88abf 0x158e42f803710a9))) (q (q (w 0x159628d88ff0869 0xc141b986cf15c9 0x79c52580fb05fe 0x1bc00745678dd2) (w 0x6ca2b6d1470ad7 0xaac7e382cb0036 0xaae3c8879f0696 0xbfa2b7c1b90431)) (q (w 0x13122b9c1e5025e 0x1bac2768d371b22 0x35646fc8512898b 0x158406085108aef) (w 0x1cc03e846b001e 0x114422b84cd0986 0x26a41d381f48183 0x3c6f182bd1d2a)))) (q (q (q (w 0x54c03d808500e2 0x2fdc63243a78242 0x1b8c688800f1636 0x249c59780c68ac3) (w 0xfc61f881f4818f 0x30fa262c1210989 0x5c461f458986e6 0x794707417382e6)) (q (w 0x704550458d823a 0x27ec16e45918c0a 0x72216ec6df0a26 0xaec28345939282) (w 0xa5414481cd0466 0x7360f38221022a 0x1482144cb6702a5 0xc5428482210576))) (q (q (w 0x16561f787708a0f 0x16660d28a0308a9 0x3b21ffc3ff161d 0x170e0a7815503f2) (w 0xb622e6c26102b9 0x25922f3c0ed037a 0x9c11b45ef89ea 0x49e0f38126846f)) (q (w 0x325415c845505bd 0x2d9a2f8c6df074a 0x5440aa85fb80de 0xf3c8c981148bfb) (w 0xc1431982208bff 0x77c119461785fe 0x2d944df82bb05fe 0xbfe14c83ce8577))))) (q (q (q (q (w 0x33d2314c0851751 0x87c869463388aa 0xe41da8ba519ce 0x87e1bc82a903f6) (w 0x410231ac1e70441 0x1e42b74639857a 0xaf443e800f052a 0x79c35e86cf0da2)) (q (w 0x15be4c085570b1a 0x18ee00f801d12c1 0x25845b0834b0351 0x18fe1a58a0a8c7b) (w 0x124629384910a49 0x155c0f386830c49 0x18e2292c6e10ade 0x1b9419b456f8226))) (q (q (w 0x31b484c8fc8866f 0x79c68b42818502 0x18e630b81148c4b 0x86a321c1e500e6) (w 0x60232cc30102ee 0x169c44e418186fa 0x191c01088ca8cd3 0x232335c8ed12ea)) (q (w 0x1b8c1c8408d8c0a 0xa841ce850e8cdf 0x33dc02581f48ce3 0xa84659829d066e) (w 0x5e61cb83d502f2 0xd844c281df0421 0x284c23e8c8283eb 0x1bec33080750e42)))) (q (q (q (w 0x19bc43440758db2 0xc440bc4211966a 0xa7633a834282f3 0x85a1b0c3e517c9) (w 0xf3a1eac07303ca 0x7840218233036e 0x19be1fd846a83c3 0x8c20a1c1430575)) (q (w 0x196c4cd898d125e 0xefe04283be8cf7 0x275c33d46839302 0x1a2e0f1915c8cf7) (w 0x1a3e36c899f0e45 0x186c8f98ea31d41 0x341c19c86c70a42 0xce636a865b131a))) (q (q (w 0x22a230dc5bb16ed 0x26645c809d0132 0xbe2349ce6123e5 0x1a9234ac65b0016) (w 0x187a34bc65f0532 0xbd46f8469988aa 0x3a17ac6e30b7a 0x1262356ca59138e)) (q (w 0x28c41294499857a 0x1abe33a8daf04a7 0xbd2240c4810bf1 0x14dc3118743094e) (w 0xf7217ac5bd09da 0x39ea2fcc9810342 0x78410d46239302 0x17cc55c8d7483c3))))))) (q (q (q (q (q (w 0x1af633a82770542 0x17da361c5451bb5 0x6843618d0b1376 0x157c2b645f78a8a) (w 0x15140d080e90626 0x342c24f914081d3 0x6842a283138bee 0x6ec32f887a893f)) (q (w 0x9c0f480888bef 0x115420783cf0436 0x1e400740278c0a 0x93c1e7408980de) (w 0x6e424a42498492 0xaf4044424f8c2e 0x1b0e0db8a5c8c2f 0x1b2608980e7143d))) (q (q (w 0xad41d28ad90ad9 0x276c07684948adb 0xe9437286c9143e 0x1b2e4ce83b6892b) (w 0xc340f2812f0f39 0xc341b386c2825f 0x15ec0d143678db2 0x1e4c40b41a3841e)) (q (w 0x4fc2b646c38366 0x18cc24a86c90282 0x4fe18a86e50dba 0x2f9a0a0c64b11c5) (w 0x1b1c13889490d12 0x1744207869907c6 0x23c21d847287c7 0x95c17582a720de)))) (q (q (q (w 0x1ea41bc83b904fe 0x35342f1848d1036 0x15ec60685df1b62 0x2e045de850484ff) (w 0x10ee2bd80dd147e 0x2f4c1db86411409 0xeda239ccf3069e 0x26a40c18373104e)) (q (w 0xc5409086d102aa 0x14fc2de88b301ca 0x3de224ac7a50112 0x60c365456d862a) (w 0x484072856d0da2 0x1e94044853f062a 0x42a072c6e30b7a 0x12444f410b8d86))) (q (q (w 0x18ec28246898e9e 0xaec12783ce8d87 0x1b2e32f91e2849f 0x22ba369c6471195) (w 0x3a378c20f09fa 0xfdc2b0470198ca 0x15040dd861f07de 0x3c4c39d89a887df)) (q (w 0xf3c2668dc9018a 0xfbc710829917ee 0xe9c15d8b1b0492 0x219c18a81210c86) (w 0x133c2a080850dc6 0xaa472e85e4818b 0x2fdc14c8dc88493 0x46c6f682711636))))) (q (q (w 0x31a1d3c7490a82 0x3614063c5950a82 0x1504042851b0346 0x3ec58443ef8262) (w 0xd2c58d80d701be 0x2b3c2fa8e5d0492 0x1f5c46185950af6 0x21421883ef1182)) (w 0x3141d382a90a82 0xc5899e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,252559415088166876883751968787),(3,15100207189),(4,69521130793681957050974341),(5,127008962437172),(6,100609676443681),(12,27771541841931476980144017406425353823809196572677),(16,15369674953),(18,64986515060305552884154408),(19,4685803655434608747365409661288488),(20,9335047911177784369204),(21,8449577176790337634356),(24,1139541562978214089),(27,16980287575),(28,34088551882759),(29,2576175535504770962805170025103432),(30,14456835245865532232684363010661335058),(31,4686035998007196393489),(36,140202833731774),(38,9076694405056833142919),(40,7305658333200229924999),(42,1148541614803296457),(44,1416248422427171174350860178514279040777830425),(47,238713322386694149),(49,4686035998006323879961),(51,38387896039554180803002384),(53,12953264180),(54,79723788034088),(55,84121834545192),(57,110510113611816),(58,9445881522749001277492),(59,7969916788280344584325),(60,84121834528808),(62,110510113595432),(63,84122371432488),(64,139102583701558),(65,110510650499112),(66,110511187370024),(67,21104030036372685446239567487525290016),(68,84122438541352),(69,7969898769482849132679),(70,139103724937412),(71,604168542421333484611220045876),(72,138851822372200349363810093619856988585990),(73,1148536116573946009),(74,9408875406115842981921),(75,12952436760),(76,1139534415010627648),(77,81922609545268),(78,139103321989175),(79,1144053406526529608),(80,76775239163221090100740168),(82,38388006909196199044751433),(83,120960977658043),(84,1139528367697559616),(85,572024226576769071),(86,118761685901447),(87,76473634929166983102111922),(88,16979255381),(91,572025875844210733),(92,4949442797771026957728874957824053),(93,270246217769164845),(95,391859900516605972),(96,552186547374757100370619719720),(97,1010196854678509964920586076204),(98,42373807852231330378398279846588751912),(99,77077470582114099364307080),(100,123709488275657),(101,76473634987712128990503090),(102,125909249400884),(103,8322342999),(106,16980386006),(109,382835107062423557),(114,631417430045821457633548664872),(115,84122639949876),(116,8301994206005082398760),(117,117107988783156),(118,84122639835188),(119,7859132714651801419830),(120,117108257234996),(121,117107988668468),(122,4612176957519572533273),(123,1153060608063275196),(124,954845044417790005),(127,116558433525781),(133,2535603288051588241590765597532164),(134,140212952265871653763376019686322193367064),(135,3173083187703512612868),(138,828753601908244520),(139,1148544913002586305),(145,436896998315434009),(146,4685909891720541708343),(147,69823399006939383589814312),(148,572010484829167648),(151,968374534258720808),(156,238718269719232517),(159,9408870902522121191464),(160,125358687567945),(161,631415011050484106257010729000),(162,74357719596934544566444057),(165,140203235270695),(172,85233956170207278378991634),(174,30829748429675369062522886),(175,73753182891143735751909401),(177,3173222820734921252885),(178,123155503390753),(179,9335065932723656401095),(180,9445872500154771898583),(181,106115153592372),(182,314474553005990655443782287404),(183,77380034168461628520775712),(185,1148555359436415127),(187,12819341489),(188,633902378211949151653123776552),(190,314456416978594864540265103366),(191,436900846740611104),(192,572025879065534511),(194,302087596125729434168235507784),(197,67076048461901),(199,1040457423105220809),(205,158475065629483205501621837831),(207,9002857885865545457716),(209,2535541386819121527738010626752536),(212,215419098289421144135301373970),(219,95118829191208),(220,95118829854760),(221,125905692565544),(222,90718635196456),(223,9076766458802043297844),(224,125905155432488),(225,9408879931157423513625),(226,125905692565556),(227,125905155432500),(228,774709854475821097),(229,1026915284114505769),(230,571997214042835696264117919784),(233,1148548762098712766),(235,563017579560869933),(236,2028468768536362809526698522509337),(239,100617059360808),(240,56221839806623085169639464),(241,127005338427432),(242,100616522227752),(243,127005875298344),(244,127004801294376),(245,1148557008569966644),(246,139103523487844),(247,68725852823612),(248,69823436044559764602110084),(249,819750800901324841),(250,9076667382909312073768),(251,572025879065714767),(252,864792845494951977),(253,2398355985748178935849),(257,27808430162463454560198676),(259,38387158331941711673212932),(261,2072790),(262,604171565252566992884712636468),(263,4612140935321771057205),(264,1148557008570081344),(265,55531041890309),(266,97317853143080),(267,869295344537632808),(268,6789194543930004275240),(269,828759099600830504),(270,792724804889280552),(271,3210026235790281318447),(272,828759099600601128),(273,40878426359450087310965444868456882228),(277,220455974060076),(278,1967616587058556246972493621166084),(280,9335092958719869878472),(283,9002984003701568512133),(285,15101247573),(290,9076694401206528942132),(291,77380587521266241588805792),(292,37782326446712278703579156),(294,9076829513045654052916),(295,5172623571047844368521726767726632),(296,1148541614467506348),(297,77380661425348222910070961),(301,4686036000755103023157),(303,572013781216280623),(305,1013427027905683604),(306,9445881522747592073417),(307,68725651234869),(308,8449491581454282096700),(309,1013427578131185728),(311,860287595594170409),(312,140754602877100),(313,68010194902618802994356384),(314,1040455773166428295),(315,140203236532443),(316,125357748584472),(319,40544780496130169543402269147708948512),(320,14905261975772955222054),(321,292766964148019217),(324,65289853400911829846261894),(325,109964048203817),(326,11879702568),(327,302085178200289716716184338501),(328,50033618231368),(329,139653413404798),(330,106114751766568),(331,563009331411722260),(332,11879686184),(333,9445602264933461328017),(334,1153061709319823575),(335,1153060606787821713),(336,12953460776),(337,11879456808),(338,125359359590496),(341,118781573913544846685339688),(345,1040457422434017446),(346,12282388532),(347,12550823988),(348,12013690932),(349,9408668240540165390376),(351,74357940935334443680751763),(352,1031427681042202664),(353,1099005318040944749),(354,633902378359595186576989626400),(360,8523265057949247488166),(361,436900845800923153),(362,4686036000755102965813),(363,14363033724),(364,846777896022474804),(365,9002857885867223318580),(366,4381527900320891116878976013778996),(367,9002839868169239298100),(368,7859159749997756579892),(369,450656118093146690296769593397),(371,628942456993733378521336307797),(372,9335083942172886859828),(377,1751930493294796804),(378,5192928282312287594472423474921662),(379,14905541204447678767136),(380,589330793846625478553500041268),(381,252569994295902161458660843524),(383,828757450198941736),(387,382835107532316694),(388,14905541237433698803765),(389,8522967770889374326806),(390,101717106917416),(391,101717107744820),(392,106115288719400),(393,77379554463064066933129369),(394,101717107744808),(395,106115287646248),(396,69826370838587),(397,9298113876332685008950),(398,1771072099552969424901),(399,247727118711201811),(400,864792845495762997),(401,138552692973661),(402,864792845495762985),(403,864792843481686057),(405,1144053407936053374),(407,9445746394417134674080),(408,123709488275639),(410,1135012122142801973),(411,9408681751889541693606),(412,633901773121827542679292543016),(414,572025876515356719),(415,8302003220352303825049),(416,38388006891177951707627582),(417,1153061709319880919),(428,4575067281746565644332),(429,15090008645184774283296),(431,139100906020916),(432,2028451432237287613870988656263174),(433,139103255052384),(435,1139511322648936488),(436,463922444504588310),(437,968374537145385126),(439,1040455772025577512),(440,963886880704430134),(449,1031444175261040773),(450,1432213955031851062),(452,79171347292193),(453,4648863265240792809516),(454,14646994047942407692292),(455,12953575596),(456,1148557009710751933),(457,1139536614974398665),(461,9408979023553500119229),(463,25995041347460474903633926),(465,139103656788055),(466,101715093651496),(469,2398355982997856133142),(470,1112515566226948150),(479,7933005281335430029352),(480,4095636603756207259692),(481,77380624437279532963586233),(483,1867976),(484,8302016736099055485124),(485,564565947841447420656262119556),(486,314474552969038610054706028588),(487,828759099466383400),(488,2576168107864461350941290377101356),(490,905329640255578152),(491,38388006918205595376345110),(497,9408870920117192917032),(500,3099219650765100589062),(504,4665503919507254170815735641989161),(509,1153061708313092311),(510,130300517253171),(511,8449577176787116400692),(512,8523364146484884848772),(516,29017724939481407440912404),(517,8523220010955307024424),(519,1031448572635545640),(520,53332153114692),(521,73752924623199415415775273),(525,139646366220380),(527,125908377215129),(528,1040455772226904199),(530,8191327264457945718919),(531,2069055869756940962659333069717544),(534,25389729855899471699968021),(538,139103657705574),(539,109964048523328),(540,29319845718424221232062489),(541,8449171789044414586905),(542,140203236270263),(545,69827377619015),(546,74357129229057803381416086),(548,38388006891179600975142974),(549,247613700187312731283102154756),(550,544758907139085357161963921540),(551,9003042556544374390985),(553,127005874356265),(554,125905154768936),(559,309515236324525701424663068676),(561,224306412503116),(562,9408970015254129524937),(563,1040437629076815912),(564,968383884336349225),(566,9002839860471919697972),(567,7969898772232433508392),(568,53332622811168),(569,309516142059524602127519580164),(575,76775202215699644704063548),(576,77379554490082916723892384),(578,69827377635407),(579,8322211925),(581,38386973832974677137629204),(583,7933005284085014405160),(584,47834259382294),(585,38388006918203397829484569),(586,42374254090002316756243263423175368744),(588,475424290046519946943859703848),(589,1031445275377049801),(590,126457260539968),(591,1153045213960741017),(592,68916926151808524284928198),(593,68010194893606654997430422),(596,2576175524018721153735848651767828),(597,37782510959200007860224032),(598,126459139260440),(599,314466089639593440526574231573),(603,563003284903239712),(607,69823915515780595155271720),(608,69823509822540955416862784),(610,4665489063924477499872734055162009),(612,119860794851473),(613,8523413693779380682884),(615,1884360),(617,1153060606586519697),(619,1040450275608510599),(621,69823915560825938351669288),(622,126457260212248),(625,20771662158012111122200733704765407252),(628,51682885181459),(629,14351972260597132320786),(631,802215372033894032627111985156),(635,7416415367633520762920),(636,4021840605968463151148),(638,8449171789044414685237),(643,7932924201696649871400),(644,7932924208294592192552),(645,14942277077601376845828),(647,77378373754336014173110312),(648,990910679573102740),(651,7859218300090709098629),(652,9261364524272049627284),(656,12483698728),(658,9408879915220948164648),(662,999917878962077846),(664,77379554463057470266015880),(665,1013428127551529110),(677,4612172460519162650677),(678,4381498184319708211448209474748469),(679,8707894651365021622478),(682,7969930299079226761256),(683,9408879915220948369448),(684,125357211312192),(685,1837537925454864445),(686,14757823148216879308818),(687,68009936535594184767217704),(689,684615318920396824),(690,1139494275454263349),(691,69822255308792517060386856),(692,8523395679382079217814),(693,689131016531509288),(694,65289927183388373549121576),(695,1148524020133732499),(697,7932955736791659372584),(699,73752592536779443454288006),(706,12839492372788973043793),(708,1148555359436914751),(710,9408708772935536533544),(712,1040457422299242536),(713,628943060755671405290886438953),(714,1031443075682607240),(715,138553499295956),(716,4645080357835764698161497741000728),(718,4021840609816753848364),(727,572017630178107414),(728,1148544913002537113),(729,866596112242166784197556568142),(731,328791911534084101),(732,1153061708849963198),(737,4381475898375874837300597534793769),(739,1112490274037334068),(742,33551454891329966674599942),(746,1148555359436914863),(755,6936804518167793008680),(756,74357239909522245437104278),(758,77379554458557169306640404),(759,968389931851899012),(760,534854479650565519360508985384),(761,1148544912532709552),(762,8043753311868068372616),(763,1040457422299570216),(764,77379554359467530467352616),(765,959350843269783592),(766,65289853400915678338400296),(767,69520023849405603923410984),(769,213861857525859),(773,8523364150336396927121),(774,454917993894682649),(775,1130524467044843668),(778,8449568153646620778548),(779,824257148368265256),(780,563017030140862524),(781,9445746396616225120463),(783,129757741613220),(785,77379554359468629978980392),(786,1040457421293019176),(788,7969898769482782023720),(789,8302016736648811298949),(792,69823768090473734640025733),(793,8449437548705657290792),(794,8523224525002375233576),(796,74355727132368820700774440),(797,37936842579973),(798,309511305987302251089151295506),(799,68723436593172),(801,74356354326180272301727784),(812,609123627862609962203474067496),(819,4990042282926429514364092131991689),(820,4685936918815997894663),(821,126458871324768),(823,9445881514500583702732),(824,9445881489759758876712),(829,9445872503453977837761),(833,968384433756512296),(834,8302021240249244057753),(836,1148553160010858686),(837,1108012517094187048),(839,9445872513899807907892),(841,1153060608197230756),(842,76473339781261803480842292),(843,1153047412648288296),(844,1062975419294580776),(851,15101075528),(854,8449622213886123122834),(855,9445881521648483180752),(862,9445881510652963987496),(863,21103705443539299784353635982117109780),(865,3394583745771010686981),(868,74357940746170611524591668),(869,69218825511269059859349636),(873,123158724927584),(876,16980549684),(878,16443547700),(879,16443416628),(888,55010736915379952298672181),(892,382836208453361669),(896,74356907868122318575288452),(897,77078097897519442973646900),(908,127008962699471),(909,1148544913740849359),(917,382838957635182617),(930,1139528917520556215),(934,1148557009576845505),(943,213856219611140),(944,572010484829167686),(945,216055242866692),(946,218254266122244),(948,213858904293420),(949,222652312633348),(951,224851335888900),(953,3350799),(955,3252501),(956,16617114724940539780477124055878795285),(957,3350805),(959,436900845800595473),(960,1153060608666992819),(963,3318043),(964,1819524072808636460),(965,3318049),(966,127008023109798),(969,3252517),(973,3252519),(974,7932928714642998607924),(977,217707194990636),(979,222105241501740),(980,224854020571180),(982,14456672959355533238530143528209760260),(984,562985690569449504),(985,123709488177345),(986,220458121805900),(989,3187007),(997,3219781),(998,3252549),(999,3318085),(1001,3252551),(1002,3285319),(1003,126459139588160),(1005,222657145061452),(1006,14647120165776485146642),(1007,217709342736460),(1008,15436906696),(1009,15052948535398095282194),(1010,218259904036963),(1011,3320778767723590647824),(1012,3318097),(1013,224307217989731),(1014,572025878663061551),(1015,9408852909568586064073),(1016,3252585),(1017,4021822604766240997454),(1019,3318109),(1022,3318111),(1023,9445872477611964604468),(1024,4686036001306805198930),(1025,69823436044574059461533828),(1026,14631444681),(1027,14942322109752514502662),(1028,1026935627428962436),(1029,1040455222470844551),(1030,130304812507261),(1031,4612122914325856264217),(1032,959377234770149510),(1037,123315045737117300424278060),(1042,391851654649405462),(1043,138542827675701),(1044,15302459433),(1045,18135842856281024290144260),(1046,18135842856281025699545094),(1053,8522967772538641850423),(1055,29139474259987),(1061,436896997912944672),(1062,1139534415682797773),(1085,1062976521022120100),(1087,628943061641223229214865694773),(1088,309514329667076999896604573728),(1089,9408979023552426205397),(1091,2535541388028047405901083754987552),(1092,563017030140936269),(1093,53332153114644),(1097,26297272838392929149165572),(1098,1751935993403334700),(1100,1103486374659940518),(1101,292763115857379348),(1102,463922444504342535),(1103,9445881518898026217662),(1104,9445669784289161216062),(1105,328793011045695495),(1151,1139537709519003701),(1152,463924093772251215),(1154,69827377741886),(1155,51682885672982),(1156,563009333223923780),(1157,69825297276990),(1158,382838957366747161),(1160,130857387319462),(1163,67624126308374),(1166,17593863946245),(1167,34088551882774),(1168,125357748912192),(1169,53332421566486),(1170,9408839395470833500310),(1171,1148536666665402521),(1172,69827377725500),(1173,10268893316),(1175,1139536613296578748),(1176,126457260597391),(1177,414377898989232148),(1178,1067469668241670228),(1180,8302007711854148894856),(1181,48854727042712331440346837525182193668),(1182,7969862735735947444360),(1183,1842001386330562566),(1185,4649007398023202455628),(1189,977365238222061640),(1190,977365238222078024),(1191,1148519072331514009),(1192,1148519072331612310),(1195,833201119059836952),(1198,8523368657784919367830),(1200,30240126828564),(1205,69827377872958),(1206,9445881522748867313852),(1207,999917878962102407),(1208,17531453724441157293981700),(1210,126459139850336),(1211,116556621946973),(1214,3172948079714691497988),(1216,106115288473640),(1217,101715093749800),(1218,106115557081140),(1219,9408979005958091751510),(1221,8522967772538641825847),(1222,1153060608197492924),(1223,1148544913069760644),(1224,972894631259349128),(1225,3320765255823988736044),(1227,1639370194458026028),(1228,959370087072161844),(1231,139101174472756),(1233,9445881489759491457177),(1235,990910129816936500),(1237,123708011642932),(1238,40546078795680418987346233165788381236),(1239,68727664648261),(1241,972890232944377992),(1243,9076770979996205916295),(1244,571992890495336480),(1246,14295203927),(1247,140200551833772),(1248,9297843613625530097688),(1251,8449622213886123122823),(1252,123709488152729),(1253,69825498669118),(1254,139101174431904),(1256,2089231806845254059076751081005060),(1257,9002839860471583375411),(1259,139103590424753),(1260,8214690355266556165292223898001429),(1263,8523251542751781896337),(1264,2072663),(1265,1144045712428294318),(1266,73752518749803148616515732),(1270,8523220012053610373207),(1271,30528956027997583424299028),(1272,4381475898375874837300598340198453),(1273,100615582834820),(1275,74357940935342691024519315),(1278,571992890495352870),(1279,7969822186295728988181),(1281,314462765019847561098163421208),(1282,247607655226182268162763169796),(1283,4686036000755103023164),(1284,4095636601008770613294),(1285,32989308690452),(1286,423386197420032007),(1287,9445881522749001547998),(1289,139100905914420),(1290,32989040255012),(1291,30226466255621554296102916),(1294,34088551882790),(1295,74357940746170611323273268),(1296,232759024621528839717696741380),(1298,100617327853740),(1299,51682885673030),(1300,69827377856604),(1301,571992890495377446),(1303,9445804942310728138925),(1305,8523260553794293334068),(1306,140204578291884),(1307,4685909891719534927897),(1308,454914145604223049),(1309,571995401465826033167269027893),(1310,67626139820052),(1312,9445602263833211363488),(1314,74357940935341591244529842),(1315,563000535318700052),(1316,563017027993190445),(1318,8781690611767021191318),(1319,8412616117598292582454),(1320,8523368657784918974599),(1321,14905766384429181534240),(1323,74355948497810652302508182),(1324,1031448023216103557),(1326,9002857885867558862900),(1329,382836208453320729),(1330,1026930671908069381),(1331,140203236565127),(1332,4612100396326712680473),(1334,69825095983126),(1336,9408969986663806828596),(1337,68725651431484),(1338,563000536661000252),(1340,382835108740366361),(1341,562979093835259945),(1344,105559626096665),(1347,1638441),(1349,1148553160883396798),(1350,122602056810528),(1352,247720521641435143),(1353,7121298999747529801873),(1356,105007051751446),(1357,38387896237737305700835372),(1358,30240126844950),(1362,247727118711201797),(1364,571992889958408224),(1365,75566940623001156706558099),(1366,1148553160883421371),(1367,8523260544995784310824),(1369,999887088206897294),(1370,999917329071923353),(1371,623995531359238163929127616564),(1372,140753461944496),(1374,15053106167432971141196),(1377,37479061866044756433608726),(1378,77077544251979760252846246),(1379,1040455223679312073),(1380,972895730301067411),(1381,968379483134885942),(1382,4021840607618468773892),(1383,37782510914153016134656053),(1384,631423777755140872551546732710),(1387,7969822193993922060423),(1389,1148524020200898612),(1390,77380587521266241387438240),(1391,140204578554060),(1392,9445746394417134698656),(1393,1153045214095122592),(1395,7969822190145161576581),(1397,1153027620096901265),(1399,139103724937380),(1401,131400163344478),(1402,121504558719036),(1403,8523368657784919367833),(1408,15436677161),(1409,16980295893),(1413,1022420481855488052),(1414,1022418281489924148),(1415,968391031027605556),(1417,38386936975519726260879436),(1419,1139528367697477686),(1422,1148541614467752086),(1423,139103053717710),(1425,88859811125191751070040070),(1429,309510701745762383706624155669),(1430,9335151509363249086587),(1431,118211393167513),(1434,140204712960188),(1435,1013428676904665224),(1436,9445746381770670342316),(1437,4686035998007666155573),(1438,1099004218328064201),(1439,139101174472878),(1441,8523395679932775022742),(1442,869295895434543257),(1443,8523409190730717003911),(1445,106115288719412),(1446,1153061707843354796),(1447,4361215774716056541024262223462453),(1450,1031444175731146949),(1451,562985691240636436),(1452,1153052361860325581),(1453,8522967767039607234585),(1454,1787975784867209222),(1455,15101231191),(1456,32989040254996),(1459,117108257235078),(1460,15101247700),(1461,50583239294995),(1462,67103426606785558249357454),(1464,119860794851527),(1465,139653279187070),(1466,125357748830262),(1468,314474553005986137548154847276),(1469,117112149426308),(1470,69826370822199),(1471,138553767559292),(1472,563009333559468052),(1476,8449622216635707891860),(1477,51682885427219),(1478,29319882602904070756810756),(1479,9076766467046702309459),(1480,382843355748802580),(1481,563000534983155732),(1482,30830818381368988665061396),(1483,563017027187785773),(1484,1787959290313760772),(1486,7047219239441146486809),(1487,2287643990609495269397),(1489,15089819488501457166344),(1490,47832917008403),(1491,34088551653395),(1493,572010485097603104),(1494,140204712845502),(1495,140204712845364),(1496,391851654649405465),(1497,990910679572848773),(1498,8191327264457341583492),(1499,1040453574210543748),(1500,1144038014773264510),(1503,1139544860908855470),(1505,74357239914028594380767382),(1506,69822679752751),(1507,391843407506776071),(1513,562985691106353184),(1514,563003285440167968),(1515,2361457992901419450412),(1516,4648867771589467684908),(1517,4648867771589669011500),(1518,9335043411426850447508),(1519,441397847553171511),(1521,855785096552194183),(1523,9408965508355497582782),(1525,69825296998447),(1526,9408979023550479794228),(1527,130300651741276),(1529,1148536114761842854),(1530,8523395679932775022793),(1531,981902929958609095),(1533,1035951623716372582),(1534,1824004580007124998),(1535,1148557009174118615),(1537,1148557008100319422),(1538,69219305198682468769243342),(1539,118209782145156),(1540,118210453495860),(1541,68725651152941),(1542,68725651284027),(1543,1004420927289540672),(1544,382828510462550021),(1545,30528771529027799841030148),(1546,1135029716073300092),(1548,8449599695888791928980),(1549,490925348289355796),(1551,67625804152854),(1552,1148556456263917743),(1553,69825297080375),(1554,69825297129531),(1555,571987392802971689),(1556,141295700901952),(1557,1148544913472233662),(1558,1071983720276877513),(1559,1148544913740849353),(1560,572025875709927444),(1561,7969961819877632319636),(1562,572024229395554336),(1563,572025876515348512),(1564,1004420926618452022),(1565,108312969494662),(1566,14631419981),(1567,1148555359436914878),(1568,1040449725718405270),(1570,117107988676660),(1571,17114456257),(1572,8191327264457543008388),(1573,1148524020133584948),(1574,572024229395554366),(1578,17248559230),(1580,68725181653069),(1581,4021840617514677665836),(1582,4021840617514879008812),(1583,4095636594410358423596),(1584,1867817),(1585,563003286044188704),(1588,68725584339004),(1589,140204176105638),(1590,1819489987478298665),(1592,127008761110703),(1594,4021845122214286106644),(1595,314474552378742799696000426028),(1596,9408879931166014644374),(1598,9372080965826292457557),(1602,12819292332),(1603,9335151509363249086651),(1604,1148553159809441964),(1605,1153027620231151761),(1606,140203236368577),(1607,1040453574143418569),(1608,8523409190181431484552),(1609,604183655912936430039030988932),(1612,1153060608197230779),(1614,222852783929048800919285923860),(1615,9371513496330056687701),(1617,77380661402830224773333190),(1619,1824027674583752780),(1620,1783495277937418316),(1621,1004420927826411592),(1622,8523287566048020906046),(1623,14967038156),(1624,631424986976031819071848169606),(1626,127008962355252),(1627,8523364153085175996551),(1629,968391031362986036),(1630,968358592548855860),(1631,84122639843380),(1634,7859141735599247138868),(1635,68916741666351189388239046),(1638,38387453493360987906490416),(1639,1148556458747240655),(1643,1067478469435760772),(1644,896260311211343880),(1647,1867879),(1648,1884388),(1649,68726255427661),(1650,77380587606836832525320352),(1651,463906499438460975),(1653,1884261),(1654,454914145603756037),(1655,563017030878896181),(1656,123709890928846),(1657,562985691240636452),(1659,74356059178275094559817878),(1662,65289927187891973176582196),(1663,122609976590540),(1664,9335178535360133865692),(1666,328784215422476295),(1668,116558232870965),(1669,9445746394417000456352),(1679,1139537705760907317),(1680,1031424930250530868),(1683,30225949719762040749342724),(1684,8264825944947502260245),(1688,1099008066954502308),(1690,12282159236),(1693,101553347930352102320373776),(1697,9076811514592278274198),(1700,454914145604149268),(1701,563003285842878496),(1702,563000535318634528),(1704,9445881507353758081184),(1705,52232909922324),(1707,138553901777020),(1709,74659618924862195027443764),(1710,436884899660742676),(1711,549493036112338997),(1712,1153061707239112879),(1713,3209981195393813356548),(1714,9445746397716005183689),(1716,1108012517094449353),(1719,1153061709118496990),(1720,140202162692249),(1721,1071983720075550921),(1724,8523368657784918950023),(1725,1031448572971753524),(1728,53332421533776),(1729,684630166488514613),(1733,1148544913673625776),(1734,1040457422299799716),(1736,9076770979996205965462),(1737,4685909894469454929945),(1739,9002984002601856114836),(1740,436884902143926289),(1741,572025878461554743),(1742,8449622214436684669076),(1745,4612068860133533720601),(1746,9076838537839242788999),(1747,247720521171632135),(1748,436889297707253777),(1750,4686035998007800373303),(1752,563003285440143392),(1753,1139528917520589001),(1755,7121289990348714901657),(1756,7969961826475842797703),(1761,14646962506250126950404),(1764,1153034218039017645),(1765,46733271146501),(1766,38385424153325907137044505),(1767,1153047412446986404),(1768,238718270792998917),(1769,571992890830938160),(1771,126457260458038),(1772,1071983719337238694),(1774,571992890495352854),(1775,571992890495377430),(1777,1040449724912705683),(1778,1153061706232570032),(1779,1099008066954502340),(1780,4685756755037546512428),(1782,1148536666665304217),(1783,9076653868809882615860),(1787,1108005919353659542),(1789,1013428676904648840),(1795,9408879935014238273736),(1797,1638501),(1798,140204712960220),(1801,210474894029341685010047090692),(1804,7969880750134456926341),(1805,1148555359436914881),(1806,9335178535360133562461),(1809,572024230267854903),(1810,563017029805154349),(1812,4612122903329531928601),(1817,950363987329343654),(1818,8523251547150365376678),(1819,47834460635158),(1822,110511187443849),(1823,140203236311206),(1825,140204712845519),(1828,563003285440069692),(1831,123709689569481),(1832,13503588686185123004494),(1834,855785096552431769),(1836,563017029805056045),(1837,16617114660564635238629881849370001412),(1838,563000534513369133),(1839,391858251249369095),(1845,1148544913942175945),(1848,3006759),(1850,140204712976574),(1852,73752924623208216073109653),(1854,572025879535558743),(1858,3468379737510098706453),(1863,9445602264933327044669),(1865,1139534415213011140),(1866,968375087236694163),(1870,436884902009765913),(1874,8523364151435908554902),(1876,15436906537),(1878,454893802491289620),(1880,1837521980522930254),(1881,4685909879623900274705),(1883,454892702778163205),(1884,8523364153085176357047),(1885,7969961819877632319624),(1891,33539064520742),(1893,391843405828882440),(1896,139103322218702),(1902,31133160660864922755940356),(1904,604181237950603220591673122964),(1907,47832447107091),(1908,563017029335531597),(1909,84023517582450822507331602),(1911,423386197419933721),(1913,1139536614907412644),(1914,140202699505868),(1915,17114587340),(1918,1040455223477985427),(1920,572017629976780822),(1922,38386900045993434027507756),(1924,1022438075987951764),(1925,30829305680793252013326340),(1926,126459139506230),(1930,117112150016204),(1931,572017632325853246),(1932,1153060608801349833),(1934,999917878961954963),(1936,454892702778335252),(1938,116551789518869),(1939,954796109908557849),(1943,549710667369995835210221011076),(1947,572004986935435337),(1949,454899300049502253),(1951,1783478785128718412),(1952,1648378493358686257),(1956,990909029500002437),(1958,391847256133115929),(1959,563003285440184340),(1961,963883583378350217),(1962,1108016365720846471),(1966,125907840344228),(1968,382835107062530056),(1972,139100905013300),(1983,4685909891719199383577),(1984,572008833883758630),(1985,1139534415213011077),(1987,8302007711856162185352),(1988,8301940157861751627912),(1999,436884902143983641),(2000,30225285519868054475153412),(2001,68726725238869),(2003,9408695262688422813719),(2006,17249050688),(2007,4612122914324849532953),(2008,69827377856572),(2013,1040455223410622617),(2015,454910297112125460),(2016,572010484829118496),(2021,572024229798355023),(2023,3726625148993857298457),(2024,68725584339012),(2030,68726724976693),(2034,391843405828792327),(2037,4575080794195117850668),(2038,1787976884513071108),(2042,105014568083509),(2044,391835709247488007),(2048,572025877991931983),(2050,13503588675189469765710),(2055,563017030409134125),(2063,68726725025851),(2068,65288783485251954930679940),(2069,4095641094161963606038),(2072,55617340012335922936791142),(2074,454899300049461268),(2076,1013428676904665284),(2077,1148541615004565708),(2078,1139536614907257008),(2082,125357211066432),(2094,140203236565190),(2095,123709689569486),(2102,247613700556333164107648778244),(2103,68726725247027),(2106,65803398109453214013232656589188038662),(2110,141304223498304),(2111,1153061709118496958),(2112,140203236565158),(2115,10810242428942808555524),(2124,1819489987813892140),(2125,237713202851774116047855476780),(2126,68726724984883),(2130,9408879910273146044582),(2131,391858251249393671),(2132,15089828512194930057237),(2135,12953329760),(2141,83569393803297),(2151,563009333223759925),(2153,2028401911310838193864330094723078),(2157,563000534983155748),(2163,8412399899736201928725),(2166,10805780496),(2177,105007051874342),(2178,9408979015304477073461),(2179,9445881514500113817783),(2182,4575080794195117850661),(2183,3136266277794537988117),(2191,10847144930335655264275),(2197,1842018978516606982),(2209,2361467000100808409132),(2211,7969822202790015082632),(2212,292756517445337105),(2213,722987208043732520057752944644),(2216,8302007711856162185364),(2226,4685909891720541560857),(2234,12483657775),(2237,9445746381770670342309),(2246,135805055565988),(2252,4648867771589668995111),(2263,722987208486467894123423760388),(2264,140204712976577),(2265,1040432130780610710),(2266,4575080795294830805029),(2268,19647295310230786880356356),(2276,454910297111830548),(2277,1148557009107083447),(2281,1148544913941913775),(2288,4949474988141278994586920310456453),(2292,4685864843627626668057),(2296,125359358738473),(2297,139103590695076),(2301,328798508603834385),(2311,1884201),(2313,4685909891720541315093),(2322,139653413634174)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2723809 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x150406280c712e9 0x46ba062c4cf010a 0x8fc56640c7a10e 0x15e400f80c6874f) (w 0x1394063c5010a06 0x36c225810f14f2 0x190409e81370066 0x17441d48c0311f2)) (q (w 0x21240c480dd1f5e 0x230a1f7c8670a36 0x1f5c428843b0422 0xe9c5c843ef87de) (w 0xd3c14b8dcb059e 0x17441d48c0311de 0x23b445e8d290c82 0x133c218886707de))) (q (q (w 0x1dac52943a7818a 0x14c01980fd079e 0x4f409b889b034a 0x62406e8aa514c6) (w 0xc8617283211092 0x21a21f7c57b0491 0x3141d388710642 0x9963a58264818b)) (q (w 0x12541a780e510cd 0x209c5b040e584ca 0x99443b432184ca 0x60c08d8b4e84cb) (w 0x99443a82e508e6 0x39419080d101be 0x21da072c4cf018a 0x3b42190c8491b46)))) (q (q (q (w 0x1a5c12843a79c86 0x994534884f095a 0x1d3c6b2857109aa 0x35941d383210b7a) (w 0x3142de80e50e9e 0x3164368869099e 0x39631f859d052d 0x121c0bf857b0955)) (q (w 0x240423b8a1684a3 0x138414884110a96 0x238a132c86f090e 0xd3c2438877166a) (w 0x10c41324321868a 0x99632083211b96 0x23e410784fd11e5 0x133c4388265086a))) (q (q (w 0x21a40628b69018a 0x2f4c2ec8e5c818b 0xe9e32a90ce84cb 0x2882062c0c510d9) (w 0x6c154877904ca 0xbfa132cb5719e6 0x88c2f742ff836e 0x2cbc08d8ded124e)) (q (w 0x88e1d285410dc6 0x35ec007812b0889 0x1b3c36882b9081e 0x3f4400e845e888b) (w 0x353424689430406 0x117e4078c631b62 0xf8c22283df011d 0x23e37184550dba))))) (q (q (q (q (w 0x18741ef86cf0419 0x194c106c6dd0c3e 0x11160628bae87c7 0x31426782231091) (w 0x174404788708447 0x6242bd845e88e7 0x10c4396847312ea 0x133c43b8ceb0a36)) (q (w 0x9ec02983ce88bf 0x3441ddc3bb027a 0x11541608633068a 0x2ebc22f4473861a) (w 0x23a111c0c50446 0x3d3a047c72d181e 0x1f5a22fc57b14e6 0x88c45e88c3011e))) (q (q (w 0x23e06284cf175e 0x166c34481711bed 0x354413882991b92 0x16f4371874f1aca) (w 0x23c22284cf0a7a 0x29d41ef8268811f 0x9a632088e28447 0x1044445801d0459)) (q (w 0x9a447244458522 0x12564ba8f0d088a 0xa44631848d03b1 0x15ec0c4880f09c2) (w 0x9fa0ecc8ad1156 0xa341e744e58312 0x10d40f582688ac3 0xd1411141eb8162)))) (q (q (q (w 0xc8c29082b705b6 0x21443883a5079e 0x9a636e845510ee 0x9fe42c827f109d) (w 0x9fc0ec84e510e1 0x115436e826902ca 0x125443b84310c12 0xd1412841d98862)) (q (w 0xb04239885910ae 0x764670800d027e 0x23c06284cf03d6 0x21b40478b6910d2) (w 0xbf40bb8218811f 0x45402785fe818b 0x4fe1a283e2809f 0x7661658fa7026d))) (q (q (w 0xebc42789571345 0x7ae04787510542 0x73c4b089ff05dd 0x15041e78221034a) (w 0xa8442482a9010a 0x9464c088488433 0x23c26781eb0432 0xe747478ace83d7)) (q (w 0x21bc24389a310b2 0x10c40f5886704a2 0x23c3a882a1099e 0x16e46e4846a83d7) (w 0x1d446f2839d04e2 0x23c15084cf0dc6 0x48c05f83708433 0x7ac06e821910de)))))) (q (q (q (q (q (w 0x15bc090824e817f 0x212418886e5010a 0x50c23741eb8542 0x15bc1e78c3b0496) (w 0xe5c1ed83d5010a 0x50e18882a10ea2 0x167c25886971911 0x21643a8817f17aa)) (q (w 0x10bc43b8143095a 0xf546f281eb10de 0x1b940bc8391099e 0x1d441cb83db0306) (w 0x23c05f83110542 0x50c06e81d88287 0x5e41ed83450306 0x2fc37283970622))) (q (q (w 0x1a9c04787510542 0x21b404784cf0862 0x6842988b36817f 0x19c20a1c0850a92) (w 0x2ae477a41798ea2 0x2614610867d1ac2 0x7664cf87511bca 0x23c05f82a102f2)) (q (w 0x1b34049408f899e 0x357a049c71b0846 0x1dbc2ad892509be 0xc7c4f780fb0202) (w 0x37439681891aba 0x46008898e817f 0x18e20bcc48710dd 0x79c0908315024e)))) (q (q (q (w 0x10020f5c60504ea 0x7a420e848f07ee 0x472406342198566 0x90c4df8ac4818f) (w 0x21418a84f70442 0x8c4706424f83ce 0x21dc27e887084a3 0x1422134c08f04a2)) (q (w 0xd0a138c1e71222 0x19d443b827f8e92 0xc6c53a42fd811e 0xc7e38488ad149e) (w 0x21220d1c1a30549 0xd3c0d1831f04e2 0x23c33a826905fa 0x30e450742698a36))) (q (q (w 0x9c639688b30e92 0x1d248e5839b12d9 0x2fca17ec6750dc2 0x1b8413881e71222) (w 0x305405f42718cea 0xbec306827f11de 0x1cb4138890d0022 0x21c2008c6750c4e)) (q (w 0x4c42a980111f5e 0x34c2008c08f04d2 0x1adc51a81bb0cbe 0xbac1b98c0f17ce) (w 0x1a2c0e78aaf0552 0x1b8439686052102 0xa7205fc08f0cea 0x9a639688c31852))))) (q (q (q (q (w 0x4445b80bf2089 0x2fe13f88b28023 0x2a7460a80fb18f1 0x73c39680bf04fe) (w 0x19d40088dd903ce 0xb8c45640bf811e 0x2b3c486885884e3 0x10c405f834f04e2)) (q (w 0x16c433a8dd903ce 0x9a205fc08f0022 0x22f455780dd07de 0x37642d880bf10a2) (w 0x23c33a80110862 0x232412881408023 0x2fe047848710ee 0xe8404485210c69))) (q (q (w 0xc545268e350226 0x9a633a81e71222 0x9a4429864b21cd 0x15ec52384fd063e) (w 0x2fc1a7808f1f5e 0x434c72e8a0484e3 0x37c2708e5f0c96 0xaa46798acf01ae)) (q (w 0x13f41388a470346 0xd3c4388faf0af6 0xbf205fc011017e 0x3bd20d1c1e718d6) (w 0x68c45591050832 0x21dc3a48a0f1e32 0x23c33a86e1090e 0x93c10790e68347)))) (q (q (q (w 0x15ec27e8a470de2 0x68c1a78871159e 0x4404780bf0862 0x39743b7881a817f) (w 0x38dc1f283e1020e 0x122415490a709fe 0x42047038407155e 0x22dc32588bf20ba)) (q (w 0x21420d1c8bb09c2 0x22ec452824f0246 0x230c45e857b0346 0x23c00880bf0152) (w 0x19441f39074849f 0x42a45ae87d91026 0x93c85384ff0492 0x13842bd81a30862))) (q (q (w 0x22f405488bb1186 0x23c3138011017e 0x1abc38d905e8023 0x1d3c2de8d6f0d8e) (w 0x4411d80bf84ee 0x4440444011811e 0x11aa0a8c15102ae 0x19d43a883fb022e)) (q (w 0x68e06e8b80822f 0x1774376859f1c35 0x194c43b857b0e1e 0x17cc34e91b10962) (w 0xa843a8867510e2 0x1af2127c011011e 0x23c008824f0ea6 0x194c1ef89088023))))))) (q (q (q (q (q (q (w 0x115436e861d0c42 0x1d4337424f8c0a 0xb7a03ace430e92 0x1a2c73c8233056e) (w 0x181465a84550dba 0x6f432c8a5c84e3 0x4bc31b800f0d72 0xad418681e71d2a)) (q (w 0x23c370867510ce 0x1f4007427f8022 0x28c1dc407380e6 0x118c3ed8ba32132) (w 0x28e25d8189096a 0xa761aa87930f71 0x21da171c6e11945 0xc7e370867500ea))) (q (q (w 0x1b8434586c70ba9 0xb641a284aa8687 0x3cbc1c481490bbe 0xbfc0f0807f00f2) (w 0xd0c2908233036e 0x46c2e88093155a 0x1b8433a857b074a 0x3e7c51a858880ff)) (q (w 0x1a7c13d8299051a 0x12344a18fa30ca6 0x177c6d884b10b3e 0x19d43968189101e) (w 0x1fc13c40938af6 0x2a6203fc57b049e 0x174463c81d301f6 0x1fc6ec8c2f039e)))) (q (q (q (w 0xc7c33a851b0126 0x23c13f801110d2 0xa340f1822080ff 0x1fe03f88708127) (w 0x79c852414982f2 0x8b2110c2b5061a 0x219a116cd631246 0x886008808f0442)) (q (w 0x224a0a0c1411191 0x222c532822d0866 0x15ec12781410822 0x10c4222886e845b) (w 0x1fc0088221045a 0x1fe4388149011e 0x1d4433a8ab9022d 0x12c45ea41498542))) (q (q (w 0x2fb42f9818310ee 0xc5c150887115b6 0x4404786e100fe 0x1b409580508023) (w 0x2da2028c42903d2 0x21b4008808f017e 0x10b444a87748023 0x16002801b01c6)) (q (w 0x447c3b2406d835e 0x1484517407f8f36 0x17145568b4d05c6 0x1d3c13b86750dc2) (w 0x35e06b8b6a81c7 0x4ae43a86490021 0x18620d7c1fd12c1 0x1e8a0f4c34b0de6))))) (q (q (q (q (w 0x7f606b876504ce 0x8ca110c6050725 0xadc522422d8e06 0x9fe00683b8849f) (w 0x21da171c3eb0a05 0x39d446842ff930e 0xc7e008864f1602 0x19347548e7511e9)) (q (w 0x2eb443b43558022 0x121c1b9839190de 0x39ac10888f88727 0x44324831f06aa) (w 0x232c73588ea8423 0x69c3278acc872f 0x13fc86d820f0a96 0x15ec5c980df14e6))) (q (q (w 0x39ac45741a7869e 0x3974566854a8737 0xe4c0d380108743 0xe6c45841a790e2) (w 0x934754439b914e 0x113a126c64910ba 0x181436e8a8b0832 0x22bc370867520ba)) (q (w 0x193c32688b1114e 0x4aa1edc0110c92 0x441b983db08a6 0x39ac45b41a7834e) (w 0x37ba1f0c43d117e 0xf8443a43e38242 0x219c324864f0c9a 0xf9e0d383e18022)))) (q (q (q (w 0xfbe0b58a331181 0x15c16391990411 0x1aac0c6871514f6 0xfac0c58db108ee) (w 0x222c20880df16ba 0x1934327857b0246 0x15c1f783da80af 0x1f0c3df87cb0f16)) (q (w 0x193c32683850f7a 0x1cb41f3886f0c92 0x69c1c983730022 0x2eb447c405790e2) (w 0x192418f83551cd6 0x13e20c6c3730022 0x83c2a58e4914f6 0x1c520d3c34f0552))) (q (q (w 0xe162bd8e49132e 0x36c42ef80c30bc5 0x1ea440a83850762 0x15ec1bc8375112a) (w 0x30fc6ec8caa8187 0xbbc0e788750cea 0x3a7439680e1016a 0x11dc1f587d10ef6)) (q (w 0x1c5435586ed003a 0xd44712845f1c92 0x1924327864d0186 0xdcc0c6857b034e) (w 0x15c1bc83750022 0x238a0bcc179031b 0x12440e788e52102 0x1dec07080b505de)))))) (q (q (q (q (q (w 0x11dc50b83eb0fa2 0x1c5435586a9003a 0x3a7422f8e4918d2 0x193406183511c4a) (w 0x15ec0d386490c9e 0xdd41bc818d02f2 0x21ba061c0570022 0xdcc06184870422)) (q (w 0x374034824881c3 0x35c37c803312fa 0x2b3c163824880d3 0x2a7403482090c9e) (w 0x7a406b8a7b12e2 0x1a62bd86f90552 0x2e020bcc29d0369 0xbba0c6c57b18ea))) (q (q (w 0x16ca05ac2b1016a 0x69e1f5845d18b2 0x392438a801d1599 0x5e20dac57b08be) (w 0x2b3428241798c9a 0x25f20f4c57b1702 0x41ba09ac033026a 0x384c17784ff159a)) (q (w 0x8240f480b5026a 0x1a42bd919902f2 0x193c32681b50652 0x7c00b8208816b) (w 0x1414009831c802f 0x2d45eb81d1002e 0x1a42bd81b50652 0xe1a009c64d0c9e)))) (q (q (q (w 0x11dc1f587c90f76 0x15ec3968e490e2a 0x5e008864d0c9e 0x1f0c3e587fd034d) (w 0x3e8c48483870f7a 0x15ec39680170482 0x44326864f0a36 0x392200bc225044e)) (q (w 0x242200fc45f003a 0x7c1208b81003a 0x1cb428d8013002e 0x15ec06180570022) (w 0x30fc43a401381c2 0x349c62c85dd0b3e 0x1c3c83786ed178e 0x6d48cc8acd1dce))) (q (q (w 0x19242bd83730e5a 0x104400e864d0c9e 0x2f1a00bc0111116 0x149c0c584150d56) (w 0x1f547f683eb0922 0x1ef43e087bf0f96 0x5c1138225070e 0x1924327864d003a)) (q (w 0x21bc270888b0822 0x1cb406180e10026 0x4e43880570022 0x362a00fc2430391) (w 0x1d3c33a907f04a6 0x1adc232405789aa 0x2fc3a08ea91602 0x1d3c00886e30b7a))))) (q (q (q (q (w 0x15c46440498092 0x1924327804917f6 0x4c00380498022 0x299c137401386e6) (w 0x9043874057a102 0x13f41c840698e26 0x3aa44768f9f049a 0xe6c371851b0026)) (q (w 0x4432786490c9a 0xc7c7358354816b 0x20a42d890e68187 0x15ec32684fd148e) (w 0x2d4061839708a6 0x193c324864d0736 0x94446840b58022 0x1ae417e40e19cd6))) (q (q (w 0x38441488f5185e 0x4d6008864d0c9e 0x19241cd83a90169 0x2d6008864d0c9e) (w 0x121c27e80950771 0x239475488ed1162 0xc841da40958c92 0x5e6008864d0026)) (q (w 0x9fc457805707b5 0x4c05a809502f2 0x2b7a04ac0110c9a 0x323482e907f094a) (w 0x229445787511856 0x30fc376828e816b 0x101c291859f0b4a 0x22fc2bd841120ba)))) (q (q (q (w 0x121c05a843d117a 0x15c45740b589c2 0xa4405a83a902f3 0x21bc008864d0c9e) (w 0x25405ac12b07c2 0x41bc774859c812b 0xbac12a86ab0d62 0x420453381cf03e6)) (q (w 0x318400841a785ca 0x15ec1a881a683a3 0x2cd40e788771d8e 0xd1409581d12102) (w 0x21c43268013076a 0x21da0d3c0950022 0x22fc35c8b2b0e9a 0x420431b8a1512c2))) (q (q (w 0x4c50e81cf03fe 0x69c04a80110c9a 0x74609586750dc2 0xbe445b865d022d) (w 0x193c63086751cd6 0xff417541178022 0x420436e81cf1bce 0xe74623889e83d3)) (q (w 0x7a445f8c8d0ea2 0x121c208857b07be 0x1b840e8811710de 0xb9443881a70256) (w 0x443268013012a 0x19241d488b08027 0x4c00380490022 0x23247279106812b)))))))) (q (q (q (q (q (q (q (w 0x19d405f827702f2 0x44326864f012a 0x4c00380490e9e 0x15e02b88e2812b) (w 0x254172812b017e 0x193400980070092 0x12cc40d40138022 0xecc6d885e31a76)) (q (w 0x1ea43f48815070a 0x15ec60687a70ed2 0x2ff407e8d5c8093 0x9f402440958ed6) (w 0x1262bd8c0b050a 0x74566906f05d5 0x21bc4458411002e 0x5e636a82fc802f))) (q (q (w 0x7ec33083b302dd 0xfec1b9859f08d6 0x390c73a807517fe 0x19d4370827b0e92) (w 0x5be6e187a280eb 0x193c31381350735 0x238a09ac0110c9a 0x4d4455887702f2)) (q (w 0x23d209ac0110c9a 0xbfa03ac0e100ea 0x45a02bc62700ae 0x30c03a8373143a) (w 0x121c09a82e500ae 0x804326864f0256 0x182a02bc0110026 0x1934024407589b2)))) (q (q (q (w 0x2d402b80110026 0x287412c8bda816b 0x30c08b80168187 0xb946058049036a) (w 0x1cb402b857b016a 0x804326864f0256 0x4e43880110026 0x4c32480bf10e9)) (q (w 0x21b4009823b0022 0x9dc5ac846a8023 0x33ca009c6750e9e 0x131200bcb57085a) (w 0x220a024c53b062a 0x115410e40578dc6 0xdcc0e78ad0816b 0x14d407d891f153a))) (q (q (w 0x13b437186810846 0x145ab40c38022 0x21a2002c85119e6 0x30fa070ca8b173a) (w 0x45e06883730c1e 0x3382095cb991539 0x4d626780110042 0x45e5ab81171c51)) (q (w 0x11ec08b84c1116d 0x11ac332869f08fa 0x13ec061800501c2 0x14846b881490c4e) (w 0x2dd402b8b7f046a 0x1b8c55682330bee 0x4d464783430cea 0x8cc2fb82a50022))))) (q (q (q (q (w 0x19d43718343155a 0x160088135191e 0x181465a81e30459 0x1b7c1e380c3a102) (w 0x1b8c09a8c8f000a 0x21c2002c01109da 0x9e40e983731c52 0x420431b88771242)) (q (w 0x19d40a48c8f03ce 0x2ad402b86e3026a 0x301a02bc011000a 0x311450f82df037a) (w 0x4bc18682b50dbe 0x1b8c008800500ae 0x2fc0b882f4800b 0x1d3c0648b1d15c6))) (q (q (w 0x1600886e3000a 0x3aa202bc86b0c9e 0x1402b8c8f0042 0x8463040058022) (w 0x162e8800480af 0x365a05fcb551831 0x1b7c276853b01e2 0x45e042899081c3)) (q (w 0x113209ac34f10d1 0x114403e847d1b06 0x13b420e8c4108ae 0x21e203ec3ed0a72) (w 0x3a540444149800a 0x5e60f3850702e3 0x69e4b0910d16c1 0x19e61b803f00cd)))) (q (q (q (w 0x6d64c081951399 0x1df4282863b0ec5 0xaa401c8eeb02c6 0x35241b041d181ae) (w 0xf3a06bc0d70a0a 0x6d443b41d38376 0x80637381ea83d3 0x1bac49081eb0939)) (q (w 0x18d4012821a8413 0x13742b982a103ce 0x79c25f4211872a 0x74a112c921093a) (w 0x77c3f08cf70542 0x894188863903ce 0x4dc09e80fb00a6 0x94577422781ba))) (q (q (w 0x79c11280511186 0x127456588370876 0x1bac11381871242 0x219c1008848804b) (w 0x57a028c3c7099e 0x57e36a865b0c0a 0x3ebc43b83c7099e 0x824428405180a2)) (q (w 0x79c0b886348403 0x80410882a1099e 0x5c6028895710ce 0x133c0f3812d09b5) (w 0x5c44338025078e 0x1664577402580a2 0x2cec1e384cf10ee 0x8c45df886880a3)))))) (q (q (q (q (q (w 0x181434588770daa 0x24840da8b7e82e3 0x144267817104f2 0x6d615083d282e3) (w 0x6541a283731306 0x24a40e8884910d2 0x524028817112ee 0x9426786e70a36)) (q (w 0xbec19186c280a3 0x6941e3860915de 0x189c0288f2514f2 0x21b401282a9099e) (w 0x14618c8fea804b 0xdec0fd80392371 0x46d41664171984e 0x18fc25441fb8596))) (q (q (w 0x8266428a568403 0x11aa085c3e50215 0x1d5442681690c36 0x22f42bd88c28423) (w 0x2152113c8b9044b 0x31f446f422d9382 0x90e1cc83d88483 0x1b9c6d28591001d)) (q (w 0x16ec602424989da 0xd4c3d1424d8b6a 0x37dc23542518696 0x1ac46e88acc84a7) (w 0x37428085050e1e 0x2f0a137c0dd147a 0x84213cc53d0a66 0x93629b858f049a)))) (q (q (q (w 0x18c20b3c1670941 0x17ec619427d883a 0x188213fc11b127a 0x1aec3668e190382) (w 0x10946c88f1d001e 0x14fc09086eb0b76 0xc540bc41c1862a 0x199414c869e82f3)) (q (w 0x141c0ef82090d0e 0x2cbc08d8085062a 0x1ec2c942098dd6 0x1552142c5951eba) (w 0xa3e2a084c3082e 0xa66007811f1b21 0x2724570832f16e1 0x1adc28c429d832e))) (q (q (w 0xc4403981cc854b 0x18da0e6c557057a 0x32c2158c60503ce 0x18dc488804d0d8e) (w 0x1360f383a91c7e 0x1bbc49487f30e21 0xb3c11f810a858f 0xd3c14b8b911f9e)) (q (w 0x8fe0f391b28217 0x18dc3668ee11e11 0x19d40f38e3f18d6 0x6a416442cd8dca) (w 0x41e15481071846 0x18e20d4c3150acd 0x1ba40f383050c2e 0x2d9c0ab42eb862a))))) (q (q (q (q (w 0x29d410783a085eb 0x15ec52380df069e 0x45442fd9146841f 0xbee2a28315032e) (w 0x1b2a089c1130111 0x1d6c0a142fd9b9e 0xbfe78a85128287 0xc6642e841f11e5)) (q (w 0x3b7218ec57504cd 0x41451b81391246 0x4e62d384e90552 0xc7e46f812311e1) (w 0x20b2190c5a706d1 0x12bc5ca4329867a 0x8a40ee8ec6865f 0x1edc3b183570f32))) (q (q (w 0x8f456182f301fa 0x1e8c0ae812a8453 0xbce01c815c8257 0xdec51589b9178a) (w 0x2e643c243438312 0xccc2d1891f02b6 0x6c37b8c2306fe 0xaa416580d3142a)) (q (w 0x1acc6c084ea82b7 0x6ce0d9878f0c06 0x119a158c6e90561 0xe3c14d4333825a) (w 0xa6e575835d06ca 0x21da1aac43511f1 0x2f641c643579606 0xaa41338e5d0f46)))) (q (q (q (w 0xd8637383ac86bb 0x5c66ef80fd02e1 0x2d8445183530255 0x21d4199886686cb) (w 0x5ba1bcc86906d3 0x26446e416f8c7e 0x1cac7d082ce8133 0xe162c88d3486ff)) (q (w 0xb2a1c6c56510ed 0x1aa47df4391a13a 0x24141e0896a8727 0x12e42204395a286) (w 0x42a0c8c9af0322 0x2bbc475410b81ba 0x8a40c38eb711de 0x2d841548065027a))) (q (q (w 0xe5e4b081a51146 0xe3c2c584c9053d 0x1b5c0cc8c8b19ca 0x1d5c26981998eae) (w 0x20c443b83450542 0xa7e1d78b61072e 0x2cfc1de81e313bd 0x1d5c26981990536)) (q (w 0x9447241998542 0x9446a41e391da 0x29c290429b91ae 0x1447240a788d6) (w 0x524437439791f6 0xe6e0a483568733 0xe8645580051169 0x2421d4c33310d1))))))) (q (q (q (q (q (q (w 0x26e45d3803904ae 0x246154837b1456 0x336212bc29f10cd 0x167c654853508ea) (w 0x1dfc2f180fb1732 0x1940c384bd1b52 0x1b9c0cc883110e2 0x95c06c886709da)) (q (w 0x242032c86910ea 0x192c032886702ca 0x30ec6f3406590ee 0x196c57782bd04ea) (w 0x130449080af0c0a 0x24636b86e70862 0x6942c8840b1081 0x43c059883f001e))) (q (q (w 0x17842cf85350852 0x16c030843f01f6 0x62409e813700a6 0xb9427686e70c96) (w 0x28940654061a3f6 0x18142fb80bf18e2 0x1b5c0f3878d0dce 0x21c403080d1078e)) (q (w 0x21dc3c68091163e 0x10c403281e70666 0x23aa030c86f10ea 0x238a032c8ef02be) (w 0x19401288e702be 0x192c21880610536 0x1bfc290406190ea 0x335c4048d010d4a)))) (q (q (q (w 0x3a4c2c78f83049a 0x10c443786d70eaa 0x16fc77e82488123 0x2444738b7f0a6e) (w 0x8c419c40918862 0x10c443980af8eaa 0x18404888770c96 0x129482e406190ea)) (q (w 0x1d244718d6f1c0e 0x24643c80050df6 0x24447e800511cd 0x1841cb864b0862) (w 0x2460f389ec80c3 0x186327838d00c1 0xf32059c5b7040d 0x30d472886730b46))) (q (q (w 0x6ca05fc6ef096e 0x24a406c80d30bb6 0xaa43778b61142a 0x118480240cb816e) (w 0xd920c3c7dd0aba 0x1acc0c3800301a6 0xd2c128822b0fca 0xaac40e80bf0196)) (q (w 0x1bbc05580b70552 0x2fe2428e508007 0xe32584fb0005 0x298c2bd88a301ad) (w 0x10c4001829b01ba 0xe0308871016e 0x32e1a986571f61 0x35e40f8ca91ca1))))) (q (q (q (q (w 0x21ba001c00310cd 0x18c0c3c8750752 0x6ce325859c8333 0x11e4096823f046a) (w 0xdf41bb8cef1252 0xccc45e834f04b6 0xc0cc88ed11c2 0xe32780610dde)) (q (w 0x5761ec815d2205 0x21a43ad90af15c5 0xd140ae41998bae 0xa84857863f1146) (w 0x21a407f890d0eb6 0x2ac05b85d710da 0xb540cc80610dde 0x219c43780610006))) (q (q (w 0x42a0c3c18702bb 0xcc4436410b8dde 0x30c40d941998216 0x1bbc6778479067a) (w 0x8fa103c34f1252 0x8ae2fb85911a6a 0x160423081ef1535 0x238c80787a90ff2)) (q (w 0x239412d83770456 0x11e4085819911aa 0xd3c6778929067a 0x184377815d030e) (w 0xe32780030bae 0x426c3c5805b0321 0x1dac682803d0b5a 0x29b454e80b30612)))) (q (q (q (w 0x3d3405580d901a6 0xcbc5ca80b7020a 0xc03088670dde 0x30c431f8394807b) (w 0x21d42d385668167 0x27b20aec31110e2 0xb9446088bd155e 0x57601e800302ba)) (q (w 0x21d40f3917b0435 0x21a43ad82a10622 0xf6327803d02ba 0x81a0aec0631159) (w 0xe1447541878c7e 0x79c11a900f2366 0x276447688d70f12 0x24a423c825b00c6))) (q (q (w 0x5743778cef069e 0x42c0c3815da3d2 0x29b479b82c6830f 0x2f4c5cb81330d62) (w 0xddc10389d90f12 0xd3c494847904b6 0x61c2eb86ef19de 0xc01e864f0216)) (q (w 0xf61cc800380c2 0x172c35c86cd13c9 0x70c0a280d10ba6 0x19d43708011172a) (w 0x184026886680c3 0x154443a86e10cea 0xf601e851b0862 0xf4026c0e310e9)))))) (q (q (q (q (q (w 0xe327800310f2 0xf629b858f0421 0x2742030c3471415 0x22ca085c2a919ce) (w 0x306c1c841458102 0x191c001418786a6 0x8f44b040039092 0x162c5df419196c2)) (q (w 0x181432d868b0a9e 0x19ec36b86e70e32 0x2ec6e941998eae 0x2fc22040bb869a) (w 0x1acc591851f0a3a 0x1f94000863b002a 0x258431f87a31cb6 0x1e6488f881d0552))) (q (q (w 0x637780ab0556 0xcf41bb84790365 0x565038fb11252 0x22c44558c2d115d) (w 0x30b442040bf914e 0x6ce41c883d1086 0x14204cc09911ad 0x13d403941ef8cda)) (q (w 0x393c2df852b08b2 0x1074373853d158e 0x8460f38866840f 0x8ae1bd82f31455) (w 0x23ac5638e4f1921 0x2fc15888e3119a 0xac404188cc847b 0x20e05f823d0366)))) (q (q (q (w 0x23b205fc3691595 0x6ce46788c10f66 0x8f66478db3195d 0x81c45e83331159) (w 0x3442b88bdc847f 0x3ec2cf81370bbe 0x31a124cc41191e 0x43c156883f017a)) (q (w 0x22a2063c03301b6 0x6641e342578c4a 0x2f7213ac8b711a2 0x73c068878d163e) (w 0x247c54e838103f6 0x310407d80bf0552 0x6640af88b8817f 0x8a410988728333))) (q (q (w 0x24345318ac30202 0xa7e0cc82a910da 0x21a4002809f10cd 0x11aa05fc0bf053e) (w 0x323c2e785c900fa 0x1aa42ec8af280fb 0x23d42818505185a 0x8a4109863b154a)) (q (w 0x24345318ac30202 0xaa403e88dd01ba 0x2fc46183331166 0x2fe43a800304ea) (w 0x56e1a1834702b5 0x4f2114c25711b1 0x62406e8307018e 0x21ac03e80c790da))))) (q (q (q (q (w 0x21d400180bf02b6 0x19404e88be817f 0x3dc0f78d7280cb 0x141435485710156) (w 0xd1403286110a06 0x66406e890d14c6 0x8fc83e823d0132 0x3ec4ae406590d6)) (q (w 0x140c02984df1ec2 0x393c06e83df1922 0x32456380990792 0x107403288ef0a7a) (w 0x167c656406590d6 0xdec5158a3b039e 0x22b475c80c08133 0x31040648c8f0a72))) (q (q (w 0x2f48e440c1883a 0x4f4019810f107e 0x3de10980dd026e 0x1d5456e862b0809) (w 0x21c429e8ac72072 0x57c43980f70306 0x21dc060841d10da 0x21ac20e80650132)) (q (w 0x1960018875017e 0x52205fc5bf0079 0x1961c6886f00ca 0x3fa060c00310d5) (w 0x19443a819100fa 0x1b3c1b540f78182 0x1fd2087c1e706de 0xfac6a985830f9a)))) (q (q (q (w 0x2e44336873308ea 0x20c35581ad1266 0xb2c16781890452 0x146c43a889b206a) (w 0xdaa041c34d0506 0x22a41088f3b054e 0xde404180dd0452 0x30420e823500fa)) (q (w 0x3dc001806510ea 0x20c08783a08107 0x8d4060841d01ee 0x19603288750a36) (w 0x20e1aa88ff10dd 0x474c119406580ca 0x79c18881cd066e 0x196032887681ef))) (q (q (w 0x43e1548dd102e1 0x56e15981cf1b99 0x3f46118b8f20d9 0x23645618feb01f6) (w 0x25846d382cb02b6 0x107437380031d5a 0x8f41548dd1184e 0x19443a823d01fe)) (q (w 0x524032810f0182 0x2f742e78b1e81fb 0x34443580ff191e 0x3f443a80030322) (w 0x43e3a2886681fb 0x21a40028003013d 0x624124415b90ce 0x16120afc0c910e2))))))))) (q (q (q (q (q (q (q (q (w 0x178423885df05c6 0x3e7c35986f50e5e 0x2f479082050fd6 0xcc0be82ad107e) (w 0xd6c02f8137027a 0x62417b87f70f9e 0x56c0af800301fe 0x3f443a80c100ca)) (q (w 0x1dc096827880bf 0x107429e8ac903e2 0xd848a488711062 0x57c02f8f2510ce) (w 0x3040ad83af064e 0x52407e806510ea 0x17e43b808310ee 0x41454e81af1d95))) (q (q (w 0x21ac0108cde80cb 0x20e087886a80ef 0x306001807700bd 0x21cc1098b8d1825) (w 0x3134497862d0d66 0x14437b8ec70072 0x6440d381fb068a 0x21b407f8f2710d2)) (q (w 0x30402f82a904be 0x1443c800310d6 0x1464f0886f02b6 0x2ec1db83470215) (w 0x2a9443c837b1bbe 0x20c060c0050312 0x31c001805f00a2 0x17c02880c10a36)))) (q (q (q (w 0x121c46340518006 0x14410540839192 0x306008832a80a3 0x146028864900bd) (w 0x374225914b14f1 0x142c05e84ee818f 0x1e3c3ca875f0f9e 0x235a05ec0dd018e)) (q (w 0x2fc43640c78cd6 0x17c0288627018e 0x36c01980bc817f 0xce06e8137027a) (w 0x1d5426a85ed048d 0x60c438886b0a7a 0x14405f80dd0066 0xce02f86410006))) (q (q (w 0x14401980d506c5 0x21e2019c05f0c92 0xcc43b40518022 0x21d403e886e8067) (w 0x2e6401a8a9c80bf 0x94431f812b02de 0x3adc328403596c2 0xc12880350fe2)) (q (w 0x2ac5b082a91862 0x21aa01ac0330dde 0x21ba02fc00300be 0x3fa01ac03506f2) (w 0x3f0201ac03500be 0x17e2d384431d0a 0x17c504831d00b1 0x39f448288890402))))) (q (q (q (q (w 0xd419785a70fda 0xcc03180330dde 0x232400288d2806b 0x1f601a839880b3) (w 0x283409d85d906b9 0x2a7412e8f0b1fca 0x3d3408280d901a6 0x363205ec2a9172a)) (q (w 0x21a407b81cd0376 0x2f4435887910ce 0xcc01a807d10ea 0x4446f40bd8006) (w 0x1f409180bd017f 0x34c3d640bd806a 0xd3c5ca8aa506ea 0x31e0c48bd31c52))) (q (q (w 0x19d434f847b1ded 0x234c28882a5187e 0x34e32988cf0aa2 0x21d443c82cd10cd) (w 0x344133857101a6 0x146c1b98fdd0c7e 0x38a412c838b0bae 0x9ec063818917a6)) (q (w 0xc05e834f1d3a 0xd403e8123017e 0xc03b80358066 0x3d40c684e280fb) (w 0x21b44bb8f4f0346 0x1bbc7e580ff1862 0xe6401a807d0066 0x9442ba892880fb)))) (q (q (q (w 0x36449f876508c6 0x241444481390402 0x1fb42d3806309d2 0x18e37786691f96) (w 0x2fa05ec57d1579 0x1de091806300ee 0xca063c1d71cb1 0xd403e800300ee)) (q (w 0x21c43538868806b 0x105203bc0350006 0x139c53685230206 0x1e2203ec4610b56) (w 0x21cc12d89d9201e 0x11e42b886ef1712 0x3441a789291f62 0x21ac003886d01a7))) (q (q (w 0x1fe403e858081ab 0x1840c387a90fb2 0x11e419e800701aa 0x3561a789291f62) (w 0x2a6a06cc0dd02b9 0xb2c78286b12002 0x96c1bb80d9030e 0x3ec423c833d0dde)) (q (w 0x35606a834f1252 0x21c4026c04d10f1 0xcc01a807701aa 0x2e2466f40d58006) (w 0x1e2206cc0d10ae2 0x29b4482813317a6 0x7dc16389d90b56 0xd3c4948fb108f2)))))) (q (q (q (q (q (w 0x227441540db800e 0x16740d889930b56 0x6040308187059e 0x24a47d8847903ee) (w 0x36c43840f5869e 0x161c3f740db81ea 0x21e466785c508d6 0x34443582630042)) (q (w 0x3d600380bf0e12 0x15c4435805510f1 0x1c05f80f5148e 0xc06a80db10e2) (w 0x1560198077006a 0x21b406ac0c910dd 0x21ac02a80dd01b7 0x3d601a88710006))) (q (q (w 0xb3c309833d06fd 0x372c0c382971722 0x2d8445340f7869e 0x36c46488c70662) (w 0xc02a80f7069e 0x21c4019807701ea 0x333c6784035806a 0xe6203bc0210fde)) (q (w 0x21aa01ac055006a 0x2b3202ac00301aa 0x3ec46e58b910356 0x35606e8187059e) (w 0xcc00186a70269 0xd402a886d01aa 0x9ba02ac0030066 0x21b406e857b030e)))) (q (q (q (w 0xd402b88710c9a 0x21ac02a80330006 0xd3c19440558006 0x8435388be81ab) (w 0x3960c380e481b7 0x11e407280d901a5 0xd3c4948cef067a 0x175c377864d01b6)) (q (w 0x3fe40c380d481a7 0x21ac0698b5e81ab 0xc019803500aa 0x1fb403180b281a7) (w 0x19603280d510e2 0x37446b802123e1 0x28243e9807c8167 0x18c02f888901ae))) (q (q (w 0x1bbc3f68e7d0b4e 0x34c43580650166 0xd4019800300aa 0x2fa02ac3990067) (w 0x154435800700ae 0x15e00180350066 0x84439864d0069 0x17e008831e806b)) (q (w 0x17c001803510d5 0x2124019805500ae 0x173c0568bb48007 0x162c58f83f517ee) (w 0x13b429c8bdd0a2a 0x2d1c40840338dae 0xd62a180731bf6 0x121c02ac4e11001))))) (q (q (q (q (w 0x17e243856280af 0x502019cdb30065 0x37ea031c00302f2 0x18e443889f3005e) (w 0x10c404284f7129a 0xc5437481e700c6 0x10aa017c8750006 0xbac4f9811d14b2)) (q (w 0x7ac253887100c7 0xc37482b10c4a 0x11ac43f833e80cb 0x14fc0e086eb1a86) (w 0xe5c472872d0242 0xc54017806511da 0x2da4438402f8006 0x13cc6578bf480cb))) (q (q (w 0x21bc20e89b30bea 0xc218894d010a 0x21ba039c875078e 0x17e203ec0030432) (w 0xa843ad8623066a 0x1abc6b740b38006 0x3c6ce82be81a7 0x13b41198a5116ce)) (q (w 0x14fc36d85910bee 0x1b9c302868b0e32 0x35e4c08fba81ab 0xc06b82d510d1) (w 0x21bc43888670732 0x2bc43b402f805e 0xbc438800301aa 0xbe039807d10de)))) (q (q (q (w 0x21d2039c1690539 0x464175402f805e 0x2be3ad849e80fb 0x34a06ac6830005) (w 0x3952069c4c70b82 0x22ac1b9831503ce 0x239400182d504b6 0xc4f982ea81af)) (q (w 0x36e2a2868481b3 0x2cdc08b841908d6 0xc2a2808509aa 0x226408e857681bb) (w 0xc540f382eb1c66 0x32c00a40f58006 0x15c407a88af114e 0x37412d892906e6))) (q (q (w 0xc4388545069e 0x5417d88b2802b 0xbc01b800310e2 0x5403e8370802b) (w 0x5601780030a36 0x4545d9813515e9 0x3a44f988c300f2 0x4c44ab81e705d6)) (q (w 0xc4388545006e 0x37405788a481bb 0x85a06ec00310e2 0x9ac0f382eb0226) (w 0x146c00a80dd06e2 0x56017800310e2 0x151401a81110a99 0x87a01ac003032e))))))) (q (q (q (q (q (q (w 0xb5447a8427104e 0x376017803706f6 0x50c01acb670069 0xc4a074c0031016) (w 0x151449081a10eb6 0x2bc00140f58006 0x37407480f4815f 0x37600a82e510e2)) (q (w 0x3a616a8d1f10ed 0x3fd410d40f5805e 0xa843ad917b0c46 0x37407a826b1302) (w 0xc438851b002a 0x79c5a24015805e 0xc134887881bb 0x1abc0c182c481eb))) (q (q (w 0x333c23584d11a16 0x9dc3a786e10cea 0x2fc2a280f5116a 0x202c01a40f78006) (w 0x2fc00180e316e6 0x3dc17283af000e 0x1c00a80bf006e 0x231201ac02f10e2)) (q (w 0x1c05f80e3015e 0xbc4388015006a 0xd62c880d8802b 0x128c1fc80d105fd) (w 0x65c4958de701ca 0xdf4677865308f2 0x24a412d857106e6 0x146c0a286ef069e)))) (q (q (q (w 0xc2a286db0c12 0x2e9441390d2815f 0x2bc154837b0072 0xdc3048871006a) (w 0x2be00a8591005e 0x22427881350171 0x24ac00080d1029e 0x22dc37780b7032e)) (q (w 0xd405988a51186 0x107c01b86090bee 0x151400a85910db6 0x2bc001802f10e2) (w 0x1d3c06980128003 0x4438801510f2 0x4e2fe80028003 0x18c00140359256))) (q (q (w 0xdc411482b1094e 0x3a446f40638c12 0x5400080630022 0xbc28d8871000e) (w 0xbf403c83ce80c7 0xa843ad917b1672 0x18c13581431302 0x21c428d80150002)) (q (w 0x643a802f0006 0x18e200ac55f0069 0xc5437481e70232 0xc04288ab006b) (w 0x123c1fa840080c7 0xc031841d196e 0x484093815280c7 0x64c4f840af862a))))) (q (q (q (q (w 0x14bc2cf82d3106a 0x2d9c05788a70236 0x1b9c29d84ed14a2 0x18c1d7800310de) (w 0x219a031c6270002 0x24443340af81ea 0x18c3138001015e 0xc098826480c7)) (q (w 0x4c46798b5700da 0xb2a036c0010006 0xc09882c907d2 0x14ec2768b428123) (w 0x1ce42cf8357015f 0x2441a3822b04c2 0x3ec05d89fd0072 0x13ec3138003123e))) (q (q (w 0xb54031837b0552 0x21da059c0630c4e 0x189c1cc803700da 0x18e059806309f6) (w 0x2ce3bb879b1275 0x24615481090121 0x6c00181311441 0x2e615482cb0592)) (q (w 0x3cfc1c3857d04cd 0x247c54e825d0172 0x6c05987bf0122 0xc09882c90596) (w 0x21a200dc0010552 0x31541ee40b380c6 0x6c1a281950542 0x189c27d80630732)))) (q (q (q (w 0xc05989810736 0x2abc4a788a48037 0x18c00d8957118a 0x21e2069c0030262) (w 0x6c06988670a4a 0xd140da401b8006 0x241405c819506e6 0x34e00189810b4e)) (q (w 0x21a400084fb137a 0x36631380630036 0x219a045c08b05e9 0x400d85a70ace) (w 0x18c06c89570c4e 0x9fa00dc0030262 0x6c43780638a76 0x6e00180b31302))) (q (q (w 0x22e2a381950115 0x22da059c0dd1155 0x3666d688b9024a 0x138427e8a3905cd) (w 0x237c12088c511a6 0xb9400885d701b2 0x35c45d40d98e12 0x4406c88e901af)) (q (w 0x36600d86270002 0x2bbc055839311c5 0x280c03081a50456 0x262c01c829b073e) (w 0x2a4195837b0176 0x4c406c88770106 0x42eb80110006 0x231201cc01b0c4e)))))) (q (q (q (q (q (w 0xaa400888df041e 0xa440c5803a8107 0xb5445c88bb09c2 0x333201dc0830dde) (w 0x874115827b04c2 0x58c0e881a500c2 0x262c0e788d51406 0xcac1bd80bb13fa)) (q (w 0x21401d88770152 0xc09880390862 0x6c00886270002 0x6c02840398552) (w 0x20142798af68077 0x150404289b3198e 0x94001841d0432 0x189c000801b0072))) (q (q (w 0x308c5bc8a268073 0x42d38e7d01a6 0x14637780ab016e 0xec313803910de) (w 0xee01c800303d2 0x260401d83bf0049 0x189c00080030072 0x13f45b940398036)) (q (w 0x237c19588c510ee 0x2cec454403b8022 0xc0d488a500c3 0x42d3801b0072) (w 0x6c01d80ab8c4e 0xec06b86270002 0xee31380010036 0xc01d807d0289)))) (q (q (q (w 0xd445a403b8072 0x21400d80390022 0x21da03ec03b0006 0x21dc06b807d0156) (w 0x2c5a03ec07d0c4e 0xec042807d006a 0xd600d80390006 0xac410b86771ea5)) (q (w 0xee0f38b730c4a 0x79c01d8085042d 0xe400d8011116a 0x29201dc003006a) (w 0x22a45ba88a70c12 0xd44c080390ace 0x401d85a70006 0x1f600d88770c4e))) (q (q (w 0xe400d80dd1151 0x29600180351302 0x1f605280b100f9 0xc04281e7042d) (w 0x222c8878906814b 0x22a4055c7610b4e 0x403e80a50177 0xd401c801b0c4e)) (q (w 0xd44c080b30076 0x94a01ac0390006 0xee2a0811b165e 0x21403ec41d1366) (w 0xd8401280a58a82 0x400d8039006a 0x230200dc0030c4e 0xe600d803580da))))) (q (q (q (q (w 0x1ea43ed80bd074d 0xdd484c85a50b42 0x3cec1a780170172 0xc0988ce704ca) (w 0x13ec01c88690552 0x4c41f482ec802f 0x285415482cb0006 0x191c00d88748073)) (q (w 0x151400a406d90d6 0x23e200ac8710342 0x40ea01ac01b006a 0x489403b8117199e) (w 0x151c00d801710e2 0xdc001806d083e 0x22a00bc03710ee 0x21400b80779302))) (q (q (w 0x5e437800300da 0xc8a381130025 0x2ce17d88708117 0x253c4a885170931) (w 0x229409889570232 0xc0368017118a 0x5e00b8866817b 0x3d2464e80d12051)) (q (w 0x151c44085710afa 0x43b206bc34f0006 0x35c2d285e1096a 0x22c0c180851a96) (w 0x22e00183150a8e 0x5c03680bd0166 0xa05ec9bd0006 0x6e41e740d78232)))) (q (q (q (w 0x3c06b82bb052a 0x26042c6856f0112 0x2f400b88790006 0x36b46eb40178732) (w 0x2f600b801b093a 0x24a448284791625 0x35e1bd834f1f62 0x366000843709f6)) (q (w 0x406c8647114d 0xe205ec017017a 0xdec50e81db104e 0x2f41aa81451186) (w 0xdc00b84fb0036 0x6c0698dd68073 0x5c27d8015017b 0x355c00180391302))) (q (q (w 0x56200ac0370036 0x3f2c0b68c770f0e 0x2e2c05c8c230612 0x1cdc73e8035016e) (w 0x24a201ac5a70dde 0xd3c61280cb02da 0xd445888a501de 0xc2d38e7d1112)) (q (w 0x1bbc01b84fb0036 0x13ec06b88688073 0x5c00a84310072 0x65c06d82728173) (w 0x24a408b84d50ae2 0x21c405c88a5069e 0x151c21880170072 0x21403b8003002a)))))))) (q (q (q (q (q (q (w 0x564de8003002a 0x1b4059808b10d1 0xa2200bc003002a 0x2141ea800913e6) (w 0x6c00b806d0a8e 0x26f40018015062a 0x36b4030400990de 0xd3c0484015893a)) (q (w 0xdc421b80071bbe 0xa4c00a800110e2 0x5600d8009011e 0x14200bc9e110ed) (w 0x2f42708dd71002 0x231a01cc01b0b4e 0x21c400380618c8e 0x5c00a80390002))) (q (q (w 0x6c004808f0526 0xd140e98db6802b 0x20c56782a11302 0x22d42438871244a) (w 0x2404788df1772 0x5404284310036 0xb5446040398006 0xd445440779162)) (q (w 0x169c444807700ae 0x1bbc38480090036 0x35c13540358072 0xd44388371000e) (w 0x2416b80390012 0x6c02888b0806b 0x34a028c0350072 0x22a202bc5a700aa)))) (q (q (q (w 0x169c028805700aa 0xe601c80350012 0xc01c814310e1 0xd40f48035002a) (w 0x23c43c40158006 0x236a01ac01b0012 0x15445c40398156 0x186443640518b4e)) (q (w 0x6c01c8051069e 0x1bbc00a82e50012 0x2147c44051806a 0x4438800700c2) (w 0x5418a800900a2 0x121c43640518006 0x2028c00900a2 0xb94004801b0072))) (q (q (w 0x21b2000c035002a 0xd42d380550012 0x191c00040358002 0x252c31488c68003) (w 0x14400a80090002 0xc01a8871000e 0xd54323809e8003 0x54028800110ee)) (q (w 0x21bc00d8009011e 0xc20f88728003 0x21b412f810c8013 0x4c4320806d0012) (w 0x146c1bd82a90006 0x219c00d88750002 0x428d839910d2 0x5606a80008013))))) (q (q (q (q (w 0x400a80630049 0xd600180091302 0x3e201cc53f10e1 0x24e449880231566) (w 0x30cc13f811b0b7e 0x400d88711392 0xe400181951302 0xd40008003002a)) (q (w 0x133410440098012 0x6c00286eb0076 0x5600080090006 0x4c02481751569) (w 0xc5400d80250a76 0x400180090242 0x6c33380888027 0xc00481210dd6))) (q (q (w 0x5400940238002 0x191c00a88ca804b 0x428d8025005e 0x1a6c2f58f1c802b) (w 0x278c0168483001e 0x54c4d9845b03be 0x190c727856d0c72 0x1400d808504f2)) (q (w 0xc0908d43062a 0x9600080090dd6 0x5401280231f0d 0x260018009062a) (w 0x15040f180130da5 0x6c001853f0a76 0x600480010a36 0x114038804308d1)))) (q (q (q (w 0x262004c0010006 0x2c0402c88a70852 0x193c28d80030a82 0xc6458040138002) (w 0x193409884ed1af2 0xc08f80010c92 0x2400981531a12 0x1002009c003023e)) (q (w 0x1b9c03e401580f6 0x4324800310ea 0x6c00a88748037 0x4c00086490006) (w 0x7e4000864f10d6 0x7fc51540138002 0x16445388c71406 0x4c4009853b0a82))) (q (q (w 0x4327851b0006 0x260048db88027 0x400182851d51 0x5420e89b28037) (w 0x1401d80090036 0x2004c0030dd6 0x4c0048015950e 0x242a0886a8013)) (q (w 0x26000864f0006 0xec75286bb1679 0x4e30286e70236 0x2445b88bf1182) (w 0xc327864d0c92 0xf141e140098002 0x584223817b1d76 0x25bc296800f0826)))))) (q (q (w 0x1ad436085c923c2 0x4142803b08d6 0x65408d8541000a 0x3aa40018b2f0012) (w 0x38f44d940098002 0x1b9c6f1841d0076 0x21ac00185410012 0x21bc004c0010c9e)) (w 0x8e6d688688037 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,434216),(1,1245237),(2,2089175),(3,15100207189),(4,1761333),(5,127008962437172),(6,100609676443681),(8,2089172),(9,1040457422434017433),(10,1638453),(11,1015895),(12,27771541841931476980144017406425353823809196572677),(13,704565),(15,797227852612673577),(16,15369674953),(17,7084121750183130882103),(19,4685803655434608747365409661288488),(20,9335047911177784369204),(21,8449577176790337634356),(24,1139541562978214089),(25,1139528917520556180),(27,16980287575),(29,1108003719524982937),(30,1139534415682789589),(31,4686035998007196393489),(38,123703514677288),(39,69520577260744911948415016),(47,83571205922840),(50,14363033696),(51,21104030036372684855894208736691290144),(52,68727664771117),(53,12953264180),(55,84121834545192),(57,9445872500154570563737),(58,1040449724912705681),(60,84121834528808),(63,119989651124386389173518340),(64,139102583701558),(66,110511187370024),(67,21104030036372685446239567487525290016),(70,139103724937412),(73,1040432680737505320),(74,1002760751408522934170427637764),(75,12952436760),(77,81922609545268),(78,139103321989175),(80,76775239163221090100740168),(81,1967616586453945731687391428812817),(82,9076838533990012100648),(83,8117535779615476686888),(84,1139528367697559616),(85,4685909891720541552693),(86,118761685901447),(87,8523395679382884524182),(88,16979255381),(90,8449401510561984184360),(91,572025875844210733),(93,64079783626428661365129269),(95,14228111444),(96,139102583947390),(97,631423777976501805285156225064),(98,472950223541218124266982146088),(99,68725651185709),(100,123709488275657),(102,125909249400884),(103,8322342999),(112,968391031631585332),(115,84122639949876),(117,117107988783156),(118,84122639835188),(120,117108257234996),(121,117107988668468),(131,2576098778687498228967131295588375),(138,828753601908244520),(148,572010484829167648),(151,968374534258720808),(159,69217054195936639607873588),(162,117659959001142),(164,1761406),(165,140203235270695),(168,7969822190145161560104),(178,123155503390753),(179,5132014198392018537763210515841225),(181,106115153592372),(185,1148555359436415127),(187,12819341489),(191,436900846740611104),(194,302087596125729434168235507784),(199,1040457423105220809),(205,158475065629483205501621837831),(207,9002857885865545457716),(212,69822218280196380820168744),(217,8486470603907814457408),(219,95118829191208),(222,90718635196456),(223,9076766458802043297844),(225,9408879931157423513625),(226,125905692565556),(227,125905155432500),(228,774709854475821097),(229,1026915284114505769),(236,9408744807232529891380),(239,100617059360808),(240,56221839806623085169639464),(242,100616522227752),(243,127005875298344),(246,139103523487844),(249,819750800901324841),(250,9076667382909312073768),(254,309512818251381413798393987076),(257,27808430162463454560198676),(259,1040455223410761768),(262,71335072812815776356147252),(266,97317853143080),(269,828759099600830504),(272,1139537714687353033),(273,8449347444823514849340),(274,9298167925025503092800),(275,9298167936027263213632),(278,9298113859840010592280),(280,9335092958719869878472),(283,9002984003701568512133),(285,15101247573),(288,9372081013107238641757),(289,9445602263833278537888),(290,9076694401206528942132),(294,1139536614907371733),(295,74357940935341591244529716),(309,1013427578131185728),(312,609136323244053498928696819752),(318,8523409190731657060485),(320,14905261975772955222054),(325,109964048203817),(326,11879702568),(327,968387732828266536),(328,50033618231368),(329,139653413404798),(332,609131789255712106652380577924),(336,12953460776),(337,11879456808),(346,12282388532),(347,12550823988),(348,12013690932),(352,1031427681042202664),(353,1099005318040944749),(360,8523265057949247488166),(364,846777896022474804),(365,9002857885867223318580),(366,4381527900320891116878976013778996),(367,9002839868169239298100),(368,7859159749997756579892),(372,9335083942172886859828),(380,589330793846625478553500041268),(389,8522967770889374326806),(390,101717106917416),(391,101717107744820),(395,106115287646248),(397,9298113876332685008950),(400,4685936918815998140438),(401,138552692973661),(402,864792845495762985),(416,38388006891177951707627582),(426,126458199507046),(427,14363041916),(428,4575067281746565644332),(431,139100906020916),(435,1139511322648936488),(449,1031444175261040773),(452,79171347292193),(455,12953575596),(459,126452293746774),(460,1032278),(465,139103656788055),(466,101715093651496),(469,2398355982997856133142),(477,455611502813971108511304851476),(480,4095636603756207259692),(483,1867976),(485,564565947841447420656262119556),(487,828759099466383400),(488,2576168107864461350941290377101356),(491,38388006918205595376345110),(497,9076766462650870865972),(504,4665503919507254170815735641989161),(511,8449577176787116400692),(516,29017724939481407440912404),(519,1031448572635545640),(520,53332153114692),(525,139646366220380),(527,125908377215129),(528,1040455772226904199),(540,29319845718424221232062489),(548,38388006891179600975142974),(554,125905154768936),(561,224306412503116),(566,9002839860471919697972),(575,76775202215699644704063548),(576,77379554490082916723892384),(579,8322211925),(581,38386973832974677137629204),(584,47834259382294),(585,38388006918203397829484569),(589,1031445275377049801),(590,126457260539968),(603,563003284903239712),(613,8523413693779380682884),(615,1884360),(619,1040450275608510599),(629,14351972260597132320786),(647,77378373754336014173110312),(656,12483698728),(662,999917878962077846),(684,125357211312192),(686,14757823148216879308818),(688,828758549710569512),(692,8523395679382079217814),(693,689131016531509288),(712,1040457422299242536),(715,138553499295956),(727,572017630178107414),(737,4381475898375874837300597534793769),(739,1112490274037334068),(742,33551454891329966674599942),(755,6936804518167793008680),(756,74357239909522245437104278),(760,534854479650565519360508985384),(763,1040457422299570216),(767,69520023849405603923410984),(778,8449568153646620778548),(780,563017030140862524),(793,8449437548705657290792),(794,8523224525002375233576),(798,309511305987302251089151295506),(821,126458871324768),(837,1108012517094187048),(839,9445872513899807907892),(841,1153060608197230756),(842,76473339781261803480842292),(844,1062975419294580776),(854,8449622213886123122834),(863,21103705443539299784353635982117109780),(868,74357940746170611524591668),(876,16980549684),(878,16443547700),(879,16443416628),(892,382836208453361669),(896,74356907868122318575288452),(908,127008962699471),(946,218254266122244),(951,224851335888900),(953,3350799),(960,1153060608666992819),(974,7932928714642998607924),(977,217707194990636),(984,562985690569449504),(986,220458121805900),(1007,217709342736460),(1008,15436906696),(1009,15052948535398095282194),(1011,3320778767723590647824),(1014,572025878663061551),(1023,9445872477611964604468),(1025,69823436044574059461533828),(1027,14942322109752514502662),(1030,130304812507261),(1042,391851654649405462),(1044,15302459433),(1053,8522967772538641850423),(1061,436896997912944672),(1085,1062976521022120100),(1091,2535541388028047405901083754987552),(1092,563017030140936269),(1093,53332153114644),(1104,9445669784289161216062),(1154,69827377741886),(1157,69825297276990),(1163,67624126308374),(1166,17593863946245),(1169,53332421566486),(1172,69827377725500),(1178,1067469668241670228),(1205,69827377872958),(1211,116556621946973),(1218,106115557081140),(1221,8522967772538641825847),(1222,1153060608197492924),(1225,3320765255823988736044),(1228,959370087072161844),(1231,139101174472756),(1235,990910129816936500),(1237,123708011642932),(1238,40546078795680418987346233165788381236),(1243,9076770979996205916295),(1244,571992890495336480),(1247,140200551833772),(1251,8449622213886123122823),(1253,69825498669118),(1257,9002839860471583375411),(1259,139103590424753),(1275,74357940935342691024519315),(1278,571992890495352870),(1283,4686036000755103023164),(1284,4095636601008770613294),(1289,139100905914420),(1295,74357940746170611323273268),(1300,69827377856604),(1312,9445602263833211363488),(1316,563017027993190445),(1320,8523368657784918974599),(1324,1031448023216103557),(1326,9002857885867558862900),(1331,140203236565127),(1336,9408969986663806828596),(1344,105559626096665),(1347,1638441),(1350,122602056810528),(1352,247720521641435143),(1353,7121298999747529801873),(1364,571992889958408224),(1365,75566940623001156706558099),(1371,623995531359238163929127616564),(1380,972895730301067411),(1382,4021840607618468773892),(1387,7969822193993922060423),(1395,7969822190145161576581),(1399,139103724937380),(1408,15436677161),(1413,1022420481855488052),(1414,1022418281489924148),(1415,968391031027605556),(1423,139103053717710),(1430,9335151509363249086587),(1445,106115288719412),(1450,1031444175731146949),(1453,8522967767039607234585),(1454,1787975784867209222),(1460,15101247700),(1462,67103426606785558249357454),(1466,125357748830262),(1469,117112149426308),(1470,69826370822199),(1477,51682885427219),(1487,2287643990609495269397),(1489,15089819488501457166344),(1491,34088551653395),(1493,572010485097603104),(1496,391851654649405465),(1499,1040453574210543748),(1506,69822679752751),(1507,391843407506776071),(1519,441397847553171511),(1521,855785096552194183),(1525,69825296998447),(1527,130300651741276),(1534,1824004580007124998),(1540,118210453495860),(1544,382828510462550021),(1551,67625804152854),(1553,69825297080375),(1554,69825297129531),(1555,571987392802971689),(1562,572024229395554336),(1563,572025876515348512),(1565,108312969494662),(1566,14631419981),(1570,117107988676660),(1572,8191327264457543008388),(1573,1148524020133584948),(1574,572024229395554366),(1581,4021840617514677665836),(1582,4021840617514879008812),(1583,4095636594410358423596),(1584,1867817),(1588,68725584339004),(1590,1819489987478298665),(1602,12819292332),(1603,9335151509363249086651),(1609,604183655912936430039030988932),(1612,1153060608197230779),(1615,9371513496330056687701),(1619,1824027674583752780),(1620,1783495277937418316),(1623,14967038156),(1626,127008962355252),(1629,968391031362986036),(1630,968358592548855860),(1631,84122639843380),(1634,7859141735599247138868),(1647,1867879),(1649,68726255427661),(1653,1884261),(1654,454914145603756037),(1662,65289927187891973176582196),(1663,122609976590540),(1680,1031424930250530868),(1688,1099008066954502308),(1709,74659618924862195027443764),(1713,3209981195393813356548),(1714,9445746397716005183689),(1716,1108012517094449353),(1737,4685909894469454929945),(1740,436884902143926289),(1741,572025878461554743),(1750,4686035998007800373303),(1753,1139528917520589001),(1774,571992890495352854),(1779,1099008066954502340),(1780,4685756755037546512428),(1787,1108005919353659542),(1797,1638501),(1804,7969880750134456926341),(1806,9335178535360133562461),(1809,572024230267854903),(1810,563017029805154349),(1818,8523251547150365376678),(1839,391858251249369095),(1848,3006759),(1852,73752924623208216073109653),(1854,572025879535558743),(1874,8523364151435908554902),(1876,15436906537),(1880,1837521980522930254),(1881,4685909879623900274705),(1891,33539064520742),(1893,391843405828882440),(1896,139103322218702),(1908,563017029335531597),(1911,423386197419933721),(1913,1139536614907412644),(1920,572017629976780822),(1926,126459139506230),(1931,572017632325853246),(1952,1648378493358686257),(1962,1108016365720846471),(1966,125907840344228),(1972,139100905013300),(1983,4685909891719199383577),(1984,572008833883758630),(1999,436884902143983641),(2001,68726725238869),(2006,17249050688),(2008,69827377856572),(2037,4575080794195117850668),(2048,572025877991931983),(2063,68726725025851),(2069,4095641094161963606038),(2072,55617340012335922936791142),(2078,1139536614907257008),(2103,68726725247027),(2124,1819489987813892140),(2131,391858251249393671),(2141,83569393803297),(2166,10805780496),(2197,1842018978516606982),(2226,4685909891720541560857),(2234,12483657775),(2246,135805055565988),(2297,139103590695076),(2311,1884201),(2313,4685909891720541315093)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2723809 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xc012c41f150d 0xbe0008c610002 0x72408382351fd5 0x308c185837b07ee) (w 0x169c4c5808d15de 0x19241aa8c270036 0xbc43b80c10002 0x7c81e40358012)) (q (w 0xd44388a5915de 0xc43b8355028a 0xe00086490012 0x18f43d18b5d10d9) (w 0xaa45e38b8b1846 0x2ec05b8c270b4e 0xc00d802f0002 0x194017801110f2))) (q (q (w 0x7f2001c02f0012 0x429c43887ed0af6 0x1c37c8877016e 0x238c47b88af09c2) (w 0x193400188d903da 0x2401780110002 0x27dc3944003802a 0x11ac12582bd0dfa)) (q (w 0x35a41fb81c91876 0x121c49a808d15de 0x21dc11086d50c9a 0x181421086e9005e) (w 0x241aa80150006 0x5600d80010c92 0x106a00fc02f10d9 0x104406380df159a)))) (q (q (q (w 0x6c00f857b1116 0x44000864d0c9e 0x2da200ac015005e 0x2400a8871005e) (w 0x1c0558870802b 0x5446c88e311ee 0xbc008800305ca 0x600080090c9a)) (q (w 0xe942f885c70531 0x14ec20f80f108aa 0xe00083ff09da 0x1b9c52884230e01) (w 0xc20f8b008013 0x21dc4d38b1f0012 0x429d84ed07fe 0x4127400386ae))) (q (q (w 0x103c5aa82330013 0x181465a87190d16 0x5600086dd0dce 0x1b742c88b7b0185) (w 0x6e0008a670dc2 0xac29c918d136d 0x422a84ed07e6 0x4bc6228632803f)) (q (w 0x1434170402f861a 0xeda01ac0010e52 0x9347b4837b02ca 0x1b1c3678035068a) (w 0x115432d869923e6 0x5414980010dba 0x21dc001801f000a 0x219c000802e8007))))) (q (q (q (q (w 0x21dc01b886f0006 0x14e40568b1e8007 0x21aa00fc49b0056 0x400f402b8042) (w 0xa00fc87710d6 0xe1ab801f0c9e 0x7e00084551de5 0xbe000835f1931)) (q (w 0xd600080cd06d9 0xd143298b0b0c39 0x10e00089aa8073 0xd2022c001012d) (w 0x1c240358cc5056e 0x115458682d90006 0x9400083a501e2 0x40358868804b))) (q (q (w 0x960128848806b 0x12615c80eb05bd 0x292462680671f3d 0x146377837b0312) (w 0x21bc2188015099d 0xc8424940158056 0x2a4c0134055820a 0x3ec418b82a1068a)) (q (w 0x17dc32988bd071e 0x191c476887b16b6 0x1cb402a80210142 0x115409882e509f6) (w 0x1f7a013c0010006 0x4ec48e805b00fe 0x191c0c484b71096 0x127202bc1051246)))) (q (q (q (w 0x15c21888c50036 0x274a02bc003004e 0x73c76582ef01a2 0xa841e7821b00a6) (w 0xc5c08284550dba 0xac02b80598002 0x19aa02bc025002a 0x9c02b88f10036)) (q (w 0x173200dc015004a 0x292417882af081a 0xdec7118ddd104a 0x9e08286ef0c8e) (w 0xac01386470099 0x5402c88690006 0x122001c01b004a 0xf446cd40158002))) (q (q (w 0x6e3778aa9186e 0xe0018021150d 0x1fb42ba86471411 0x39f444485df1096) (w 0x219a012c6ef0b4e 0x5dc5f140038006 0x794186821b022a 0x185400780278002)) (q (w 0x115418682c1002a 0xae00082b50dba 0x2c01580211601 0x832001c0010006) (w 0x8600086dd1c3a 0x841a290bb076d 0x8632d91f30d8e 0x88c015c13f1451)))))) (q (q (q (q (q (w 0x8443b822d0093 0x2154008886106f6 0x115400183a5109e 0x39c424404d8002) (w 0xb414681e1001e 0x2c2c5868a1306be 0x115432d91f30d32 0x29c1e7402d8002)) (q (w 0x115414780851eba 0x2a3429a40578002 0xadc16f8e790d9a 0x13c15185210712) (w 0x1b74037811f079e 0x11546ad827112ee 0xc2eb859700ae 0x1e42ff40598002))) (q (q (w 0x9c402c805b801e 0x11b42cb80571ab6 0x175c22a80030dba 0xe411140578002) (w 0x2154430822d1452 0x115400186dd00ae 0x21bc026802d10ee 0xb600180110002)) (q (w 0xe600083a51091 0x483a024c0010091 0x17645f740138026 0x2924336801b05f2) (w 0x1bbc1bd8d9b1c46 0xe6400086270006 0x8ca00dc8771602 0x4c00d4057990e)))) (q (q (q (w 0x1b746988b008037 0x15a02cc0010cb6 0x8c434a86791426 0x196c02c81c51602) (w 0x4c00186dd0036 0x4e01688670002 0x21dc3ae857b1141 0x4c437401b8bae)) (q (w 0xc43640139092 0xae0158618805b 0x175c00188b9044e 0xd202bc0010dde) (w 0x284a009c8490026 0x16c585806f0ac2 0x1b742368aef23e6 0x219a01ac00108aa))) (q (q (w 0x21dc43c80599b5a 0xc008804d006a 0x262c1d140358026 0x36b443b837b0c92) (w 0xa448008184809b 0xc6c27086ef0c9e 0x13445481450102 0x13628d80030c12)) (q (w 0x245c24888072131 0x358c60f83511cbe 0x74387871520de 0x23ec6f3888b0ca6) (w 0x13fc327864907be 0x22d464f887709c2 0xd402680c111be 0xc008851b0dba))))) (q (q (q (q (w 0x17a00ec0010026 0x7442788611b5a 0x7600980030022 0x146c054845500ad) (w 0x22e42438011118a 0xd6000800300d6 0x28a446083df0585 0x1b7401a864909fe)) (q (w 0x121c2708011118a 0x2a42eb88b9044a 0x4001851b00d6 0x4e00e80131092) (w 0x14c2f18ba31d61 0x73c35180b50962 0x2df47638c350cda 0x1443ae8359065a))) (q (q (w 0x8413d8bc50472 0x175c1bd89b9076e 0x6241d780110262 0x4001802d08aa) (w 0x7600988670732 0x860088f7f11bd 0x2c421c91650481 0x122a010c0110042)) (q (w 0x8445488b52426 0x30d47a040218022 0xa041968b7d03aa 0xdec4dc83b718da) (w 0x2541cc88230312 0x6240168a911822 0x4c0018021003a 0x174143401d90ce)))) (q (q (q (w 0x3ac43b287af1746 0x308c61a8ca9194e 0x15ec2bc8359065a 0xa1a010c0010472) (w 0x80c0518bfd0f5e 0x842ef85e30b52 0x2e9c5e282390202 0x26e45d583ab076e)) (q (w 0xc8a010c18906f6 0x168c62e40358006 0x13661a85df0bc6 0x15e43b82e910d1) (w 0xc00e802d0af6 0xaa02ec00108aa 0x17402b80010dde 0xc00e802d08aa))) (q (q (w 0x3eb44c6402b8002 0x742b880351ed2 0x1ac45cf40358002 0x316c23b8ee90a0a) (w 0x37a402689cb189a 0x1bbc30c80691452 0x4c016860910ee 0x21a2026c001006a)) (q (w 0x30f4231401d803a 0x80c350912b0cfe 0x178c5488c350962 0x60c12140579756) (w 0x15c0008757133e 0x1a3c11986ed0dfa 0x275c3ab81c5005e 0x13432d801d05d2))))))) (q (q (q (q (q (q (w 0x4c016802b006a 0x4443c80010006 0xb6a009c8670006 0x416f401d8002) (w 0xd60008b4a8057 0x39a026c00105b1 0x407540578002 0x17e00080ec80bb)) (q (w 0xae2030c00101e5 0x436c40638002 0x19e00086de80cb 0xad2036c0010db9) (w 0x415b40718002 0x1e600081c680ef 0x297203dc001133d 0x450f407d8002))) (q (q (w 0x206000898480ff 0x1ffa041c001161d 0x455b40898002 0x2360008a128117) (w 0xd62047c00114e1 0x465e40918002 0x25e00089ac812b 0x33f204cc0011975)) (q (w 0x4690409f8002 0x28e0008d5a8143 0x2662053c0011bd1 0x462540ab8002) (w 0x2ce0008c448163 0xbe2005c0010015 0x43ce40b58002 0x2e60008244816f)))) (q (q (q (w 0x5aa05dc001197d 0x404d40bd8002 0x3060008cb48137 0xc3a061c0011811) (w 0x407840c78002 0xa600080288197 0x1152066c0010335 0x403540d38002)) (q (w 0x35600083a480d7 0x67a06bc001062d 0x40de40d98002 0x36000800c81b7) (w 0x6da06ec0010619 0x40df40df8002 0x396000846c81c7 0xb02073c0010d29))) (q (q (w 0x431940e98002 0x3b600085e681d7 0x762077c0010a1d 0x436440f18002) (w 0x3d6000836681e7 0x4ba07bc00105b9 0x40fa40f98002 0x3fe000827081fb)) (q (w 0xf8a070c00101c1 0x271c02d40018002 0x34c03680d501ca 0x1ce29f80728207) (w 0x28c73c86cd0bd1 0xc29f810315ae 0x1bc08a804b009e 0x35403680e500b6))))) (q (q (q (q (w 0xac438823b01a6 0x1bc1e7852100ee 0x1b406a80e500b6 0x212406986270026) (w 0x4c438404b805a 0x12e324804a809f 0x19e439a808d1659 0x196c07382310cda)) (q (w 0x45d202dc00300da 0x1d54039406f8012 0x19e4119407390ee 0x1de00180c1016a) (w 0xbc03b807310b9 0x121c32d875510de 0x3fc43a407390ee 0x35407286ad0146))) (q (q (w 0x1de001806d01a6 0x25ac1a483510781 0x7ca051ca07120a 0x18dc7aa80a304aa) (w 0xe0a051c96b0cda 0x16fc6fb8bb700f2 0x1b9c38c853f0236 0x181437380a280f3)) (q (w 0x1cc03b837b10ea 0x1ce016804b009e 0x12c0398079072d 0x1ce027802d000e) (w 0x12c03980791181 0x2da2025c04f00d6 0x12c43740738006 0xb6027802d000e)))) (q (q (q (w 0x11ac2bf806f1325 0x125c5148fa3203e 0x29246cd86530cba 0xdec4b5866d016a) (w 0x304302800300da 0x12e37387190dde 0x18dc7aa8a4103e5 0xb6016884880df)) (q (w 0x1a4c76884c70051 0x21dc0698755003e 0x1124024401f809e 0xdec009800310da) (w 0x146c069801f0732 0x2241368232803f 0x1d540178031207a 0x21da014c18f11f2))) (q (q (w 0xa41bd887500b6 0x4c41d783250c92 0x483a014c51b0732 0xa4001886d0096) (w 0x524016804f003e 0x4cc7748408803f 0xa64fe82f10d62 0x7e00f8073009d)) (q (w 0xb643480d70085 0x6ca017c04f003e 0x4c0c784310c92 0x4e017801f009e) (w 0x13c145809d10ed 0xc6009802f003e 0x1ba024c649005d 0x181400180b5101a)))))) (q (q (q (q (q (w 0x12046f3404b8dce 0x24346869108d6 0x19e4040823307b2 0x16fc0ce838f0096) (w 0x181406087190dce 0x124145875b10ea 0xc400f804f00da 0x146c1cc802f0026)) (q (w 0x26433804f00e6 0x2ea009c01110c1 0x34c0018855004e 0x2406e80eb01d2) (w 0x284072800e803f 0x2406e80d300da 0x2407c8849005f 0x9c01780128063))) (q (q (w 0xc00388710252 0x21bc00480e901a6 0x24006801f0062 0x34c013809a800f) (w 0x2407480dd01d6 0xd1406983ba8027 0x37407580d101d2 0x1e0038009001a)) (q (w 0xa8404081df0435 0x1bac07e8868803f 0xc6003800901d2 0x214442e86470179) (w 0x7a024c0090016 0x4a4462401f81ba 0xc0248a810022 0x22ec013802f0026)))) (q (q (q (w 0x3a400f88bd0062 0x4e003800901a6 0x34c001801f04d5 0xc4003800901d2) (w 0x2c43a86490026 0x14e462440038012 0x3a9443a40078132 0x170a004c11b09da)) (q (w 0x100c6cc823721da 0x14ec08d86490012 0xe4192808301c2 0x26001837b00ce) (w 0x2cc00380ad19fd 0xcc29c8db300ba 0xec3628096800f 0x14ec08d8e191926))) (q (q (w 0x19c065808301c2 0x2124005c00309da 0x21bc43688670012 0x2bc32288c08013) (w 0x46c0058caf01aa 0x22e445d885101c2 0x260018009117e 0xc630805110ed)) (q (w 0x219c00183c7000e 0x643da400b8012 0x15743d587730ede 0x62463084eb0fc6) (w 0x2c43640138006 0x7747388f408017 0x30d40098bdf0c02 0x1bdc7638b7d1846))))) (q (q (q (q (w 0x272c08082390122 0xeac1db8ba7178a 0x238c1bd80511f3e 0x31840c4800b1156) (w 0x21c443480030012 0x3e4059807e8013 0x1bac0338c6101ba 0x2e4368003025a)) (q (w 0x19c03080db0055 0x21bc00580088027 0x3b406c83ca8013 0xc042854101aa) (w 0x6600188728017 0x2c43a80930119 0x641e38641010a 0x2e00180d500ca))) (q (q (w 0x1a740c182150299 0x19b42f180d1009a 0x313432986bf068a 0x1c3c494896b0962) (w 0x6c377857b1c4a 0x2439688770eba 0x46c00580d506f6 0x2e424800909f6)) (q (w 0x3acc42d80751081 0x2c32688291d52 0x1b9c052400b8006 0x213c7868b750c9a) (w 0x21c4001800b115e 0x318401088668017 0x2400588710006 0x6e11c80908017)))) (q (q (q (w 0x1d92005c00b10d1 0x1a40538ca9019a 0x33b4377892919c6 0x7c0538ba6803f) (w 0x7e377892900d2 0x30944828beb0035 0xc0c1b983b9076e 0x343758071025a)) (q (w 0x21405d81528037 0x3e406e81210a82 0xcec06f82328043 0x3c02b8095009a) (w 0xc8c23f402781da 0x9c1a2808d10ee 0x212400080e30042 0x13ec39680dd01f2))) (q (q (w 0x2122000c0030dd6 0x2da00dc01b018e 0x38c2a0856907e2 0x167c42486eb018e) (w 0x221a010c12d0036 0x15ec3d8847f0692 0x2db2013c00309f6 0x11c117814709e6)) (q (w 0x3c0e5852d0a6a 0x23402f80b900fa 0x38c05b80f300fe 0xc03286eb018e) (w 0x16a401388771092 0x2eac010801b0b3e 0x1cb4000812d1552 0x16a41014001801a)))))))) (q (q (q (q (q (q (w 0xc8c06885df0bc6 0x37c07a8345009a 0xc0c1b98c85076e 0x463080dd025a) (w 0x24375807109f6 0x21c4001800b001a 0x3ba000c86f10d2 0x2603d82a10eae)) (q (w 0x21da005c0db0099 0xc1e34007800e 0x3c030800a8037 0x21b4003801a8017) (w 0x21cc26b8cea800f 0x18c07b401b8006 0x14e400d809b001e 0xf1c27686ef0132))) (q (q (w 0x1c436800301ae 0x2ac00540078002 0x6e0018c608017 0x1140004007800e) (w 0x1a405389048043 0x1bbc2bd8619003e 0xc1d7887710e6 0x198c3c0801c803f)) (q (w 0x1d5c004838f01be 0x7c03d806501ae 0x1e00080070042 0x400380c310cd) (w 0x6437801b10e2 0x3c5c485862f0a45 0x146c054837b1f02 0x21dc01b80010b4e)))) (q (q (q (w 0xc2ac40078002 0x40038dad0013 0x2a441d88da800f 0x1c01b80010a36) (w 0x1e000848710ee 0x1e00380230001 0x337a00bc0170001 0x22c71a401f8006)) (q (w 0x219c43a807103ce 0x35438480670196 0x169c0bf88da8043 0x1642d3800d0352) (w 0x8600f88490042 0x229400481a91181 0x5c2d3802110a2 0x1f9a003c0070002))) (q (q (w 0x1784012803f0aea 0x6244448c351b26 0x21a437780010b4e 0x21a003c017000e) (w 0x1bbc44487ed0f62 0x3443340098b4e 0x21a40008dad0012 0x219a003c017000e)) (q (w 0xb42004c431017a 0xd403888f303ce 0x20a4323864b0006 0xc0048b75017a) (w 0x400b804500aa 0x40ac1eb4001800e 0x4141bd85af104a 0x60008870800f))))) (q (q (q (q (w 0x14f426a81671ac9 0x26001803d0eaa 0x2f1413080290771 0x125c1bd80010bae) (w 0x5e3778e231b36 0x27c0aa8ae70ad5 0x14fc06a81970236 0x212400d886f0002)) (q (w 0x16fc00488768043 0x2600c8e0b0002 0x1184634834918bd 0x338c00b8a490682) (w 0x8400085d712d6 0x5e377837b0032 0x5c43680c910d5 0x400486410c96))) (q (q (w 0x1b3426540098032 0x9f420e88031592 0x81c78640178a7a 0x5c43a40218006) (w 0x190432680010042 0x2da00bc0090032 0x1f8406e81e7025a 0x24326801716ea)) (q (w 0x2004c0030032 0x2400c864d005a 0x9ec31a400990de 0x3409d83b900a6) (w 0xc041b9830501f6 0x1c406e86e903ce 0x15140658150801b 0x428d8b69032e)))) (q (q (q (w 0x5e42480090072 0x2ec43178b5b06a9 0x4141bd8f0105e2 0x22010c51b028a) (w 0x1e4338019000e 0x21a406e80090042 0xd52011c01701ae 0x146c010800d019e)) (q (w 0x7c43a40098012 0x1e0048007001a 0x1c000804310d1 0x600d80170046) (w 0xe62003c0fd0015 0x23c55540098002 0x21e2005c0b3001e 0x19c005400d8002))) (q (q (w 0x31403e400b8dca 0xc0402089bf01be 0x4c00581e5060a 0x1b9406e807100ce) (w 0x55c0b981528017 0x32c0428547011e 0xebc01c88751092 0xf1c0068011003e)) (q (w 0x52c29440178006 0x4140e1859f1dde 0x7c43388750037 0x2600b800d0012) (w 0x181c47d800b0021 0x2ca00bc0030002 0x7401580c50082 0x444df806701be)))))) (q (q (q (w 0x79c8188e35001a 0x1c400f83af002e 0x26000800901ba 0x7400780410189) (w 0x3740388067002a 0x260048868801f 0x56078839d01dd 0xa843a8806b10a6)) (q (w 0xa843a88014802f 0x229c00d87e0802b 0x21bc0048017002a 0x16001800d000a) (w 0x16002864b0031 0xc144df80df001d 0x4c37281e71c6a 0x1a004c0dd00e2))) (q (w 0x24303800b0162 0x2fc00280dd0dca 0x60008003001a 0x3400084fb0021) (w 0x190c9a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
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
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h15 h28 h44 h52 h58 h59 h60 h64 h78 h79 h120 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3941 u14 14) u78 78)
  have u81 := (R (R Z3942 u14 14) u78 78)
  have u33 := (R (R Z3947 u14 14) u78 78)
  have u97 := (R (R Z3948 u14 14) u78 78)
  have u53 := (R (R Z3955 u14 14) u78 78)
  have u117 := (R (R Z3956 u14 14) u78 78)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2723809 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3757,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u52 Z996 52),(R Z1760 u97 97),(R u57 Z2490 57)⟩,⟨⟨Z185,Z4022,Z185,Z185⟩,Z1193,(R u101 Z1936 101),Z2849⟩,⟨Z520,Z1389,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z3143 121)⟩,⟨(R u79 Z776 79),Z1571,(R Z2351 u14 14),Z3428⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3823,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1040 u116 116),Z1801,(R Z2591 u116 116)⟩,⟨⟨Z353,Z4048,Z353,Z353⟩,(R u120 Z1226 120),(R u101 Z1987 101),(R u120 Z2909 120)⟩,⟨Z548,(R Z1443 u124 124),Z2188,Z3205⟩,⟨Z822,Z1592,Z2383,Z3519⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3910,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1085 21),(R (R Z1840 u44 44) u164 164),(R u60 (R u52 Z2649 52) 60)⟩,⟨⟨(R u65 Z434 65),Z4072,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1288,Z2042,(R u121 Z2936 121)⟩,⟨Z595,(R u85 Z1493 85),Z2258,Z3260⟩,⟨Z925,Z1636,Z2416,Z3610⟩⟩,⟨⟨⟨Z156,Z3939,Z156,Z156⟩,(R u21 Z1142 21),(R u37 Z1879 37),(R u120 Z2793 120)⟩,⟨⟨(R Z480 u14 14),Z4124,(R Z480 u14 14),(R Z480 u14 14)⟩,Z1339,(R u57 Z2067 57),(R u121 Z3036 121)⟩,⟨(R u79 Z657 79),Z1537,(R u101 Z2304 101),Z3318⟩,⟨Z968,Z1723,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3773,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z1010 u28 28) u148 148),Z1770,Z2541⟩,⟨⟨Z189,Z4026,Z189,Z189⟩,Z1213,Z1958,(R u120 Z2887 120)⟩,⟨Z532,Z1393,Z2147,Z3158⟩,⟨Z796,(R Z1578 u15 15),Z2358,Z3449⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3866,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1050 21),Z1811,(R u52 Z2600 52)⟩,⟨⟨Z401,Z4054,Z401,Z401⟩,(R u57 Z1239 57),(R u101 Z1997 101),(R u57 Z2924 57)⟩,⟨(R u79 Z555 79),(R u21 Z1449 21),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3209⟩,⟨Z897,(R u79 Z1598 79),Z2390,Z3525⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z3918 u14 14) u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1106 85),Z1849,(R u60 (R u52 Z2656 52) 60)⟩,⟨⟨(R u65 Z443 65),Z4104,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u120 Z2047 120),(R u121 Z2940 121)⟩,⟨Z606,Z1504,Z2267,(R u120 Z3292 120)⟩,⟨(R Z930 u81 81),Z1643,(R u79 Z2421 79),Z3632⟩⟩,⟨⟨⟨Z161,(R (R Z3946 u14 14) u78 78),Z161,Z161⟩,(R u85 Z1156 85),(R u101 Z1895 101),Z2797⟩,⟨⟨Z489,Z4132,Z489,Z489⟩,Z1355,(R u57 Z2080 57),(R u121 Z3040 121)⟩,⟨(R u79 Z752 79),(R Z1547 u78 78),(R u101 Z2313 101),Z3323⟩,⟨Z972,Z1732,Z2468,Z3694⟩⟩⟩,⟨⟨⟨⟨Z35,Z3795,Z35,Z35⟩,Z1020,Z1783,(R u52 Z2557 52)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4034,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u120 Z1217 120),(R u37 Z1969 37),(R u120 Z2895 120)⟩,⟨(R u79 Z539 79),Z1425,Z2165,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R (R Z801 u14 14) u15 15),Z1583,Z2369,Z3489⟩⟩,⟨⟨⟨Z88,(R (R Z3896 u14 14) u78 78),Z88,Z88⟩,(R u85 Z1066 85),Z1818,(R (R Z2620 u59 59) u179 179)⟩,⟨⟨Z405,Z4058,Z405,Z405⟩,(R u57 Z1251 57),Z2011,(R u57 Z2928 57)⟩,⟨Z565,(R u21 Z1461 21),Z2220,Z3231⟩,⟨Z903,Z1609,(R Z2406 u15 15),Z3559⟩⟩,⟨⟨⟨Z139,Z3925,Z139,Z139⟩,(R u85 Z1110 85),(R Z1865 u116 116),(R (R u52 Z2670 52) u56 56)⟩,⟨⟨Z459,Z4112,Z459,Z459⟩,Z1325,(R u120 Z2051 120),(R u121 Z2944 121)⟩,⟨Z614,Z1515,(R Z2274 u124 124),(R u120 Z3299 120)⟩,⟨Z941,Z1648,(R u79 Z2427 79),Z3641⟩⟩,⟨⟨⟨Z176,(R (R Z3952 u14 14) u78 78),Z176,Z176⟩,(R u85 Z1167 85),(R u37 Z1907 37),Z2824⟩,⟨⟨Z501,Z4140,Z501,Z501⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u121 Z2100 121),(R u57 Z3111 57)⟩,⟨(R u79 Z756 79),(R Z1552 u78 78),Z2329,Z3328⟩,⟨Z982,Z1751,Z2478,Z3706⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3816,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1036,Z1797,Z2586⟩,⟨⟨(R u79 Z343 79),Z4040,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u120 Z1221 120),(R u37 Z1974 37),(R u120 Z2905 120)⟩,⟨(R u79 Z544 79),Z1432,Z2169,Z3188⟩,⟨(R u79 Z811 79),(R u79 Z1587 79),(R Z2379 u78 78),Z3500⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3906,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1078 21),Z1825,(R Z2643 u116 116)⟩,⟨⟨(R u1 Z415 1),Z4068,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u121 Z1271 121),Z2024,(R u121 Z2932 121)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u85 Z1482 85),Z2251,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z921,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u79 Z2412 79),Z3601⟩⟩,⟨⟨⟨Z149,Z3931,Z149,Z149⟩,(R u21 Z1131 21),(R Z1869 u116 116),(R (R Z2776 u53 53) u56 56)⟩,⟨⟨Z473,Z4116,Z473,Z473⟩,Z1335,(R u120 Z2056 120),(R u121 Z2979 121)⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R Z1525 u14 14),(R u37 Z2281 37),Z3306⟩,⟨Z954,Z1656,Z2439,Z3651⟩⟩,⟨⟨⟨Z181,(R (R Z3960 u14 14) u78 78),Z181,Z181⟩,Z1180,(R u37 Z1913 37),(R u120 Z2839 120)⟩,⟨⟨(R Z510 u78 78),Z4152,(R Z510 u78 78),(R Z510 u78 78)⟩,Z1376,(R Z2112 u97 97),(R Z3129 u53 53)⟩,⟨(R u79 Z772 79),Z1558,Z2340,Z3418⟩,⟨Z989,Z1755,Z2485,Z3749⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3765,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u52 Z999 52),(R Z1761 u97 97),(R (R (R Z2511 u17 17) u33 33) u53 53)⟩,⟨⟨Z186,Z4023,Z186,Z186⟩,Z1196,(R u101 Z1937 101),Z2850⟩,⟨Z521,Z1390,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z3144 121)⟩,⟨Z777,(R Z1574 u15 15),(R Z2353 u14 14),Z3430⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3824,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1041 u116 116),Z1808,Z2592⟩,⟨⟨Z372,Z4049,Z372,Z372⟩,(R u120 Z1227 120),(R u101 Z1988 101),(R u120 (R Z2910 u116 116) 120)⟩,⟨(R u79 Z550 79),(R Z1444 u124 124),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3206⟩,⟨Z823,(R u79 Z1595 79),Z2385,Z3521⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3911,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1103 85),Z1845,(R u52 Z2650 52)⟩,⟨⟨(R u65 Z437 65),Z4077,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1294,(R u120 Z2043 120),(R u121 Z2937 121)⟩,⟨Z598,Z1496,Z2260,Z3261⟩,⟨Z926,Z1637,(R u79 Z2417 79),Z3611⟩⟩,⟨⟨⟨Z158,(R (R Z3943 u14 14) u78 78),Z158,Z158⟩,(R u21 Z1143 21),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u120 Z2794 120)⟩,⟨⟨(R Z481 u14 14),Z4125,(R Z481 u14 14),(R Z481 u14 14)⟩,Z1340,(R u57 Z2070 57),(R u121 Z3037 121)⟩,⟨(R u79 Z660 79),Z1539,(R u101 Z2307 101),Z3319⟩,⟨Z969,Z1726,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3774,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1016,Z1773,(R u52 Z2544 52)⟩,⟨⟨Z190,Z4027,Z190,Z190⟩,Z1214,(R u37 Z1959 37),(R u120 Z2888 120)⟩,⟨(R Z533 u15 15),Z1421,Z2156,Z3168⟩,⟨Z797,(R Z1579 u15 15),Z2361,Z3473⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3868,(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R Z1813 u97 97),(R u52 Z2604 52)⟩,⟨⟨Z402,Z4055,Z402,Z402⟩,(R u57 Z1242 57),(R u101 Z1998 101),(R u57 Z2925 57)⟩,⟨(R u79 Z556 79),(R u21 Z1452 21),Z2217,Z3210⟩,⟨Z898,(R u79 Z1599 79),Z2394,Z3545⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3922,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1107 85),Z1853,(R u60 (R u52 Z2661 52) 60)⟩,⟨⟨(R u65 Z447 65),Z4105,(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2048,(R u121 Z2941 121)⟩,⟨Z609,Z1507,(R Z2270 u124 124),Z3293⟩,⟨(R Z932 u81 81),Z1644,(R u79 Z2424 79),Z3633⟩⟩,⟨⟨⟨Z172,(R (R Z3949 u14 14) u78 78),Z172,Z172⟩,(R u85 Z1157 85),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R Z2804 u117 117)⟩,⟨⟨Z495,Z4133,Z495,Z495⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),(R Z2086 u33 33),(R u121 Z3041 121)⟩,⟨(R u79 Z753 79),(R Z1549 u78 78),(R u101 Z2320 101),Z3325⟩,⟨Z979,(R Z1735 u33 33),Z2471,Z3697⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3800,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1026,Z1785,Z2560⟩,⟨⟨(R u79 Z331 79),Z4035,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u120 Z1218 120),(R u37 Z1970 37),(R u120 Z2899 120)⟩,⟨Z541,Z1426,Z2166,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z808 79),Z1584,Z2372,Z3491⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3901,(R u1 Z90 1),(R u1 Z90 1)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u52 Z1821 52),Z2639⟩,⟨⟨Z406,Z4063,Z406,Z406⟩,(R Z1256 u17 17),Z2016,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z566,(R Z1470 u157 157),Z2221,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R Z906 u17 17),Z1620,(R Z2408 u15 15),Z3560⟩⟩,⟨⟨⟨Z141,Z3928,Z141,Z141⟩,(R u85 Z1111 85),Z1866,Z2753⟩,⟨⟨Z462,Z4113,Z462,Z462⟩,Z1326,(R u120 Z2053 120),(R u121 Z2945 121)⟩,⟨Z615,Z1518,(R Z2275 u124 124),Z3300⟩,⟨Z944,Z1653,(R u79 Z2428 79),Z3645⟩⟩,⟨⟨⟨Z177,(R (R Z3953 u14 14) u78 78),Z177,Z177⟩,(R u85 Z1168 85),(R u37 Z1908 37),(R (R Z2829 u53 53) u56 56)⟩,⟨⟨Z505,Z4141,Z505,Z505⟩,Z1369,(R u121 Z2102 121),(R u57 Z3112 57)⟩,⟨(R u79 Z757 79),Z1553,Z2330,Z3390⟩,⟨(R Z983 u81 81),Z1752,Z2482,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3817,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1037 u116 116),Z1798,(R Z2588 u116 116)⟩,⟨⟨(R u79 Z344 79),Z4041,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1222,(R Z1983 u167 167),(R u120 (R Z2906 u116 116) 120)⟩,⟨(R u79 Z545 79),Z1434,Z2170,Z3199⟩,⟨(R u79 Z812 79),Z1588,(R Z2380 u78 78),Z3501⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3907,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1080 21),(R u52 Z1830 52),(R Z2644 u116 116)⟩,⟨⟨(R u1 Z420 1),Z4069,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u121 Z1274 121),Z2026,(R u121 Z2933 121)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u85 Z1487 85),Z2253,Z3246⟩,⟨Z922,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2413,Z3606⟩⟩,⟨⟨⟨Z150,Z3932,Z150,Z150⟩,(R u21 Z1133 21),(R Z1870 u116 116),(R u120 Z2790 120)⟩,⟨⟨Z474,Z4117,Z474,Z474⟩,Z1336,(R u120 Z2057 120),(R u121 Z2980 121)⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z1527,(R u37 Z2284 37),(R u120 Z3310 120)⟩,⟨Z956,Z1657,Z2450,Z3661⟩⟩,⟨⟨⟨Z182,Z4017,Z182,Z182⟩,Z1182,(R u101 Z1932 101),(R u120 Z2840 120)⟩,⟨⟨Z512,Z4153,Z512,Z512⟩,Z1381,Z2117,(R u121 Z3132 121)⟩,⟨(R u79 Z773 79),Z1560,Z2341,Z3420⟩,⟨Z990,Z1756,Z2486,Z3752⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3767,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1001,(R Z1763 u97 97),(R u121 Z2516 121)⟩,⟨⟨Z187,Z4024,Z187,Z187⟩,Z1199,(R u101 Z1939 101),Z2851⟩,⟨Z522,Z1391,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z3150 121)⟩,⟨Z794,(R Z1576 u15 15),(R Z2354 u14 14),Z3445⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3825,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1044 21),Z1809,(R Z2593 u116 116)⟩,⟨⟨(R Z375 u136 136),Z4050,(R Z375 u136 136),(R Z375 u136 136)⟩,(R u120 Z1228 120),(R u101 Z1995 101),(R u120 (R Z2911 u116 116) 120)⟩,⟨(R u79 Z551 79),(R Z1445 u124 124),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3207⟩,⟨Z883,(R u79 Z1596 79),Z2387,Z3522⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3916,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1104 85),Z1846,(R u52 Z2651 52)⟩,⟨⟨(R u65 Z440 65),Z4078,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1296,Z2044,(R u121 Z2938 121)⟩,⟨Z600,Z1500,Z2262,Z3262⟩,⟨Z927,Z1639,(R u79 Z2418 79),Z3612⟩⟩,⟨⟨⟨Z159,(R (R Z3944 u14 14) u78 78),Z159,Z159⟩,(R u21 Z1144 21),(R u101 Z1889 101),(R u120 Z2795 120)⟩,⟨⟨(R Z484 u14 14),Z4126,(R Z484 u14 14),(R Z484 u14 14)⟩,Z1341,(R u57 Z2074 57),(R u121 Z3038 121)⟩,⟨(R (R Z669 u69 69) u78 78),Z1541,(R u101 Z2310 101),Z3321⟩,⟨Z970,Z1727,Z2465,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3793,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1017,Z1774,Z2551⟩,⟨⟨Z289,Z4032,Z289,Z289⟩,(R u120 Z1215 120),(R u37 Z1960 37),(R u120 Z2889 120)⟩,⟨(R Z534 u15 15),Z1422,Z2161,Z3178⟩,⟨(R (R Z798 u14 14) u15 15),Z1580,Z2366,Z3475⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3872,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1060 85),(R Z1814 u97 97),Z2607⟩,⟨⟨Z403,Z4056,Z403,Z403⟩,(R u57 Z1245 57),(R u101 Z2000 101),(R u57 Z2926 57)⟩,⟨(R u79 Z557 79),(R u21 Z1456 21),Z2218,Z3211⟩,⟨Z900,Z1601,Z2399,Z3546⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3923,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1108 85),Z1857,(R u60 (R u52 Z2662 52) 60)⟩,⟨⟨(R u65 Z450 65),Z4106,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u120 Z2049 120),(R u121 Z2942 121)⟩,⟨Z612,Z1511,(R Z2272 u124 124),Z3294⟩,⟨(R Z934 u81 81),Z1646,Z2425,Z3635⟩⟩,⟨⟨⟨Z173,(R (R Z3950 u14 14) u78 78),Z173,Z173⟩,(R u85 Z1159 85),Z1905,Z2806⟩,⟨⟨Z499,Z4134,Z499,Z499⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u121 Z2093 121),Z3105⟩,⟨(R u79 Z754 79),(R Z1550 u78 78),(R u101 Z2322 101),Z3326⟩,⟨Z980,Z1749,Z2474,Z3701⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3810,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1027,(R Z1788 u33 33),(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R u79 Z334 79),Z4038,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1219,(R u37 Z1971 37),(R u120 Z2900 120)⟩,⟨Z542,Z1428,Z2167,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z809 79),(R u79 Z1585 79),(R Z2377 u78 78),Z3495⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3902,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1076,Z1822,(R Z2641 u116 116)⟩,⟨⟨(R u1 Z408 1),Z4064,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u121 Z1265 121),Z2020,(R u121 Z2930 121)⟩,⟨Z567,(R u85 Z1475 85),Z2222,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R Z908 u17 17),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2409,Z3561⟩⟩,⟨⟨⟨Z146,Z3929,Z146,Z146⟩,Z1129,(R Z1867 u116 116),Z2770⟩,⟨⟨Z463,Z4114,Z463,Z463⟩,Z1328,(R u120 Z2054 120),(R u121 Z2977 121)⟩,⟨Z616,(R Z1521 u14 14),Z2276,(R u120 Z3304 120)⟩,⟨Z945,Z1654,Z2429,Z3647⟩⟩,⟨⟨⟨Z178,(R (R Z3954 u14 14) u78 78),Z178,Z178⟩,(R u85 Z1170 85),(R u37 Z1910 37),(R u120 Z2837 120)⟩,⟨⟨(R Z506 u78 78),Z4146,(R Z506 u78 78),(R Z506 u78 78)⟩,Z1372,(R u121 Z2106 121),(R u57 Z3117 57)⟩,⟨(R u79 Z760 79),Z1554,Z2332,Z3412⟩,⟨(R Z985 u81 81),Z1753,Z2483,Z3745⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3820,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1038 u116 116),Z1799,(R Z2589 u116 116)⟩,⟨⟨(R u79 Z346 79),Z4042,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u120 Z1223 120),(R u101 Z1985 101),(R u120 (R Z2907 u116 116) 120)⟩,⟨Z546,Z1437,Z2183,Z3200⟩,⟨(R u79 Z813 79),(R u79 Z1589 79),(R Z2381 u78 78),Z3505⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3908,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1081 21),(R u52 Z1834 52),(R Z2645 u116 116)⟩,⟨⟨(R u1 Z421 1),Z4070,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u121 Z1277 121),Z2029,(R u121 Z2934 121)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u85 Z1488 85),Z2254,Z3258⟩,⟨Z923,Z1633,Z2414,Z3608⟩⟩,⟨⟨⟨Z152,Z3933,Z152,Z152⟩,(R u21 Z1140 21),(R u37 Z1873 37),(R u120 Z2791 120)⟩,⟨⟨Z475,Z4122,Z475,Z475⟩,Z1337,Z2059,(R u121 Z2981 121)⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),Z1530,(R u37 Z2287 37),(R Z3313 u124 124)⟩,⟨(R Z959 u17 17),Z1658,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3663⟩⟩,⟨⟨⟨Z183,Z4018,Z183,Z183⟩,Z1187,(R u101 Z1933 101),(R u120 Z2841 120)⟩,⟨⟨Z515,Z4167,Z515,Z515⟩,Z1384,Z2135,(R u121 Z3137 121)⟩,⟨(R u79 Z774 79),Z1562,Z2343,Z3424⟩,⟨Z992,Z1757,Z2487,Z3755⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3769,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u52 Z1008 52),Z1765,(R (R (R Z2537 u81 81) u97 97) u117 117)⟩,⟨⟨Z188,Z4025,Z188,Z188⟩,(R Z1205 u56 56),Z1957,(R Z2858 u117 117)⟩,⟨Z528,Z1392,Z2144,(R Z3155 u117 117)⟩,⟨Z795,(R Z1577 u15 15),Z2356,Z3447⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3854,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1046 21),Z1810,Z2594⟩,⟨⟨Z400,Z4053,Z400,Z400⟩,Z1235,(R u101 Z1996 101),(R u57 Z2923 57)⟩,⟨Z554,(R Z1446 u124 124),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3208⟩,⟨Z894,Z1597,Z2388,Z3524⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3917,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1105 85),Z1848,(R u60 (R u52 Z2655 52) 60)⟩,⟨⟨(R u65 Z441 65),Z4103,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1305,(R u120 Z2045 120),(R u121 Z2939 121)⟩,⟨Z604,Z1501,Z2264,Z3263⟩,⟨Z929,Z1640,Z2420,Z3613⟩⟩,⟨⟨⟨Z160,(R (R Z3945 u14 14) u78 78),Z160,Z160⟩,(R Z1154 u151 151),(R u101 Z1891 101),Z2796⟩,⟨⟨Z488,Z4131,Z488,Z488⟩,Z1353,(R u57 Z2076 57),(R u121 Z3039 121)⟩,⟨(R u79 Z751 79),Z1544,(R u101 Z2311 101),Z3322⟩,⟨Z971,Z1729,Z2467,Z3690⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3794,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z1018,Z1782,(R u52 Z2553 52)⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4033,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,Z1216,(R u37 Z1961 37),(R u120 Z2894 120)⟩,⟨(R Z538 u15 15),Z1423,Z2164,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R (R Z799 u14 14) u15 15),(R u79 Z1582 79),Z2367,Z3488⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3895,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1062 85),(R Z1817 u97 97),Z2613⟩,⟨⟨Z404,Z4057,Z404,Z404⟩,(R u57 Z1248 57),Z2009,(R u57 Z2927 57)⟩,⟨Z558,(R u21 Z1458 21),Z2219,Z3227⟩,⟨Z901,Z1606,(R Z2404 u15 15),Z3550⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3924,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1109 85),Z1862,(R u60 (R u52 Z2667 52) 60)⟩,⟨⟨Z455,Z4107,Z455,Z455⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2050,(R u121 Z2943 121)⟩,⟨Z613,Z1513,(R Z2273 u124 124),(R u120 Z3298 120)⟩,⟨Z936,Z1647,(R u79 Z2426 79),Z3639⟩⟩,⟨⟨⟨Z175,(R (R Z3951 u14 14) u78 78),Z175,Z175⟩,(R u85 Z1166 85),(R u37 Z1906 37),Z2823⟩,⟨⟨Z500,Z4139,Z500,Z500⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u121 Z2096 121),(R u57 Z3106 57)⟩,⟨(R u79 Z755 79),(R Z1551 u78 78),Z2325,Z3327⟩,⟨Z981,Z1750,Z2477,Z3703⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3813,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1029,Z1796,Z2574⟩,⟨⟨(R u79 Z335 79),Z4039,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1220,(R u37 Z1972 37),(R u120 Z2901 120)⟩,⟨(R u79 Z543 79),Z1431,Z2168,Z3187⟩,⟨(R u79 Z810 79),Z1586,(R Z2378 u78 78),Z3498⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3903,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1077 21),(R u52 Z1824 52),(R Z2642 u116 116)⟩,⟨⟨(R u1 Z414 1),Z4067,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u121 Z1268 121),Z2022,(R u121 Z2931 121)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u85 Z1481 85),Z2250,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z920,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2411,Z3598⟩⟩,⟨⟨⟨Z147,Z3930,Z147,Z147⟩,(R u21 Z1130 21),(R Z1868 u116 116),Z2771⟩,⟨⟨Z469,Z4115,Z469,Z469⟩,Z1331,Z2055,(R u121 Z2978 121)⟩,⟨Z617,(R Z1524 u14 14),(R u37 Z2278 37),(R u120 Z3305 120)⟩,⟨Z953,Z1655,Z2435,Z3649⟩⟩,⟨⟨⟨Z180,(R (R Z3959 u14 14) u78 78),Z180,Z180⟩,(R u85 Z1171 85),(R u37 Z1911 37),(R u120 Z2838 120)⟩,⟨⟨(R Z507 u78 78),Z4147,(R Z507 u78 78),(R Z507 u78 78)⟩,Z1375,(R u121 Z2109 121),(R u57 Z3118 57)⟩,⟨(R u79 Z771 79),Z1557,Z2335,Z3415⟩,⟨(R Z988 u81 81),Z1754,Z2484,Z3747⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3821,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1039 u116 116),Z1800,(R Z2590 u116 116)⟩,⟨⟨(R Z349 u69 69),Z4043,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u120 Z1224 120),(R u101 Z1986 101),(R u120 (R Z2908 u116 116) 120)⟩,⟨Z547,(R Z1442 u124 124),Z2185,Z3204⟩,⟨Z820,(R u79 Z1591 79),Z2382,Z3517⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3909,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1083 21),(R u52 Z1837 52),Z2646⟩,⟨⟨(R Z429 u137 137),Z4071,(R Z429 u137 137),(R Z429 u137 137)⟩,(R u121 Z1280 121),(R Z2034 u56 56),(R u121 Z2935 121)⟩,⟨Z592,(R u85 Z1490 85),Z2256,Z3259⟩,⟨Z924,Z1635,(R u79 Z2415 79),Z3609⟩⟩,⟨⟨⟨Z155,Z3938,Z155,Z155⟩,(R u21 Z1141 21),(R u37 Z1875 37),(R u120 Z2792 120)⟩,⟨⟨Z479,Z4123,Z479,Z479⟩,Z1338,Z2064,(R u121 Z2982 121)⟩,⟨(R u79 Z656 79),Z1533,(R Z2299 u173 173),Z3317⟩,⟨Z967,Z1712,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3665⟩⟩,⟨⟨⟨Z184,Z4019,Z184,Z184⟩,Z1190,(R u101 Z1934 101),(R u120 Z2842 120)⟩,⟨Z516,Z1388,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z3138 121)⟩,⟨(R u79 Z775 79),Z1566,Z2346,Z3427⟩,⟨(R u52 Z993 52),Z1758,Z2488,Z3756⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
