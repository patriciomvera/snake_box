import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s2598907 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211529) (lf 57349) (lf 57349)) (lf 1324114368627277863) (lf 15503909063) (lf 15906709701)) (node (node (lf 92919001325701) (lf 3293509) (lf 92919001325701) (lf 92919001325701)) (lf 12819243183) (lf 16040714439) (lf 139104396091597)) (node (node (lf 12147925139) (lf 92369177608216) (lf 12147925139) (lf 12147925139)) (lf 101716973625493) (lf 52232641470535) (lf 2056437)) (node (node (lf 14832279693) (lf 136354475212896) (lf 14832279693) (lf 14832279693)) (lf 9298023808194401697964) (lf 15101305051) (lf 141304224768237))) (node (node (node (lf 4630814725) (lf 3244315) (lf 4630814725) (lf 4630814725)) (lf 97318121824421) (lf 1044953874766020804) (lf 495453140528414790)) (node (node (lf 1216014783430647814) (lf 3293521) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 35737416605737) (lf 15101206735) (lf 13503521126143398363182)) (node (node (lf 47830433718279) (lf 123156577386536) (lf 47830433718279) (lf 47830433718279)) (lf 136902151184537) (lf 123709622509781) (lf 2040053)) (node (lf 999903581619536014) (lf 1144019871287689390) (lf 53332690034775) (lf 69827176546366))) (node (node (node (lf 1543626759) (lf 3227943) (lf 1543626759) (lf 1543626759)) (lf 163831125229612) (lf 6241787981) (lf 66527500754985)) (node (node (lf 6493974569610265067656) (lf 3342691) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 132503030849681) (lf 5839167571) (lf 1974385)) (node (node (lf 17593863946260) (lf 1572928) (lf 17593863946260) (lf 17593863946260)) (lf 12685107355) (lf 16711950553) (lf 141303956283577)) (node (lf 15100813465) (lf 141300197728417) (lf 140202833862863) (lf 141304358969569))) (node (node (node (lf 13745036271623) (lf 3195197) (lf 13745036271623) (lf 13745036271623)) (lf 11611185293) (lf 1695823) (lf 2040041)) (node (node (lf 12013756563) (lf 3219847) (lf 12013756563) (lf 12013756563)) (lf 12550840499) (lf 50583239802900) (lf 141303419347121)) (node (node (lf 1269787) (lf 139650862661696) (lf 1269787) (lf 1269787)) (lf 106115557187765) (lf 14967070875) (lf 16980599003)) (node (lf 1315075283132653572) (lf 1745093) (lf 53332622934096) (lf 9482770506747171700928)))) (node (node (node (node (lf 1106053) (lf 3293453) (lf 1106053) (lf 1106053)) (lf 127005338443943) (lf 118211393151111) (lf 1099008067021586596)) (node (node (lf 10268844169) (lf 3227975) (lf 10268844169) (lf 10268844169)) (lf 11745419407) (lf 16040714383) (lf 16980484269)) (node (node (lf 12147957909) (lf 116558433779736) (lf 12147957909) (lf 12147957909)) (lf 9002857885867424759956) (lf 47834259308566) (lf 2056439)) (node (node (lf 990895282853200012) (lf 136354877866086) (lf 990895282853200012) (lf 990895282853200012)) (lf 1432179870104240174) (lf 123709890928845) (lf 139104127525053))) (node (node (node (lf 11074084997) (lf 3178785) (lf 11074084997) (lf 11074084997)) (lf 101716705222821) (lf 1044953874766020744) (lf 128108608413863)) (node (node (lf 13892722831) (lf 3244381) (lf 13892722831) (lf 13892722831)) (lf 62126769446957) (lf 123709085573265) (lf 140203907735759)) (node (node (lf 118207768879251) (lf 138549740404776) (lf 118207768879251) (lf 118207768879251)) (lf 1116998273120764056) (lf 15101272279) (lf 16980549845)) (node (lf 53328528744465) (lf 35738356162593) (lf 69825498701903) (lf 141304358985951))) (node (node (node (lf 2582715319200744800263) (lf 3162411) (lf 2582715319200744800263) (lf 2582715319200744800263)) (lf 1417261) (lf 5167947789) (lf 16712016103)) (node (node (lf 7674638256168252833928) (lf 3342697) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 106114751766673) (lf 5839151123) (lf 62129722499121)) (node (node (lf 119307280507029) (lf 1884262) (lf 119307280507029) (lf 119307280507029)) (lf 9224227824150620029082) (lf 9150593986187843240088) (lf 9445854497302812229816)) (node (lf 10805780625) (lf 9445602264933595545776) (lf 14967070935) (lf 141304358772929))) (node (node (node (lf 22541666164741) (lf 3326269) (lf 22541666164741) (lf 22541666164741)) (lf 15906218125) (lf 6375989319) (lf 136905372803241)) (node (node (lf 29138736029715) (lf 92368640737296) (lf 29138736029715) (lf 29138736029715)) (lf 1482805) (lf 121510330785941) (lf 8892402629997261095088)) (node (node (lf 1269907) (lf 131955623329876) (lf 1269907) (lf 1269907)) (lf 139100906021045) (lf 53332555817045) (lf 16846119099)) (node (lf 99517145063557) (lf 13758931077) (lf 53332488618016) (lf 3162371)))) (node (node (node (node (lf 1089541) (lf 3277077) (lf 1089541) (lf 1089541)) (lf 126455515504774) (lf 14564253893) (lf 1099008067021340836)) (node (node (lf 1207006484530044932) (lf 3162443) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 16040452239) (lf 53331750412305) (lf 1957999)) (node (node (lf 117110136316053) (lf 131951596797976) (lf 117110136316053) (lf 117110136316053)) (lf 106115288703145) (lf 122609976631495) (lf 2056419)) (node (node (lf 14966595739) (lf 138554572243056) (lf 14966595739) (lf 14966595739)) (lf 1432213954964701230) (lf 15101305037) (lf 9445872513899808129212))) (node (node (node (lf 11074183301) (lf 3178789) (lf 11074183301) (lf 11074183301)) (lf 8560118009301034123428) (lf 745551) (lf 9076870068535266394278)) (node (node (lf 927837190414786694) (lf 3211615) (lf 927837190414786694) (lf 927837190414786694)) (lf 62126769446929) (lf 14027432081) (lf 140203773452463)) (node (node (lf 14429642899) (lf 116560312827956) (lf 14429642899) (lf 14429642899)) (lf 4228358203) (lf 14564384921) (lf 16443416757)) (node (lf 1297089471455625232) (lf 35738289143840) (lf 12913288357932669026382) (lf 9445881521099197104318))) (node (node (node (lf 10134610055) (lf 3309867) (lf 10134610055) (lf 10134610055)) (lf 4094009381) (lf 15906513101) (lf 16175145191)) (node (node (lf 1812127763) (lf 3309933) (lf 1812127763) (lf 1812127763)) (lf 132504104607913) (lf 14295916691) (lf 508967238280806448)) (node (node (lf 101715094446217) (lf 2080894) (lf 101715094446217) (lf 101715094446217)) (lf 68723570860085) (lf 8255152219) (lf 2056315)) (node (lf 15100813457) (lf 9445602263833815416992) (lf 17114587351) (lf 141304224686305))) (node (node (node (lf 84122371432583) (lf 3277119) (lf 84122371432583) (lf 84122371432583)) (lf 4228259887) (lf 6375989263) (lf 68727060930637)) (node (node (lf 46730922074117) (lf 116557896908816) (lf 46730922074117) (lf 46730922074117)) (lf 33538661720085) (lf 119311307415701) (lf 1007715)) (node (node (lf 14698111123) (lf 123159664394326) (lf 14698111123) (lf 14698111123)) (lf 139101174472885) (lf 68725987057749) (lf 68727732019261)) (node (lf 12148121765) (lf 47834057990151) (lf 8302034753247350751392) (lf 3227907)))) (node (node (node (node (lf 2483134469) (lf 3277079) (lf 2483134469) (lf 2483134469)) (lf 468400752277372964) (lf 14027382921) (lf 61029808365639)) (node (node (lf 11610988677) (lf 3293515) (lf 11610988677) (lf 11610988677)) (lf 26941189333009) (lf 62127843418129) (lf 69826572574799)) (node (node (lf 117110136283269) (lf 98967321215016) (lf 117110136283269) (lf 117110136283269)) (lf 136901614280873) (lf 9076798002144061571222) (lf 1859763)) (node (node (lf 855771900466610318) (lf 139654889193596) (lf 855771900466610318) (lf 855771900466610318)) (lf 140200686117039) (lf 16980353237) (lf 69827243663455))) (node (node (node (lf 1105927) (lf 3309861) (lf 1105927) (lf 1105927)) (lf 8560118009301034107016) (lf 1794255) (lf 9076870067985174806694)) (node (node (lf 2951623176328392572936) (lf 3342687) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 97318524493969) (lf 15101206673) (lf 1144046262788341934)) (node (node (lf 18143619768341) (lf 131953475846196) (lf 18143619768341) (lf 18143619768341)) (lf 4228341811) (lf 123709622493337) (lf 17114783975)) (node (lf 1581217) (lf 141300197744825) (lf 15101321435) (lf 141304359002353))) (node (node (node (lf 13355901063) (lf 3227955) (lf 13355901063) (lf 13355901063)) (lf 11879686309) (lf 15906611405) (lf 15638257833)) (node (node (lf 10134659219) (lf 3285391) (lf 10134659219) (lf 10134659219)) (lf 1466419) (lf 981902380739747986) (lf 132507192107217)) (node (node (lf 7969822190145161576596) (lf 126456722931776) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 68723570810925) (lf 14967087323) (lf 8523833435)) (node (lf 1351717) (lf 178125984538628) (lf 53332690051153) (lf 141303956250817))) (node (node (node (lf 10268778631) (lf 3178821) (lf 10268778631) (lf 10268778631)) (lf 4228243471) (lf 14966989007) (lf 1639378441399271468)) (node (node (lf 10182981059645083369476) (lf 131951059927056) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 32988905898004) (lf 9002984002601856041108) (lf 811059)) (node (node (lf 12684845205) (lf 138552827412566) (lf 12684845205) (lf 12684845205)) (lf 12685058221) (lf 12839492374438441861196) (lf 68727664902204)) (node (lf 1368103) (lf 1468229558850871302) (lf 9445746396616225063072) (lf 3318163))))) (node (node (node (node (node (lf 155653) (lf 3227913) (lf 155653) (lf 155653)) (lf 1324114368224616454) (lf 14430036103) (lf 15906709669)) (node (node (lf 10268778629) (lf 3342661) (lf 10268778629) (lf 10268778629)) (lf 11879702671) (lf 13893165199) (lf 139104396091565)) (node (node (lf 14295408787) (lf 98966247473176) (lf 14295408787) (lf 14295408787)) (lf 103915996881045) (lf 52232641372183) (lf 2007267)) (node (node (lf 846764701211852940) (lf 138553498501216) (lf 846764701211852940) (lf 846764701211852940)) (lf 1564735) (lf 139103053766869) (lf 141304224768189))) (node (node (node (lf 2508919334607006007301) (lf 3277083) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 101716168335525) (lf 972891882010476680) (lf 495453140528414758)) (node (node (lf 9731956871) (lf 3162451) (lf 9731956871) (lf 9731956871)) (lf 26941055115281) (lf 16174948559) (lf 140203907735783)) (node (node (lf 1252013892092182534) (lf 126455112319016) (lf 1252013892092182534) (lf 1252013892092182534)) (lf 136901614182553) (lf 14564384981) (lf 16712114389)) (node (lf 999903581216882830) (lf 1581121) (lf 69825498701915) (lf 69827176415294))) (node (node (node (lf 2617434119) (lf 3260711) (lf 2617434119) (lf 2617434119)) (lf 1433773) (lf 7315529805) (lf 66528037642281)) (node (node (lf 7674566190327676371080) (lf 3178857) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 106114751766697) (lf 6107603027) (lf 62129856946257)) (node (node (lf 13745371906056) (lf 1736788) (lf 13745371906056) (lf 13745371906056)) (lf 12819325083) (lf 15101272217) (lf 141303956054201)) (node (lf 12953329809) (lf 141300197695665) (lf 15101321423) (lf 141304358969537))) (node (node (node (lf 22541129293831) (lf 3244349) (lf 22541129293831) (lf 22541129293831)) (lf 15906218149) (lf 5436465223) (lf 16712016041)) (node (node (lf 14161240211) (lf 3277179) (lf 14161240211) (lf 14161240211)) (lf 12148170899) (lf 46734747664404) (lf 132507057660081)) (node (node (lf 155035032051730) (lf 117661971955796) (lf 155035032051730) (lf 155035032051730)) (lf 12953559227) (lf 14698569883) (lf 16980598971)) (node (lf 1315079681447600132) (lf 14295801989) (lf 436900847076114464) (lf 9482770506746634698944)))) (node (node (node (node (lf 1204357) (lf 3162383) (lf 1204357) (lf 1204357)) (lf 127004935774343) (lf 127007486173319) (lf 1062977070576468132)) (node (node (lf 11342585993) (lf 3260743) (lf 11342585993) (lf 11342585993)) (lf 16040452263) (lf 8781650092566125265038) (lf 15906480301)) (node (node (lf 14295441557) (lf 117657945423896) (lf 14295441557) (lf 14295441557)) (lf 9002839869819446395028) (lf 51682885550102) (lf 2023651)) (node (node (lf 990895282450497676) (lf 138553901154406) (lf 990895282450497676) (lf 990895282450497676)) (lf 1432213955031851066) (lf 139103322218709) (lf 9445872513900345131228))) (node (node (node (lf 13221568645) (lf 3244321) (lf 13221568645) (lf 13221568645)) (lf 101716168319113) (lf 1044953874766004360) (lf 127008828350631)) (node (node (lf 11745222791) (lf 3277149) (lf 11745222791) (lf 11745222791)) (lf 35737416572945) (lf 132505178595473) (lf 140203907735727)) (node (node (lf 10268893319) (lf 139649252048936) (lf 10268893319) (lf 10268893319)) (lf 1116994424494424216) (lf 136904298930391) (lf 16980549813)) (node (lf 53330676293657) (lf 35738221944865) (lf 69825364451415) (lf 9445881521099734106334))) (node (node (node (lf 10134560903) (lf 3195179) (lf 10134560903) (lf 10134560903)) (lf 3288703013) (lf 7315628109) (lf 1908967)) (node (node (lf 1204243) (lf 3178861) (lf 1204243) (lf 1204243)) (lf 132504104607917) (lf 12470404365078758055954) (lf 508967238281003088)) (node (node (lf 101715631349911) (lf 1966192) (lf 101715631349911) (lf 101715631349911)) (lf 1548349) (lf 1794139) (lf 9187586568371679461560)) (node (lf 12953329817) (lf 9445602264933595545760) (lf 17114587355) (lf 141304224751857))) (node (node (node (lf 22541666230281) (lf 3162431) (lf 22541666230281) (lf 22541666230281)) (lf 8707709976289488437388) (lf 7449731143) (lf 16175145129)) (node (node (lf 46730922074131) (lf 98965710602256) (lf 46730922074131) (lf 46730922074131)) (lf 33538661834789) (lf 117112149942421) (lf 9445818464107209818288)) (node (node (lf 1532059) (lf 136353669906516) (lf 1532059) (lf 1532059)) (lf 16980091067) (lf 68725987057755) (lf 1144052860663316666)) (node (lf 12148088997) (lf 14295801989) (lf 141302345490653) (lf 3187075)))) (node (node (node (node (lf 1409359877) (lf 3293461) (lf 1409359877) (lf 1409359877)) (lf 1384489) (lf 13356277897) (lf 1892455)) (node (node (lf 9731940485) (lf 3195211) (lf 9731940485) (lf 9731940485)) (lf 8781505959783715618958) (lf 62127843434513) (lf 69826572574823)) (node (node (lf 12147925125) (lf 136349643374616) (lf 12147925125) (lf 12147925125)) (lf 106115288703129) (lf 122609976533143) (lf 2056403)) (node (node (lf 12819112087) (lf 139654083887216) (lf 12819112087) (lf 12819112087)) (lf 12953575611) (lf 16980386013) (lf 9335178535360133824700))) (node (node (node (lf 13221666949) (lf 3195173) (lf 13221666949) (lf 13221666949)) (lf 8560081976655523119240) (lf 181425459019852) (lf 8781695141208057757862)) (node (node (lf 1187857) (lf 3277151) (lf 1187857) (lf 1187857)) (lf 91880723694654925561987088) (lf 132506252353741) (lf 131407143362735)) (node (node (lf 14429642887) (lf 117659824472116) (lf 14429642887) (lf 14429642887)) (lf 4094124083) (lf 136903762043033) (lf 17114800375)) (node (lf 1297089473536073744) (lf 35738289045536) (lf 12913288357382577635406) (lf 9445881518900173848766))) (node (node (node (lf 11208351879) (lf 3326251) (lf 11208351879) (lf 11208351879)) (lf 7315234853) (lf 14832738501) (lf 132506789404841)) (node (node (lf 3422740499) (lf 3342701) (lf 3422740499) (lf 3422740499)) (lf 132503030800529) (lf 14698602707) (lf 508967238012370992)) (node (node (lf 119309428007061) (lf 116561118134336) (lf 119309428007061) (lf 119309428007061)) (lf 35738221977645) (lf 6376087635) (lf 8523849851)) (node (lf 15101075617) (lf 1613893) (lf 17114587343) (lf 141304224686273))) (node (node (node (lf 92918464454791) (lf 3309887) (lf 92918464454791) (lf 92918464454791)) (lf 7449485359) (lf 7449731087) (lf 68727060930605)) (node (node (lf 46732801155093) (lf 117657408552976) (lf 46732801155093) (lf 46732801155093)) (lf 32988906012708) (lf 9003002018649834406084) (lf 1007699)) (node (node (lf 12550627475) (lf 126458199326806) (lf 12550627475) (lf 12550627475)) (lf 12953559213) (lf 68725987057741) (lf 68727731888189)) (node (lf 11611185285) (lf 56630687883271) (lf 9445746397716005191840) (lf 3252619)))) (node (node (node (node (lf 4630618117) (lf 3293463) (lf 4630618117) (lf 4630618117)) (lf 468396903785332744) (lf 14564335813) (lf 61029808365607)) (node (node (lf 13758472325) (lf 3342667) (lf 13758472325) (lf 13758472325)) (lf 62125695688745) (lf 62128917192721) (lf 69826572574767)) (node (node (lf 7822230218758660702340) (lf 1376296) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 136901614280857) (lf 9076770979996205891734) (lf 1728691)) (node (lf 999887088542466190) (lf 17114341567) (lf 16980353229) (lf 69827243532351))) (node (node (node (lf 1543577607) (lf 3326245) (lf 1543577607) (lf 1543577607)) (lf 385069) (lf 14631420108) (lf 1908841)) (node (node (lf 2951695233922430500872) (lf 3162467) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 132503030849705) (lf 16174948497) (lf 1080995317645164718)) (node (node (lf 13745439023113) (lf 136351522422836) (lf 13745439023113) (lf 13745439023113)) (lf 8254906427) (lf 16711885013) (lf 17114783959)) (node (lf 1843361) (lf 141300197744817) (lf 123710025162959) (lf 141304359002337))) (node (node (node (lf 13356032135) (lf 3277107) (lf 13356032135) (lf 13356032135)) (lf 12685025453) (lf 14832738445) (lf 16712081641)) (node (node (lf 10403094675) (lf 3342703) (lf 10403094675) (lf 10403094675)) (lf 3959857203) (lf 1744981) (lf 141303419363505)) (node (node (lf 7969822186296669536392) (lf 131954281152576) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 11658630518499585720364) (lf 14832853147) (lf 8523833403)) (node (lf 29140078370853) (lf 14295867589) (lf 53332690051105) (lf 141303956119745))) (node (node (node (lf 11342520455) (lf 3195205) (lf 11342520455) (lf 11342520455)) (lf 7449600047) (lf 16040730831) (lf 16980517101)) (node (node (lf 10268876947) (lf 136349106503696) (lf 10268876947) (lf 10268876947)) (lf 101716973740197) (lf 9003002017000365523092) (lf 679987)) (node (node (lf 14832328853) (lf 139652339056726) (lf 14832328853) (lf 14832328853)) (lf 139100905971885) (lf 12839492372788973043788) (lf 68727664771132)) (node (lf 56628003282983) (lf 14430101703) (lf 1859683) (lf 3326211))))) (node (node (node (node (node (lf 155655) (lf 3293449) (lf 155655) (lf 155655)) (lf 1324114368627269638) (lf 15503777927) (lf 15906414757)) (node (node (lf 11342520453) (lf 3162439) (lf 11342520453) (lf 11342520453)) (lf 16040468655) (lf 16040845519) (lf 132507057627309)) (node (node (lf 117110136283283) (lf 1245208) (lf 117110136283283) (lf 117110136283283)) (lf 6936804533563976614036) (lf 51682885648454) (lf 2007251)) (node (node (lf 990879889287708812) (lf 139653010145376) (lf 990879889287708812) (lf 990879889287708812)) (lf 69823350956091) (lf 14832853205) (lf 141304224653533))) (node (node (node (lf 9463472261) (lf 3293467) (lf 9463472261) (lf 9463472261)) (lf 101716705222823) (lf 1044949476048404616) (lf 468430992672604198)) (node (node (lf 113809185431687) (lf 3178845) (lf 113809185431687) (lf 113809185431687)) (lf 62125695672361) (lf 14027448465) (lf 132507192058063)) (node (node (lf 1252047976952643590) (lf 131952670539816) (lf 1252047976952643590) (lf 1252047976952643590)) (lf 864792845361676440) (lf 136903762043093) (lf 16712114357)) (node (lf 1318945) (lf 35738356260913) (lf 53332690001999) (lf 69826371108926))) (node (node (node (lf 4764917767) (lf 3309863) (lf 4764917767) (lf 4764917767)) (lf 1532079) (lf 6241755205) (lf 1621357445551800360)) (node (node (lf 7674638256168252850316) (lf 3211625) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 97318390276241) (lf 5704933395) (lf 62129856946225)) (node (node (lf 17593863946248) (lf 1753174) (lf 17593863946248) (lf 17593863946248)) (lf 12550824091) (lf 136904298930329) (lf 9445854497302812360920)) (node (lf 15100813457) (lf 141300197695649) (lf 17114603743) (lf 141304358904033))) (node (node (node (lf 22541666164743) (lf 3277117) (lf 22541666164743) (lf 22541666164743)) (lf 12684992653) (lf 6376005711) (lf 1908905)) (node (node (lf 7748434236364146507923) (lf 3342715) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12550824083) (lf 50583239688212) (lf 9445818464107210014928)) (node (node (lf 155037179535378) (lf 123159530176596) (lf 155037179535378) (lf 155037179535378)) (lf 139101174472891) (lf 9224371956933029675162) (lf 17114816731)) (node (lf 99517413531813) (lf 1613957) (lf 53332622934048) (lf 9482770504547611443392)))) (node (node (node (node (lf 1204359) (lf 3211535) (lf 1204359) (lf 1204359)) (lf 127005338427527) (lf 127008023044231) (lf 1099005867595432100)) (node (node (lf 11342651529) (lf 3293511) (lf 11342651529) (lf 11342651529)) (lf 12819226767) (lf 1712209) (lf 139104127393965)) (node (node (lf 99516071190661) (lf 123155503644696) (lf 99516071190661) (lf 99516071190661)) (lf 9002857884217955877012) (lf 423386199232135190) (lf 2023635)) (node (node (lf 990895282853150860) (lf 139653412798566) (lf 990895282853150860) (lf 990895282853150860)) (lf 11732696719620923932718) (lf 15101305045) (lf 9445872513900345131196))) (node (node (node (lf 11074117765) (lf 3293473) (lf 11074117765) (lf 11074117765)) (lf 101716705222793) (lf 647245) (lf 131407143297191)) (node (node (lf 13892706439) (lf 3293533) (lf 13892706439) (lf 13892706439)) (lf 62126769446953) (lf 15101206733) (lf 132507191861423)) (node (node (lf 14429659287) (lf 1474612) (lf 14429659287) (lf 14429659287)) (lf 1116998273120665752) (lf 123709622509721) (lf 2007253)) (node (lf 53330676293649) (lf 292768064666468384) (lf 69825364418639) (lf 9445881521099734106302))) (node (node (node (lf 11208302727) (lf 3244331) (lf 11208302727) (lf 11208302727)) (lf 4094042157) (lf 14027432133) (lf 15638257833)) (node (node (lf 1543675923) (lf 3195245) (lf 1543675923) (lf 1543675923)) (lf 132503030833297) (lf 14430150867) (lf 508967238281003056)) (node (node (lf 101715094462601) (lf 2031736) (lf 101715094462601) (lf 101715094462601)) (lf 35738222026805) (lf 6376104027) (lf 9445854497302006923448)) (node (lf 15100813465) (lf 9445602264933595480224) (lf 140202699579599) (lf 141304224751841))) (node (node (node (lf 9739988966106397196292) (lf 3211583) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 1433647) (lf 5302181903) (lf 16712016041)) (node (node (lf 46732801122323) (lf 1179664) (lf 46732801122323) (lf 46732801122323)) (lf 33538661834773) (lf 121510599237829) (lf 9445818464106941382832)) (node (node (lf 1794203) (lf 138552693194836) (lf 1794203) (lf 1794203)) (lf 106115557138605) (lf 68725718605909) (lf 2072701)) (node (lf 11342749829) (lf 1630279) (lf 141302345474257) (lf 3195139)))) (node (node (node (node (lf 2483101701) (lf 3211543) (lf 2483101701) (lf 2483101701)) (lf 26940786647049) (lf 14564335815) (lf 57731273482311)) (node (node (lf 11611021453) (lf 3244363) (lf 11611021453) (lf 11611021453)) (lf 1450033) (lf 62128917192781) (lf 62129856897103)) (node (node (lf 14295408773) (lf 138548666662936) (lf 14295408773) (lf 14295408773)) (lf 136902151184565) (lf 9076798002144061571270) (lf 2056371)) (node (node (lf 12819062927) (lf 138555109113976) (lf 12819062927) (lf 12819062927)) (lf 140200686117051) (lf 139103053717709) (lf 9445872510601273245884))) (node (node (node (lf 13221798021) (lf 3227941) (lf 13221798021) (lf 13221798021)) (lf 8560118005452542083208) (lf 1695949) (lf 9076843046387410583718)) (node (node (lf 44532435656713) (lf 3293535) (lf 44532435656713) (lf 44532435656713)) (lf 91882494582086001678942224) (lf 132505178579089) (lf 140203773255855)) (node (node (lf 963853893275631750) (lf 123157382692916) (lf 963853893275631750) (lf 963853893275631750)) (lf 4094124059) (lf 15101272277) (lf 16712130791)) (node (lf 1319065) (lf 35738154827808) (lf 123710025195735) (lf 9408965512754617893054))) (node (node (node (lf 13355835527) (lf 3178801) (lf 13355835527) (lf 13355835527)) (lf 4094009357) (lf 15906480325) (lf 16712016103)) (node (node (lf 5570224147) (lf 3211631) (lf 5570224147) (lf 5570224147)) (lf 132504104607889) (lf 14430134419) (lf 508966138500743216)) (node (node (lf 6789122479188201341064) (lf 117660629778496) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 68723839311925) (lf 8255168603) (lf 8389615707)) (node (lf 123705863905425) (lf 46734412128261) (lf 9371954918371161194702) (lf 141304224555201))) (node (node (node (lf 9731907719) (lf 3326271) (lf 9731907719) (lf 9731907719)) (lf 4228243495) (lf 4058707078566841466894) (lf 62129722466349)) (node (node (lf 46732801122309) (lf 123154966773776) (lf 46732801122309) (lf 46732801122309)) (lf 32988906012692) (lf 8117540287063797563540) (lf 1007667)) (node (node (lf 14698111123) (lf 131955757547606) (lf 14698111123) (lf 14698111123)) (lf 139101174472877) (lf 68725718556749) (lf 68726792364093)) (node (lf 12148056197) (lf 1468229559387799623) (lf 9445746397716005126304) (lf 3260675)))) (node (node (node (node (lf 2483200005) (lf 3326231) (lf 2483200005) (lf 2483200005)) (lf 468400752277372936) (lf 14564237449) (lf 56631493189671)) (node (node (lf 918828891648401540) (lf 3178833) (lf 918828891648401540) (lf 918828891648401540)) (lf 62126769446959) (lf 12396644407632502292496) (lf 69826438291535)) (node (node (lf 1237015) (lf 105564391079976) (lf 1237015) (lf 1237015)) (lf 106115288604825) (lf 9076798002144061472918) (lf 9224480056518695862450)) (node (lf 999903581619568790) (lf 17114325179) (lf 9298167940976811344076) (lf 69826438225983))) (node (node (node (lf 2617319431) (lf 3162407) (lf 2617319431) (lf 2617319431)) (lf 483373) (lf 1679437) (lf 66528037642343)) (node (node (lf 2951695242168969052168) (lf 3228003) (lf 2951695242168969052168) (lf 2951695242168969052168)) (lf 106114751783057) (lf 132506252353681) (lf 1144046262788145326)) (node (node (lf 18143619768329) (lf 138550545711156) (lf 18143619768329) (lf 18143619768329)) (lf 4501284810151336230938) (lf 14564368537) (lf 16577781975)) (node (lf 10805780625) (lf 141300197728441) (lf 140202833862871) (lf 141304359002305))) (node (node (node (lf 7305658333200028598407) (lf 3309875) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15906250925) (lf 15906480269) (lf 1974505)) (node (node (lf 12013707411) (lf 3252619) (lf 12013707411) (lf 12013707411)) (lf 3557187603) (lf 51132995510293) (lf 141303419347177)) (node (node (lf 7969822190145161576584) (lf 136352327729216) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 11658900736126696767532) (lf 14967070931) (lf 13946306041455445753914)) (node (lf 29139809902597) (lf 1679557) (lf 53332689952801) (lf 141303419248833))) (node (node (node (lf 84122371432581) (lf 3227973) (lf 84122371432581) (lf 84122371432581)) (lf 4058562945784431820814) (lf 14027448463) (lf 16175177933)) (node (node (lf 99516071190675) (lf 138548129792016) (lf 99516071190675) (lf 99516071190675)) (lf 99517816152213) (lf 9003002018649834291348) (lf 67076786634802)) (node (node (lf 12684845197) (lf 126458870415456) (lf 12684845197) (lf 12684845197)) (lf 16980091061) (lf 123709890978005) (lf 563017030879117372)) (node (lf 56627600613383) (lf 15503843527) (lf 23757373539) (lf 3350935))))) (node (node (node (node (node (lf 141838207991812) (lf 3326217) (lf 141838207991812) (lf 141838207991812)) (lf 96218610196615) (lf 127008023109831) (lf 1099008067021586628)) (node (node (lf 92919001391241) (lf 3211591) (lf 92919001391241) (lf 92919001391241)) (lf 12819226791) (lf 14966972559) (lf 16980484301)) (node (node (lf 10268876933) (lf 105563317338136) (lf 10268876933) (lf 10268876933)) (lf 9002857885867424759972) (lf 51682885648406) (lf 2007219)) (node (node (lf 990895282853200020) (lf 131956831289446) (lf 990895282853200020) (lf 990895282853200020)) (lf 69823350956079) (lf 16980353243) (lf 141304224653501))) (node (node (node (lf 10000343173) (lf 3326235) (lf 10000343173) (lf 10000343173)) (lf 101716168335497) (lf 1044953874094915720) (lf 495453140528185382)) (node (node (lf 11745239183) (lf 3195229) (lf 11745239183) (lf 11745239183)) (lf 35737416605713) (lf 132506252353743) (lf 132507192058031)) (node (node (lf 10268893331) (lf 136350717116456) (lf 10268893331) (lf 10268893331)) (lf 1116998273120764072) (lf 119311441764505) (lf 2072821)) (node (lf 35736342700049) (lf 35738356260897) (lf 69825498701911) (lf 141304358985967))) (node (node (node (lf 4765048839) (lf 3326247) (lf 4765048839) (lf 4765048839)) (lf 12483674284) (lf 7315497029) (lf 16175145191)) (node (node (lf 7674638256168252850312) (lf 3228009) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 132503030833321) (lf 6107619411) (lf 62129856716849)) (node (node (lf 17593863929864) (lf 1835104) (lf 17593863929864) (lf 17593863929864)) (lf 16845856923) (lf 16711884953) (lf 9445854497302812360888)) (node (lf 15101075617) (lf 7121298999747529801888) (lf 140202699612375) (lf 141304358904001))) (node (node (node (lf 13745036271621) (lf 3309885) (lf 13745036271621) (lf 13745036271621)) (lf 15906349229) (lf 7449747535) (lf 16712081641)) (node (node (lf 1220629) (lf 83572547584016) (lf 1220629) (lf 1220629)) (lf 102266662445202) (lf 121510599237843) (lf 9445818464107210014896)) (node (node (lf 155037179789339) (lf 126458065109076) (lf 155037179789339) (lf 155037179789339)) (lf 12685107381) (lf 1810525) (lf 17114816699)) (node (lf 11611218085) (lf 14295867589) (lf 53332622835744) (lf 9482761497348356702400)))) (node (node (node (node (lf 9798992004) (lf 3178773) (lf 9798992004) (lf 9798992004)) (lf 95668787273862) (lf 1035945575865442438) (lf 1099008066618687652)) (node (node (lf 1155085) (lf 3342663) (lf 1155085) (lf 1155085)) (lf 16040583343) (lf 62128917192783) (lf 1135039063399170220)) (node (node (lf 117108257235077) (lf 126454038577176) (lf 117108257235077) (lf 117108257235077)) (lf 9002857885867424645268) (lf 122610110881991) (lf 2023603)) (node (node (lf 10805797015) (lf 136355548954736) (lf 10805797015) (lf 10805797015)) (lf 1432213955031851054) (lf 139103322218701) (lf 9445872513900345000124))) (node (node (node (lf 13221601413) (lf 3326241) (lf 13221601413) (lf 13221601413)) (lf 6789194545579406164104) (lf 745549) (lf 9076870068535266394310)) (node (node (lf 13892968591) (lf 3342685) (lf 13892968591) (lf 13892968591)) (lf 62125695639569) (lf 16174948557) (lf 140203773452495)) (node (node (lf 118207768879239) (lf 105565196386356) (lf 118207768879239) (lf 118207768879239)) (lf 1531963) (lf 16711885015) (lf 2007221)) (node (lf 1297071879269580816) (lf 35738289143856) (lf 12913153249393756520526) (lf 9445881521099733975230))) (node (node (node (lf 13355786375) (lf 3260715) (lf 13355786375) (lf 13355786375)) (lf 7315267629) (lf 14832771277) (lf 136905372803303)) (node (node (lf 3422724115) (lf 3244397) (lf 3422724115) (lf 3422724115)) (lf 106114751733905) (lf 14698586323) (lf 4169459615997977296944)) (node (node (lf 119309428007063) (lf 2064508) (lf 119309428007063) (lf 119309428007063)) (lf 68723839311931) (lf 6241869907) (lf 9445854496202495295672)) (node (lf 12953329809) (lf 9445602264933327044768) (lf 14967038159) (lf 141304224751809))) (node (node (node (lf 9740061023700435124228) (lf 3244351) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 3288719399) (lf 7449862223) (lf 1941613)) (node (node (lf 29138736029701) (lf 105562780467216) (lf 29138736029701) (lf 29138736029701)) (lf 29140480991253) (lf 121510599237781) (lf 9445818463007429755056)) (node (node (lf 12550627475) (lf 139652204838996) (lf 12550627475) (lf 12550627475)) (lf 12953559221) (lf 53332555767885) (lf 68727732019293)) (node (lf 99517413499013) (lf 56630687948871) (lf 9445746397716005191888) (lf 3219847)))) (node (node (node (node (lf 4630585349) (lf 3227927) (lf 4630585349) (lf 4630585349)) (lf 216195324652584968) (lf 15638077639) (lf 61029942616135)) (node (node (lf 13758505101) (lf 3260747) (lf 13758505101) (lf 13758505101)) (lf 35737416622121) (lf 53331750395921) (lf 62129856897071)) (node (node (lf 14295670933) (lf 139648178307096) (lf 14295670933) (lf 14295670933)) (lf 101716973658265) (lf 8191327264458147414166) (lf 1859795)) (node (node (lf 14966841499) (lf 139654620758136) (lf 14966841499) (lf 14966841499)) (lf 12953575599) (lf 14832804045) (lf 2089087))) (node (node (node (lf 7231862348606289805445) (lf 3260709) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8560118009301034123400) (lf 1794253) (lf 9076870068535266164902)) (node (node (lf 1771031555610981269512) (lf 3318163) (lf 1771031555610981269512) (lf 1771031555610981269512)) (lf 106114751783081) (lf 16175079633) (lf 1144046262788341966)) (node (node (lf 1253401) (lf 126455917625396) (lf 1253401) (lf 1253401)) (lf 8254890043) (lf 136904298930389) (lf 16712130775)) (node (lf 1319057) (lf 106115691389105) (lf 140202833862875) (lf 141304359002361))) (node (node (node (lf 11208417415) (lf 3211569) (lf 11208417415) (lf 11208417415)) (lf 7315365933) (lf 13758931085) (lf 136904835915945)) (node (node (lf 3025491222364862709779) (lf 3244399) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 8855234388183685070992) (lf 14698569875) (lf 141303419363565)) (node (node (lf 7969714099905612644488) (lf 123158187999296) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 68723839311917) (lf 4501428942933745877018) (lf 8389615675)) (node (lf 123708011454617) (lf 178126521466949) (lf 1843297) (lf 141303956250849))) (node (node (node (lf 92919001325703) (lf 3350935) (lf 92919001325703) (lf 92919001325703)) (lf 7449468967) (lf 14027448519) (lf 1639371844329504812)) (node (node (lf 10182836929063844724740) (lf 126453501706256) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 29140413874196) (lf 9003002018649834406036) (lf 811091)) (node (node (lf 10403094669) (lf 136353804124246) (lf 10403094669) (lf 10403094669)) (lf 16980123837) (lf 12839366271999406669900) (lf 68727664902236)) (node (lf 810742502202318980) (lf 1468220762757849094) (lf 9445746397715736690848) (lf 3293443)))) (node (node (node (node (lf 4630683653) (lf 3162395) (lf 4630683653) (lf 4630683653)) (lf 468400752277356552) (lf 14564335753) (lf 61029808136231)) (node (node (lf 1216014783430656015) (lf 3211601) (lf 1216014783430656015) (lf 1216014783430656015)) (lf 62125695688721) (lf 12396716465226540220432) (lf 69826438291503)) (node (node (lf 47830433718291) (lf 117659019165736) (lf 47830433718291) (lf 47830433718291)) (lf 136902151184553) (lf 9076798001593970114710) (lf 16980582645)) (node (lf 999903581619568782) (lf 17114325167) (lf 1826911) (lf 69827176546398))) (node (node (node (lf 4764803079) (lf 3211559) (lf 4764803079) (lf 4764803079)) (lf 483375) (lf 5436448837) (lf 62129454243881)) (node (node (lf 2951695242168969035784) (lf 3309923) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 132504104607919) (lf 1728595) (lf 1144045712428351662)) (node (node (lf 18143619751945) (lf 139650057355316) (lf 18143619751945) (lf 18143619751945)) (lf 12819341499) (lf 136903762026649) (lf 2039929)) (node (lf 12953329817) (lf 141300197728433) (lf 15101321431) (lf 141304358969585))) (node (node (node (lf 1122313) (lf 3178813) (lf 1122313) (lf 1122313)) (lf 12684992677) (lf 8707854109071898083468) (lf 16175145129)) (node (node (lf 14161207443) (lf 3187075) (lf 14161207443) (lf 14161207443)) (lf 1378133375302656018) (lf 50583239802948) (lf 141303419347153)) (node (node (lf 7969822190145161560200) (lf 138551351017536) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 11658900734477227950124) (lf 16846151899) (lf 17114833147)) (node (lf 29140078338053) (lf 13758931077) (lf 53332555735073) (lf 9482770506747171700960))) (node (node (node (lf 9731907717) (lf 3260741) (lf 9731907717) (lf 9731907717)) (lf 11879702695) (lf 14966972615) (lf 16175177901)) (node (node (lf 117108257235091) (lf 139647641436176) (lf 117108257235091) (lf 117108257235091)) (lf 103916265447589) (lf 1761367) (lf 2023669)) (node (node (lf 12684894357) (lf 131956428636256) (lf 12684894357) (lf 12684894357)) (lf 16980091053) (lf 139103322218715) (lf 68726725247036)) (node (lf 1324083581899038726) (lf 13893165191) (lf 1892579) (lf 3178761))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x266e1f785a50a09 0x26764a4863d1295 0x5024cfc5990f25 0x1c1c18749a181e6) (w 0x7bc1bc8305860a 0x7a418241ef8226 0x1d4c3d149a38226 0x269e2608506934b)) (q (w 0x26a612f82610305 0x26ae3bb86f309bd 0xe561ca8399048d 0x122a4d6c6f30f45) (w 0xa142e181a100b2 0x196421249af8502 0x1e4041800e9363 0x26d622b809c9367))) (q (q (w 0x1e463ca87010f21 0xc223cac0f305e9 0x14524dbc36f0626 0x18424dcc73b0b9a) (w 0x2c2305c60b0e06 0x156421d46118522 0x60c0c3845b1377 0x1c3c38c8630937b)) (q (w 0x270634987a0937f 0x270e38687130f55 0x170c4e2c5b90875 0x272637d8506938f) (w 0xcc4e5c103001d 0x13d24e6c4f309ee 0x13da27ac4fd0e0a 0x1ca43c584fd8e26)))) (q (q (q (w 0x1ca43af878a939f 0x274e26084e093a3 0x2756096873b0a31 0x49c4ebc12b001d) (w 0x145c386851c93b3 0x276e2dd83fb0a2f 0x210a4eec3e309f1 0xc8c48e484391b2)) (q (w 0x19ec49e49df92ba 0x1f344ab49e19272 0x7040ae49e38f9e 0xc5c189891c93cb) (w 0xe4c1cb824693cf 0x27ae0df815c93d3 0x24ee49d853b1261 0x27b62a3853d12d5))) (q (q (w 0x27b4489853b1211 0x151c2a189809213 0x244c2a0890c93db 0xc744f549ed93da) (w 0x27c629e893093df 0x27ce3af87bd0f1d 0x1d324fac32113bd 0x224a3a6c74f0dfe)) (q (w 0xc74493474f91c2 0x1e3a4efc9df13ea 0x1cac4f949f58ebe 0x130428249f786e2) (w 0x27ee38f874493f3 0x17ca4fec7230e89 0xe7c12349ff8f92 0x280e3db87449403))))) (q (q (q (q (w 0x255a502c63d0da5 0x5740e0892113de 0x281e201805c93df 0x244a504c66d0e99) (w 0x199448e4a0b8cc2 0xf8433d8606941b 0x284629e8952941f 0x246a509c6650c0d)) (q (w 0x285e4a08a15863a 0x100431a4a19920a 0x2876200851a9437 0x2404483831f1225) (w 0x1bcc3cf4a1f93be 0x241a511c5051443 0x28964f389010622 0x255a513c3db09e5))) (q (q (w 0x1d7c3c64a298a86 0x1744201851c9457 0x100c28b451d8e76 0x28be29e8942945b) (w 0x572518c7bb13e9 0x20540914a33836a 0x28de0da8198946b 0xc2251cc6670e99)) (q (w 0xb0c1234a3b8e1e 0x28fe1ed84f4947b 0x17e2520c1b50335 0x19bc3c94a43896e) (w 0x1e7c1c84a458ace 0x282523c6f505b6 0x1e42050c27908e2 0x1fe440d4a498cf6)))) (q (q (q (w 0x1c7c394896a8ff3 0x24bc18e89189037 0x4444b749e793ce 0x1a4c5024a4b927e) (w 0x214445b8898949b 0x91a527c2410866 0xb8c1844a518d56 0x11b42398a2294a7)) (q (w 0x11ce336874a88db 0x1b9a511c403001d 0xdc43c74a558d56 0x6fc1cd83ce94af) (w 0x9043fe885294b3 0xdf4395878e90a7 0x29763b1824694b7 0x275252fc3830765))) (q (q (w 0x6d40ab49d58ba2 0x205e46e881694c3 0x298e2cc872909ed 0x1614532c5970875) (w 0x29a618b891a94cf 0x11342144a6b925a 0x1ff440e4a6d884e 0x29be12c8246903b)) (q (w 0x1e3a538c3231299 0x1a043c84a738e0a 0x13042714a758b36 0x29e6201851a94ef) (w 0xf6c2cb810309e9 0x29f60b4800e94f7 0x1d1a53fc75f122d 0x75c4974a818632)))))) (q (q (q (q (q (w 0xb4411c4a83926a 0x7340e58956950b 0x2a262df8516950f 0x1b92545c7590f45) (w 0x19ec3734a8d8cf6 0x2a462c3843a951f 0x902549c6fb09c5 0x17142fb485190a2)) (q (w 0x82c11b4a958382 0x164c52d4a978cb2 0x1564229843a9533 0x17dc2fc847f08a7) (w 0x135c0b885649537 0x1a0c16386ee82e3 0x19ac1688236953b 0x72c1bb83d0953f))) (q (q (w 0x2a8e018860c9543 0x13d24e6ca671399 0x3c2cb83db022a 0x273426784d10876) (w 0x28fe2cb8a3e954b 0x42c4e684cf0876 0x10ac22784f4939b 0x134421d89b307b6)) (q (w 0xf8427c4aa7899e 0x3a553caa71553 0x2a9c555c10f01fe 0x2ab63378608954f) (w 0x2aac27c845309ed 0x157c3d4876a88a7 0x114c28c4aaf848a 0x1c4c3da4ab1899a)))) (q (q (q (w 0x1dea559c5d113aa 0x11443034ab58ea6 0x24b255cc44d156f 0x2af64828abb8636) (w 0x3a55fc7210e95 0x2b0e0838ac181f6 0x1a3a562c10702bd 0x15842ea4ac788aa)) (q (w 0x15860d0819908fe 0x18a402d83fd154d 0x2b261f0860c954f 0x2a92565c6fb05e9) (w 0x1c8c02d83fd0a76 0x289e2ca8a26954b 0x1a84219874f11a9 0x2b3e3af87aa959b))) (q (q (w 0x2134568c8dd0fe1 0xf4c3034ad3800e 0x98c3474ad58cde 0x8e256bc6070c1a) (w 0x2b66347825d04c6 0xda61b4837b048d 0x10cc0038ad11129 0x1fb43f78a3486f7)) (q (w 0x169c28247ef800e 0x137c56a8776946b 0x2b560b6856495a3 0x2b6e0b685870ac9) (w 0x91a56ec6870c0d 0x2a4256fc36b06fe 0xd0c1d04a918b36 0x1fea570c1a10336))))) (q (q (q (q (w 0x1b8456347fb8ffa 0x182411c860d04ba 0x1dda370c31903d6 0x40400747fd955a) (w 0x1fac43c83d8955b 0x2b8e2198891158f 0x3c529c10114a5 0x1d443d14ae59346)) (q (w 0x1d4c3bb4ae78706 0x2bae2cf850495d3 0x91a576c7610e39 0x1d8c21d868d8d1a) (w 0x2b7c3c8878f0ec2 0xfb451a4aef9522 0x88c208860c95e3 0x2bd63a8877a95e7))) (q (q (w 0x24bc57bc1ab0bc9 0x15c43a38319063e 0x18a439a87210b3e 0x2be602d8287041e) (w 0x15c427084c11289 0x1d1257ec0f315f7 0x2bf42878aff8e42 0x2be6314873515f2)) (q (w 0x2c0607986fb05ed 0x15c430681d909c2 0x27e44994b0381e6 0x27e44aa4b05862a) (w 0x10445818b0515ee 0x1c043a287470a1e 0xfb42cf8af90f5a 0x18ac31686290e6a)))) (q (q (q (w 0x10ea287c571120a 0x1bb437384770d0a 0x1d1c579820e93f3 0x1ecc38082870e8a) (w 0x16c39a850f0f56 0x143e315862d0c52 0x1b96376825d0dc9 0x1d12579c7210e8d)) (q (w 0xec257cc7230a4a 0x1d12581c3550356 0x2c1e3918b058a76 0x2c2615683550769) (w 0x14ec4a14b0b8356 0x1cd43148745161b 0x2c3c3918942961f 0x9fc112820e961f))) (q (q (w 0x143e2878b0e844b 0x1de2588c767048d 0xdcc4f44b138ce6 0x2c560dc83d1079e) (w 0x2a0258bc49b0bcd 0x19bc3bb4a818e4a 0x25443a987fc9633 0x15c431587470446)) (q (w 0x1a58dc7350c52 0x2c6a3f8c7f30fe2 0x1c843fe47f38e42 0x1c8430347fd83b2) (w 0x1ff63fe82f69637 0x138258ec50f12a1 0x1ff42b88b1f8df6 0x15c43a9862b0c52))))))) (q (q (q (q (q (q (w 0x2c3c48280f3163a 0x2c7658f82f68ffb 0x28d258fc16b0339 0x10044998b218982) (w 0x1ac0a24b2387da 0x37c07181a2964b 0x10dc2ea876b0e3a 0xbec0fa868f001e)) (q (w 0x1054303860d0dda 0x1db42eb83fd0822 0xa24143827f0802 0x2c8c1078243048a) (w 0x1c843a2874712a2 0x143c58787f30ffa 0x18b4314805b0e6a 0xd40fb40df8c56))) (q (q (w 0xbee1aa877a8347 0x502287c85311b5 0x111c3bb47f3823a 0x2c3e46586768ffb) (w 0x2c8e21988910fd6 0x91a593c0e709c9 0x5ac0c44b298412 0x2b4e56982409657)) (q (w 0x2c72596c4590319 0x1bd417a4b2f81e6 0xbec1aa80f31663 0x2cce172871c85f7) (w 0x1dda426c84d0481 0x10ca59ac4e10de6 0xd841234895912a 0xde41b38246966f)))) (q (q (q (w 0x2cee379877a9673 0x1c541864b3d89be 0x172c56a4b3f94b6 0x1a2c3044b418eca) (w 0x2d1654982f69687 0xb9a5a3c0f305ed 0x24c0c640e181c2 0x2d2e34486089693)) (q (w 0x1e8a5a6c3d309c5 0x1fa40034b4f8dea 0xc6457247eb8fd6 0x1c56387e895cb) (w 0x2b1e5a6860c8fd3 0x2d362b880f313a5 0x2c6c5a8c3d309bd 0x2d562b8866f16a7))) (q (q (w 0xa1c3da859f0bc9 0xd2c3a88ae5041e 0x24b45aa877f0eee 0x18b4314805b0e6a) (w 0x6ac26085710c56 0x2d562b885e495cb 0x2b92568c75115a1 0x2502572c9510e42)) (q (w 0x28d457289510f86 0x1ed2572c4c107da 0x2d663b28b578b96 0x37c4a28b4d15c9) (w 0x37e4828401129e 0x1dec33786f316a5 0x21b41c44ae58efe 0x10cc44988e116a7))))) (q (q (q (q (w 0x2d763db895096b7 0x16a45afc48f0bcd 0x1edc578895096c3 0x1422578c4c101be) (w 0x2bc44a24b638982 0x1d7c3d64af18802 0x1eb41438aee96cb 0x130451a89510ebe)) (q (w 0xff431683ed128a 0x1cd406f871f15e2 0x12342f340df8802 0x2bc629d874a95df) (w 0xed25b3c3eb0c19 0x3bc0a34b69855a 0x37e06f894296d7 0x23b25b6c169030d))) (q (q (w 0x2540624b6f836e 0xbd437a877a96e3 0x207e46f881e96e7 0x29f206fcaa501bd) (w 0x13b40c681870126 0xb3406244ed89e2 0x2a961f584f489e3 0x11fc3d4855f0ba9)) (q (w 0x1ea61f084f28abf 0x2dd648f85a71255 0x1ed25bbc16901c9 0x2aec06f4b79873a) (w 0x2df62a3874a96f7 0x1c725bfc5470e89 0x1c8c3a54b8189b2 0x166427b4b838a7e)))) (q (q (q (w 0x2e1e58b88ec970b 0x25125c4cb211285 0x5b40c34b8b8802 0xfb45c48b8a971b) (w 0x1d143db8aa712a2 0x37c31487350a8e 0x26cc0b481989713 0x1304284811d02ae)) (q (w 0xfb41fe89cd12da 0xa24143805b1586 0x16c3a58323041e 0x25e439a862901be) (w 0x37c2a38b890802 0x273639080df036a 0x6825c4c0e709c1 0xa241438b8b836a))) (q (q (w 0x151c3a58323041e 0x38451b4b8f80b6 0x2e3c2888aaf0e3a 0x83c1228289050e) (w 0x16c299874b0646 0x2c844a282e90eda 0x18ac31483ed0e6a 0x2e464e6872101be)) (q (w 0x2ac62998ab11285 0x15742a384531285 0x175c02d8ab10baa 0x18a439a8b8f08fe) (w 0x114e5c8872101be 0x1c8406f853f154d 0x5b43b58b809563 0x4b4093819f05ce)))))) (q (q (q (q (q (w 0x83c1228289050e 0xba43b683230296 0xd1c1a2871c8297 0x2ac40a58b7c868f) (w 0x18ac314805b0e6a 0x114c39089cd01be 0xc8c122820e8297 0x49c38e874b05ce)) (q (w 0x157c2ea855d0a8e 0x52c02d851308fe 0x18ac314873508a6 0x1c8417480df0bae) (w 0x19cc1ac87788297 0x114e08e850885cf 0x3842888aaf0e39 0x91409681990342))) (q (q (w 0x52e0a589508a23 0x144e219874f1161 0xd54572455d8b66 0xe022afc57112aa) (w 0x1d9c5bc43418682 0x1d3e040800e8b67 0x4740cd815502d2 0xa1c10783230a12)) (q (w 0x2abe02d8ac307da 0x2aba558caf50f69 0x16c55882870162 0xa240584aaf86aa) (w 0x2b96046815e9563 0x26ca57ac5470646 0x4744de815702d2 0x90c12285090702)))) (q (q (q (w 0x151c5578af5041e 0xfb439a8ac307fa 0x1db406f862d00b6 0x26f60d282e9139a) (w 0x31c2588b590875 0x22413f8289050e 0x2df657a820e96f3 0x2df25c7c05b1586)) (q (w 0x1cd41fe8b791712 0x15c406f862d00b6 0x15c44de8b7d939a 0x52c3e1855f0982) (w 0x6944e686290c56 0x2e465bc8b8e937b 0x37c0de84c116f9 0x18ac0a587c30abe))) (q (q (w 0xed25bec9cd0c52 0x6d45574b938556 0x13042b885e50b3e 0x18b44de8b7d07fa) (w 0x27340a587c30abe 0x1cd4314862b01be 0x2abe2b885e8937b 0x23bc5bec1bd171d)) (q (w 0x37c1438aaf0936 0x2b425cac95b139a 0x1cd45ca87b50e02 0x15c4316862b0c52) (w 0x2e42568c4c1139a 0xff406f862d0e6a 0xa1c22981a09723 0xff45c88ab1171e))))) (q (q (q (q (w 0x130406f805b07da 0x27342af8ad1034a 0x1f0c4de86290c56 0x1782229c14b0f7e) (w 0x6945c888ef0936 0x256c229859f16aa 0x1efc4e68571137a 0x250a229c14b0f86)) (q (w 0x37c31487351706 0x1d0455389428abf 0x114c06f855f0e86 0x83c1438ab288a7) (w 0x14cc390874b0646 0x1cd40a5845300b6 0x52e06f862d0c52 0x114e18d87250e95))) (q (q (w 0xa2414381b50a21 0x16c1918741041e 0x14cc2298abf0eda 0x37c31586290e6a) (w 0x6b42f44511939a 0x23aa2afc5710936 0x52c5bd462b96f2 0x6940d6862a8e83)) (q (w 0x1c043da859f0bca 0xa1c1fe85470e96 0x2c8449f85710c5a 0x37c3a08b831262) (w 0x24cc4e687350c52 0x18ae0a583ed0a22 0x24c45be855f11d5 0x126c2f4455f9706)))) (q (q (q (w 0x24e4315855e8c5b 0xfb4590893f0f7e 0x1d045c18931139a 0x24cc39a862901be) (w 0x24fa2afc14b0a22 0x157c49787c3146a 0xfb449989310982 0x1d045c185110296)) (q (w 0x52e39a862901be 0x114a288c36d166d 0x18a439a814b0a8e 0x1a6c3cf414b81be) (w 0x52c2a38afe8abf 0x37e39a862901be 0x1d140a5c541128d 0x18a42a08afe8c57))) (q (q (w 0x18a606f89470e6a 0x17c23a0c5410e89 0x19bc36649338b7e 0x25443e08946937b) (w 0x2bd2314c0df0c52 0x1c8c57849cd836a 0x1bb422886e6954f 0x2b46330874c9567)) (q (w 0x2bc62a086610e95 0x142457fc6f70c41 0xf2c15e8510966f 0x1c643074b79879e) (w 0x2df6057819e96f7 0x1e7a5c1c0a7018d 0x17fc31a4b8f8d26 0x6325c8c7350c92)))))))) (q (q (q (q (q (q (q (w 0x16d428a4b95812a 0x9641824b9789a6 0x19243a34b9987a2 0xd8c1b982469737) (w 0x2e7e2e287ae973b 0x2e6a43dc8e110f5 0x74c1e84b9b8e6a 0x2e8e24086bc9743)) (q (w 0x2e9634e869f149d 0x17e25d3c2bf079d 0x2eae2c78ba9895a 0x183a5d6c7530f3d) (w 0xb2c4f44baf8606 0x17da5d8c3cb07a2 0x17e25d9c4a70b76 0x16042f94bb58b22))) (q (q (w 0x20c5624bb78b6a 0x57401381589773 0x1cd43248abe9777 0x27a413f83ce977b) (w 0x27a25dfc36d0a22 0x2f061e583d10592 0x27a415e80a70525 0x2f041b68511177e)) (q (w 0x2f0e0b58348977f 0x61a5e2c6910c5d 0x19bc3074bc782d6 0x2f2e02b820e9793) (w 0x19ec3c64bcd850e 0x2f463ea8a98979f 0x18d2537c28114dd 0xb845374bd3809e)))) (q (q (q (w 0xc3e1e88309061e 0x2f563818719060d 0xc2a5ebc7390c69 0x17e25ecc7030e32) (w 0x1fec0034bdb88a2 0x2f762de85168ff7 0x2f7e4c982af11fd 0x31a5f0c0a70341)) (q (w 0x19743774be38146 0x2f9e202842897cb 0x1e4a5f4c6930d99 0xaac47c4baf975e) (w 0xb40c64beb855a 0x19bc3a8879297db 0x2fc6131879097df 0x1eb25f9c0a90915))) (q (q (w 0x19442144bf59622 0x14c0604bf7896e 0x27a41e74bf9809a 0x196c4a54bfb838e) (w 0x2ffe2c584f697fb 0x30061ba8365048d 0x18ba5e2c3ed1789 0xabc4ad4c038bfe)) (q (w 0x1e82603c8ef180b 0x150451c4c098ea6 0x2fde2028bf69473 0x1ecc3d786ab1621) (w 0xdb416583d09817 0x303e388860e981b 0xe743d74c118f16 0xf2a609cb11048e))))) (q (q (q (q (w 0x1eca187c371061e 0x18423d8c7b10e12 0xbc4da46118912 0x26d60298ab08f67) (w 0x2be24edc52913b5 0xd140704ab18e6e 0xd163eb8a3881c3 0x14724dbc109136d)) (q (w 0x1ec54b451d8266 0x2a5e3968ac89473 0x2d9a564c7271695 0x1c9c6084af98e5a) (w 0x2d9e0e18bc09697 0x2efa236c5ad08d9 0xa0c4d74bbf8386 0x1b8639286e0935f))) (q (q (w 0x1a3fbc7f7000d 0x1fd400347ed8fda 0x1fd64248240800f 0x902424c84b0481) (w 0x216416f4241909e 0x213e42d82de9097 0x10ca16fc85d05bd 0x224c21948599122)) (q (w 0x217644b843290b7 0x10ca448c8990865 0x228c26544339136 0x224e45e85fc8997) (w 0x17f244bc8c10bf9 0x22ec2fe4899917e 0x226e471875c8bfb 0x21aa3aec8e50eb9)))) (q (q (q (w 0x237c405486b91be 0x20f646f883c9017 0x1fd2442c8df1109 0x237c42c47f591be) (w 0x132e46f84ca90b3 0x20ca2fec8df0bf9 0x2384430483391c2 0x228e47088a690c3)) (q (w 0x1fb2453c8e11199 0x238442447ed91c2 0x216e470885a9093 0x20d2401c8dd1005) (w 0x2374420483591ba 0x21f646e887c9083 0x231a444c8dd1111 0x237442548bb91ba))) (q (q (w 0x224e46e88929097 0x21fa41bc8d9106d 0x2364445487f91b2 0x1e46c80069117) (w 0x2172120c8d90481 0x22dc402485d91b2 0x202645b8808900b 0x2092409c8b71025)) (q (w 0x22dc4164825916e 0x220645b8880905b 0x2282446c8b71119 0x22dc45648a1916e) (w 0x22d645b88b4915b 0x22423fbc8b70fed 0x21dc43a4891916e 0x20ee43b883a90eb)))))) (q (q (q (q (q (w 0x211a413c877104d 0x21dc403484790ee 0x21a643b8868900f 0x1b82417c877105d) (w 0x6dc27646e18cc6 0x21de37c82f689db 0x22de26883e3001d 0x2b4a45ec4f709ea)) (q (w 0xbd40ee82dd05b6 0xf9421548bf85f2 0x10ea460c65d096e 0xc2a463c5b70b82) (w 0x10a2466c1eb05c6 0x1b9a46cc4b70cd6 0xeca46ec6530d46 0x129c2f748df8562))) (q (q (w 0x82458848e18b82 0x23743d686310cfe 0x197c2ff87390d46 0xabc035821e91bb) (w 0xa0414680c091c7 0x2f06018830691cb 0x304626284c306f5 0x297260aca9305e9)) (q (w 0x29763c8878f04ba 0x305e0fd81fd15a5 0x91a60cc75f0f5d 0x2a2a60dc2c9057a) (w 0x12542194a8b8b46 0x3440b24c1d891e 0x30743ac879e81a3 0x3086389851a983f)))) (q (q (q (w 0x29162f48a450da9 0x2b6a611c2e11785 0x2b6e3b085c909a6 0x39626a813101c9) (w 0x3096080816905c6 0x2062613cc1b11d9 0x3a614c125000e 0x73c4764c2b8146)) (q (w 0x22444688678985b 0x30c607384e2985f 0x137a3f9c1a50fe5 0x168c2f24c338ad2) (w 0x81410c4c358ad2 0x30e62e88c18986f 0xe3a61dc73b1831 0x25421c5c38b047e))) (q (q (w 0x17c10f438f8736 0x30fe3b1878e987b 0x31061af824110c9 0x1ef42e8839b1875) (w 0x310e00388109877 0x108a622c1b711dd 0x11643c74c4787fe 0x312e1fd89b89893)) (q (w 0x173c626c5c90875 0x1b2c5f7879e989f 0x24c03f80c897df 0x314e3de8c1898a3) (w 0x13825f1c07517c5 0x19bc3654c558ace 0x31661cd83cc98af 0x316e43a875b0711))))) (q (q (q (q (w 0x10ec62ec4a50191 0x30262fc09300fe 0x17a2630c0a3012a 0x1a4c3654c63892a) (w 0x319e0998a2c98cb 0x31a63fa885f06b5 0x9044384c6b866e 0xe36198838d18db)) (q (w 0x31ae3bf8c6b0eed 0x29e2637c52309ed 0x173c28b4a798266 0x31ce3ab877a98e3) (w 0x3a63ac73b0f69 0x188a63bcc5117c6 0x3a63cc69703f6 0x1e8263dc1310266))) (q (q (w 0x1e9263ec27104e6 0x28aa63fc27104e6 0x39c0a34c818f7a 0x321619683049907) (w 0x3162643c1b918b1 0x1fd442a4c898f8e 0x323642c889c9917 0x323e39e84010a29)) (q (w 0x324626685230a31 0x1dfa649c7b9159d 0xd3c6394c95849a 0x32260e18c88992f) (w 0x189207ccc4301f1 0x3c40a34c43808a 0x11bc3104c9980d2 0x10c6214c9b88d2)))) (q (q (q (w 0x32762e889989887 0x127a64fc6a30dd9 0x252a650c431085e 0x253c651c9410fa6) (w 0x22ac075857a994b 0x329e44a885d0fe2 0x27a2654c3890f41 0x1d6c3d14cab8d06)) (q (w 0x1ef44ad4cad870a 0x1f4c4c94caf8f72 0x2662657ccaf12c2 0x32bc4c8895f0f8e) (w 0x2cfe3958b3e995f 0x18ba658c6a30f61 0x1a8c3288cb38802 0x1cec3dc8c38996b))) (q (q (w 0x32de337878a9873 0x16a42f384670f3d 0x32ee1c283b09973 0x138265ec5d112a1) (w 0x325265fc0eb01aa 0x148c50e4c95849e 0xb544764cc1899a 0x1d6c3d04cc39296)) (q (w 0x1cac3dc89f4998b 0x10fc22189aa998f 0x302c16583cc9993 0x332e3e3839b0372) (w 0x2b4a666c8db0d41 0x32ac3774ccf86ae 0x1a8c3184cab879a 0xd3c65d4cd18ca2))))))) (q (q (q (q (q (q (w 0xa5c15088509977 0x32161be8c8499a7 0x31da66ac3870765 0x21c41c84c77836e) (w 0x336638887b499af 0x1e4a66dc4c309bd 0xe546054cdd8ec6 0xe545fa4cdf8f8e)) (q (w 0x2fd63e382cb057e 0x10ea670c39b0f61 0x70c6554ce38ec2 0x32ae3e982d50976) (w 0x2fd432886a31565 0x323a559c7c70d46 0x1e7a5fac523099a 0x10042144c8f8d22))) (q (q (w 0x128c257843a99cb 0x33a63b1878c99cf 0x2242675c39f1815 0x2252676c5a90b46) (w 0x30ca677c5a90b46 0xdf459f4c338986 0x133429284f699e3 0x33d63db8a2a99e7)) (q (w 0x144267bc5670bc9 0x2d9c5df8b79051e 0x125c2f44b798386 0xb2c15f8246892f) (w 0x33e62b8894e977f 0x3a67dc3fb0875 0xf7c2154cfd820a 0xed267fc4b107bf)))) (q (q (q (w 0x173c28a4d0186ae 0x1d42144d0387f6 0x12942144d058806 0x18bc145820e9a0f) (w 0x1fc67f4d098c6a 0x342e23c842899ff 0x3436214802b0841 0x13e2602c2ab1809)) (q (w 0x2f041844d0f820a 0x344614786ba9783 0x296a624cc4919e9 0x13540074d138ace) (w 0x345e12c80c09a2b 0x274268cc0970319 0x1eb268dc6810b2a 0x30268ec6ab073e))) (q (q (w 0x1efc3a24d1f8146 0x11ec35e4d218e66 0x349608b830c9a47 0xfda64dcc9b0bcd) (w 0x22044684d27808e 0x34ae33b8d2987b2 0x34b62708257003e 0x326c23384630c41)) (q (w 0x28c049800e9937 0xed2697c0c70192 0x19bc3bf42a7854e 0x34ce2e385149a63) (w 0x18c265ac73b1969 0x1ccc3cb862f0c52 0x34d61aa87788c53 0xc22587c7f5161d))))) (q (q (q (q (w 0x19ec3c94d3786e2 0x34ee25085f69a73 0xa340584d3d8b86 0x2eb2058c19d0336) (w 0x6040614d3f8d26 0x350623f840e8303 0x3a6a1c72309f1 0x57407e8d4580f2)) (q (w 0x4340af4d4782b2 0xdb45cc4d498106 0xc3a5ccc7c9072a 0x162c27a430f8e56) (w 0x3536337860a9a97 0x1bba5e9c04d17a5 0x4a40074d4f8cfa 0x354e3de8b649aa3))) (q (q (w 0x355638f87cf0e91 0x2afa6abc49b0da9 0x1cbc4db4abf8cc2 0x356e171800e9ab3) (w 0x5726aec07d001d 0x1c40de8d5f8256 0x358e34987a49ac3 0x319a6b2c127001d)) (q (w 0xe541e54d678b3e 0x12c0af4d69981a 0x2f643064d6b82b2 0x35be24684249adb) (w 0x35c637f870b0c19 0x11ac34d875b149d 0x35ce28287a50f46 0x18226bac4cf09f5)))) (q (q (q (w 0x1d1a6bbc67f03e2 0x181427d4d798e6a 0x1c5438d87931af7 0x180c3c64d7d8612) (w 0x18bc06f86309aff 0x36062ff860881bf 0x360e083807d02a9 0x361632485ff1635)) (q (w 0x14ec6c3c3e109e9 0x46608c8cfc9b13 0x33f61bb859913e5 0x37a6c5c2950d99) (w 0x363639a86490bfe 0x1e7a6c7c0f309c1 0x11b423a4d918d32 0x11d626684f288db))) (q (q (w 0x364e330852f0e95 0xf2c3d882851739 0x365658a81b90736 0xf1a6cbc7331831) (w 0x1ea26ccc1c31836 0x14d46c34d9b8a6a 0x367e2c587909b3b 0x2ab26d0c4b70ddd)) (q (w 0x32541da4da38226 0x12dc2fb4da586ae 0x13826d4c5291b4f 0x29226d5c54d0aa6) (w 0xd0c5374dad8fa6 0x36a21a1c3d10796 0x1f740e98daf8b7e 0x13cc01984f69b63)))))) (q (q (q (q (q (w 0x2045624db38e46 0x36de1bb878e9b6b 0x1ec26dcc6610e89 0xa440d046ab8d56) (w 0x1cb427b4dbb8f62 0x2dee5bd830c9b7b 0x36fe25b85290bdd 0x13ea552c1151549)) (q (w 0x12f42fa4dc187c2 0x37063948dc0897b 0x1abc6e1c3fd0c5d 0x7ac1824dc58e72) (w 0x1eaa6e4c3171b8f 0x17c26e5c7390d46 0x1cf46594dcd8942 0x19ec393878a9b9f))) (q (q (w 0x1aa42e087b09ba3 0x2a563e28a949ba7 0x2aa2466c72f1199 0x98c0fb4aa98e5a) (w 0x375e1bb87909bab 0x28726ecc2d11541 0x1c9c6db4a1d8e7a 0xd0c1824ddb8f7a)) (q (w 0x7ac18883048687 0x377e2e987b09bbb 0x1ca44cf4de18d52 0x1d7c1ba878c933f) (w 0x7826f1c6890e4e 0x1d7c54c4de5906a 0x37a62ff8a969bcf 0x18326f5c3e10c15)))) (q (q (q (w 0x16646e04ded8cca 0x11ce19184729b83 0x41c0c6802502ad 0x37c63e68a989bdf) (w 0xf2a6f9c52f0e89 0x149428c4df5837e 0xc6c1844df78e6e 0x37ee3338d209bf3)) (q (w 0x1d126cbc7b71b2d 0x14dc5ff4dfd8e6a 0xaac1d94dff8e3e 0x37e63928df89c03) (w 0x199c690c7211a41 0x38163908db89c07 0x17d2703c6490e89 0x162427a4e0983a6))) (q (q (w 0x145402c85189c17 0x37ce3db8df29c1b 0x1cdc26685251c19 0x11e4269843a9c1b) (w 0x10a4536851b0a2e 0x13402b87370a5e 0x3846099851e9c1f 0x1cdc29587d70e89)) (q (w 0x385633d86089c27 0x381e39a87211c0d 0x37c270bc1bb0be5 0x18043a24df18e12) (w 0x37fc4e78d4b0e1a 0x70409581a0939f 0x1eac68887ae9bff 0x386616986ec9a23))))) (q (q (q (q (w 0x289a239c54708e5 0x13342918a278e52 0x38760d48b169c37 0x2e1270fc4090a3d) (w 0x56a5c2c7290216 0xf1a710c157078a 0x128c2154e2393d2 0x29ce3898a729c4b)) (q (w 0x319a713c3711bb9 0x150c2f94e298b9e 0x17fc1058bd69c57 0x2f6c3c84bd7880a) (w 0x1f540eb85f297b7 0x4bc2df8a2c9c5b 0x14a46334a2d8a5a 0x16346ce4e2f8b7e))) (q (q (w 0x38ce09581549c63 0x302271ac4ad0be1 0xdbc6ee4e378d26 0x17d271dc0e71c73) (w 0xb443774e3d896e 0x39060738a769c7f 0x13da6c3c1111b0d 0x19ec6744e4389a2)) (q (w 0x230604188c099d3 0x2aa2722c2690d1d 0x17fc3064e4789a2 0x392e2e185f09c93) (w 0x2f3a52bc7d514ad 0x1ca467e4bcf8e4e 0x13cc389878a99fb 0x3936394844d08a2)))) (q (q (q (w 0x2c4a727c1c10be1 0x6ec2f84b1386ae 0x99c3474e518b22 0x39562c085649ca7) (w 0x342272bc2ad0da5 0x2872707cb911c1e 0x1cdc7074e5989aa 0x383e2ff86550802)) (q (w 0x12d472dc0970191 0x1c9418a87469cbb 0x39861be8a489cbf 0x398e3af837d179d) (w 0x1b9a732c4a30dd9 0x181a733c6ef08f6 0x179a734c3e10bfe 0x1ab43734e6b8b3e))) (q (q (w 0xdbc0848ddc9cdb 0x72c08481869cdf 0x361e29e8d869ce3 0x11d2739c57109bd) (w 0x172428c447587c2 0x134c28c4e7589a6 0x39e60d688de9cef 0x1c5c3068dd50c0d)) (q (w 0x12dc2154e7b8e0a 0x3fe07f8e469cfb 0x292273fc07902b9 0x1ee43c54e818fa2) (w 0x3a0e393875f0cf6 0x1d2638f87b70e91 0x13ca742c08d0855 0x2742743c58b0e52))))))))) (q (q (q (q (q (q (q (q (w 0x2bc24e8c58b0f76 0x159c3c94af18e42 0x56420e81549d13 0x7ac07e830a9d17) (w 0x2340ae4e8d8e5e 0x552748c5431d1f 0x21041024e93839a 0x3a5e13081f69d2b)) (q (w 0xd22507c5ff141d 0x17fc65a4e9982e6 0x2ce41ce8c22996b 0xb0474dc2471622) (w 0x103468a4e9d859a 0x345639e85170a32 0xc1a74fc2850d79 0x28f2750c1eb05c2))) (q (q (w 0xaec3734a3d856e 0x3a8e3c88adf0d4e 0x1cd42a3871f0e95 0x3a9e39c862e9d4b) (w 0x3aa6225854d0865 0x27f2660c73d1981 0x97c0d149fd8a6e 0x1e2c38886091636)) (q (w 0x3aae3e5867b1492 0x1884312827703fd 0x2fce2528bf29d5b 0x33761238adf19b9) (w 0x3abe07680f50ff5 0x19e2758c5711679 0x1eec5cf4eb386aa 0x10ea5cfc7130e1a)))) (q (q (q (w 0x3ade2508eb5895a 0x1c5c3828713175d 0x3ae619f8246975f 0x3aee3c7878b04ce) (w 0x960168025045d 0x34ca23ac72d08e9 0x2982699c73b09a6 0xd643bd4a618256)) (q (w 0xb7401087ee9d7b 0x3afe26e82f505f2 0x1c0c38883770f19 0x112c1298b0e9d83) (w 0x1dfa761c77b0ef2 0x122435d4ec584a6 0x3b1417946bb8522 0x9141c04ec586b2))) (q (q (w 0x118c1fc43818486 0x3b262d389a69d8f 0x182a765c1b502bd 0x6a42f34ecd87a6) (w 0x1ed42cf85069d9f 0x288651085069da3 0x1d32769c06b028d 0x3b5e3318ed58a8e)) (q (w 0x2aa276cc1f11591 0x2d9276dc4cd0a46 0x1b276ec6a30e72 0xd2c3c94edf900e) (w 0x1b541da85670cde 0x126c0d68ee18bd2 0x17fc6594ee38562 0x1a442cf87b09967))))) (q (q (q (q (w 0x3b9e3df87469dcb 0x3ba63da87130a3d 0x3bae3a985a7171d 0x3bb63a985a70f3d) (w 0x274a777c7c31cbd 0x19dc3bc4ef18ae2 0x183422a8ad89de7 0x6fc7114ef58c12)) (q (w 0x1cbc1b08ea09c47 0xe545d34ef78622 0x2e9e6b48c0d0a22 0x42c6b4c53d1551) (w 0x3bee34886ca9df3 0x3bf61f0872d09f5 0x18d2732c6a91cc9 0x1f0c3a24eff880a))) (q (q (w 0x3c06391853b0e66 0x181c781c4510855 0x3c1e43a84329e0b 0x2d42784c6a30c51) (w 0x150c5214f0b8ace 0x3c3e3e88dd09e1b 0x552572c54315c9 0x3c4e08e8f11811a)) (q (w 0x137c2b387271a71 0x318e2b78c629a73 0x219278ac7b9179d 0x3c5e1ae83d910fe) (w 0xd2c78cc0e705f1 0x3c762cc878e9e37 0x37d278fc71309f5 0x1d7c78e4df5863a)))) (q (q (q (w 0x3c862e285f29e3b 0x55a5c1c2b91705 0x16645244f23811a 0x3c9e23c85f89e4b) (w 0x2bda794c4410af5 0x1bcc51a4f2b8b4e 0x2bba796ccb908c6 0x6ac1da4f2f8b3e)) (q (w 0x193e3278f089e63 0x109a784c65b0e89 0x15c45b94f3387da 0x39660948e589e6b) (w 0x1b9c377847b0d7d 0x3ce62cd878a9e6f 0x3cee34084b30ddd 0x31be266872918dd))) (q (q (w 0x2f3a5edc58f17b5 0x14845ff4f3d86ee 0x1c72290c4cd0e52 0xd1c070816d0ed6) (w 0x1dae22e8e44868f 0x33ca5ffc71f19e9 0x13346fb4cf38e46 0x378e3de8de299eb)) (q (w 0x1d226fbc7b91db9 0x148c23a47498e66 0x3fe29e80fe88eb 0x3962722c7331ddd) (w 0x1f144704e598a62 0x322616a8c8891c3 0x366a06fc73501bd 0x113c7264d9b8e5a)))))) (q (q (q (q (q (w 0x33a63938ce89c9b 0x295a460c5431181 0x1ee47314a578e56 0x39c61b78e709cc7) (w 0x3a82752c6551d49 0xc5c7464ea18e5e 0x31263af8c489d1b 0x2e9a559c7391565)) (q (w 0x1c847554ba78f8e 0x3ace1288eb29d57 0x34ba76ec2a91a01 0x194c7514d2f836e) (w 0x18cc38586369d47 0x18de1718e8c8c67 0x3aaa624c7b71891 0x15d46644e8d8cb6))) (q (q (w 0x15a42b784329993 0x3bbe2c98e609d57 0x1e4459f87131af5 0x45c1be85990f1e) (w 0x7f4032821a9af7 0x3d063dd8ace9e7f 0x1bba25ec7c50979 0x31543c54f43859a)) (q (w 0x1d842c38a5a9e8b 0x12dc29a85ee9e8f 0x3d2e08f85069e93 0xdea6a8c12f1aa1) (w 0x141408f837b87de 0x22c42d84f4d934e 0x134c28f4f4f90b6 0x15b426f4f518e76)))) (q (q (q (w 0x1fec3f48f538866 0x15d43fe84de9eab 0x1dec00f8cce9eaf 0x3da667c4e109be) (w 0x3c427acc7eb101e 0x92c0f14f5b862e 0x4a407e81589ebb 0x3d8635887b49ebf)) (q (w 0x2b3a793cf270be5 0x16442fa4f638f6e 0x154c2f04f658966 0x9dc36945538a9e) (w 0x1bcc6c84f6784de 0x1b4c1278c2e9b23 0xd5c3bd4f698d96 0xa9e0d382a69ed7))) (q (q (w 0x3ae25bec39f16f9 0x6140c3828d04ca 0x145a132c19d1482 0x145a75cc05700b6) (w 0x34527b6c04b009e 0x2e00585bf0262 0x3dbe39e8401172d 0x3dc63ac85ab0f3d)) (q (w 0x17c27b9c88f07f1 0x16b45274f7598aa 0xb6c3ca4f778b56 0x1c0c38b84fa8f2b) (w 0x179c22085e49ef3 0x1cdc3e589fa9ef7 0xa5424686ee93f7 0x3dfe2b38e8c9efb))))) (q (q (q (q (w 0x25da7c0c3551569 0x242a293c9130a4e 0x149e29385250a7e 0x261a4bbc67b0dd1) (w 0xf627c1c6990d3a 0x21744554f8590fa 0x25ca7c4cf291f0f 0x192c6594de99bd2)) (q (w 0x27ee33089fa9967 0x1ba23d4c70d0f51 0x1ffa12cc26304b2 0x3e360378f8b8fd6) (w 0x3e3e0f087f71071 0x3e46426884103fd 0x1e927b1c7331ec5 0x169c2f24f938b5a))) (q (q (w 0x16842b485e49f2b 0x3e662d387a49f2f 0x2e8244dc6fd1136 0x1be43114ba1973a) (w 0x3e763378d8a9f37 0xe527cfc5d30875 0x1e4c48a4fa19bc6 0x6327d1c5670ae2)) (q (w 0x2f220c8c18b0322 0x6325e4c7190e0e 0x281a7d2c26904ce 0x281e0978eb91eda) (w 0x3ae642c88a50aed 0xbcc17a801d1f1d 0x335e1208cd69edb 0x1cf4105840d0c69)))) (q (q (q (w 0x3e3e0668f58881b 0x3e9e2d285a11129 0x13d27d4c2730d41 0xf8c0878fab8a7a) (w 0x3eb62b884e087c7 0xfe27d7c5a71349 0x22527d8c8951112 0x3640af4fb39126)) (q (w 0x1a4c3694fb582ba 0x3ee632e86069f6f 0x12727ddc0f30285 0x1c846c94c8d991a) (w 0x19cc5274d938e6e 0x35be1f68d6e9f7b 0x3b327dfc7390f59 0x1ac10e4ecd83b2))) (q (q (w 0x3dce3fd8f729f83 0x3f0e30481a30c0d 0x5527e2c4c90df9 0x1ce46a94fc7820e) (w 0x16402a8ae09aa7 0x72456181569f93 0x3f360d589a09f97 0x305a7e7c72108e5)) (q (w 0xbea7e8c2db05ba 0x1fc46774fd38ae2 0x3f5e1ab8a4e9fab 0x1b27ecc1dd043d) (w 0x9441da4f8b9f16 0x3f760d583b29fb7 0x3f7e3aa856d0eed 0xc1a7f0c12d0a2d))))))) (q (q (q (q (q (q (w 0x1fba7f1c6ff0e1e 0x7641794fe581da 0x3fa634b8a4e9fcf 0x1de27f5c2f10769) (w 0x1c345c24fed8ea6 0x3fc626084de9fdf 0x2e927f9c7f71089 0x76417c4ff58ad6)) (q (w 0x3fe62d385e09fef 0x7040968bbb1a29 0x3fee1cd87ac9777 0xbca7fec03103ed) (w 0x1a743cf4fff85b6 0x15b466d50018b52 0x401630f821aa007 0x3052803cae309c5))) (q (q (w 0xe14662500981e6 0x24ce2948932a017 0x40362318d910a09 0x1272659c73d1965) (w 0x12e42f8500f80d6 0x404e0788ae2a023 0x17a280ac2750439 0x166423a50178896)) (q (w 0x1d542a68776a033 0x269c09c89d2a037 0x179c2b58c1ca03b 0x4843fd501f8bca) (w 0xd443bc5021823e 0x110c33c50238eae 0x409e60e85e6a04b 0x2132814c3d314ed)))) (q (q (q (w 0x22ac2bc502b9006 0x40be2d6902d90ba 0xcf2818c5350be1 0x1114816416582ca) (w 0x40d622086d4a067 0x19c43bb84410d95 0x307433886caa06f 0xe1c1c28850a073)) (q (w 0x40f63498626a077 0x10ca81fc4c11ead 0x164c6eb504188d6 0x211c0ff50438faa) (w 0x411e0848f5aa08b 0x41264d3811d0396 0x2e3c825c6f10c45 0x217c1ae504d8d26))) (q (q (w 0x2047e3504f8fea 0x125e2b984969f8f 0x2132828c1cb078d 0x9ec31150539bca) (w 0x15c43bd505584ea 0x41662468422a0af 0x3c8a700c1ad1c01 0x3d43f8505b8a62)) (q (w 0x1940908142a0bb 0x4186023821ca0bf 0x1b4a831c3f9007e 0x3e3a832c46f08ca) (w 0x269c2829067808a 0x8410f50698982 0x41b62348508a0d7 0x1eec60c506f934e))))) (q (q (q (q (w 0x41ce1288850a0e3 0x87c3fb82750662 0x4841d983b5043a 0x78a83ac1390276) (w 0x87410c813f1fb6 0x3aa43f484de9fb7 0x187c50286cd0886 0x1fdc3fd88391fb6)) (q (w 0x269c284906507e6 0x3ac07884c120ea 0xfcc2845077855a 0x1b5283cd0210ff6) (w 0x41f6664907b8ce2 0x10cc1ec854d19b5 0xec5b1507f9106 0x42060fe83f3043a))) (q (q (w 0x2204841d03b1f25 0xeba842c3d915c6 0x421e16f83390666 0x33c63e8859319e1) (w 0x22541d8813920dd 0xd3c37e856d0672 0x1fc44288757192e 0x3ac07884c10fee)) (q (w 0x220c1ec8f52a0df 0x42262a886fc9ea7 0x1414845c46b1759 0x170c21d508d8b5a) (w 0x120c051840ea11f 0x15e2848c425018e 0x14148108dab115e 0x138427184450a12)))) (q (q (q (w 0x12dc2a450938982 0x15e284ac427084a 0x9d410c50978862 0x426e7638504a133) (w 0x418225ec5c50979 0x40843fd850900ca 0x21347d48cc4a13b 0x1d543bd509f91ae)) (q (w 0x15a444a50a18ada 0x14147bd85e508c6 0x256a851c4c10bce 0x1d7c663879318ae) (w 0x2542663c72b12c2 0x1cac66390a593e6 0x31fc80a4cc786fa 0x179c3ad8389027a))) (q (q (w 0x15e4663879f0f4a 0x429263fc76d0ace 0x331e395894106e2 0x3ada853c33905bd) (w 0x1f240ce85f502da 0x812854c1c70b8a 0x42ae10d821f04de 0x1604856c5910875)) (q (w 0x251c3af8bd0a15f 0x2162858c94112a2 0x15e484988a508d2 0x138427184451b56) (w 0x408475550938982 0x13842ed85a50282 0x16b466350b38982 0x42d6023821a998f)))))) (q (q (q (q (q (w 0x42de09080650a12 0xe3c4a887bd0f5d 0x1c545e889470b4e 0x1cac1be830d0e1e) (w 0x22942bc50b98b3e 0x3c03a8d2ea177 0x1e7c62d87a49a5f 0x47c3f44c5b9d56)) (q (w 0x111485fc121217b 0x430e3a8879ea183 0x398c4a850c58f26 0xea43d290c79296) (w 0x86c10f861f055a 0x1fa400b80211932 0x223484b83f8a193 0x6ac41f88451146))) (q (q (w 0x5c0108c992156 0x14143b690c92182 0x1114090811f0982 0x432e3ab8ef2a193) (w 0x216452790cd9196 0xa844a790cf8ada 0x87c1d581fb055a 0x5c0108c990436)) (q (w 0x434622283ef0fd2 0x15e4869c7570ef1 0x19dc1fc88490862 0xa8445188a7111a) (w 0x9bc41f8845055a 0x42ac10f81ab0756 0x5c0108c990436 0x250486490d12182)))) (q (q (q (w 0x141427084e3088a 0x269c090811f0982 0x87411d8204a193 0x43468558f5d03c6) (w 0x1fdc6568cd320e9 0xeb286ac11f0242 0x8f411d82510722 0x1dea1d6cf5d03c6)) (q (w 0x41bc1a787570aea 0xa8466990c7129e 0x86c10f81fb0c3a 0x250483b90d5075a) (w 0x20fc436883921a2 0x4e409d87ed0fee 0x47c17490c901e2 0x130428289a70242))) (q (q (w 0x43263a88b8e875b 0x251c33d8bd11296 0xe8c8628c5b21ab 0x25441b8872b0ace) (w 0x187c62dc56713ee 0x5c010821b03f6 0x48408f83ef0fd2 0x138c2228505134e)) (q (w 0x31fa86bc4c109c2 0xfe4763843108d6 0x2104451888d10de 0x84855883f108a) (w 0x48486b90c1002e 0x11141d18505134e 0x228e26084e109c6 0x31fe4a887c9128d))))) (q (q (q (q (w 0xe3c1b790d7879a 0x253c2b88bad21b3 0x10cc42390aaa1b7 0x436c86ec61f08d6) (w 0x69414a894f0ada 0x8464c821b043e 0x111445190c1002e 0x269c09084e109c6)) (q (w 0x1792451c4c10a0a 0x1c545e889471d56 0xdc439581d9061a 0x4354821894697a3) (w 0x1fa421f85e32162 0x9bc30f8c5b09be 0xe8c5e8821b043e 0x1fdc41c90d107de))) (q (q (w 0x141417487ed107e 0x32244a54bd18982 0x187c47689510d9e 0xba47ae821d017e) (w 0xa540dc90d698b7 0xe3c1b78c5b043e 0x111c22485e315d2 0x3d542ba84df087e)) (q (w 0x43441f78bd1129e 0x1fb43fb883f1072 0x3c409c813b2042 0x4841d688a301ce) (w 0x13044d38505023e 0x16b442c43ad85d2 0x250415690c70893 0x176c3b68579114a)))) (q (q (q (w 0x228e30d86fc8bc7 0x42ea5e8c333198a 0xcf262dc859219e 0x232c40f87f501a2) (w 0x1be437887790cee 0x316c2378621129e 0xeac15682a10752 0x176c28185e31282)) (q (w 0x8410f821b04de 0x111485e8c99002e 0x13842718dab20be 0x253a068c3ad0982) (w 0x2124869833da18e 0xeac15682a10cee 0x229c42d85ad1282 0x326406890ab107e))) (q (q (w 0x8410f821b04de 0x138422290bd002e 0x138c1d68dab20be 0x112445240d18982) (w 0x1db44fb857912a2 0x228c60444498ace 0x293c62d83310666 0x16c415782a30ea6)) (q (w 0x20bc45990ab0366 0x1304219885d108e 0x87c10d826f0bb6 0x11244a790d90b5a) (w 0x87c14a85db034a 0x8464c80d10746 0xeb46d590bd002e 0x1384271844520be)))))))) (q (q (q (q (q (q (q (w 0x1a457140d18982 0x344284814308d2 0x13842718dab088a 0x432a068c3ad0982) (w 0x334c1508449869e 0x15e44a0907720ea 0x229446887f11f4e 0x1fdc41c90d10fd6)) (q (w 0x3c407587ed107e 0x4ec2a682e90242 0x1d6c5e883b08bc7 0x3d74669821b070a) (w 0x228e2d8894120ea 0x15342f1842d0ade 0x13044588139075a 0x20fc3fb883921a2))) (q (q (w 0x3c409d80eb0fda 0x178e174812101a2 0x434445881391145 0x1fb441f87f71072) (w 0x17a417481210276 0x42fc216842f087e 0xeb426085e309be 0x34409c80eb01e2)) (q (w 0x94c3678cc28bc7 0x23c10f80bf03c6 0x6e486c818d052a 0x119423785ad06de) (w 0xba42b3854d0866 0x228c85e84de9147 0x228e09084c11f4e 0x87c4f482950799)))) (q (q (q (w 0x7640f881b90faa 0xdbc4a790b9128e 0x2ba422384de97a3 0x13042d88bd10aea) (w 0x17a25e8c42f085a 0x2f4475584df087e 0x20e42f188a3085a 0x1fdc3fd87f11162)) (q (w 0x39c1d684c10fda 0x4e409080eb01e2 0x42da2f1c0d10276 0x20ec84e87fb1eba) (w 0x1d6c30f87a09147 0x3d7466983a90436 0x1e6c1d74bd19072 0x18740f186fd04a2))) (q (q (w 0x2f4410e821f210e 0x11a43fb8f731072 0xab441a909e97a3 0x92c14b8f5d0752) (w 0x2f441f990b720c6 0x223c2848469028a 0xccc37e4bd19146 0x1d6c66283b10c32)) (q (w 0x330e1508cd32076 0x421c3cd861d0df9 0x20e466183b31fb6 0x19409f87f71ee6) (w 0x16c44a0879b97a2 0x3c407588a31172 0x178c284846905d2 0x3441d6854d0982))))) (q (q (q (q (w 0xeb428484691d56 0x3c407585e31146 0x2f4626082e901a2 0x10ec25c89af1a5d) (w 0x5b404e800f048e 0x7d40f882e105c6 0x32141848187031a 0x257c397837d0376)) (q (w 0xdf451849af92ae 0x16c4217907e990b 0x257c2c989ae9987 0x10cc21e844715d2) (w 0x330c4ab873f0b56 0x39c09b873f065a 0x22e41d6850908d2 0x3c407585e31146))) (q (q (w 0x2f4426f82e901a2 0x11a43cd49af8982 0x130407880eb0a12 0x22e428484691986) (w 0x130407880eb1146 0x3442f183ad135e 0x93410f479b85d2 0x26be3ab835b04a2)) (q (w 0xfcc85b8f5d20c5 0x217c43287eb106e 0xf62432c8a3111e 0x25040d585e9087e) (w 0x3ac45188830f36 0x137c17480d101e2 0x17d23cdc4c117a2 0x3d1c0dc8bd19d6e)))) (q (q (q (w 0x15d44a3894f0faa 0xba4451859f0866 0x11a42a685670982 0x3c407584c10a12) (w 0x6e42c98bd09987 0x253c4a387d51e8e 0x111c2d88ae90b3e 0x142423483d9085e)) (q (w 0xba445188b91106 0x3ac66184c109be 0x27dc4a84cc381e2 0x3d7410e4d2f929e) (w 0x32546354fa78436 0x1ec2635c6d50536 0x253c3de90c71df6 0x26ba77dc38f12a2))) (q (q (w 0x17a43bb877f027e 0x219421f84471df6 0x228c441850907b2 0x3aac26f83a305d2) (w 0x228c3cd8cc30b4e 0x3ac2f1850908d2 0xeb42cf80d101e2 0x1fa2068c2e90982)) (q (w 0x34448d43ad888a 0x178e00b87e881a3 0x50c234801715c5 0x5c0a3479b8a12) (w 0x138485985db10cb 0x6624d7c4c109c6 0x36ac3cd4cc382d6 0x13842718445134e)))))) (q (q (q (q (q (w 0xac436a4efb8982 0x41d63ba82f89fb7 0x138427190c1134d 0x93482750778982) (w 0x421e5a382f905b6 0xbe4496509d925e 0x4276137909d0756 0x24d447584bd1271)) (q (w 0xeac4d282f9127e 0x25040d382ad0752 0x86c10f81a5213a 0x41dc00b80211932) (w 0x130427084e30ace 0x4276079892c897b 0xe2225ec0d1097a 0x427483b509f84f6))) (q (q (w 0xe8c843892ca0ef 0x42c630f90aaa10f 0x42ce5d6846b149d 0xf1a85bc3ef149d) (w 0xd64859838f0656 0x2d1c17c82db0696 0x9bc843856d125a 0x8410d821f052a)) (q (w 0x138427181a5088a 0x41dc07880691932 0x3442608505097a 0x1e6a25ec73f026e) (w 0x11146d5905f217a 0x12f426084e109c6 0xb7e3fb82dea0ef 0x332e66583731815)))) (q (q (q (w 0x16b43a9903f0865 0x34484e50878b56 0x128421d5077a0ee 0x1e3c2fa86870ec2) (w 0x164c82183770e4e 0x24b285cc1d30faa 0x188485550bb81a2 0x293c424846f107e)) (q (w 0x42f610d821f04de 0xbe437c82db049a 0x140c10f90bb168e 0x36ac0a184450042) (w 0x3c403484e109c6 0x130425e90770002 0x3da442390b0897b 0x413a83bc21b0866))) (q (q (w 0x87c16d824d04de 0x845a382f90436 0x178c0a381ab217e 0x1384271856f0ae2) (w 0x47c090892d01e6 0x17a2858c4c1134e 0xcac1e550bb8356 0xe6c0dc83770f7a)) (q (w 0x6a464488eaa183 0x1dfc2f489390696 0x24bc860893d18d6 0x137c21f84472176) (w 0x3ac45184331d56 0x130449f89af01e2 0x42c42d085a70b4a 0x12f4068873f026e))))) (q (q (q (q (w 0x228c07989ae9147 0x34606884bd2162 0x1e8c3d285512081 0x42ca25ec7f72076) (w 0x228e5d689a504f6 0x2d6a475c0d11235 0x1f447864b5b84f6 0x379e3dd8de69913)) (q (w 0x1ce4358839f16c9 0x41063e28e3c96cb 0x42c632884b70841 0x264a6f3cde712a1) (w 0x70478650b38fa2 0x42a2860c7c51e1b 0x243448b90cb8736 0xfe430c86fca1ab))) (q (q (w 0x435e21885511ee2 0x21f444288a90af2 0x1fa41ec80d310f2 0x13042828045088a) (w 0x19ec5f250d9934e 0x436e2db843a97cb 0x5c01090051f61 0x15b45d6846b15c6)) (q (w 0x81486b90b6a1bf 0x212441f884d1096 0x32b41508cd3111a 0x87c10d826f1282) (w 0x436400180170042 0x13042828045088a 0x11422290df134e 0x212e4d384c10a0a)))) (q (q (q (w 0x1cac2b38c8512a1 0x253c6f3892c990b 0x205c0914de7928e 0x43663fc8122a16f) (w 0x226286fc2ad0679 0x15441fc86fd111a 0x212c6f350e18862 0x43960f18218a1c7)) (q (w 0xe4411d90e784ea 0x1d5c3b98cd3075e 0x21ac2fe883b0dfa 0x34c43c88831102) (w 0x2b8c3f483d907de 0x316a874c045088a 0x316e2b68a4f069e 0x112645384491091))) (q (q (w 0x316c1f790ab107e 0x86c13782a1055a 0x111400b8021043e 0x13044a090e921d7) (w 0x212c871856d008a 0x130428284e109c6 0x18747d3484b934e 0x154444186fd1076)) (q (w 0x1fa457183d901a6 0x253a871c045088a 0x2642874c3d106e2 0x75c87487d50fba) (w 0xdc46d650e98626 0x36b6874898312fe 0x87c83b82af0939 0x2a0c6448938a0ef))))))) (q (q (q (q (q (q (w 0x32266d68935127a 0x3dc442c889d20ee 0x87c10d82950c3e 0x11142b390e30042) (w 0xfbc1d189a7008a 0x3dc244ec4c10a0a 0x34c2a886fd0c32 0x227400b85e315c6)) (q (w 0x1414022844507de 0x434244ec9a70982 0x21e4441883d1076 0x19e43654dad87b2) (w 0x3b1c2358c89054a 0x2114453888d07f2 0x87c8558295107e 0x159c1d18dad0042))) (q (q (w 0x251a453c045088a 0x1d44496894f14ae 0x34c43c85fd0dfa 0x229c00b85e307b2) (w 0x1142228567113a 0x22764d384c10a0a 0xf62453cd2f1259 0x322641c8a579102)) (q (w 0x24b44fb8c851309 0xf42642c567129e 0x321283bc3710faa 0x40141fc489d913a) (w 0x225457188890042 0x14140228bad08d6 0xd0a642c9a70982 0x424738836f18fe)))) (q (q (q (w 0x24b41d18313150e 0x11142b38c850687 0xd0a63fc89d0ada 0x5c571846b175a) (w 0x212c44e856d18fe 0x11142b388eb120a 0x130428284e109c6 0x12f63fd84bc9097)) (q (w 0x1f9436f86dd0841 0x175c2b38fa314b6 0x15c448a837d0e56 0x179c1d48f928dbb) (w 0xa5c527846308d6 0x7ec52743a9995a 0x3a54426489d87de 0xea615083a898ff))) (q (q (w 0x2b8c40e80030245 0x1e7c2358c859d56 0x11141e986dd0ea2 0x1e5c2b4804507da) (w 0x15a42228c848dbb 0x36b476f8882990b 0x5c8354dad87b2 0x118c2f381ad1b5a)) (q (w 0x1141d48c851336 0x130428284450ad2 0xcf21d4c941134e 0x3214231846b1cae) (w 0x181a19ec571008a 0x395c2ff864b13c2 0x266c231846b126e 0xcf4642893d0e4e))))) (q (q (q (q (w 0xf4c47583a91282 0x269c2608505008a 0x11ac7d8433d8ae2 0x97413682d68753) (w 0xf2c1e383890fa6 0x6941c1833b218a 0x3e4c3cf80b30e56 0x21ac6d6894f0bce)) (q (w 0x21e44cd846308d6 0xe8c02283d915c6 0x187c7d840b38a0a 0x41441c187a508d6) (w 0x8410f821b052a 0xdbc18980b3002e 0x24b42828045120a 0x15c42b38d2e8167))) (q (q (w 0x27863af8dda90d7 0x2cc435893d127e 0x13044d388eb067a 0x15c42b484450ace) (w 0x130427084e31096 0x1e3c57383ca8167 0x4c00e821e867b 0x21ae86c8cd29097)) (q (w 0x1fbc02280cd1096 0x23ac4a08cad15cf 0x141402280b3019a 0x17ca697c9a70982) (w 0x1726d6c9571452 0x301447780a300e2 0x7e40078dad0f8a 0x212c132821b02d2)))) (q (q (q (w 0x41a40088013003a 0x241c4b081c10b8a 0x4742b380e712ae 0x269c260850507da) (w 0x251c3dd8a98980b 0x43044a54a998ebe 0xab44828951128e 0x36b62b390691096)) (q (w 0x30125f0c39f17c1 0x2cc4758d2f1b5a 0x1f541898aa09a5f 0x2eb2550c947120a) (w 0x253c2ba856d21ba 0x4c00e821b008a 0x141417480b320d2 0x2a8447589a70982))) (q (q (w 0x23ac834884b052a 0x2a861748d2f0166 0x34be231846b0d95 0x14146edc0450fdd) (w 0xc3a738c9a70982 0x251c18981d70faa 0xa64426430f920a 0x141400f90668533)) (q (w 0x3a5626089a709be 0xba476fc0b311d6 0xd4c17c4aa19542 0xe945a74fa383b6) (w 0x8417b82f9043e 0x3d47f25005802e 0x111480284bca0a3 0x241225ec4e31f46)))))) (q (q (q (q (q (w 0x114573500591d6 0x2cc4978cad019a 0x13042828aa111d6 0x93417c4ae7934e) (w 0x1d64219506783b6 0x4306127821ea0d7 0xf4c2ff864b0c19 0x3dc457150d18e4e)) (q (w 0x256286cc3ef0d26 0x3a044ad90d921a2 0x1d64235902ca1a3 0x40ea86ec7a30f4a) (w 0x434452bd0dd14ae 0xbd40ec81db0696 0x141473882dd05ee 0x138c22285670eda))) (q (q (w 0x295a868c4c109c2 0x141486889571f46 0x138427184450eda 0x2e3c85550d18982) (w 0x3a04426895b1082 0xb6c1a5824d04de 0x87c10d89570dea 0x5c25e82f705f2)) (q (w 0x159c868800303ba 0x141402284e109c6 0x3f92868c9a70982 0x269c2608505008a) (w 0x41448684fe581ea 0x141402288eb15ce 0x1082573c9a70982 0x43462a184b70cba)))) (q (q (q (w 0x252a550caa11259 0xcc442650e39d02 0x1bf42af87a31126 0x4364393878f0ea2) (w 0xbd40ed834b21c6 0x141473882dd05ee 0x138c22285670faa 0x8122afc4c109c2)) (q (w 0x2124871883f171e 0xb6c1a5824d04de 0xbe410f821b0dea 0x157c0ee801705ee) (w 0x138c4d38505008a 0x157e26084e10ace 0x1fba86cc69b0f49 0x157a871c04501ea))) (q (q (w 0x2a8457388eb1fca 0x295c4af455f928e 0x138427184450a0a 0xd444514a578982) (w 0xbd452b8ae78ada 0x7740ed8e7105ba 0x138427184450a0a 0xd644514a578982)) (q (w 0xb6c25e895f0ada 0x295c17b82f905ba 0x11144d38505008a 0x228e26084e109c6) (w 0xb7417a8ae7129d 0x138427184450a0a 0x2eb41ae4a578982 0x210442f90ab0c3e))))) (q (q (q (q (w 0x9bc833884d0fea 0xbe410d821f05b6 0x1140ee801705ee 0x130427189a70a0a) (w 0xbdc0ed8a5695cf 0xe8c5738e7105ba 0x141402290511146 0x172451c9a70982)) (q (w 0x228c5504a578146 0x22422afc8eb0abe 0x2d3c3cf90a708d6 0x266c85548a38dea) (w 0x205440c885b1086 0x227442090aa9087 0x48a44ec21b109a 0x137c619856f1086))) (q (q (w 0x41a4009801f003a 0x3342608505008a 0x157c47580b3134e 0x2a864cd8ae29087) (w 0x43a63ad83310f45 0x43b62b785691f61 0x43b423590851e2d 0xb7417a8aa121d2)) (q (w 0x1140ee81db1ce2 0x15a427189a70a0a 0x130427085710ade 0x12f45738e709e2f) (w 0x138478b82f705ba 0x269c2608505008a 0x1304282804520a2 0x157c4758843134e)))) (q (q (q (w 0x157e518897e897b 0xa6c10e82770d9d 0x1a8c2ff8ea68d9f 0x7743f748438c8e) (w 0x21ac10f4ae7808a 0xbdc16d8ddb002e 0x1fa2435c04515ce 0x138a573c44503ba)) (q (w 0x1141d6c4e1075a 0x376e4d384c10a0a 0x227442f856d06b9 0x87c833826f0fea) (w 0xb6c6ed80170436 0x21ac57382f705f2 0x11427084e3088a 0x217e4d384c10a0a))) (q (q (w 0x1864366855f1325 0x183c337867b21c2 0x17ec1e985670e4e 0x157e26085510dfa) (w 0x23444c88eb30d99 0xf6430c888121a2 0x157c4c1891521c2 0xf4c26085510dfa)) (q (w 0xd2c0ec83ed088a 0xf622a8c29706aa 0x11142bc88ab10fe 0x22ae7c2884c8abf) (w 0xd341aa855f0aa2 0x17f22a8c1db088a 0xf64571887907de 0x11142af87730dfa)))))))))) (q (q (q (q (q (w 0x250439390a48abf 0x13042af856d129e 0x1bf2573c34b0ace 0x15445734ddb9132) (w 0xc16e82f705ea 0x11427084e310be 0x2cc4d384c10a0a 0x25022a8c4bd11d6)) (q (w 0xa6c426485f86ee 0x112c33c4ae7854a 0x15d42b688949ce3 0xa6615182989d67) (w 0x182a151c72713e9 0x86a78bc67b0cba 0x213414c826f1f16 0xd447ff42998fe2))) (q (q (w 0xd0e1a190d49f0b 0x438a7c5c42d212d 0xa6410c4fff819a 0x187410c4299982e) (w 0xd743ae824d0dfa 0x1fc4431829906b2 0x1d767ff85048533 0x218e2a888eb1fc9)) (q (w 0x1147ffc0cd0fdd 0x42164d384c10a0a 0x421400f8dad09bd 0x13042a884bd11d6) (w 0xd0c6024dad90c6 0x421400f84df0ace 0x4742a884bd11d6 0x36b443189a70982)))) (q (q (q (w 0x154626083ac8687 0x137c431c4470efd 0x30163f88eb31eaa 0x226a6d6c6f50eed) (w 0x21fc1a683a70bfa 0xf6417a85e710f2 0xb744cd846308d6 0x1144358c850006)) (q (w 0x15a44d384c10a0a 0x3f62435c4dd0ade 0x226243fc7e90bc6 0xd7419b86fd1542) (w 0x220c44081db10d2 0xb741ec82f505ee 0x9bc44e43378006 0x419c17b821b05b6))) (q (q (w 0x1fa42f1887f03ba 0x11426e886b066e 0x15a44d384c10a0a 0x13043ae43378ade) (w 0xcdc7f284e290d7 0x10fc2f043378982 0x137c06680f50fd2 0x1414022833709c2)) (q (w 0x23ac1a189a70982 0x118c21f8f52866f 0x137c2f080f51d5e 0x11419b857109c2) (w 0xd0c26089a70a0a 0x24f47418938866f 0xab486f887f927e 0x41a4009801d043e))))) (q (q (q (w 0x15c42b384bd11d6 0x2ce19b80b30686 0x2cc19b88a71281 0x12f41a185710ace) (w 0x2cc19b8ede8167 0xcde79e89388167 0xd0e1b88bcf1295 0x252a25ec3130609)) (q (w 0x25fa44dc75f1ba2 0x252a453c7bb0f72 0x2d2a550c89b0f72 0x3fda5a5c34b1fee) (w 0x2d2c5244edf8696 0x159c5504b4b8cf6 0x2b3c19f8a509e7b 0x181c12f870b1816))) (q (w 0x19ec393865d1e2e 0x167c3dc875f179e 0x3cf426f894b07a6 0x150c6d34c0b8982) (w 0x2cc605894e9ea7 0xfc85a4c0b92a2 0x1fb3 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(5,1040455223477985427),(18,6789194545579405975685),(80,1216024130420334598),(88,67102983767830900373586054),(89,50779349004306307181355049),(104,50779349004302458756079641),(111,9187550532977523703905),(112,12081062043),(114,968371786755506323),(124,3099287203109908037636),(127,14295441555),(140,117110136283270),(165,16711884896),(178,698235057715145910666859528210),(184,1126021967399051411),(192,66800826099900788803485832),(200,1004423675800354956),(209,887308094182588581),(247,101167217877125),(274,101716705206406),(288,220455974060076),(300,8892402627796626940069),(306,67103500276664964442407060),(332,1375009118641418346876387228551176478570817308561339946121475641098244),(337,1153061709319733436),(339,292766964148019217),(367,2140056527769685770244),(371,563017031214342189),(381,4612100396326712680473),(386,846777897163456660),(391,9334921795540850835480),(411,77380587633843586009530420),(414,42540427918928269018173453686568640606),(416,9298023808193998979227),(417,9445872513896922128496),(418,136905372737720),(419,628949711360505988119847665819),(436,139100905971886),(445,255042852133805447216663412740),(448,1135012671898681519),(453,174830805057599),(454,4648867771589669011500),(455,12953575550),(458,140200686117036),(468,4095636601008636354566),(470,3136315798696392441860),(495,8560262142083711697029),(497,120960574496901),(518,8560329705974398263431),(537,224306412503116),(548,118781573967600687872589868),(553,9187586561773535666329),(566,38387453479846891496267846),(569,1121531563521417369),(570,14765711573),(587,563003284902903825),(606,7121289988698641997972),(613,14351972260597132320786),(630,8006846303025088307334),(632,72845455256526777146785932),(634,990910679573102740),(638,9261364524272049627284),(647,201764276387884),(648,106115557138606),(649,192970331111500),(651,999917878962077846),(654,140202229817479),(656,1139534415213011092),(659,977398225181523992),(680,3210116285790112759812),(681,53332421533776),(686,4649007398023202455628),(687,15952622436367634313726001083280932868),(688,628941247698974383220416757902),(729,1148553160883421371),(753,342311506039349254),(766,26106183779),(773,129757942939812),(776,131401304367238),(788,9408961004756541432034),(789,9445854497302812360800),(790,508960090381090833),(793,1071984270166769830),(795,99517144965267),(807,1148554810352263394),(838,1139541011611467950),(853,9445881516150320775343),(861,131957436235919),(871,34156139369251540314693640),(878,185595364314950624881725442221047016832755628297617431),(880,77682782190773638266167432),(882,9445818464106941382829),(928,9445854497302812360929),(932,1148557009912266936),(934,1153058409375531192),(935,761192459464155270),(942,232759024658543926704322306069),(949,138554573168781),(968,1153060608667254972),(970,382838957635182617),(973,1927051767851142243682250140074004),(980,1112523263144820949),(984,1153061708313116862),(985,108313439240333),(1012,342311506039324676),(1013,213856219611140),(1014,216055242866692),(1015,108099036648620036),(1016,218254266122244),(1017,88520819679252),(1018,213858904293420),(1019,222652312633348),(1020,3318039),(1021,224851335888900),(1022,563017029805252677),(1025,3252489),(1026,3318025),(1027,3350793),(1028,3318029),(1029,3186959),(1033,3318037),(1035,3252503),(1037,139104663568468),(1038,3350807),(1039,3186971),(1042,3318043),(1043,3350811),(1046,3318049),(1047,3350817),(1049,3219749),(1050,3252517),(1051,3285285),(1053,3350821),(1054,3186983),(1056,3252519),(1057,140203907670214),(1059,3350823),(1060,216057927548972),(1061,468400752277233669),(1062,217707194990636),(1063,1801471740275482642),(1064,222105241501740),(1065,224854020571180),(1068,213861052039244),(1069,216060075294796),(1070,220458121805900),(1071,16980090944),(1072,3219773),(1073,563000536124137532),(1074,310765968152494085),(1076,3350845),(1077,28412966877247718063005717),(1082,3350847),(1083,54429382639636),(1085,3219781),(1086,3252549),(1087,8117378109642684366900),(1088,3318085),(1090,3187015),(1092,3252551),(1093,3285319),(1094,3318087),(1096,222657145061452),(1097,26643054691),(1098,217709342736460),(1099,27381252195),(1100,27112816739),(1101,1153061709319733360),(1102,1159761266432580034302558510024558872509874182),(1104,3318097),(1105,314465183056003779485535461394),(1107,1157565308946219104),(1109,2804215879467064983556),(1110,3318109),(1114,3318111),(1115,117112149942406),(1117,3252585),(1118,9003002018649833898118),(1119,18135842856281025699545094),(1120,132506251894917),(1123,140202833862860),(1126,828761848581095571),(1132,8892344072204706979976),(1134,77380661380308375593943209),(1135,508942496181780497),(1136,9408924968811891458255),(1137,4169432557562009690129),(1138,7047444454062500708488),(1141,6198651001501764984857),(1156,119305065365528),(1177,1013430876867526816),(1181,977380083239649332),(1211,9335137999664684073136),(1229,463924093772251215),(1230,131956831363177),(1231,1139548160517644476),(1232,382835107532316694),(1233,846777897163497605),(1234,69827377741886),(1235,51682885672982),(1236,779213455983067284),(1237,563009333223923780),(1238,69825297276990),(1239,3579096240098713477140),(1240,8523332619641111781512),(1241,10268852361),(1242,113260906021007),(1243,1098984424098644121),(1244,9408812373322977894598),(1245,122610379243724),(1246,1067415241476603952),(1247,1071984270166614182),(1248,572024230469492798),(1249,1153061708313116883),(1250,123710025089228),(1251,15101321420),(1252,51682885394454),(1253,117107988676740),(1254,136900540309652),(1255,5192923331459341326499108607402132),(1256,1148557009039925461),(1257,50583374045204),(1258,1148536666665402521),(1259,84122774159492),(1260,10268893316),(1261,123709488226454),(1262,9002984002601855647877),(1263,833250051756654632),(1264,140204712886465),(1265,1157564209166024768),(1266,8302007711854148894856),(1267,833250047998459944),(1268,12953575596),(1269,7969862735735947444360),(1270,119305065463832),(1271,534845713204365852970920181800),(1272,977380085454241844),(1273,9408979022452780179644),(1274,9445881522748867182780),(1275,1148557007965921461),(1276,633898146676441616215547707565),(1277,1139547611097399511),(1278,9445854497302006997205),(1279,77077323035185857238147232),(1280,140200551858348),(1281,77078356174465470442569944),(1282,4464621033075656753200),(1283,8191327264454321750151),(1284,1153058408301527209),(1285,128103306166296),(1286,128105990062120),(1287,9335151512112833814741),(1288,977386682524008512),(1289,1099008066618687657),(1290,106115288473640),(1291,101715093749800),(1292,101709120864280),(1293,9076843046387410722982),(1294,1040450275608510614),(1295,833231906056503320),(1296,572017632124526614),(1297,118210855846020),(1298,833265441161150488),(1299,1139529467276443853),(1300,977386682524106816),(1301,9445881522748867313852),(1302,123709487784071),(1303,14563876948),(1304,9408979022453115945148),(1305,972878684850667656),(1306,572010484829143110),(1307,855768601864618126),(1308,1040432680804884615),(1309,9113790554088039424148),(1310,106115355779241),(1311,118761551667348),(1312,999883789940473998),(1313,9445818456959310561440),(1314,42041906573270440252408935167459459104),(1315,96113661366432238636785710),(1316,1153060609002799292),(1317,9371635122109512581172),(1318,4686017992406457778224),(1319,3320765255823988736044),(1320,1148550412171165868),(1321,1098981675520925843),(1322,77380661380311127191584943),(1323,7305658333200229924999),(1324,9445881489759491457177),(1325,1153060609606779061),(1326,77380587606836832189685934),(1327,105007722922016),(1328,972861642084778119),(1329,1139529467276443796),(1330,121510666346702),(1331,14832804046),(1332,101716973527080),(1333,101715093651496),(1334,1044953874564694152),(1335,105015844151461),(1336,101716168220792),(1337,1153060607593439420),(1338,1153060609002676412),(1339,47834460618772),(1340,1108004270019068039),(1341,118761551667347),(1342,10402971780),(1343,1139548704635600920),(1344,9445854497302006636713),(1345,6641553030194527731764),(1346,72846340790327503502999688),(1347,88520954478656),(1348,1013428677844189334),(1349,69825498669118),(1350,9445872508952140120272),(1351,9445872508952140120240),(1352,16980353230),(1353,46733808001044),(1354,9408924968811622957209),(1355,127558517170340),(1356,140204712566880),(1357,77379554463061318557016224),(1358,77380587593332631719485609),(1359,8892199939422498898056),(1360,140204712886384),(1361,9003056067341779640453),(1362,120960776315013),(1363,1121531562716471480),(1364,118761551708308),(1365,117108257235078),(1366,99515802632324),(1367,563003285440167968),(1368,1153058409375523029),(1369,1148550411634450625),(1370,69827377725500),(1371,9003056067342652514500),(1372,1099005867595538637),(1373,136901614051380),(1374,136901613223960),(1375,136905708208312),(1376,84122639843460),(1377,10268876934),(1378,7969822190145161461893),(1379,73753035303646262333161492),(1380,1139538264241578148),(1381,45633759518740),(1382,33854018585810625662386222),(1383,9445881522749001547998),(1384,140754200232120),(1385,2140029502323630850052),(1386,1126021967399051474),(1387,76171329727821077353693380),(1388,623994324093810174514053849224),(1389,16980336855),(1390,9335151507164628623556),(1391,16980091054),(1392,76774980764684476340158606),(1393,405366852517666820),(1394,8301863588420205617300),(1395,1783487578738401321),(1396,69827377856604),(1397,122601385640006),(1398,76473634987712128990462130),(1399,114905475432480),(1400,136905708282040),(1401,1153058410315186360),(1402,1121489226686472340),(1403,436900847075991577),(1404,1044959372659425413),(1405,963839046244278292),(1406,7895769466833128038425),(1407,495453140528291910),(1408,382851601616109593),(1409,4612122903329531928601),(1410,9445854497302812360917),(1411,1153058410315186389),(1412,4612194960922965778464),(1413,37783101264002721608179737),(1414,16711884884),(1415,4132561606655657492524),(1416,140204578291884),(1417,563017031214440493),(1418,140750441873584),(1419,508960090515308561),(1420,130300517498972),(1421,1121526065158439108),(1422,414377898519330836),(1423,999903583431557270),(1424,572010484829167686),(1425,4132561614353581309996),(1426,184665178586136593),(1427,81919790981188),(1428,1040433780048076967),(1429,990895284665188492),(1430,8744680032226770059404),(1431,414377898519330841),(1432,67623992074260),(1433,75566940623001156505264275),(1434,563009333223923732),(1435,4058752127208035762198),(1436,12685058222),(1437,68725651431484),(1438,563000536661000252),(1439,77380587498732848476881044),(1440,140202498285778),(1441,9003056067342383816868),(1442,382843355278901268),(1443,382835108740366361),(1444,8117414157133011886213),(1445,77380587593326033843429396),(1446,4612122915425703338009),(1447,69825297104947),(1448,108308070047826),(1449,1765446242529656878),(1450,563003286044188704),(1451,9408965512754617868478),(1452,1148553160883396798),(1453,33551012259561783989624890),(1454,141304224751742),(1455,508960090515693600),(1456,572019281593229344),(1457,47834460635158),(1458,1153061709319823535),(1459,1153027620096901265),(1460,508942496047636512),(1461,238708374114467845),(1462,990895282853150867),(1463,1318928),(1464,7674638263316085088398),(1465,563000534983155732),(1466,9371909852130196578344),(1467,945853788350218387),(1468,1153027619828441233),(1469,73753182742504063771115668),(1470,9408839390520346411162),(1471,9445854497302812360857),(1472,5071211541165059919798140304507026),(1473,7674633757517434462344),(1474,1139529467276443801),(1475,648580475258650656),(1476,81919790981202),(1477,999903581149773966),(1478,990912327162527892),(1479,572024230469492830),(1480,136904701427878),(1481,292766963879641105),(1482,8117414164280642797713),(1483,9076811514592278274246),(1484,631417429234200764237563035796),(1485,1153058410180960440),(1486,12953559214),(1487,1148557008301613246),(1488,9445746381770670342318),(1489,1144046262788087982),(1490,38387490413869084560539692),(1491,9408924951217289207968),(1492,9445746396616225038496),(1493,9445872500154570481824),(1494,69827377872990),(1495,76473265944736015861588117),(1496,9445818439364976771232),(1497,77380144799408473029337248),(1498,9445746394416664912032),(1499,9445746396066469306528),(1500,972878685320454277),(1501,69823768117495883099472025),(1502,136904701575352),(1503,132504104681649),(1504,9002857885867424759941),(1505,1126004373065261234),(1506,9076843046387409870919),(1507,990895284665188500),(1508,107764153352301),(1509,95668787273879),(1510,105014636109975),(1511,1153060609606951100),(1512,9445746397716005208224),(1513,9076843046387410083975),(1514,1022420481855627428),(1515,1148545463831830663),(1516,1022418282630906004),(1517,77380587521266241387331744),(1518,9408852906269715513494),(1519,9372026932528314458153),(1520,9408839372927153651857),(1521,936845490254913671),(1522,1153060609002700976),(1523,8560329700476370092167),(1524,4685981960860727042096),(1525,1080943079768596521),(1526,8117414159882596286597),(1527,42041784819391696973237511897744130128),(1528,9445872497403912102053),(1529,1071978770998018193),(1530,127008492937429),(1531,8892371098751481217159),(1532,6494006103054195196039),(1533,9445746381770670342316),(1534,16712015984),(1535,1148557009912430780),(1536,139101174472878),(1537,1108016365787996358),(1538,309510702520629221440601767940),(1539,8855301925678172479529),(1540,69827377872958),(1541,3407756811784545571632093632045097),(1542,77380144655275690485457056),(1543,1130537662727880868),(1544,3136320334185749331972),(1545,9445881518899099713708),(1546,382843355748802580),(1547,31131979875570177766735876),(1548,9445881522749001416894),(1549,106115355779217),(1550,1837530776884428881),(1551,123315119582654135588864081),(1552,9261373529272213880982),(1553,1126004373065261237),(1554,14429888659),(1555,106115355779088),(1556,387322213545590788),(1557,80274080784516),(1558,12953329680),(1559,4575283472122610548780),(1560,81919321194564),(1561,53332421550148),(1562,572010485097603104),(1563,727940178934465571109608914950),(1564,1148557009375387838),(1565,140204712845505),(1566,617050326775963684),(1567,9445872510600199241915),(1568,4575067281746565644332),(1569,468430992672219143),(1570,105563921317904),(1571,7969930302377627287687),(1572,9408979025203169960124),(1573,1148536666665402575),(1574,122609976590540),(1575,14967038156),(1576,936845490254913669),(1577,9408979023552426025150),(1578,121501739794452),(1579,1067415241476603984),(1580,9445881489759759892640),(1581,20771459301727517705606335405331169324),(1582,7637744768020833730696),(1583,8043699247229109936261),(1584,6494033124651959386247),(1585,508960089911697440),(1586,4685981960860727042128),(1587,122060287959175),(1588,2361457992901419450412),(1589,2535581007550171765673003395219497),(1590,175375997321260),(1591,1139531666433941652),(1592,972895730905170070),(1593,68725651243067),(1594,9408965508355497582782),(1595,114361021644945),(1596,4169432591651031081001),(1597,14429642884),(1598,69827176046639),(1599,3763397025106856566790),(1600,9408979022453853921468),(1601,81915763957768),(1602,240188478282967624695062650886),(1603,1153061705292939440),(1604,161083554308100),(1605,167679415926828),(1606,3542180230654153293840),(1607,131400163344478),(1608,1108007568553975958),(1609,9408979023553701462238),(1610,68725651152941),(1611,68725651284027),(1612,382828510462550021),(1613,3837386691975785865248),(1614,1135029716073300092),(1615,77380661380308928101482672),(1616,1513271053555212304),(1617,141304223629376),(1618,141295566585920),(1619,2515249074903823188992562502352900),(1620,96114288681857373589422126),(1621,9335137996363531780241),(1622,69825297129531),(1623,1157494381789184064),(1624,9445881516150925017278),(1625,15973802199),(1626,140203907670231),(1627,9445872513900345000045),(1628,572024229395554336),(1629,572025876515348512),(1630,14967038078),(1631,414377896640176147),(1632,127008023158934),(1633,855786744276238478),(1634,69826370846779),(1635,76472675473221492698374208),(1636,68725181653069),(1637,77380661402831873436557502),(1638,15053047628335000698926),(1639,20771662115917615945649282286008549382),(1640,9408947495606859612326),(1641,1819489987478298665),(1642,571992890025566240),(1643,567488191557648428),(1644,9408947493957323702462),(1645,50583642480708),(1646,9335151509363248971948),(1647,9408947495606255362220),(1648,1153061708313116865),(1649,139105066926284),(1650,8560329700476840444040),(1651,16175022289),(1652,1153060609002537147),(1653,77380661402831873436410028),(1654,1824027674583752780),(1655,1783495277937418316),(1656,9335137992514435580052),(1657,1121517267924459668),(1658,1121518367436087446),(1659,121502545199136),(1660,138544975421525),(1661,119861197504711),(1662,140204712829121),(1663,1044953874564259973),(1664,562985690770808864),(1665,1108004270019068111),(1666,8560262145932203794567),(1667,8560262141533486194824),(1668,74357498236005667501834374),(1669,8560293671679284527240),(1670,1044953874766020741),(1671,73752444949314404689027219),(1672,633902378359595187678180262094),(1673,1153060609606459485),(1674,8523395679932774531204),(1675,52292129844532700460974216),(1676,8117490733720645304465),(1677,9445881522748665798861),(1678,9445881521099734130863),(1679,6493974569610130817159),(1680,1148554810352271576),(1681,1144046262788169902),(1682,9002970478057132277924),(1683,1468220762757849127),(1684,200665972908036),(1685,4132561606656395673604),(1686,277331515423093440838376136765),(1687,508966138500735047),(1688,130300517253180),(1689,1148538315999994054),(1690,563017030878896181),(1691,76473560971029160861778068),(1692,76473782548133020070199364),(1693,9445746397715736682656),(1694,1153045214162182304),(1695,572025879736934494),(1696,1035950524204638342),(1697,9187451443338951557268),(1698,84122438541444),(1699,65288783476248604302295172),(1700,7969822201690503454853),(1701,9335065929974743072916),(1702,127556503502957),(1703,9445818460806795862192),(1704,118207768879236),(1705,9408979019154983493822),(1706,9335174032858675683512),(1707,4169450606599229276177),(1708,106115020243097),(1709,99517815898244),(1710,689131017068421254),(1711,7969822190145161461895),(1712,972878684850626695),(1713,572019281996005438),(1714,84122774061188),(1715,118761685311583),(1716,117112082473108),(1717,7969822190145161560199),(1718,73753035168549275071447188),(1719,1044942874816946247),(1720,135805256892580),(1721,2576145822525718206518734099038252),(1722,9003002020299101733012),(1723,9003096603038974386349),(1724,9445854496202495418552),(1725,1153060609204068533),(1726,5132053810961823121390707389276308),(1727,77380587633871627113431205),(1728,1099008067021627556),(1729,6789122479188201316485),(1730,136905037242564),(1731,120960574726297),(1732,136903963353236),(1733,797199263834407016),(1734,136905171460193),(1735,414377900465627161),(1736,572019281391935567),(1737,16711868600),(1738,1153061707239137464),(1739,1148557009912316094),(1740,7121298999747664085137),(1741,123709823819986),(1742,123709823819924),(1743,9445872506202488479932),(1744,9445818463007429894320),(1745,12147925126),(1746,563000535318634528),(1747,9445818456959444779168),(1748,9445818456959444770976),(1749,52232909922324),(1750,68726725247027),(1751,1153054010859249824),(1752,132506252402881),(1753,9187469459386929922181),(1754,7969822195093433688197),(1755,9445872513900345000129),(1756,1153058410315284696),(1757,77380661294717441678770326),(1758,990910679573217428),(1759,9445818456959444811991),(1760,139102516822164),(1761,9076870068535266394319),(1762,1148545463832297679),(1763,846777897163497620),(1764,846776247090618516),(1765,9445881521099398504670),(1766,8302034753247350743200),(1767,1071984270166999255),(1768,1153060609606951132),(1769,9445881516150522241214),(1770,1067452079008948356),(1771,1153060608667254977),(1772,77380587593311189632098457),(1773,1819521326512750642),(1774,869298094323605652),(1775,1153061708312993982),(1776,1153061708514320574),(1777,140204712665261),(1778,1787953244006555652),(1779,69277554835508),(1780,8560253137630484283478),(1781,129757943079076),(1782,1099002567047061668),(1783,66498889919009148279898245),(1784,1139547611500126389),(1785,77078356174465470442569943),(1786,9445602264933595422873),(1787,1148557009375518910),(1788,9187325324955051303060),(1789,1148554810553671896),(1790,9445854496202495418584),(1791,8302034736750447935623),(1792,436884902143926289),(1793,140204444623064),(1794,140754200477912),(1795,140754200355032),(1796,9445746397716005126337),(1797,8302007727800557535380),(1798,1121518367436087431),(1799,136904701567144),(1800,9076798001593970114695),(1801,9187577559523157352663),(1802,9335151512112833773732),(1803,1153045214564942040),(1804,77380144857964063808102545),(1805,139102651064525),(1806,508960090515251217),(1807,74357129229057803783684231),(1808,77681453772958617790742664),(1809,7121289990348714901657),(1810,8892375597402702774408),(1811,1139516820744904852),(1812,118761685901447),(1813,9445746397716004733081),(1814,76472860125378542650794137),(1815,15101255815),(1816,15101239444),(1817,6789122479188067025031),(1818,8302034753247350726816),(1819,572025879736934462),(1820,106115020169364),(1821,106115020169237),(1822,9445818456959444811936),(1823,77380144848956864553558185),(1824,81919455436868),(1825,9003002018649833898131),(1826,1148554809747972277),(1827,118761551200403),(1828,1099005867930976420),(1829,8302025743848535875744),(1830,9445872495206566863053),(1831,8302034753247350751385),(1832,1013431976446263501),(1833,1135039063399170237),(1834,9224385468831423414426),(1835,4169459613797343305769),(1836,127008022667411),(1837,7674768869354546274440),(1838,8892253978219376681096),(1839,9445854497302006735029),(1840,1153060609002799285),(1841,140204713058485),(1842,9445881516150992003248),(1843,9445818463007429746864),(1844,1099008067021627605),(1845,122602056712224),(1846,77380144848956864486310063),(1847,106115020169369),(1848,1639378441399410732),(1849,563003285440184388),(1850,1108005919353659542),(1851,9076798003793396162710),(1852,508960088569397265),(1853,8560239617486827618436),(1854,8892375602351109079176),(1855,7969822190145161576583),(1856,1139543211977179324),(1857,140204713058524),(1858,8560262142083107987609),(1859,9335065929974743187652),(1860,9335178535360133562461),(1861,7268845915344198615188),(1862,9335174030110164943016),(1863,7969822195093433688214),(1864,8301863588420205617302),(1865,8301863579623441465480),(1866,28413151353713248478363669),(1867,810740302977540228),(1868,9224227824150620029075),(1869,140199880671404),(1870,1148550408278778001),(1871,1144046262788145329),(1872,846779546632364201),(1873,77380587593334832286630057),(1874,1139547610426048665),(1875,9408911461862038323398),(1876,1837528577726980174),(1877,1837521980522930254),(1878,88859885128367218314510342),(1879,1842018980395655174),(1880,563003285440069692),(1881,1783494178157273166),(1882,123709689569486),(1883,15101280465),(1884,3542193746401240399948),(1885,77380587633871626241040558),(1886,563017029805056045),(1887,230282539526668469289428901894),(1888,1153060608667312321),(1889,37783433372947294347182117),(1890,563000534513369133),(1891,1468229559052197894),(1892,572010484829167638),(1893,972878684850651272),(1894,129757941899301),(1895,436900846270357521),(1896,631424986976139899957829845014),(1897,184665178586120209),(1898,1153058409375269017),(1899,1153058406153920665),(1900,1139538264241643693),(1901,14430150804),(1902,563012080190726176),(1903,103914922221588),(1904,42041906573247772561218232999414726688),(1905,626473226744648405331644784657),(1906,1153061705090981983),(1907,77078208587000982171091128),(1908,631423777755100336306609701014),(1909,4686036006804967399511),(1910,572025879535558743),(1911,1153060609002840245),(1912,563003285574426644),(1913,110016861820450414577287212),(1914,5111771407403501696451492009246856),(1915,106115422920873),(1916,14295908505),(1917,391859898503315476),(1918,120960574963860),(1919,9076843046387410321543),(1920,1148554809748136129),(1921,8744801644812892143752),(1922,73753035303674857689481352),(1923,175378145067084),(1924,9445854497302812434648),(1925,121509256011858),(1926,1153054010859290777),(1927,1139548160853287132),(1928,6789163015433339715732),(1929,6789163015433339699223),(1930,1148557009979580604),(1931,139104395755684),(1932,81917643235364),(1933,103913848479780),(1934,9445881522748867125436),(1935,9261364524271848161428),(1936,9445881507354093748384),(1937,7969754636150751019156),(1938,1153060609002741948),(1939,9445746396616225054880),(1940,12839492372788973043793),(1941,4685909894469454929945),(1942,4685909891720273322016),(1943,122609573044256),(1944,436884902009765913),(1945,1044953873960206407),(1946,4612122914324513988628),(1947,633902075796053850299794063534),(1948,9445872513900345131213),(1949,77380587593332632860598448),(1950,140204712001629),(1951,3837386660635610390535),(1952,9408979023553500029150),(1953,77380144848956864553394321),(1954,633901773896676370955582980116),(1955,140754468692149),(1956,9445818456959444811989),(1957,423386199231766547),(1958,17115717215089039464917264092310323204),(1959,4649011904371877331020),(1960,9408839397120100843670),(1961,9445818456959444320409),(1962,309510702520629230236694790148),(1963,563017029335531597),(1964,1918569481602930360324),(1965,6678482550991082406036),(1966,1315079681783144452),(1967,65289927187903518518485139),(1968,77078245480481981489201327),(1969,1148557009912447198),(1970,9445818456959444689056),(1971,508963937866604583),(1972,307043285955930541509908742220),(1973,563017029805154349),(1974,18135842874295424141901830),(1975,1040455223679320279),(1976,69826371084375),(1977,3763487110841554223108),(1978,557140121031340012155456602132),(1979,38386900045993434027507756),(1980,1022438075987951764),(1981,53332622811168),(1982,9445818463007428714545),(1983,9335174030107480490077),(1984,572025878327337013),(1985,1080990362929848399),(1986,68723436593188),(1987,191870819483724),(1988,37480131907821365780660300),(1989,1567320846489067599),(1990,1475820599486753849348),(1991,1918569482702643314692),(1992,2140029502325107515398),(1993,572017631654699070),(1994,572010485164728352),(1995,436899197473169440),(1996,572017632325853246),(1997,495453140528029734),(1998,1067450426050068584),(1999,140202699604172),(2000,140204712665279),(2001,292763115857453076),(2002,1067474069577007252),(2003,88255421988844984502124548),(2004,13503521126143398363185),(2005,990909029164458132),(2006,563003285440184340),(2007,572025878663061566),(2008,3763541157889266212870),(2009,459421593857802316),(2010,7969822190145161552008),(2011,4685981958661636489264),(2012,1099010816069091524),(2013,382835107062530056),(2014,309519165997544756920166334510),(2015,9445881521099197178046),(2016,3837138962656239230993),(2017,73753182904654541010337960),(2018,549493036447842323),(2019,6789163015433339715717),(2020,76774980796219570276008071),(2021,7969682573058617966726),(2022,3579051192005664382998),(2023,136905707823257),(2024,31131795439656287464644612),(2025,4612122914324849532953),(2026,38386973868998523199995908),(2027,309512213530320782689804173358),(2028,468413396661075975),(2029,4169450606598088564753),(2030,436884902143983641),(2031,68726725238869),(2032,999917878962077849),(2033,1112492474403037348),(2035,90713736257586),(2036,279808000370424894123485380652),(2037,2398315446753254703125),(2038,69827377856572),(2039,1139546509908025497),(2040,50583374045252),(2041,162179173105668),(2042,2576175538225075449395465706487852),(2043,90713736257556),(2044,572010485164728400),(2045,9445881521099734106305),(2046,810742502202318997),(2047,108099036849946628),(2048,572024229798355023),(2049,68725584339012),(2050,6198790622437203173461),(2051,27203967257159742552965124),(2052,382843355748802585),(2053,69826370871355),(2054,4685981953163004616783),(2055,831924723608170158328480210953),(2056,8302034753247350358161),(2057,27203967239144244062134293),(2058,3837206520499544596488),(2059,490945691066671136),(2060,16980304085),(2061,68726725271643),(2062,3468402264857574121497),(2063,15053106176229332729888),(2064,1842020078028251140),(2065,68726724976693),(2066,1639378441399312428),(2067,15053052124237509902368),(2068,108307734503444),(2069,145689183371308),(2070,4575224926977527496780),(2071,314474250221097398578958753868),(2072,8302034753247149424800),(2073,4575224926977527496773),(2074,4169450606598961078320),(2075,4612235519711716900941),(2076,1010196855158192875277879296077),(2077,1819524072808636460),(2078,4685981958661636407334),(2079,563017029469773901),(2080,9408924968812025708704),(2081,139104060448961),(2082,1841997539046645766),(2083,815244452025278614),(2084,58337349278952996511342677),(2085,554003234286264358),(2086,4685981958661636603942),(2087,4575080794195117850668),(2088,3136185196506557620230),(2089,2140029502325107499012),(2090,468430992672546863),(2091,563017030140862524),(2092,972886384317628497),(2093,7932861148003331915924),(2094,14647097629632178044934),(2095,391835709247488007),(2096,3837242549296160636935),(2097,98531291680769657035685929),(2098,508963938873499696),(2101,1837538475210555468),(2102,427889798859579414),(2103,170157468268197705247493073479826606825478),(2104,9408979023552627589310),(2105,1819487788455018533),(2106,4612176961917619044372),(2107,76472859994754359898800288),(2108,123616465476733266517180420),(2109,4612194982365254754352),(2110,4612194982365590298672),(2111,15052971052846073610244),(2112,31435871731119442756968455),(2113,122106193749516061940129836),(2115,15053115190025522962517),(2116,441403896880578610),(2117,572025878461669447),(2118,572025877991931983),(2119,123710025187532),(2120,4706088545150464891001834642219144),(2121,307038147467718293178493861892),(2122,5030634338930143517415445326135432),(2124,3837206520499544596516),(2125,98531217857769513719308294),(2126,98961750958101),(2127,1432205708694642746),(2128,68725584339004),(2129,14610258207224705490976),(2131,1819488887564034066),(2132,9408852908467262308502),(2133,88859885123832280323784710),(2134,123709890969806),(2135,15101305038),(2136,8892371098751481725124),(2137,9482770507295383076976),(2139,1787942247749271558),(2140,139103322226881),(2141,436899746759057433),(2142,1159772156797833466235783947336243416435589126),(2143,3210075780331971207172),(2144,4021858607171692167176),(2145,137997233012830),(2146,626471413061253009550160543838),(2147,139100368650352),(2148,1130473333042503774),(2149,1148541614803132566),(2150,117270416693082401068769324),(2151,2535578527135920332030199153934380),(2152,1085491218543575193),(2153,68726724984891),(2155,6612379995671306050116424070217734),(2156,572019281391763503),(2157,1148541615004565708),(2158,314474250221092894978391728190),(2160,30831039904443404764200966),(2162,722988416932649641539545645060),(2163,5922721114836959459402475278508036),(2164,69825297096763),(2165,1393938148325425485686172365143747307767906309),(2166,30831187487404843432730630)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2598907,get4 s2598907 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2598907 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1424021803b0435 0xaac0d84fd99fb2 0xbc481d83af0762 0x1f447a94fe583b6) (w 0x38f2833c9470382 0x1f442c990698376 0x169c2cf9067121a 0x252c4758c0b0166)) (q (w 0x17648164c0b929e 0x3e8c2228c2f0daa 0x419427084e31b56 0x111c36a5067855a) (w 0x425e571843f210b 0x40d6816844b2069 0x164c48281c11c55 0xb474b50a5928e))) (q (q (w 0x251c3dd89509d2f 0x40d2852c59f214a 0x253a81ad0650a9a 0x421421950a5a14a) (w 0x111c6175085983a 0xbc41da85dd0daa 0x42147578fd903b6 0x130483382ad20ca)) (q (w 0xbc47ec50858b42 0x3aac2ed8eaf076a 0xab4832908509be 0xeba842c4c120ce) (w 0x1e742238c2f06a6 0xab48328e570daa 0x3abc7f28fd8a16b 0x10fc2198891105e)))) (q (q (q (w 0x429426f85ab216a 0x41948339085206a 0x2cc47584c1055a 0x305c3114fe59816) (w 0x42163ea8984a0cf 0x255a852c5930be5 0x258285ac7bd0f76 0x2502842d0b5210a)) (q (w 0x3e741e650b58f7a 0x241442f81bf1902 0x25041c787b10d22 0x25443938f9da16a) (w 0x2cc475894f0b3e 0x138a605cfe51816 0x437e27090d5a066 0x38b285cd0b91219))) (q (q (w 0x167c4a385930a86 0x23ac4a090b90b4e 0x2cc2d38fe50b3e 0x3efa605c94f1816) (w 0x419433b4e2d8d46 0xb743f44fbf8866 0x16c45d286269fcb 0x293c44988b103f6)) (q (w 0xf6285cc89510b6 0x7ec31350e39106 0x214c1ec88790bfa 0x1bf485c846f21c6) (w 0x76c1a887730abe 0x15c47f282f705ea 0x138c6d584e10aea 0x2b9c7794fe58982))))) (q (q (q (q (w 0xf64440887d11a2 0x142401d8043043a 0xb6c1758ae308d2 0xbae7ec81db0dea) (w 0x3bce1ec88811131 0x142423780430c4e 0x1dcc2af8ae30dfa 0x15c47f282eb05ea)) (q (w 0x138c6d584e10aea 0x227485e42eb8982 0x1be416d835904de 0xbdc17c821b043e) (w 0xbac00081dd002e 0x13842718dab0aea 0x111c3f442eb8982 0xbb437a84dd0efa))) (q (q (w 0x3d426082ef1fb2 0x1fbc83642ed81da 0x13047ec87f11d66 0x137c2afc0ed01ea) (w 0xbac26082ef05da 0x1dfc2238fbe85db 0x325c66990a11d8a 0x3d4a177c8d306aa)) (q (w 0x1df64838957150e 0x227639c85ff19a1 0xbc41a882991ee5 0x10bc3f78c050a12) (w 0x421c17783d9085a 0x3d475787f71106 0x137426082ed01da 0x1ce44a4429985d6)))) (q (q (q (w 0xbbe3be838f0f5e 0x1d5c57386770efd 0x21f42fe88d10dfa 0x189c1ec88791102) (w 0x142401d8043043a 0x3d47a7846908de 0x3f6417881db09ba 0x2ad485088630982)) (q (w 0x137414c8fd905e2 0x302c17584c105da 0x2b8a3bec8eb0166 0x2a1e3bf8863888e) (w 0xbc43be85a50b42 0x3d426e82991fb2 0x23ac0598c0b05d6 0x48c28442998982))) (q (q (w 0x10cc40c877d88d2 0x3d42608eaf000e 0xab4867400781da 0x16c240cc575052e) (w 0x22c440c83af2076 0x15342b8889110b6 0xe441d848198aea 0x90441688710362)) (q (w 0x224c46741b190a2 0x434c37e88718cee 0xaac14b81b10eae 0xec021821d0c4e) (w 0x11bc2d685091cae 0x130440c846908ca 0x40f240cc5750ae2 0x224c33b81fd07e6)))))) (q (q (q (q (q (w 0x16c43a986fd0ef2 0x224442d88d11162 0x15342b884c11d66 0x21c43bc4c058aea) (w 0x1f1417748718dfa 0x252c4388751128e 0x21341c5816485df 0x1bf4449886f1042)) (q (w 0xbbc365829b0ede 0x10c4a8821d0c4e 0x11bc2d685090076 0x2064602846908ca) (w 0x157c0ed82f1000e 0x137c2b8854d0aea 0xbac07682ed0532 0x302c059859f11d6))) (q (q (w 0x38f448840078982 0x16944a34165921a 0xbae2228f4e8533 0x2612176c89b12a1) (w 0x395c17688a72166 0xbac232846f129e 0x1f4449c42eb8ace 0x1a4c6ed42ed926a)) (q (w 0x40bc17542ef8f32 0x138c22280b31b56 0x3e9a175c4c109c2 0x142401d80431912) (w 0x2b8c2afc00108d2 0x40cc270476f8002 0x2cc26084e31b56 0x24b4663894e8f33)))) (q (q (q (w 0x13842b382eb0f32 0xbae00380b30982 0x3e743ccc2ad1dc1 0x1cac4a88aa10ebe) (w 0x159c2ec85db125a 0x253c2cf84c109c2 0x2cc47582eb0b4e 0xc3c4a042eb800e)) (q (w 0xbb47a9430f925a 0x240c0e0859f1272 0x212c84b42ed926a 0x206481a84de9033) (w 0x1304176889b855a 0xbb66f385ad0b56 0x181a453c01f15c5 0x7047a94c058e22))) (q (q (w 0x251c3e8894a9817 0x251c777894a998f 0x130444d82ed198e 0xbb66f385ad0b56) (w 0x253c17680e7061d 0xbac00380b311d6 0x431c156881885db 0xc3e2d085a70b4a)) (q (w 0x25443af87991541 0x137c2b385d90bb6 0x1cac2d384c1061e 0x1ef41e5430f925a) (w 0xc4c1c78371037e 0xc3c482894112a2 0xbb44a785a7125a 0x1c05988eb05d6))))) (q (q (q (q (w 0x1ce43588f4085d7 0xc3e323860685db 0xc4c0eb8b990795 0x206634481f68f33) (w 0xfe2187c5ff061d 0x94461b489b911a 0xd6c11d8c95186f 0x221c4478861108e)) (q (w 0x21867c7850907f2 0x944408883703c5 0x21840028fd901ee 0x111c81f877f0eae) (w 0x34426082eb114e 0x2cc2d085a5000e 0x218600f84dd0426 0x78a5d3cba71295))) (q (q (w 0x39cc1754cd184a6 0x218610984c110c2 0x17f437e8333109d 0x42846688831106e) (w 0xbac45385552036 0x157c7ec8005003e 0x130410980b3000e 0x21e42fe86fc9bb7)) (q (w 0x15547aa83d9019e 0xbac05984c1114e 0x21e66ed801f0426 0x376c43c8fff20d9) (w 0x84c068801f0166 0xec7d348798982 0x418c6edc5090086 0x14226f3cfd91eba)))) (q (q (q (w 0x222c6f38fff07f2 0x16c445888b31066 0x10b4217844715d2 0x2cc06884c110f2) (w 0x137410982eb000e 0xc4c4824879803e 0x218643088789117 0x216441b84691bb5)) (q (w 0x407b880f1022 0x11a47d8480f800a 0x1df2459cfff0a12 0x20fc422885b0ff2) (w 0xc009801d2156 0x15d4009c80f1166 0xbac43084df0a9a 0x2cc06880070982))) (q (q (w 0xa14288477d8426 0xc4c0eb8799079e 0x20dc7ae47998f92 0x3d644088fd92102) (w 0x34400384c101ee 0x2e9c4a848118426 0x69449689411116 0x10fc22385e918d6)) (q (w 0x13042b88e73114e 0x169c2d2800701a2 0xbac10980b30b42 0x71c48648378426) (w 0x3ffc2844861837e 0x157e21684690abe 0x72c5cc87990f61 0x25444a389050f92))))))) (q (q (q (q (q (q (w 0x24b43ccc9411116 0x1f741b78bb09167 0x37fc0074b999296 0x7d460d82d70506) (w 0xf1c17082e303e2 0xe0c1b789b7060a 0x251c5cc86c11c6e 0x218448282d78e5e)) (q (w 0x22cc49689411116 0x2cc2cf800701a2 0x20dc3be80e70426 0x20de514815e8efb) (w 0x1df6109877d05d5 0x24b43cc81091209 0x2cc2cf800701a2 0x1e663be8ef10426))) (q (q (w 0xbaa459c7c91b29 0x3aca3ccc2130f32 0xb5c16c86fd1126 0x1d4c3978109136e) (w 0x2184109888b120a 0x34426089d3125a 0x25043be859f000e 0x2cc3cc85ad0b4e)) (q (w 0xb5e10982eb0426 0x22143bec1fb20c5 0x142440087ff1092 0x86410f8fff00da) (w 0x1df410e47999fb2 0x14066806d0a12 0x1fd4402881301ee 0x78c4188839110a)))) (q (q (q (w 0x6b41ab83ab0f32 0x10fc22385e90efe 0x169400380d1114e 0x15c464b80b30b42) (w 0x39cc00f82d70426 0x7ec10c40058982 0x1dfc1ab884903c6 0x22d4223883319a6)) (q (w 0x21e42d88f4f1162 0x325c00280070166 0x84c16b84df003e 0xa5c10c40f78982) (w 0x187441d885319a2 0x3dac28486fd20fe 0x155480d80cd019e 0x21e407b8811085e))) (q (q (w 0x325c00280070166 0x84c16b84df003e 0x137c00f855f0982 0x1c05980d10982) (w 0x11a47a740f78426 0x1c2608f8f0a12 0x2cc2a6800501a2 0x20522afc5750426)) (q (w 0x1424224c1230892 0xa841568c5b08d2 0x157c001884b052e 0x3dc2a68575101e) (w 0x34400380b30982 0x3de00282d70426 0xd5c5898ec30431 0xe1c1c2903b0556))))) (q (q (q (q (w 0x18647d38c0900da 0x33c28486fd0c3a 0x224440788111f1e 0x1d4c81f80130b5a) (w 0x20ec26080070b56 0x34407b9087100e 0x4e10982d70166 0xa5c15082ad18b5)) (q (w 0x229c26f80131096 0x16b42d580050982 0x3dc3a9903f0166 0x1bf2002c21305ae) (w 0x22aa009c7731de6 0x34c009862703f6 0x11a423785090fde 0xd5c1a7876f1e9e))) (q (q (w 0xa5c15581b08027 0x86464481e281ef 0x6c413a8c7e8363 0x21c43ab80f7075e) (w 0x1bc4695877881ef 0xf6207bc0f70c42 0xebc1c8886d10f6 0x3dc11e823b0542)) (q (w 0x142472b87ef01a6 0x3d3c234846508de 0x34400380130ede 0x3bc40598dab09c6) (w 0x130400284e10aea 0x1122009c21305ae 0x142414b82a1055a 0x8400b90eb043e)))) (q (q (q (w 0x138c3b78ef10006 0x146d584e10aea 0x344059800705ae 0x2b8a003c4c10426) (w 0x138c00380130b5a 0x13842ba80b31b56 0xbac10984c1000a 0x9d460440058426)) (q (w 0xdbc1e5400784ee 0x2ce69e843a8027 0x252a068c5430382 0x150c85240f799e2) (w 0x78e0dc8c448363 0x4a13bc5110795 0x6ec18887c90736 0x1f243e3897e8027))) (q (q (w 0x241484e89d285af 0x24fc6c7891685d7 0xb446068bfa8893 0x19ac73e455f8fba) (w 0x318c571461d811a 0xc2c5e4877e8edf 0x1cbc6b647738696 0x1e660f5865f0efb)) (q (w 0xbac4e98e3b2009 0x20066a686cc8fff 0xf2c1e882c30729 0x79c33f8608900f) (w 0x41f4571480f8cbe 0x1448d4811803e 0x8bc095874e9027 0x1ed41e0828b1eb6)))))) (q (q (q (q (q (w 0x1c3c38a83950f5e 0x28f4185836d0a22 0x3bdc0f5872f1bba 0x39c18e859f0c6e) (w 0x1c3c3088ed0845f 0x67c1a4811d0256 0x28f4588816b033a 0xf1c15b82cf0586)) (q (w 0xd261cd81cb063a 0x39cc1a4834b150d 0x167c26085a50b42 0xb5c6ca436d9322) (w 0x167c49c80f506da 0xc7452c42d7863a 0x8bc16b87c705a2 0xd22117c7ff1026))) (q (q (w 0xa7c0d742d78982 0x111c2198a4f105e 0x1dec3bf8c950eae 0x137c00f876f1022) (w 0xb5c1a5894f0982 0x167c2d285a1026e 0x8be11787ff1026 0x3d3c2348f130a11)) (q (w 0x1dec3bf8555088e 0xd241a5831d09be 0x260a16bc4c10b3e 0xc742cf82d71166) (w 0x204c073822f0396 0xe6c1e5422f8ffe 0x79c33f860a85af 0x3b1452743498cbe)))) (q (q (q (w 0x9b437a8757088e 0xd2c5ce877b0efe 0x1e6449f83491c46 0x16942d08e7307a6) (w 0xb44073831d0982 0x26143ee8b1486db 0xc744c982d106da 0x204414a8b1486db)) (q (w 0x175c2d285a10fbe 0x137c360831d0e7e 0x1ffc409899906da 0x2b921b6c4c1045e) (w 0x8bc1b6898503ae 0x1ffc409831d01ce 0x1dcc182422f93a6 0x25021b6c1eb0e5e))) (q (q (w 0x28f41e3422f845e 0x19bc3488d8a8783 0x6e43c687b1079a 0x1c9c19b83770736) (w 0x39c48280f31c4e 0x1ef43af90050b3e 0x138219bc22f13a6 0x401419b84491c76)) (q (w 0x28f41e743378982 0xd94288c3950893 0x15563de880706ea 0x1ef41bb839b1be9) (w 0x8bc19b88130c23 0xcde0e58554845f 0xc7471181e70471 0x41dc77b8a3c8c6f))))) (q (q (q (q (w 0x8be11789508e9f 0x1dce073837d1b8d 0x304a117c22f1281 0xe7c35547999a3a) (w 0x1f7e3448a2a8d57 0x1ed23ffc6ff1475 0x204638a82e114a2 0x24b4438c0f31209)) (q (w 0x1bd47f3860a90f3 0x3ab2445c77b0cde 0x169445348ab9886 0x130426f88b18b42) (w 0x28ee1aa877e9167 0x111c528c92d129e 0x274a5ccc8b3150f 0x2a1c26084df1162))) (q (q (w 0x1fec01f85089163 0x6ac0759021028a 0xdb44a74ba78982 0x7ac332877c9793) (w 0xf4c4e980e70efb 0x310e40984c109be 0x2e62622c6f505e5 0x130426f89d31886)) (q (w 0x42ec4824b99845e 0x29a4459843f1887 0x274c26084df000a 0x130426f88b1045e) (w 0x23fa458cb99045e 0x2f646f648b3835a 0x145e4891a94d3 0x137c1e989d301ce)))) (q (q (q (w 0x7045724b998982 0x11a485f85089793 0x130426f801f1e9e 0x316e4e989051162) (w 0xd2c0f5872f16f5 0x316c80d90a10cde 0x137c1e989d301ce 0x1453590050982)) (q (w 0x18325bdcb9905d2 0xd2c5ccc30d0e32 0x246c0f5872f0cca 0x145bd84470efe) (w 0x137c1e989d301ce 0x22c2124b7b8982 0x31ae3268e4898b7 0x25225bdcb7b129d))) (q (q (w 0x11bc30586210c9a 0xbcc0ec8f4f08d2 0x1dec85086f50de2 0x24b452883550cde) (w 0xf4c45880051236 0x13041178b7b09be 0x8bc5bd84df150e 0x150c79148b18982)) (q (w 0xd341a9885094a3 0x22c6458894e950f 0x2dee48680f31269 0x782668cc450ef5) (w 0x23446c4cf19912 0x163c21d48d98a86 0x197c33d860a9adb 0x371e343843a9b2b)))))))) (q (q (q (q (q (q (q (w 0xdf45ccc6651731 0x39c6edc72b03d6 0x130426f83d309c2 0xf4c6ed4ddd9162) (w 0x37766ee90049bb7 0x204c6f3c37d1b91 0x377445889d301ce 0x18762a1861c9bbb)) (q (w 0xe743d886bb0341 0x37b660982470e72 0x1ec26ddc39f1b75 0x7ac5344dff873e) (w 0x37fe6ff8ade94d3 0x1422175cddd05d5 0x53e08e814f1e66 0x377625283fd1361))) (q (q (w 0x388e39c839f1ec1 0x5a41238099001d 0x2660c6818702d6 0x28c21d84a5018d) (w 0x5b436a800f052a 0x1174049866f02d2 0x6d40c68793030e 0x1ed41cf8ade9c4f)) (q (w 0x37fa739c75f0e16 0x1a4473986070f0e 0x199457184470d96 0x28026ffc72707a6) (w 0x1c2c0f387b50b66 0x91a500c6070c16 0x3b0e1cf8e73873a 0x28043c286890f62)))) (q (q (q (w 0x389c22386cb0d22 0x21c3328dff15c6 0x1dbc77185dd11da 0x7c1e980e70b3e) (w 0x1d7c26084e109be 0x1448d85a10b4a 0x1c2c3cc476f8e4e 0x19ec32f83490c0e)) (q (w 0x1c9c3b7894b0f72 0xf4c2cf80051236 0xbac3af84c109be 0x6c2117c22f1162) (w 0x251c0d8c7bb039a 0x8bc45882eb0b3e 0x6c60d88920845f 0x1994528814f15c9))) (q (q (w 0x36ec6f642eb811a 0x8be11789508edf 0x2e9a151cadf0545 0x2504482879981e2) (w 0x15c42b3894f13ee 0x22c611785a51d56 0xdf4500cdc91235 0x14458894f01ce)) (q (w 0x2412458c22f0ae2 0x26d401249af935e 0xe7c5be819f0506 0xdc59c817d0126) (w 0x3c04081e91346 0x6d47ad81270256 0x9649483170212 0x941be81091401))))) (q (q (q (q (w 0x22c427183d3135e 0x15c42cf80050982 0x4c4a04025845e 0x10ea009d005128e) (w 0x23c05c88ed012e 0x23e0c3818d02da 0x189c11e889920dd 0xed413881ff0722)) (q (w 0x21cc047834b0762 0x4840dd87f7108a 0x251c07881390276 0x11842b38005120a) (w 0x39c237847108ca 0x3d3c2348b63019a 0x4c11785750a9a 0x3c04d843a8027))) (q (q (w 0x7ac332860a811f 0x41044a586cb0cde 0x11942cf89470376 0x4c27183d308de) (w 0x15342b384c11e9e 0x4e1178575200a 0x253a04dc7750d99 0x4e0128a990026)) (q (w 0x24a44c1831715c9 0x2e46f381b08173 0x15d422284e301ce 0x167c00284c11e9e) (w 0x940da822f0a9a 0x3d6c49040b98026 0x6c675b85f082fb 0xa0e132816d0a86)))) (q (q (q (w 0x2d8c08e85670b3e 0x14084817d08d2 0x11a45b1811d036a 0x4c012822f0172) (w 0x960f58c6a8027 0x23474940b98e5e 0xd8c1b9851082fb 0x24621b1c7c9100e)) (q (w 0xae4060437394a2 0xa8e3dd82a28a23 0x24b2403c0610289 0x15c44a340138026) (w 0xb1c12348b1845e 0x21e44d742c78576 0x40b24d7c01305d2 0x138c222854d0532))) (q (q (w 0x8bc4d78b7b0982 0xa66458801305d2 0x23b24d7cadf0131 0x1c9c08e8ee317c2) (w 0x388c4a483f30a12 0x18444a08aa1135e 0x253c48d81b50ebe 0x26d601c80050982)) (q (w 0x1b4c198827b0721 0x237e15888df076a 0x3aac07389b51d5d 0x4c45882990b4a) (w 0x26d62cf822f0ace 0xe42500caa1129d 0xd2c1d882f505b6 0x3da434b87271c4e)))))) (q (q (q (q (q (w 0x253c117854d0ace 0x2a86002891b010e 0x61c04a816b048d 0x388c5bdcadf031a) (w 0x1d7c0da8aa11292 0x26d450088df11da 0x18444a0859f0ace 0x22c44a780051236)) (q (w 0x15bc2ec85db10ea 0x4c14c85a51d56 0xb1406049b5845e 0x5ac0bb839f048e) (w 0x4ac051819b0342 0x26d407d8107001e 0x280446f88ed010e 0x176c2ec85670b3e))) (q (q (w 0x18444a081b510ea 0x22c44a780051236 0x8bc14c85a51d56 0x3abc2714299928e) (w 0x3d3c2d884451172 0x432c4a045b18a9a 0x22c60dd83628c23 0x1304284811d0c21)) (q (w 0x15d47a784690ace 0xa642eb822f0a9a 0x94c41881e08c23 0x1bd401087790fd6) (w 0x47c80482f505f2 0x237e00280f30242 0x18441aa8b63120a 0x4c2a68f4f08d2)))) (q (q (q (w 0x8bc2ba82990bae 0x2ec126835c8c23 0x21a441781b305b6 0x22bc0a382f705f2) (w 0x3e2c00b80210036 0x16c4271846508e2 0x130407990930002 0xa642eb8013045e)) (q (w 0x1fd4101827c8037 0xeac1d38353107a 0x11bc45282db0c42 0x21dc17c846908e2) (w 0x40b42bc814705ee 0x111400b80210002 0x3cc271801b2126 0x142608611120a))) (q (q (w 0x175c009822f0a9a 0xd8c4a0401b8532 0x285c0da82039236 0x11c65148e8e84fb) (w 0x6c13ec00504f9 0x39c52845b18532 0x2524325860a8c23 0x7643bc86210cde)) (q (w 0xbe41e986f50df2 0x47430884e305ea 0x3d3c234846f0a12 0x7042eb854d0982) (w 0x1448d82990036 0x4c1aa822f0aea 0x1eec71540138b62 0x159c2cf8013129e))))) (q (q (q (q (w 0x8bc14c801b0382 0x6e2a190108027 0x8be4a08555129d 0x28ca009c01312a1) (w 0x5ac1e04299811a 0x155618889408783 0x7c022901d0fdd 0x33426f85050bca)) (q (w 0x7e26089a713a6 0x159c4a789f71281 0x16c600f892d0ae2 0x138a2aac5551259) (w 0x13043cc902110ca 0x179c2318eaa8f33 0x24140d587998f32 0x7c2d889a70a0a))) (q (q (w 0x3bc22d8c0130982 0x363c48247ef90f2 0x3b1c2f3482f8982 0x5c8108f4d111e) (w 0x141409081a5028e 0x269c271822f0982 0x4014260890501e6 0x20bc2b785710ad2)) (q (w 0x253a117c0130b62 0x17c82c486593c2 0x23ba4dac1470bce 0x17c04581470352) (w 0xfb44328a0d084e 0x3cc271850507a6 0x159c2b8822f1432 0x4c00284c1105e)))) (q (q (q (w 0x1cfc27f8549200a 0x8be2d885d709b6 0x1414022905113a5 0x1082417c9a70982) (w 0x3abc53b83d30cca 0x179c24684631d56 0x136c39f84ff0a92 0x130428283ed0bae)) (q (w 0x2786332842690cb 0x29dc1e98a018116 0x21940d688e720a2 0x13fc2a49005105e) (w 0xfb42eb84db0e7e 0x269c2608505008a 0x20be00985b1045e 0x20bc0d587991b1d))) (q (q (w 0x16c411789a70a0a 0x2f0a117c0130982 0x3a5427045b18e0e 0x1eaa3ccc1370982) (w 0x20be207847f0902 0x39c2f281a51e21 0x474409886593a6 0x4dc0028a19134e)) (q (w 0x286419b894e9453 0x2504002891b026e 0x4c1178a290ae2 0x269c08e8864866f) (w 0x28a601083ac90cb 0x3e7a519c1b5208d 0x126c4764aa18b96 0x7245c3894a96fb))))))) (q (q (q (q (q (q (w 0x296c82387b9034a 0x246c08e892d0ebe 0x2ac02e4b87929e 0x15c45c34ba7840e) (w 0x4c4d3801f0ace 0x7a5c3c005045e 0x2c5a5f0c01319f2 0x19942124de7835a)) (q (w 0x14141f685e7091a 0x37b626084e307a6 0x2f840098f3d003d 0x1b4c2358c8497c3) (w 0x1142ef8ebf0756 0x2346f64dff89c6 0x14144d3886b1bfe 0x4dc00f8b870982))) (q (q (w 0xcdc5f08813045e 0x74c101401f8026 0x269a101c9471282 0x14101422f8026) (w 0x80e8028555003e 0x9da19bc11d134d 0x4742e2839b1b76 0x24644d381d70f92)) (q (w 0x144f38921123a 0x11c60e0847084ef 0x11c2435c16904c9 0x41244ab822f023a) (w 0x80c13b800513ce 0x24d2117c013003e 0x8bc541892f06c6 0x1410189e704ee)))) (q (q (q (w 0x253a101c01f0026 0xdb4802422f9532 0x137c1e989d301ce 0x9de00f822f0982) (w 0x2264339829d20dd 0x118c23586cb0da6 0x40843fb8f4d0866 0x1304282804501e2)) (q (w 0x1df21b1c9a7023e 0x252c1b184e307a6 0xdb62609005120a 0x2b64238c4510849) (w 0x7ac332807b0c16 0x40140808113001e 0xf4c3b6850507da 0xdb426080e709c6))) (q (q (w 0x1f142e2906886db 0x15d42b6836d0efb 0x9dc4a3822f0ace 0x24b4101801f0026) (w 0xdb63aa855684ef 0x213414e907d06c5 0x58c1b6901d1b4a 0x11407887f11042)) (q (w 0x47c2708c970a0a 0x10ea1b6c4c1134e 0x425411688219cca 0x1df47b2866b0b02) (w 0x6ec1b6894b0f8a 0x13fc26d84df07a6 0x14141f690050e7e 0x8b648285c50982))))) (q (q (q (q (w 0x69c47684b918b5 0xf4c2f18665028e 0x1df44a5836309c6 0x8b42b385750ada) (w 0x141402283ed200a 0x269c482811f0982 0x9dc1948947045e 0xe8c00f80130e7e)) (q (w 0x28cc49042038406 0x4242e28282845b 0x474002822d036a 0x8b63cc8567134e) (w 0x994040807714f9 0x150c4f2422f82aa 0x41c007807704cb 0x8be0e6822f01f6))) (q (q (w 0x9de0e6800506e5 0x54c27183d313c1 0x8bc13b80e702a2 0x8b448c89350b8a) (w 0x14141f687990ace 0x1426089a7023a 0x54e009801f0406 0x1bb2101c1c10c21)) (q (w 0x237a116c4b70cd6 0x7c4a3422f86aa 0x9de09b9050803f 0xbe427182dd1451) (w 0x9dc141c4c105ea 0xbda13bc04506aa 0x1e4a194c4e31452 0xe3c854436386fe)))) (q (q (q (w 0x47427085671282 0x21c42608013134e 0xa0a1b6c153003e 0x1141aa822f20a2) (w 0x17042db8dc686e7 0x1e6607990508c23 0x2e1e28289e5808a 0x54c00989a70982)) (q (w 0x23b43378fda97c3 0xdfc24684b90f22 0x6ec4a5876f0bea 0x17143dd811d0efa) (w 0x159c2828373129e 0x2f844d384c109c2 0x4c0a9801f06da 0xdb413e801e86db))) (q (q (w 0xdce51482f884fb 0x17cc5ed85b701a1 0xd2c4a787bb0a86 0x138c2b381371d7e) (w 0x6d402284c109c2 0x4c4d3850504ee 0x13045f0801f06da 0x4e4a8815304fa)) (q (w 0x91a00fc6970da5 0x3a8a068cadf178e 0x15c474a41538cf6 0x24a43958d3684ef) (w 0x1e400782e304ee 0x4740df81550106 0x401447585a7134e 0x9f607380051232)))))) (q (q (q (q (q (w 0x5646a48d6b1ac9 0x9f449081d70a86 0x1448c900501ce 0x20c03c8d5a84fb) (w 0x4240e58155136e 0x269c494811d0e56 0x1480285a71de2 0x6340f8809c86db)) (q (w 0x12b4084836f060a 0x13842b38f750036 0x75c2a18d490982 0x4746a3476fa00a) (w 0x35243b7859f134e 0xdb449081d70a86 0x1448c900504fa 0x14802891d13ce))) (q (q (w 0x118c219427d8026 0x179c61a8f7b2042 0xdb62d3813901e2 0x244213bc5a704ed) (w 0x1f4c47381a5162e 0x81c02e8073078e 0x3c4f483c90156 0x7940f48a3d048e)) (q (w 0xc2418282e105c6 0x9dc48a872b06e2 0xdb44818907144a 0x47413e800501ce) (w 0x28d41f685a7134e 0x2502055c4c10026 0x1ec4f042779c72 0xf4c4d18101001e)))) (q (q (q (w 0x152413b894106de 0x136c39f84ff0bae 0x2ac2718a3507da 0x9f42aa80130982) (w 0x38ec13e40ab925a 0xf064f483c084ef 0x6723b7ce3904f9 0xf044f4819f00a2)) (q (w 0x38dc51c894880a3 0x14416183c70706 0x251c007855f1296 0x404089836f0b3e) (w 0x1dbc00981b904fa 0x61a2afc9410156 0x157c496476f8782 0x2722afc27d0aaa))) (q (q (w 0x60c1e3845b059e 0x116e1e089e90ede 0x253a3b7c1c7128d 0x1d3e3b789470e9e) (w 0x250413e80ab0abe 0x155613e8555125a 0xce437e86191131 0x2d6a19cc7530f3e)) (q (w 0x1304282879f08d6 0x1e7c23588910672 0x274c2ba856d0a0a 0x4c2608753134a) (w 0xc44055874e8abf 0x155413b855f04fa 0x8e2055c92d1282 0x7ac77b8665147a))))) (q (q (q (q (w 0x2ac737827c84ef 0x1d3e03b8e328aab 0x20da3bec12710d5 0x1d3c3be800f0102) (w 0x37241a58ab50ace 0x169c4ab81c10b3e 0x356a41bc1090026 0xdf4182830903d2)) (q (w 0x169c4ab81c10e9e 0x20dc4af872b0026 0x279c13e85550212 0x2b922aac0ab000a) (w 0x9f449a800513ce 0x4c2d380ab1506 0xb0c4f4474f8aaa 0x21ae6fa83d1106f))) (q (q (w 0xdd41b28a3d17f5 0x27ba44cc7d510d6 0x3c03b812b0a86 0x24d43a7810701f6) (w 0x9f400985a70aaa 0x1556055800513ce 0x9f44d3811d1465 0x24ba3a7c5550156)) (q (w 0xcdc78848eb8396 0x1554475800513ce 0xcde3a7827d0156 0xb0c36a866f19b9) (w 0x109431b848d052a 0x1f4c39386651272 0xf4c1f6886b174e 0x3c2718a3500ee)))) (q (q (q (w 0x474083837701f6 0x24d443289a70ace 0x24bc00289e70982 0x4c13e80ab11d6) (w 0xcdc073855f127a 0x24f444c874f0aaa 0x23ac19b80e70abe 0x279c2aa874f125e)) (q (w 0x2ae002827d0156 0x4c13ec5a7128d 0x3ac07887fa866f 0x13042d5879a8aab) (w 0x157e0098753207e 0x40fc2d685ab2026 0x2623a7c0130ea6 0xb4c06380a71672))) (q (q (w 0x22c25c85f50fc2 0xfc0a281a711da 0x137c2aa85670072 0x1e5c39f874f09c6) (w 0x1db42cf88130746 0x6ec2608509210e 0xcdc48280130156 0x1284359848a8133)) (q (w 0x25244d7808f015e 0x13042aa90790072 0x6ec07880eb07da 0x7ac5cc474f8b26) (w 0x3194663479b87a6 0x5b401c8bd107f2 0x21960dd8593030e 0x1284245828f0341))))))))) (q (q (q (q (q (q (q (q (w 0x26bc0478135015e 0x137c754844110ca 0x1d3c44784330f36 0x61c0c6816d02d2) (w 0x13fc0dd859306fa 0x16ac2d3859f0982 0x4c48283ed0b5a 0x13042848efb0e56)) (q (w 0x204c04c894f120a 0x3ab44a4408f866e 0x199430685fb0bfe 0x138c1e9872f03d6) (w 0x130484388470aaa 0x4842818013000a 0x1b2c16c82ee8133 0x11040f580f7061a))) (q (q (w 0x253c39584df0896 0xdf43fb84330f36 0x1cac48280f10aaa 0x43544e942ef929e) (w 0x47c090809905de 0x169c40984c1120a 0xcdc00985ad0b56 0x157c271408f811e)) (q (w 0x39c48280990982 0x274c22285a7205a 0x39c27185ad0b56 0x204c04780130982) (w 0x26634d87a0811f 0xc5c177cae5128d 0x23c40985a7036a 0x23413243378026)))) (q (q (q (w 0x23c084833684cb 0x205c7598cce811f 0x1d4c4d28123070e 0x13042828045195a) (w 0x251a091c013134e 0x204c0bec31702fa 0xcde04789a7023a 0x3c440d290b72145)) (q (w 0x11408e80cd066e 0x23c4d384c10a0a 0xcde4098317026e 0x32120bec11d02f9) (w 0x3c440d285e708c6 0xcdc4e984e302fa 0x13042828045023a 0xc5c09b808f134e))) (q (q (w 0x40820bec1091026 0x48c2b6843301e2 0x33426f8753207e 0x4c4d384c109c6) (w 0x13042828bad08d6 0x319407b41238026 0x3dcc225844103d6 0x22bc86b8f8b0af2)) (q (w 0x3c42aa82df111e 0x13044828947129e 0x114656881301ce 0x33426f817d0a0a) (w 0x4c4d384c109c6 0x3de055808f0246 0x138c07b836d1209 0x13040478505134e))))) (q (q (q (q (w 0x333a07bc17d0026 0x228a066c0cd09ba 0x3ec430c86fd01a6 0x11ac06689d30ada) (w 0x26945d6903f070e 0x14140228cad0ea6 0x4c05589a70982 0x39c6ed894e819b)) (q (w 0x23c07b80cd1026 0x48e0f58e4881a7 0x1cac1e980251291 0x1d648164025929e) (w 0x252c16fc3ef171e 0x7ac4a78d95004a 0xf4c26085051026 0x274c222808f019a))) (q (q (w 0x9607b801301a6 0x5c36e81ab028d 0x47c2a883a30e7e 0x942eb8549120a) (w 0x5f407b80d313a6 0x11439f84ff09b6 0x23c4d384c10a0a 0x9649680130156)) (q (w 0xeba047c25305e5 0xb9c81d87a10d8a 0x2ae3a983550ef2 0xeba066d03b1811) (w 0x40d2069c7a11f52 0x285c3f082b10eda 0x138c07382ef063a 0x17cc47684b71296)))) (q (q (q (w 0x1cfc2b3801b0be2 0x137c4a385430b3e 0x3de4a387970382 0x130407b887909c5) (w 0x169c01282e9000a 0x129c2fa40f78026 0x246a19bc7d102fb 0xeba07bc00501ee)) (q (w 0xb4458a444198fa 0x275a2afc7dd0aa3 0xbbc74880d9020e 0x4c2d389470382) (w 0xbe412986768c33 0x285c1aa80ab0ef2 0x9400284dd0c32 0x1d4c81f889111a2))) (q (q (w 0x3dc00985ab0b5a 0x39c50b82ee8c33 0x186455a89d306aa 0x251c0e08025000a) (w 0x40ba177c0130b4e 0x3dc2d582ef088a 0xbaa177c0130b4e 0x70417789d301ce)) (q (w 0x4c2d384c1128e 0x782175c0f707a6 0x1de417c82530042 0x1a6c36642ef86aa) (w 0x1b7601083d88c33 0x18644a587dd1c79 0xd443ba885118fa 0x8bc46f894106b2)))))) (q (q (q (q (q (w 0x22440dd87531df6 0x363c2b38445205a 0xbac4a3890510f2 0x167c01282e90982) (w 0x4c2d685ab0b4e 0x3de002891b01ee 0x3b407a87f11d65 0xe22117c4e309be)) (q (w 0x20d4436833905de 0x15b4759885b1122 0x9ec3a9903f09ba 0x1145d6846b045e) (w 0x2b4a117c4c10a0a 0x3af487480ed01ea 0x9ec1178ab509c2 0x269c2828bad008a))) (q (q (w 0x142608753134a 0x8be07b80250026 0x13044d38b8709c5 0x3012175c0f7004a) (w 0x374432f867b0e4e 0x841d382f885df 0x47c2f183ad028e 0x11422284dd0982)) (q (w 0x59453a89c68673 0x3afc3e881bb0696 0x437419c89151222 0x1142eb84450ace) (w 0x41347c583f882cb 0x40ec7c8888d115a 0xe1c19c8ebf06a6 0x1465690dd02ca)))) (q (q (q (w 0x175c22280250026 0x269c2608505008a 0x21245a9416581ee 0x245417789108673) (w 0x1e6e0f082f68e9f 0x204e81d8ba50f49 0x224440983531d7d 0x204e02283ef088a)) (q (w 0x179c3d283a71d7d 0x204c7d8846308d6 0x14141f689e09027 0xf4c07b84c10a86) (w 0x204a432c08d05d6 0x1142b48445195a 0x32946ec894a9027 0x18ca44cc941129e))) (q (q (w 0x28e410584611d3e 0xfb44a48fb10cb2 0x3aac13a90449147 0x228c1f78d63209a) (w 0x3ec00788990d82 0x25040e58f11020e 0x14140228813142e 0x251c2b489a7023a)) (q (w 0x14260813710ca 0x3dc01280130f2e 0x204e1758445045e 0x271a432c2db0711) (w 0xb443358e3d1e76 0x219244cc1c70faa 0x1e8c13d90e110ea 0xfe43ac8f71111e))))) (q (q (q (q (w 0x410c3378d2f1f62 0x1114012801305be 0x3dc2608505129e 0x22644a589410bae) (w 0xbac2b381651282 0x269c090822f129e 0x4e07b8813120a 0x26d40d48a0111d9)) (q (w 0xfb400989470a92 0x137440989050a0a 0x13fc26d82eb07a6 0x4e07b873f0982) (w 0x363c07b875d134d 0x9400984c109c2 0x960e68a508027 0x1600280131235))) (q (q (w 0x4e17a825103c1 0x1d2a07bc1091791 0x28220b2c66d0a82 0x1dac01b422f8a82) (w 0x1412175c60b05bf 0xdb626089a706da 0x152613d825718d1 0x3a3a3aec5711f29)) (q (w 0x195c6bc48138a8e 0x22660f38ac890cb 0x18c209ac04b0269 0xaec11c48a38d4e) (w 0xcde2e1833691a3 0x182246fc07318c1 0x91a475c67b0cbe 0x2b2412349a38d12)))) (q (q (q (w 0x26d6002894c935f 0xda47508bd5135d 0x26be11a823904fe 0x271e0f5808d0cca) (w 0xc12468c66911a1 0x18ba4f0c1091672 0x7ac4d749e79d3e 0x237e16288de935f)) (q (w 0x394a4f7c3ef0a15 0x3f8c306860907ba 0x1c940b283450e16 0x1b820b2c1eb0cda) (w 0x29a45ec8345883a 0x2a04392874b03d6 0xd1409146e18cda 0x48e33687250bfe))) (q (q (w 0x1b821a2c6711f79 0x7ac392830b0e1e 0x13047d6894e8dc3 0x1b844a380e70e4b) (w 0x8ba0b2c9b502ca 0x368c46646e18f9a 0x23340074a01801e 0x1ec0428a00919b)) (q (w 0x19b40b289af935e 0x1ccc7e74165936a 0x5960b2892c9403 0x1b32514c377125d) (w 0x1ed2519c6d508ce 0xc644a646b58d6a 0x1d120b2c00502ca 0xa8a51cc7330f82))))))) (q (q (q (q (q (q (w 0x385a151c593051e 0x33ac6094a698b26 0x5960b2892c9507 0x2b2635787391e81) (w 0x2b4e33e83dd0c15 0xb1a5a9c5ff11d5 0x2ca44514b5b873a 0x15fc6b64b87848e)) (q (w 0x11061c384409733 0x34d25e3c9d902b9 0x18625e4c3551662 0x11dc2074619853a) (w 0x18ca5e8c4270856 0x16b44f74be18d22 0x68435d87b493df 0x7b41f2860a8d77))) (q (q (w 0xf9416f8bfb8cca 0x36d400742df83da 0x29c42a2812b024e 0x8460a4a718376) (w 0x27bc219907918b7 0x76456385ff1292 0x15b417a82f905ba 0x241443c82fb0aea)) (q (w 0x142608a7113df 0xd54390866305d2 0x29c64a8811d02ca 0x27ba132c32304c9) (w 0x27be1aa82e90982 0x13042ff8ff7158d 0x2b1e1aa87210cc6 0x1be45c785030c41)))) (q (q (q (w 0x2b1c4a4869305ea 0x9944a589ef10e2 0xd5439086630ea6 0x996538895102ca) (w 0x253c4da87d70f82 0x7b41f28d7093df 0x2b1e2b88f8094e3 0x2340ad80e716e5)) (q (w 0x318619183550a8e 0x11ca312c03d0c49 0x27bc4a34c698e66 0x1b6c6c68210999f) (w 0x7b411c823511a2 0x4ac093800f0102 0xc8c33183a30fc6 0x84613f82108db7))) (q (q (w 0x1b6a468c239046a 0x26d439089ef18d2 0x333c7e98905199e 0x2b1c4a846db82ca) (w 0x5942b88c6093df 0x333c7e986db120a 0xa6236dc9b502ca 0x1b6c4a742998a8e)) (q (w 0xb0c1df80508db7 0x31862ff8ef480a3 0x622634c08505bd 0xefe16183bf0782) (w 0x333e2ba856d149d 0x1b6c4da87db1281 0x5247814cdd928e 0x2fec16f83e515b2))))) (q (q (q (q (w 0x244c4ec808d0cca 0x265c3e38213143e 0x1b6c4ae811d1d92 0xe320a4c00519ba) (w 0x363c0a442df84ea 0x33744ca85710982 0x3c420a4c00502ca 0x15c40e584c11712)) (q (w 0x84c50f8913132a 0x1b6c4ae8cdd0292 0x5942608d8f000a 0x337400289950ae2) (w 0xe3607389cc8293 0x241c764811d0531 0x25841098005143e 0x5240b284c11b1e))) (q (q (w 0x337436d895f0ae2 0x7b463088d09713 0x28044834c618e42 0x363c36d81491712) (w 0x594260895f0ae2 0x243a36dccdd0db6 0x27aa500c753171e 0x2bd408380fb13ae)) (q (w 0x24440df8547011a 0x198c6304af5863e 0x4ac093800f0102 0x3b2448b4b89863e) (w 0x1f0c3ec811d1712 0x2e2666e81490db6 0x204e18f81bf1025 0x1b6a1c6c38d1de1)))) (q (q (q (w 0x2e2448281491026 0x18b60d4862c8293 0x5940a48b4d129d 0xe7458f414999ba) (w 0x1b6e84d85e0873b 0x1bba409c66f1a69 0x16e48564b1f895e 0x12dc69e85f70bf2)) (q (w 0x175c00289ed169b 0x159c2a08a429713 0x5945c4894105f6 0x369a5c4c9b50292) (w 0x6ec5c44c618a82 0x171470b4b89929e 0x150451c826499bb 0x25044da86630e42))) (q (q (w 0x3b5a132c94f1712 0x33ae4868b898646 0x1ccc579c66315e5 0x33ac48289ef0646) (w 0x33ae0b289b50292 0x33ac697cfd3128d 0x241a675c26502ca 0x84c0028a1f1dae)) (q (w 0x363c67589b50292 0x130467589570ae2 0x9964a7826502ca 0x26d4132831f0aa1) (w 0x2e2448b45518292 0x144f68a08943f 0x26d4132831f0292 0x2bd41c68a009713)))))) (q (q (q (q (q (w 0x5242d3872110ca 0x15444da8265063e 0x1ccc50f438d9712 0xe3433187210e8e) (w 0x26d4132831f0292 0x5241178946871b 0x3eb44da8265063e 0x594260838d01e6)) (q (w 0xfcc1bd4149929e 0x9961f68be0845f 0x10dc2c3809d077d 0xf0451b84870baa) (w 0xb0c16783bb00a2 0x72c7e383770c6e 0x18342ff88d080a3 0xe363328bd686f7))) (q (q (w 0xeee0b3881f1061 0x7821dfc0a9018d 0xf0617a82f706a6 0x121e16282b9048d) (w 0xe9c4298f97204d 0x1fdc81d455186a6 0x1a6445690828bab 0x178a40fd0330af2)) (q (w 0x11140a38121023e 0x3cc0d584e309c2 0xac46ab48d18982 0xd944f484489403) (w 0x11260df886b06ea 0x632101c11d0405 0xadc52e486b8696 0x19941f2837a943f)))) (q (q (q (w 0x39b21bdc1ed0102 0xdae1b58adf058e 0xdac67482c71ccd 0x29c21b5c65f0cf6) (w 0x19c8104a378cca 0x2bd60338b6a94e3 0x1e2a1b9c3731829 0x1c9c34383dd180a)) (q (w 0x23464688fcc9713 0x2f5e1988251209d 0x251a14cc3230531 0x2f864da81490f9a) (w 0x26d45f085a716b9 0x2412675c9a70292 0x33ac08e89b50532 0x5960b28be111a2))) (q (q (w 0x250214cc08b2121 0x5940a488d18f9e 0xfcc59b4149936a 0x2b7c3c741658242) (w 0x33ae2e98c1297c3 0x2e0607081691701 0x1e34548868919d5 0x33ae3af8adf0f1e)) (q (w 0x174c21d8a911711 0x33ac1cf8d970b96 0xf2a675c7330e3e 0x20dc1e54d3793d2) (w 0x351e0dc8837962a 0x35b64a08d6b86ee 0x2502647cc8f01bd 0x5260a48d6d063e))))) (q (q (q (q (w 0x2b4241bc1c7106d 0xa5410f4ad18a8e 0x2e044f4819c9af3 0x2a442c38689090a) (w 0x6e41bb878f0f1a 0x91c359843a8f1b 0x1cd432a8b7e9b1f 0x12142448ae096ff)) (q (w 0x15845c84ae18d66 0x1af4145828f0522 0x2dfe5bf89488523 0x2504482832115a1) (w 0x369e3af8ffa95a3 0x369c2428fa10f5d 0x30626d3c9f31522 0x36d63af87ad090a))) (q (q (w 0x35fa6ddc6611cbd 0x1c7c1828df90e2a 0xa4657082909aff 0x3a92568c8d115a1) (w 0x6a45924dc98636 0x37660d48ed2964b 0x23b40d48f7f0bc9 0x27a41e64cab9956)) (q (w 0x1e443b18689184e 0x38744e985670f1e 0x169c07981b910be 0x252c5fe8caa984f) (w 0x169c0a4885f184e 0x1c7c56887cf05d2 0x1f3c6dd892c8293 0x21045734bfd8292)))) (q (q (q (w 0x1d02613d0ab043e 0x15fc21d47418caa 0x4292655c5f31a7a 0x15046dc4dbb8ede) (w 0x251c3e7871f1b73 0xdd40d14bfd97fa 0x19ec5e78b1b0c12 0x38745bc88ec9bb7)) (q (w 0xc541b88bcf1296 0x169c38487cf125a 0x5260a48bfd15a2 0x36ea568c76f1a79) (w 0x2eac568cad1138a 0x1f3c4a3876f0a82 0x31244dd41498292 0x217c3af871f0f1e))) (q (q (w 0x378c1ca8c191b6a 0x5244ddc7cf12a2 0x161c6da843a96f3 0x25421cacde3072a) (w 0x5260a48b790e66 0x25025bcc3151259 0x169c1b641498292 0xda43ef8c1286db)) (q (w 0x17ca3efcc19073e 0x1a448614bfd838e 0x243c2ff8d8d0f1a 0x1f3c3a383211cbe) (w 0x1bba3c6c63b0e3e 0x3b0458d8bbf0836 0x18fc488867b19d2 0xddc764811d0f1a)))))))) (q (q (q (q (q (q (w 0x169c27f84db0e8a 0x1d1c190831f1202 0x52431d871f0f9e 0x1d8c3448d8e8f1b) (w 0x1e3c3c88b890ec2 0x363442f89d30ace 0x1f3c3c680f31292 0x363e0a4863b0e3e)) (q (w 0x18fc4a58c551d19 0x1e340798d8f1236 0x1d1c18f8e5f0982 0x52431d871f0f9e) (w 0x1c7c3e7874716f2 0x1e364dd81490c76 0x25024ddcbc3048d 0x22c5c1478d8f1a))) (q (q (w 0x1e344f1862a9b1f 0x18ae0a4863b0e3e 0x25223c6c5471201 0x376c4a549e38e6a) (w 0x1c2c384871f1b77 0x18fc18f83150f9e 0xc7c48d89e30c76 0x1c7c1748dba9bb7)) (q (w 0x36ee10987cf0c76 0x18fc6dd83431259 0x278c3e7870b0e12 0x376c6b6891a8687) (w 0x52431583430f9e 0xd0e12f81f68293 0x6320a4c1491281 0x1834303802d0f0a)))) (q (q (q (w 0x26d60a489b48c57 0x1c9c1f281070c55 0x5260a4894c8c57 0x27644f1c07902a9) (w 0x83431a4d6d801e 0x376e12384051b77 0x1c9c30388190c19 0xf4c6188e8a9033)) (q (w 0x7d43064c319032 0x15c31a4de387ca 0x1d84352843a9bdb 0xdd41658bcf0dce) (w 0x182430383dd0346 0x244439385ff0cf6 0x68e31d89010c86 0xadc6358f0b14b9))) (q (q (w 0x8a639383cd0452 0xba40d182131431 0x35ac4da8149121e 0x524174890f0346) (w 0x371c51541a3936a 0x1b6c757888e9ad7 0x10ea6fac4c109c2 0x1d845df83dd1cce)) (q (w 0x2f3c6748df98c0e 0x18ec39385ff0cf6 0x1a9c5474dff936a 0x18ec5474e239802) (w 0x389e6748bbe951f 0x2a3a70ac7271c29 0xd946008bbf0d4e 0x37fe4da8dff151f))))) (q (q (q (q (w 0xf3437f870313cd 0xe0c3a881a50f1e 0x118c7c9879f0bce 0x15a47d8846108d6) (w 0x1146fa85670ade 0x169c51a89a707da 0x1e3a381c7970982 0x34f421d87610afe)) (q (w 0x25fc4f3c5431756 0x190c4f389209c57 0x1c0c43087271c56 0x5246ff81a30c76) (w 0x1122430c377136a 0x68c4308449863a 0x33a43888df890c3 0x279e33d8727179e))) (q (q (w 0x248c321898706ee 0x26d443084490c76 0x279a430c1a30292 0x190c4c94ce98c76) (w 0x11641ca4df99256 0x37e439c89f31456 0x388a1cacce90e4e 0x1ac46a94dff977e)) (q (w 0x37e46a9cfa11802 0x18c21cac395151e 0x11241ca4a8f8d62 0x30045df8a54872b) (w 0x261c33d8bcf06ca 0x29563af863b0c86 0x263452a84491245 0x26d40d18861072a)))) (q (q (q (w 0x33a44da41a38292 0x24043218910872b 0x24e4321891890c3 0x17fc76c8d3694ab) (w 0x295431d8313037e 0x5244da839510c2 0x37fc52a43958346 0x18ec1ca836506e2)) (q (w 0xe560d18149136a 0x2d4a674c4491205 0x8c25a9c72f03d6 0x7ac44c8a3d1652) (w 0x289451ec5ff1dee 0x68c109863b19d2 0x261a1cac9b5072a 0x289631d864313ce))) (q (q (w 0xdc451289c71245 0xe5448789370626 0x68e0d18149136a 0xe566518643142d) (w 0x4740e5862b1861 0x25fc4e3c5a7134e 0xba43ea87d30982 0x190c4e38920942f)) (q (w 0x13041748395142e 0x1f4c6fc87d50c76 0x376c00743958f7a 0x26dc529870f05c2) (w 0x17fc6f18ed90626 0xe5452a863b0e4e 0x261a1cac7d30bfe 0x3f0a4dbc9230c86)))))) (q (q (q (w 0xe541ba83710f0e 0x218439389b70bfe 0x1f4c0a489b50c76 0x7b463543958346) (w 0x4ac028486187ca 0x1f5422d8ac100a3 0x13fc0e5831d0f7a 0x22643938861011a)) (q (w 0x68c482863b0bfe 0x25241bb89b5072a 0xe5632e89e68347 0x41442708c8509c5) (w 0x271e3888818936b 0x249250bc9e71221 0x285c22489e793ce 0x116a512c0050c76))) (q (q (w 0xdec161800f01f6 0x13fc0df863700a2 0x1f543de80050c76 0x24440468727063a) (w 0x18f451287d3124a 0x68c0a480050c82 0xba4195405186ee 0x308a1bdc2130347)) (q (w 0x1bc45c746378726 0x295625b8be4944b 0x252a560c2dd0759 0xea43cf4be5872a) (w 0x1bd451a83d50ad2 0x29dc19483ad09c2 0x3a98982 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,66527433515093),(3,69827377356839),(5,1040455223477985427),(9,88253540411941717050294276),(13,8302034753243592204433),(15,4169432591649823129647),(18,1013402835159793812),(40,9334921743859576209432),(71,490925348289396781),(76,572024230469156911),(77,37783101322570959925256240),(80,1216024130420334598),(85,14905541237437054328885),(88,67102983767830900373586054),(89,9445746395516713402528),(92,127006747828393),(102,14905541237436853002284),(104,9335043388884110278804),(105,7423676388582859890083266424193084),(111,9187550532977523703905),(112,12081062043),(114,968371786755506323),(123,1013411083376205977),(124,3099287203109908037636),(127,14295441555),(140,117110136283270),(145,77682782190776389461254313),(154,963853893275631753),(164,1139476682261569600),(165,16711884896),(167,574463422419562005420531441746),(169,9445872508951670259881),(178,4058752127208035393543),(184,1126021967399051411),(190,77380144799411771899764896),(192,66800826099900788803485832),(200,1004423675800354956),(209,1116994423688986677),(216,8302034753247485034656),(241,10805051408),(247,101167217877125),(257,1013402835158753301),(264,126455716831366),(274,101716705206406),(276,348491185248122205280589446351789247602770),(278,9445818464106471358633),(279,31133160660864922755940356),(288,220455974060076),(300,8892402627796626940069),(306,1044962118283944007),(315,869295895300350088),(318,123153825914967),(321,3210116307782694240262),(328,42208039780445848928740629105213702294),(332,4706088545150464891001835246321809),(337,1148557009241252031),(339,292766964148019217),(355,132503634845865),(363,9445881489759759958176),(367,4648867771589668995111),(371,563017031214342189),(373,623994323909180582197724250245),(374,9408979015306290380975),(375,9445872508950931865769),(381,4612100396326712680473),(386,846777897163456660),(391,1099010816069132484),(404,25692699171557227712626694),(411,9335137992517053178016),(412,288265014660677676),(414,42540427918928269018173453686568640606),(416,9298023808193998979227),(417,851279296895164548),(418,37783101318059662709833774),(419,628949711360505988119847665819),(420,132504305901737),(433,9335178535360133824685),(436,139100905971886),(437,1153060609002692777),(438,4685909891720541315093),(441,25692699203084074371661830),(445,1116994422614433833),(448,1135012671898681519),(453,174830805057599),(454,140203236073607),(455,12953575550),(458,1153060609002578108),(462,1148539963320828054),(468,21103563479053892540972200749806272518),(470,3136315798696392441860),(477,161084493742107),(479,7674777876553801015432),(480,88253983147315782721110020),(495,8560262142083711697029),(497,120960574496901),(518,8560329705974398263431),(537,224306412503116),(544,572024227247915055),(548,1153060605781155993),(553,9187586561773535666329),(557,477901681466855204862767038596),(566,38387453479846891496267846),(568,8744801638765108428936),(569,1121531563521417369),(570,14765711573),(579,102266461036689),(587,563003284902903825),(606,7121289988698641997972),(613,14351972260597132320786),(630,8006846303025088307334),(632,72845455256526777146785932),(634,990910679573102740),(638,9261364524272049627284),(647,201764276387884),(648,52896740328292604724740232),(649,192970331111500),(651,999917878962077846),(654,140202229817479),(656,1139534415213011092),(659,977398225181523992),(676,33551713172779043142451252),(680,153823748644475007592568984539406925209646),(681,53332421533776),(682,1842018978516606982),(686,4649007398023202455628),(687,1085491218207932585),(688,628941247698974383220416757902),(728,1126034609769251003),(729,1148553160883421371),(746,38385793133245025526792196),(753,342311506039349254),(766,26106183779),(773,129757942939812),(776,1148557009107034335),(780,4685981960860726730799),(782,1085491218409136281),(786,3837386691973973352455),(788,9408961004756541432034),(789,636377653311083253675299381381),(790,508960090381033489),(793,1071984270166769830),(795,1126006022332702901),(807,1148554810352263394),(838,1139541011611467950),(853,1153061708514443439),(858,77078245480477032680243375),(861,5172633493308612027649046307143830),(871,34156139369251540314693640),(877,807167736801559851526183862278),(878,178125984538661),(880,1139547610023395497),(882,9445818464106941382829),(897,23386847568271685356779569199875330892184731426869),(914,1134960438250479636),(928,9445854497302812352737),(932,1148557009912266936),(934,1153058409375531192),(935,633891798266078374155336417304),(942,4686035998007800537120),(949,138554573168781),(951,12953329760),(953,1139511872942579733),(958,8191345248616261517459),(966,1121515615501484056),(968,1153060608667254972),(970,382838957635182617),(972,382835106928304134),(973,88253540411943916274876420),(980,1112523263144820949),(984,1153061708313116862),(985,108313439240333),(1007,77380661434359821083852981),(1012,342311506039324676),(1013,213856219611140),(1014,216055242866692),(1015,6641512482404785905749),(1016,218254266122244),(1017,88520819679252),(1018,213858904293420),(1019,222652312633348),(1020,3318039),(1021,224851335888900),(1022,563017029805252677),(1023,1112492474403037332),(1024,70124929399977854955749424),(1025,3252489),(1026,3318025),(1027,144128933447737351),(1028,3318029),(1029,3186959),(1031,1099010815397568681),(1032,631423777865780787003830722732),(1033,1067421839351357493),(1035,3252503),(1036,76473118397796776538341508),(1037,139104663568468),(1038,3350807),(1039,172884047721921403446451972331942309273644),(1040,77380661380308927229034672),(1042,3318043),(1043,3350811),(1046,3318049),(1047,633902378359595182179548192902),(1049,3219749),(1050,3252517),(1051,9445746381770938843305),(1053,3350821),(1054,3186983),(1056,3252519),(1057,140203907670214),(1059,3350823),(1060,216057927548972),(1061,468400752277233669),(1062,217707194990636),(1063,1801471740275482642),(1064,222105241501740),(1065,224854020571180),(1068,213861052039244),(1069,216060075294796),(1070,220458121805900),(1071,16980090944),(1072,134155922120837),(1073,490941842641690628),(1074,9445854496202427924649),(1076,3350845),(1077,990879888884990013),(1080,83568588398613),(1082,3350847),(1083,54429382639636),(1084,98966247743509),(1085,3219781),(1086,3252549),(1087,8117378109642684366900),(1088,3318085),(1090,3187015),(1092,3252551),(1093,70124929224335269256724533),(1094,3318087),(1096,222657145061452),(1097,26643054691),(1098,217709342736460),(1099,27381252195),(1100,1139538264241578153),(1101,1824013929413140486),(1102,140203907670182),(1104,3318097),(1105,74357830281905344559308966),(1107,405366852517666837),(1109,88859885128367218314510359),(1110,3318109),(1112,1148541612991119529),(1113,9371594577066536214561),(1114,3318111),(1115,117112149942406),(1117,3252585),(1118,9003002018649833898118),(1119,18135842856281025699545094),(1120,132506251894917),(1123,140202833862860),(1126,6789217063576334811268),(1128,141304224751680),(1132,1085491218543354009),(1134,77380661380308375593943209),(1135,779215655006249095),(1136,9408924968811891458255),(1137,4169432557562009690129),(1138,7047444454062500708488),(1141,9335151512112430653604),(1156,119305065365528),(1177,1013430876867526816),(1181,977380083239649332),(1211,9335137999664684073136),(1229,463924093772251215),(1230,131956831363177),(1231,1139548160517644476),(1232,382835107532316694),(1233,139104127238318),(1234,69827377741886),(1235,51682885672982),(1236,779213455983067284),(1237,563009333223923780),(1238,69825297276990),(1239,1139538261423071401),(1240,8523332619641111781512),(1241,10268852361),(1242,240186060320647922198362906630),(1243,8855473075661977755750),(1244,9408812373322977894598),(1245,9224227824150016016556),(1246,1067415241476603952),(1247,1071984270166614182),(1248,572024230469492798),(1249,1153061708313116883),(1250,123710025089228),(1251,76473819401093175265525892),(1252,51682885394454),(1253,117107988676740),(1254,136900540309652),(1255,5192923331459341326499108607402132),(1256,1148557009039925461),(1257,50583374045204),(1258,1148536666665402521),(1259,84122774159492),(1260,10268893316),(1261,123709488226454),(1262,9002984002601855647877),(1263,833250051756654632),(1264,828761848916770969),(1265,6789122479188201341063),(1266,382845004546236437),(1267,633901773232363874338334441512),(1268,12953575596),(1269,7969862735735947444360),(1270,119305065463832),(1271,9371508992729892266037),(1272,977380085454241844),(1273,9408979022452780179644),(1274,9445881522748867182780),(1275,1148557007965921461),(1276,633898146676441616215547707565),(1277,1139547611097399511),(1278,9445854497302006997205),(1279,77077323035185857238147232),(1280,4169450606599229415441),(1281,77078356174465470442569944),(1282,4464621033075656753200),(1283,8191327264454321750151),(1284,1153058408301527209),(1285,128103306166296),(1286,128105990062120),(1287,9335151512112833814741),(1288,977386682524008512),(1289,1099008066618687657),(1290,106115288473640),(1291,633901773232363874337260699672),(1292,101709120864280),(1293,9076843046387410722982),(1294,1040450275608510614),(1295,633901773675207332047424463017),(1296,572017632124526614),(1297,118210855846020),(1298,572019281996046430),(1299,1139529467276443853),(1300,1139514621653680180),(1301,9445881522748867313852),(1302,123709487784071),(1303,14563876948),(1304,9408979022453115945148),(1305,508966138500735024),(1306,572010484829143110),(1307,16577273989),(1308,9408961008055076266200),(1309,563009333223759925),(1310,76473118420313125676294313),(1311,118761551667348),(1312,999883789940473998),(1313,9445818456959310561440),(1314,42041906573270440252408935167459459104),(1315,96113661366432238636785710),(1316,1153060609002799292),(1317,9371635122109512581172),(1318,4686017992406457778224),(1319,3320765255823988736044),(1320,8301796029477522948244),(1321,1098981675520925843),(1322,1153060609002840240),(1323,7305658333200229924999),(1324,9445881489759491457177),(1325,1153060609606779061),(1326,77380587606836832189685934),(1327,105007722922016),(1328,972861642084778119),(1329,1139529467276443796),(1330,121510666346702),(1331,14832804046),(1332,1153060607929073880),(1333,101715093651496),(1334,1044953874564694152),(1335,105015844151461),(1336,15089828479207433445385),(1337,1153060607593439420),(1338,1153060609002676412),(1339,47834460618772),(1340,1108004270019068039),(1341,118761551667347),(1342,10402971780),(1343,1139548704635600920),(1344,9445854497302006636713),(1345,9445881518900375175340),(1346,72846340790327503502999688),(1347,1819489987679658030),(1348,1013428677844189334),(1349,69825498669118),(1350,9445872508952140120272),(1351,77078097843478997297914022),(1352,16980353230),(1353,46733808001044),(1354,9408924968811622957209),(1355,127558517170340),(1356,140204712566880),(1357,77379554463061318557016224),(1358,77380587593332631719485609),(1359,8892199939422498898056),(1360,17114587340),(1361,9003056067341779640453),(1362,120960776315013),(1363,1121531562716471480),(1364,118761551708308),(1365,117108257235078),(1366,99515802632324),(1367,563003285440167968),(1368,1153058409375523029),(1369,1148550411634450625),(1370,69827377725500),(1371,9003056067342652514500),(1372,1099005867595538637),(1373,136901614051380),(1374,136901613223960),(1375,136905708208312),(1376,25692699171557777468342276),(1377,10268876934),(1378,7969822190145161461893),(1379,4686035998007666155573),(1380,9408979015306290381007),(1381,45633759518740),(1382,33854018585810625662386222),(1383,9445881522749001547998),(1384,77380587521266241320263776),(1385,132506722082980),(1386,1126021967399051474),(1387,76171329727821077353693380),(1388,623994324093810174514053849224),(1389,16980336855),(1390,9335151507164628623556),(1391,16980091054),(1392,76775608129641512021786774),(1393,405366852517666820),(1394,8301863588420205617300),(1395,1783487578738401321),(1396,69827377856604),(1397,122601385640006),(1398,76473634987712128990462130),(1399,114905475432480),(1400,136905708282040),(1401,1153058410314793129),(1402,238708374114541573),(1403,436900847075991577),(1404,1044959372659425413),(1405,963839046244278292),(1406,7895769466833128038425),(1407,495453140528291910),(1408,382851601616109593),(1409,4612122903329531928601),(1410,9445854497302812360917),(1411,1153058410315186389),(1412,4612194960922965778464),(1413,37783101264002721608179737),(1414,16711884884),(1415,4132561606655657492524),(1416,140204578291884),(1417,563017031214440493),(1418,140750441873584),(1419,508960090515308561),(1420,130300517498972),(1421,1121526065158439108),(1422,414377898519330836),(1423,9445818463007429730480),(1424,572010484829167686),(1425,4132561614353581309996),(1426,436871705521209361),(1427,81919790981188),(1428,1040433780048076967),(1429,990895284665188492),(1430,8744680032226770059404),(1431,414377898519330841),(1432,67623992074260),(1433,75566940623001156505264275),(1434,563009333223923732),(1435,4058752127208035762198),(1436,12685058222),(1437,68725651431484),(1438,563000536661000252),(1439,77380587498732848476881044),(1440,140202498285778),(1441,9003056067342383816868),(1442,382843355278901268),(1443,382835108740366361),(1444,8117414157133011886213),(1445,77380587593326033843429396),(1446,1153054010859258016),(1447,69825297104947),(1448,108308070047826),(1449,1139543212379513001),(1450,563003286044188704),(1451,9408965512754617868478),(1452,1148553160883396798),(1453,1148550408949866665),(1454,141304224751742),(1455,508960090515693600),(1456,572019281593229344),(1457,47834460635158),(1458,1153061709319823535),(1459,1153027620096901265),(1460,508942496047636512),(1461,238708374114467845),(1462,990895282853150867),(1463,1318928),(1464,7674638263316085088398),(1465,563000534983155732),(1466,9371909852130196578344),(1467,945853788350218387),(1468,136902151184436),(1469,9335043388883304874129),(1470,79172421296209),(1471,1153058410180321382),(1472,5071211541165059919798140304523419),(1473,7674633757517434462344),(1474,1139529467276443801),(1475,609139345669368582630597296297),(1476,1153060608398819533),(1477,999903581149773966),(1478,990912327162527892),(1479,572024230469492830),(1480,136904701427878),(1481,292766963879641105),(1482,8117414164280642797713),(1483,9076811514592278274246),(1484,139103322218702),(1485,1153058410180960440),(1486,12953559214),(1487,1148557008301613246),(1488,9445746381770670342318),(1489,1144046262788087982),(1490,38387490413869084560539692),(1491,7305698876042572267655),(1492,9445746396616225038496),(1493,9445872500154570481824),(1494,69827377872990),(1495,76473265944736015861588117),(1496,9445818439364976771232),(1497,77380144799408473029337248),(1498,9445746394416664912032),(1499,9445746396066469306528),(1500,972878685320454277),(1501,69823768117495883099472025),(1502,136904701575352),(1503,132504104681649),(1504,9002857885867424759941),(1505,1126004373065261234),(1506,9076843046387409870919),(1507,7969822190145161461892),(1508,563009331411722260),(1509,95668787273879),(1510,105014636109975),(1511,1153060609606951100),(1512,70126184012817578937352326),(1513,9076843046387410083975),(1514,1022420481855627428),(1515,4575080795294830805029),(1516,1022418282630906004),(1517,77380587521266241387331744),(1518,9408852906269715513494),(1519,9372026932528314458153),(1520,9445872513900345000110),(1521,936845490254913671),(1522,1153060605781311600),(1523,8560329700476370092167),(1524,4685981960860727042096),(1525,1080943079768596521),(1526,8117414159882596286597),(1527,42041784819391696973237511897744130128),(1528,9445872497403912102053),(1529,1071978770998018193),(1530,127008492937429),(1531,8892371098751481217159),(1532,6494006103054195196039),(1533,15839076485),(1534,9445746397716005191873),(1535,1148557009912430780),(1536,139101174472878),(1537,1108016365787996358),(1538,1130537662728175812),(1539,8855301925678172479529),(1540,69827377872958),(1541,1153054010859307161),(1542,77380144655275690485457056),(1543,1130537662727880868),(1544,3136320334185749331972),(1545,9445881518899099713708),(1546,382843355748802580),(1547,31131979875570177766735876),(1548,9445881522749001416894),(1549,106115355779217),(1550,1837530776884428881),(1551,123315119582654135588864081),(1552,9261373529272213880982),(1554,14429888659),(1555,279805884713202944843284807686),(1556,387322213545590788),(1557,80274080784516),(1558,12953329680),(1559,4575283472122610548780),(1561,53332421550148),(1562,572010485097603104),(1563,5963285945831621582885781317689350),(1564,1148557009375387838),(1565,140204712845505),(1566,617050326775963684),(1567,9445872510600199241915),(1568,4575067281746565644332),(1569,684600475848933441),(1570,67623992074276),(1571,7969930302377627287687),(1572,9408979025203169960124),(1573,1148536666665402575),(1574,122609976590540),(1575,14967038156),(1576,936845490254913669),(1577,9408979023552426025150),(1578,121501739794452),(1579,1067415241476603984),(1580,9445881489759759892640),(1581,3136216737647807332357),(1582,7637744768020833730696),(1583,8043699247229109936261),(1584,9445854494552758141088),(1585,508960089911697440),(1586,4685981960860727042128),(1587,122060287959175),(1588,1135039058835308677),(1589,1099005315826131108),(1590,175375997321260),(1591,1139531666433941652),(1592,972895730905170070),(1593,68725651243067),(1594,9408965508355497582782),(1595,114361021644945),(1596,4169432591651031081001),(1597,14429642884),(1598,69827176046639),(1599,3763397025106856566790),(1600,9408979022453853921468),(1601,81915763957768),(1603,1153061705292939440),(1604,161083554308100),(1605,167679415926828),(1606,3542180230654153293840),(1607,616564265785070670788671840350),(1608,1108007568553975958),(1609,9408979023553701462238),(1610,68725651152941),(1611,68725651284027),(1612,382828510462550021),(1613,3837386691975785865248),(1614,1135029716073300092),(1615,77380661380308928101482672),(1616,1513271053555212304),(1617,141304223629376),(1618,141295566585920),(1619,2515249074903823188992562502352900),(1620,96114288681857373589422126),(1621,77380587521269540660543648),(1622,69825297129531),(1623,1157494381789184064),(1624,9445881516150925017278),(1625,15973802199),(1626,140203907670231),(1627,9445872513900345000045),(1628,572024229395554336),(1629,572025876515348512),(1630,14967038078),(1631,414377896640176147),(1632,127008023158934),(1633,855786744276238478),(1634,69826370846779),(1635,141304223629408),(1636,68725181653069),(1637,77380661402831873436557502),(1638,15053047628335000698926),(1639,37782363340203724858834988),(1640,563000534983155748),(1641,1819489987478298665),(1642,571992890025566240),(1643,567488191557648428),(1644,9408947493957323702462),(1645,50583642480708),(1646,1153061707440685272),(1647,9408947495606255362220),(1648,1153061708313116865),(1649,139105066926284),(1650,8560329700476840444040),(1651,16175022289),(1653,1153061709319971048),(1654,1824027674583752780),(1655,1783495277937418316),(1656,2804215871770080878596),(1657,1121517267924459668),(1658,1121518367436087446),(1659,121502545199136),(1660,138544975421525),(1661,119861197504711),(1662,140204712829121),(1663,1044953874564259973),(1664,562985690770808864),(1665,1108004270019068111),(1666,8560262145932203794567),(1667,8560262141533486194824),(1668,74357498236005667501834374),(1669,8560293671679284527240),(1670,1044953874766020741),(1671,73752444949314404689027219),(1672,633902378359595187678180262094),(1673,1153060609606459485),(1674,8523395679932774531204),(1675,52292129844532700460974216),(1676,8117490733720645304465),(1677,9445881522748665798861),(1678,9445881521099734130863),(1679,6493974569610130817159),(1680,1148554810352271576),(1681,1144046262788169902),(1682,9002970478057132277924),(1683,1468220762757849127),(1684,200665972908036),(1685,4132561606656395673604),(1686,277331515423093440838376136765),(1687,8264704341708907126809),(1688,130300517253180),(1689,1148538315999994054),(1690,563017030878896181),(1692,76473782548133020070199364),(1693,9445746397715736682656),(1694,1153045214162182304),(1695,572025879736934494),(1696,1035950524204638342),(1697,9187451443338951557268),(1698,84122438541444),(1699,1153027620096901289),(1700,7969822201690503454853),(1701,9335065929974743072916),(1702,127556503502957),(1703,9445818460806795862192),(1704,118207768879236),(1705,1148557008704118973),(1706,9335174032858675683512),(1707,4169450606599229276177),(1708,106115020243097),(1709,99517815898244),(1710,689131017068421254),(1711,7969822190145161461895),(1712,972878684850626695),(1713,572019281996005438),(1714,84122774061188),(1715,118761685311583),(1716,117112082473108),(1717,77380661434358719827263676),(1718,6789122479188067106948),(1719,1044942874816946247),(1720,135805256892580),(1721,2576145822525718206518734099038252),(1722,9003002020299101733012),(1723,9003096603038974386349),(1724,797194311400980488),(1725,1153060609204068533),(1726,5132053810961823121390707389276308),(1727,5192923331458935331476507225956500),(1728,1099008067021627556),(1729,6789122479188201316485),(1730,136905037242564),(1731,120960574726297),(1732,136903963353236),(1733,797199263834407016),(1734,136905171460193),(1735,936844941103202449),(1736,572019281391935567),(1737,16711868600),(1738,1139543210030604452),(1739,1148557009912316094),(1740,7121298999747664085137),(1741,123709823819986),(1742,123709823819924),(1743,9445872506202488479932),(1744,9445818463007429894320),(1745,12147925126),(1746,563000535318634528),(1747,633902378470293669818421223612),(1748,9445818456959444770976),(1749,52232909922324),(1750,68726725247027),(1751,1153054010859249824),(1752,132506252402881),(1753,9187469459386929922181),(1754,9445881522749001294014),(1755,9445872513900345000129),(1756,1153058410315284705),(1757,74357498236005667501891719),(1758,990910679573217428),(1759,9445818456959444811991),(1760,139102516822164),(1761,9076870068535266394319),(1762,1148545463832297679),(1763,139104127500494),(1764,1139547610426024089),(1765,9445881521099398504670),(1766,8302034753247350743200),(1767,1071984270166999255),(1768,1153060609606951132),(1769,9445881516150522241214),(1770,1067452079008948356),(1771,1153060608667254977),(1772,436871705521192977),(1774,8523328114940160647304),(1775,1153061708312993982),(1776,1153061708514320574),(1777,1099005867595309189),(1778,1787953244006555652),(1779,508960090515578897),(1780,8560253137630484283478),(1781,129757943079076),(1782,74357498236005667501695111),(1783,66498889919009148279898245),(1784,1139547611500126389),(1785,77078356174465470442569943),(1786,252569087933745495694482251782),(1787,1148557009375518910),(1788,9372026945722454581353),(1789,1148554810553671896),(1790,9445854496202495418584),(1792,436884902143926289),(1793,140204444623064),(1794,140754200477912),(1795,140754200355032),(1796,9445746397716005126337),(1797,8302007727800557535380),(1798,1121518367436087431),(1799,136904701567144),(1800,9076798001593970114695),(1801,9187577559523157352663),(1802,1139543212446990500),(1803,1153045214564942040),(1804,77380144857964063808102545),(1805,139102651064525),(1806,508960090515251217),(1807,74357129229057803783684231),(1808,77681453772958617790742664),(1810,8892375597402702774408),(1811,9445872508949119860913),(1812,118761685901447),(1814,9445881521099398504638),(1815,15101255815),(1816,15101239444),(1818,8302034753247350726816),(1819,572025879736934462),(1823,77380144848956864553558185),(1824,81919455436868),(1825,9003002018649833898131),(1826,1148554809747972277),(1827,118761551200403),(1829,8302025743848535875744),(1830,9445872495206566863053),(1831,8302034753247350751385),(1832,1013431976446263501),(1833,1135039063399170237),(1834,9224385468831423414426),(1835,4169459613797343305769),(1836,127008022667411),(1837,7674768869354546274440),(1838,8892253978219376681096),(1840,1153060609002799285),(1841,140204713058485),(1842,9445881516150992003248),(1844,1099008067021627605),(1845,122602056712224),(1846,77380144848956864486310063),(1848,1639378441399410732),(1849,140200551760044),(1850,1108005919353659542),(1851,9076798003793396162710),(1852,508960088569397265),(1853,8560239617486827618436),(1854,8892375602351109079176),(1855,7969822190145161576583),(1856,1139543211977179324),(1857,140204713058524),(1858,8560262142083107987609),(1859,9335065929974743187652),(1860,9335178535360133562461),(1867,98967322140813),(1868,9224227824150620029075),(1869,140199880671404),(1870,1148550408278778001),(1873,77380587593334832286630057),(1875,9408911461862038323398),(1876,1837528577726980174),(1878,88859885128367218314510342),(1880,563003285440069692),(1881,1783494178157273166),(1882,123709689569486),(1883,15101280465),(1884,3542193746401240399948),(1885,77380587633871626241040558),(1886,563017029805056045),(1889,17114325164),(1890,563000534513369133),(1891,1468229559052197894),(1893,972878684850651272),(1894,129757941899301),(1895,436900846270357521),(1898,1153058409375269017),(1900,1139538264241643693),(1901,14430150804),(1902,563012080190726176),(1903,103914922221588),(1905,626473226744648405331644784657),(1906,1153061705090981983),(1907,77078208587000982171091128),(1908,631423777755100336306609701014),(1909,4686036006804967399511),(1910,572025879535558743),(1912,563003285574426644),(1916,14295908505),(1918,120960574963860),(1919,9076843046387410321543),(1920,1148554809748136129),(1921,8744801644812892143752),(1922,73753035303674857689481352),(1923,175378145067084),(1924,9445854497302812434648),(1926,1153054010859290777),(1927,1139548160853287132),(1930,1148557009979580604),(1931,139104395755684),(1932,81917643235364),(1933,103913848479780),(1934,9445881522748867125436),(1935,9261364524271848161428),(1936,9445881507354093748384),(1938,1153060609002741948),(1939,9445746396616225054880),(1940,12839492372788973043793),(1941,4685909894469454929945),(1942,4685909891720273322016),(1943,122609573044256),(1944,436884902009765913),(1946,4612122914324513988628),(1947,633902075796053850299794063534),(1948,9445872513900345131213),(1950,140204712001629),(1951,3837386660635610390535),(1952,9408979023553500029150),(1953,77380144848956864553394321),(1954,633901773896676370955582980116),(1955,140754468692149),(1956,9445818456959444811989),(1957,423386199231766547),(1960,9408839397120100843670),(1962,309510702520629230236694790148),(1963,563017029335531597),(1967,65289927187903518518485139),(1969,1148557009912447198),(1970,9445818456959444689056),(1971,508963937866604583),(1974,18135842874295424141901830),(1975,1040455223679320279),(1976,69826371084375),(1977,3763487110841554223108),(1979,38386900045993434027507756),(1980,1022438075987951764),(1981,53332622811168),(1982,9445818463007428714545),(1984,572025878327337013),(1985,1080990362929848399),(1986,68723436593188),(1987,191870819483724),(1988,37480131907821365780660300),(1990,1475820599486753849348),(1992,2140029502325107515398),(1994,572010485164728352),(1995,436899197473169440),(1996,572017632325853246),(1997,495453140528029734),(1999,140202699604172),(2000,140204712665279),(2001,292763115857453076),(2002,1067474069577007252),(2005,990909029164458132),(2006,563003285440184340),(2007,572025878663061566),(2008,3763541157889266212870),(2009,459421593857802316),(2010,7969822190145161552008),(2011,4685981958661636489264),(2012,1099010816069091524),(2013,382835107062530056),(2016,3837138962656239230993),(2017,73753182904654541010337960),(2018,549493036447842323),(2020,76774980796219570276008071),(2021,7969682573058617966726),(2022,3579051192005664382998),(2024,31131795439656287464644612),(2025,4612122914324849532953),(2026,38386973868998523199995908),(2027,309512213530320782689804173358),(2030,436884902143983641),(2031,68726725238869),(2032,999917878962077849),(2036,279808000370424894123485380652),(2037,2398315446753254703125),(2038,69827377856572),(2039,1139546509908025497),(2040,50583374045252),(2041,162179173105668),(2042,2576175538225075449395465706487852),(2044,572010485164728400),(2046,810742502202318997),(2048,572024229798355023),(2049,68725584339012),(2051,27203967257159742552965124),(2053,69826370871355),(2054,4685981953163004616783),(2055,831924723608170158328480210953),(2056,8302034753247350358161),(2057,27203967239144244062134293),(2058,3837206520499544596488),(2059,490945691066671136),(2060,16980304085),(2063,15053106176229332729888),(2064,1842020078028251140),(2065,68726724976693),(2066,1639378441399312428),(2068,108307734503444),(2069,145689183371308),(2072,8302034753247149424800),(2075,4612235519711716900941),(2076,1010196855158192875277879296077),(2077,1819524072808636460),(2079,563017029469773901),(2085,554003234286264358),(2086,4685981958661636603942),(2087,4575080794195117850668),(2088,3136185196506557620230),(2089,2140029502325107499012),(2090,468430992672546863),(2091,563017030140862524),(2093,7932861148003331915924),(2094,14647097629632178044934),(2095,391835709247488007),(2096,3837242549296160636935),(2098,508963938873499696),(2099,2231322579063310783879495375011844),(2100,1153054010859307228),(2101,1837538475210555468),(2104,9408979023552627589310),(2105,1819487788455018533),(2106,4612176961917619044372),(2108,123616465476733266517180420),(2109,4612194982365254754352),(2114,1157564200911634496),(2116,441403896880578610),(2117,572025878461669447),(2118,572025877991931983),(2119,123710025187532),(2120,4706088545150464891001834642219144),(2124,3837206520499544596516),(2126,98961750958101),(2127,1432205708694642746),(2128,68725584339004),(2131,1819488887564034066),(2133,88859885123832280323784710),(2135,15101305038),(2136,8892371098751481725124),(2138,141304359002176),(2144,4021858607171692167176),(2145,137997233012830),(2146,626471413061253009550160543838),(2148,1130473333042503774),(2149,1148541614803132566),(2150,117270416693082401068769324),(2152,1085491218543575193),(2156,572019281391763503),(2157,1148541615004565708),(2159,37480242588286357860892692),(2162,722988416932649641539545645060),(2163,5922721114836959459402475278508036),(2164,69825297096763),(2166,30831187487404843432730630)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2598907 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2f921eac39512fd 0x308e1bb80050c86 0x1c9c50fca1f0799 0x47c00887e89863) (w 0x269c40c84450242 0x17fc53b83d309c2 0x130448c89b701e6 0x26723f4c0050c76)) (q (w 0x1431d892d0e06 0x1c0e36080050c7a 0xcf4114c9e90451 0x226427085670ede) (w 0x13044ce85ff0e4e 0x427438180050c76 0x1431e86c10fd2 0x18ec51e899c867b))) (q (q (w 0xcf4381c91b0622 0x308c5f280050d82 0x1ce43938da6867b 0x1b044a8899d0ebe) (w 0xcf43f4c00517ca 0x27a425b8a9c867b 0xf5416881c7079a 0x308c002863b13ce)) (q (w 0xf564a5833d0b4e 0x17fc41b88990451 0x18ec4ce876f128e 0x169c61184c11236) (w 0xf5400286c1067a 0xddc02881490fd2 0x185c1d489468453 0x47c19486f50f3e)))) (q (q (q (w 0x13044d385050242 0x4274496827d000a 0x8a43ea814900a2 0x143218ca480a3) (w 0x143b680510e06 0x14611487d30292 0x8a40a4c7bd12a1 0x1a9c600405180a2)) (q (w 0x1444a042298dce 0x91c5948a8e80a3 0xf7456e427d8e72 0xea62c3878e867b) (w 0x370a1eac683048d 0x151c19246838d4a 0x10ea381c7470e8a 0x97c30447e98946))) (q (q (w 0x1c243858bcf1f86 0x196c3e5867b0e4e 0x28ac68e8ade906f 0x279e33d87270ebe) (w 0x20dc02883a30e05 0x1c0e32d87270f96 0x161e3b085870f25 0x2e92381c7031299)) (q (w 0x20de3d1879f070a 0x36024f3c9e712a1 0x9a40c14a3d8c8e 0x2b7625280c2951f) (w 0x2f963888751191d 0xdca611d0c30f1d 0x1cd43a04c85823e 0x12842e185ee8e83))))) (q (q (q (q (w 0x1ac0d38146991f 0x34de3438f4499d3 0x25424d1c7631345 0x2ffa675c66119d6) (w 0xe7c609868915be 0x2d746754bff9b2e 0x304e3438f3896bb 0x261a675c1db05e5)) (q (w 0x1e3c3a88be5106e 0xdcc38f834b06a6 0x2bdc2b785671f2e 0x50408f81210982) (w 0x365e2d380510356 0x1e8c7c188912075 0x1e3c3a88be50f3e 0xab41da834b06a6))) (q (q (w 0x365c7cb85670ade 0x169c38f81ab15ee 0x11451a4d9780a2 0x3f0a6d3c4c106e6) (w 0x141a6e1c78b0e22 0x31543c74da79b4e 0x369c62ac4c10696 0x369e2d3871f0982)) (q (w 0xbd462ac71f18a9 0x1d143848da705ba 0x1c7c6cb89050a8e 0x17526cbc91b0cc2) (w 0x175615683b31932 0xf4c00889c70f1d 0x138427183ad0ace 0x269a1d6c34b0982)))) (q (q (q (w 0x1c7c1d649c78242 0x269a1d6c9c70cc2 0x271c14183ad023e 0x16b42d590de875b) (w 0x365c3b684c1075a 0x31563848c54875b 0x25246d3c3f30a09 0x37f462a84c10506)) (q (w 0xa0e38f86610e8a 0x167c4a381c11955 0x1c2469b83250506 0x130433087450e9a) (w 0x365c028871f0746 0x2d746cb83ad13da 0x414428342838e06 0xeb62d380f30982))) (q (q (w 0x13044828b7f1b4e 0x315638f85a701e6 0x32ae64789c50be5 0x251c2c981cd1826) (w 0x1d3419287090e3e 0x1c7c33087450746 0x31544f68c5500a2 0xa0e5ae828301e6)) (q (w 0xed408f83530ba9 0x169c0d589c70282 0xe1c2a845d5855a 0x1546028834d0b4e) (w 0x2764148c2911b19 0x25242ff862b138f 0x39e447681c91ac6 0x1f343cb83a309fe)))))) (q (q (q (q (q (w 0x27b602886610b4e 0x3f0a62ac34b0aa2 0x25243c3837f0bfe 0x169c38f8d6313da) (w 0x1a6452349ed8cc2 0xbd44248a4f10da 0x274c2b785691f46 0x31544f68385070e)) (q (w 0x252c2ea85a7120a 0xd4c17a45d580a2 0xdca4f6cd73169e 0x48408f89ed0aa2) (w 0x2bdc7cb81410ade 0x169c02884c10356 0x17562ea891a8aa3 0x251a4f6c443185d))) (q (q (w 0x25222eac7cd0baa 0x315634886931b1a 0x18ac1f287871635 0x369c4a485ff138e) (w 0x198448281b5075a 0x1e5c1d184c109fe 0x1442d380f30f9a 0xa0c3e689470baa)) (q (w 0x512141c70316ba 0xa0c49643ad80ca 0x175612b86cc8507 0x268c3c8462b9882) (w 0x183a381cadf0f1e 0x1e7436949a384be 0x2d7614e8a86938f 0x25326b9c5930e05)))) (q (q (q (w 0x1a547f44d8d8506 0x12c404b845e9b2f 0x369e34383dd0b36 0x55a5a4c1071691) (w 0x2a8e04183e51546 0x38e071856309b1 0x3dba26cc71f1891 0x171c7a845638a52)) (q (w 0x2b4e32e8ad29893 0x281a6bdc72f1af5 0x22c6ee4a078a62 0x3de18b80f69bb7) (w 0x36e200dc1d50035 0x1c9c47541d58e42 0x31863eb8c6091d7 0x29526dcc72f1bc5))) (q (q (w 0x19443414a558fa2 0x304e3938c128d07 0x9da6eec63d17d1 0x1c9c38142778622) (w 0x35ce3938d728e07 0x20425ddc5bf1775 0x1abc57048118e1e 0x332e1cd8cca95c3)) (q (w 0x116a6f1c4652019 0x175c568445b8372 0x5360a6814e95a3 0x294a0a7cc111ea9) (w 0x35f2529c72b06fa 0x45c182872b0b32 0xfc2f14d7d86fa 0x237e0db88de8bc7))))) (q (q (q (q (w 0x1df25ddc52d1775 0x1f1c665477d81f6 0x2b463ea8ad09997 0x1d0638f87cd0e81) (w 0xbb660c82ed1d75 0x114c1be81090ffd 0x1f7e2cf87de9833 0x1edc3af8d1313a5)) (q (w 0x2dba4e9c28312a2 0x1f2c4a582911c3a 0x4745f285e51a26 0x24142d381ab0282) (w 0x19543a08dc9128e 0x1e5c02883a309fe 0x1f2c67b8a488523 0xe1c315474186fa))) (q (q (w 0x1a4c1d983b5070a 0x1d044a5863f055a 0x1442d381ab0eda 0xa46148894905d2) (w 0x3062315c1c902bd 0x241455e85470cc2 0x10ea148c2e90522 0x6ec7a38c8f17b6)) (q (w 0x52c3e6837d0b26 0x752148c291128e 0x3b523a0c7cd1be2 0xa444e94b6f8636) (w 0x199c5b742918506 0xa4448d49d38f96 0x27b64f686d28523 0x1edc69b8aa117fd)))) (q (q (q (w 0x13044a887330ebe 0x1d8c1ea4b6f8e3e 0x2b7c1eac78f0f22 0x128c35686ec97b7) (w 0x1e3c53a8ce297cb 0x37445c48ce294eb 0x1f2c5ed82bb17ca 0x2bdc2b385511296)) (q (w 0x144336871f0b4e 0x29a464789c48aa3 0x1d143848d370b26 0x15444a3814b0f9a) (w 0x13041918905125a 0x251a4e2c66d0e3e 0x2714370892d0aa2 0x28dc0da8bc68aa3))) (q (q (w 0x24142398547011a 0xa442a889c50e3e 0xc644d7447396de 0xa4614884730cda) (w 0x28e2239c3231209 0x2e022a8c9171416 0x2d6c3d8466d82da 0x1e4a370c6a91cca)) (q (w 0x25324d7c5670e22 0x11f435e42918522 0x1745d384290c66 0x1e4a23ec4050416) (w 0x27162b383d3180a 0x3dca505c0790851 0x10ea51bc6990d26 0x1fdc8394af79b9a))))))) (q (q (q (q (q (q (w 0x174c3578bf296b7 0x2e060b6819c96df 0x34ea5d3c1dd05ed 0xdb44a84bc78b82) (w 0x2ffe1488947120a 0x379c47680890c55 0x39c4a885a71296 0x1444e9831b0a8e)) (q (w 0xf9433084268c57 0xa0c315894693a7 0x18ae4a68bff0522 0x10ec1568a5f1b69) (w 0x304c7a387331296 0x24140d587b70ebe 0x36347318d8d00a2 0xdf46bf4bff8c56))) (q (q (w 0x39c5ff831b0e8e 0x1ccc6c6872b0522 0x17923a3c62b0f6e 0x6ac52d85670fbe) (w 0x1cac028875f1202 0x18ac3db87331b1a 0x1e343a447df8e8e 0x1d1c3ef81370636)) (q (w 0x1ad218dc62b1b1a 0x55a315c5d3073e 0x2a456e46b580fa 0xc6e18d894c8e8f) (w 0x17fc32486af0c51 0xc6e18d89468c53 0xc6a3a4c1bb0be9 0xa0e4a682830e82)))) (q (q (q (w 0xa4218dc4bb1b1d 0x1ccc501474190f2 0x2734141478d8e3e 0x1d063a0829101ce) (w 0x1d0418c87730521 0x18d2141c94d0506 0x271427042918446 0x1431d84c114ee)) (q (w 0x190449247418506 0x19044c647738c7a 0xe9c59847df9256 0x1e7c3d28799138b) (w 0x114231846b0bce 0x13042d38507146a 0x1148768df48f33 0x28d43cc84c10a0e))) (q (q (w 0x10ea4e6c4c10b4e 0x97c341833d0b0e 0xa0c002863b1f86 0x1c9c33d8a3d0bfe) (w 0x1d84341843a8b0f 0x190c4a54a038e12 0x12847254add9236 0x97c3848d389663)) (q (w 0x28f42608fc30b0e 0x1c9c2ff860707a6 0xa0c002863b0cf6 0x34e419e8a028b0f) (w 0x181c1e9858706fa 0x1431d84c10bfe 0x161e33d87270506 0x161c4a486411235))))) (q (q (q (q (w 0x34e22c3c283000a 0x12501c3d306fa 0xa0c2c38bff95ba 0x3016202800e8b0f) (w 0xb1e16389f904f9 0x4744fcc3ed16c5 0x19ec2c98ea29833 0xec6424ce38fa2)) (q (w 0x1d040a381410696 0x1c9c26080f30356 0x3a0c4a8474180a2 0x321626084df0ace) (w 0x1c2c4a887b913cd 0x18ec64283d30c0e 0xa0c33d8727000a 0x141c02289b493cf))) (q (q (w 0x169c3a08a350f32 0x14123a0c0510982 0x1d044a347998c2e 0x1d0649689e70cf6) (w 0x1f4452a82bb1ae5 0x28d23a0c5870e82 0x47c2b781470bc6 0x6ac53b81410bca)) (q (w 0x280a4dac5a70982 0x7ac4758d950e22 0x1d063a085870982 0x1cac1b48c3f048d) (w 0x24e431e893691d7 0x3c26b8b329273 0x371413e838d0876 0xcf44a8875f0e72)))) (q (q (q (w 0x1c9c02889cd10c2 0x161c2ff88990c26 0x135e14180050c76 0x8f611e834d1ed9) (w 0x267449684d7128d 0x135e3a08283000a 0x2d3c022889b2075 0x10c42d589a70a0a)) (q (w 0xd4c5188951103e 0x76417c82f70696 0x252c2b3844518d6 0x1db453b84e107a6) (w 0x175c3a085870982 0x144393861309ae 0x9240fc87900a3 0x135c40f886113b2))) (q (q (w 0x14407387270b0e 0x1d04002899d125a 0x40a405c40258506 0x2442028c587004a) (w 0x2ca477f44d7811a 0x1c3c17082e3001e 0x1c9c1be830d10c2 0x18ec2ff889903d6)) (q (w 0x1442c3802501ce 0x144ce8283000a 0xbda012c2830e82 0x153c282405185ba) (w 0xa0e44688911d8e 0x153c2c3c1210a0d 0x1d0624788910506 0x28da40fd03b0761)))))) (q (q (q (q (q (w 0x1f344fe48618992 0xf601e82049137 0x20643c280311b11 0xf8454b8b051636) (w 0x1cd42ff80251286 0x206e012881b0c92 0x14d440c80311a95 0x17fc32583e1152e)) (q (w 0x12a625485f0939b 0x10ea40dc81b1299 0x298a4f3c5830b2a 0x375a4fec10309a2) (w 0x354c4f94a038b32 0x20640188bec9463 0x166432583e1152e 0xc427a4a558bfe))) (q (q (w 0x2972599c3eb15f2 0xbe252ec3cd057a 0x2542642c3b5042a 0xecc1c3859913ea) (w 0xd2c1a68cd3150e 0x1a4642811f0fee 0x1ca482f81470282 0x246c012892d1286)) (q (w 0x131c3fd8c1c93eb 0x179c2478f73146a 0x131c51a4cf78b4e 0x23b442f8b669a27) (w 0x246c1958dd916cf 0x206c39f89f51282 0x25041958b6693eb 0x1cfc4fa81ab0352)))) (q (q (q (w 0x3cb42f3432b9036 0x2d9e84f879e93eb 0x32141a581b714a9 0x2542642c92d1236) (w 0x250465287bd19ee 0x23b4034811f190a 0x376482f81470282 0x943b6891b1286)) (q (w 0x309a642c32b0c26 0x3072613c2f921d2 0x1b6e2f086db098e 0x1b3c57390e9117d) (w 0x1b6c2ef8e710daa 0x1fec3f888871196 0x1b3e2d387ed0fd6 0x169c2858a371441))) (q (q (w 0x76c0ee86ce8db7 0x1db408f813d184e 0x1a443046cf8b4e 0x50c283850b1442) (w 0x545ad46cf8d9e 0x417c36748618662 0x1ef432189510b4e 0x246c4968941194a)) (q (w 0x1db41958c850356 0x4312195c81b0c26 0x2412361c66f0d86 0xa5c66a432b8656) (w 0xec45ae83b29037 0x42aa5add03b146f 0x4540c64b5d83ba 0x27344a14c278126))))) (q (q (q (q (w 0xcae1958947004a 0x2a5a642c0a90341 0x31a66ac5ff0c96 0x34de05481a108f2) (w 0x2192140c281048d 0x40ea432c31f0f9e 0x7b457c4d398552 0x97c1234d4b8bfe)) (q (w 0xec469c83b49ae7 0x131c3ac85569a73 0x16545504d7f8b56 0xe3c39c8a3118a6) (w 0xf6c21d4d8992a2 0x2cc421585b91b1b 0x23b425c85350be2 0x50c0d281a700be))) (q (q (w 0x250c2c5864d0282 0x17141764d8f804a 0xbb63af87390f76 0x2d6c69c823b150d) (w 0x11f26cac7f716b7 0x1c34268800f17a6 0x17fc08e85351b36 0x1ca42c582ed1a96)) (q (w 0x944a189411b1e 0xa0a23ecce30c9a 0x338e2d38b5b091e 0x3dec6718a0f1295) (w 0x184c79585a70bce 0x48401289430e52 0x1592507c1ab0282 0x10ec26881730b06)))) (q (q (q (w 0xcf46e2800f1542 0x22646a5827d071a 0x944a187290bfe 0x251c50789510ebe) (w 0x24b4326894108fa 0x217c61841738656 0x17fc44c89e90746 0x250c2c587d50c9a)) (q (w 0x9f62eb876f004a 0xbd417b827b10c1 0x288426489ad007e 0x169c283850b1392) (w 0x250c0a18cfd12a2 0x40c615438d804a 0x133c0b68efd0332 0xcf44f48ddb0876))) (q (q (w 0x309c2ff889907c2 0x6a4476885f0b32 0x944a18729034a 0xe3408e83a30c9a) (w 0x2d9a23ec27d128e 0x43a437a8b4f10e6 0x123c17c82f70506 0x179c2f28f7b002a)) (q (w 0x3622430c5a719ee 0x300461f4a0f8e52 0x1bb454e86a7048e 0x21844a58ca505a2) (w 0x179c2f2848d0ace 0x283c2d3847d028e 0x251c1c6811f0242 0x19340b983a304fa)))))))) (q (q (q (q (q (q (q (w 0x1db449689430e52 0x5ce1958613004a 0x241213ec2db05e9 0x1c4c6db417382e6) (w 0xe6c6da432b9b36 0x11f60818b6c871b 0xed2430c7351135 0x283e1a982f90496)) (q (w 0x381a54ec655154d 0x19545824aa78a6e 0x2d9e3e78b4f8e6a 0x2a9a5b6c08b077d) (w 0x1ca45a74aa78f9a 0x1ca42cc8be0969f 0x3672615cb6517c3 0x5cc618c0e70b16))) (q (q (w 0x944a18c3f928e 0x3dec3a08b5a9b13 0x252c0d58f2b0bce 0x1d062d386131282) (w 0x1a9c24686511519 0x25045ed81ab0bce 0x1d0439485a70b32 0x1a9e01289431b12)) (q (w 0x3bc09081391b29 0x30c43f2474181d2 0x250c0b986a70f2e 0x1b046634a8d804a) (w 0x3dca353c6a7151a 0x28842358a8d807e 0x3a4077813b0a16 0x344c7944c318b4e)))) (q (q (q (w 0x408444788af1d8e 0x3cac61881450242 0x1db44a081ab0bce 0x169c0778613004a) (w 0x3bf2353c1730d4e 0xddc2cc878f0e26 0x1a9c0b980e70e52 0x36261bb8f249a27)) (q (w 0x3bc090813919ed 0x344c4a14cf781d2 0x1f544a34d13804a 0x23b26c7c6a71a26) (w 0x6a427d8a6309da 0x141c0a28039097e 0x252c67b8c310db6 0x184c39483770b32))) (q (q (w 0x1f4c07480ef01ce 0x946c789430b4e 0x13b63538d1302e6 0x24b21d6c1210759) (w 0x133c56a44ed89da 0x251a353c5990ec2 0x252a32bc65710c2 0x195c2d38a2118aa)) (q (w 0x25043a0894a8caf 0x5cc38f88650cae 0x1f2c0a9465789da 0x250c27685990cae) (w 0x3fac10f4153804a 0x13dc20288b68caf 0x195429d84290856 0x13445e9800e8db7))))) (q (q (q (q (w 0x13dc27a802b0e2e 0x1cd432a853b0db6 0x1cd41928a9c8057 0x2d9a0a9c15309da) (w 0x250c27681530e3e 0xea421d4153804a 0x1b6e23d843a8753 0x1c5c26783db01be)) (q (w 0x298c27a86550056 0x24d438f873f1276 0x944988599154e 0x54c276817301ce) (w 0xec41c28cd28057 0x1d7c6154153876a 0x1d060b8843a89db 0x25942c9872705d9))) (q (q (w 0xac0128c3f12de 0x2186015895085db 0xae4053839f0525 0x6dc5bd86b10412) (w 0x14242d28a8c8527 0xab432b42b98a0e 0xae425f8dc08caf 0x184c432c1ab028a)) (q (w 0x179a45bccfd1282 0x126c73c80bd0142 0x2034476894b0562 0x4e44a087ed0526) (w 0x39c45b81210276 0x33f42cc80e901de 0x246c56e86568143 0x6ac432813b1296)))) (q (q (q (w 0x250407480ef01ce 0xbb467e86130142 0x250c4a6886102e6 0x1ee427640a1804a) (w 0x944a180a110c2 0x1abc2e98f628143 0x21843db8b4e8277 0x13641d441738142)) (q (w 0x1c7c5b2813b15be 0x5cc4b787b70ebe 0xae050802b004a 0xcf2050cf790c0d) (w 0xac496413b8e2e 0x5ce26385068057 0xac48242938b56 0xea60db8b7a85db))) (q (q (w 0x136615682b111d1 0x30a276c56114ad 0x113436d40c38146 0x1b6e4298ccc8caf) (w 0x13ca406c0251285 0x21863948583099e 0x782432ccfd12b5 0x1aac5f048b78032)) (q (w 0x24c63af8d1b1542 0x2bca49dc5991d05 0xe7c75d4a8d863e 0x199c5824a9d8ebe) (w 0x1ca42cc8db6954f 0xbbc3b08d8c95e7 0x10ea177c36b1ba2 0x1c4c279436b8b06)))))) (q (q (q (q (q (w 0x13ec0738b4a960b 0x3ff427d4b4b8e52 0x16dc6e54b4f8c1e 0x2d9e2e986aa96cb) (w 0xf525bdc66b17c9 0x39b460043d59802 0x217c53a4be185a2 0xbbe2c582ee94eb)) (q (w 0x377a5f2c53d144d 0x133c5c24c2b8d22 0x75c7934c318a72 0x7347934c3f8a72) (w 0x102c31c45398a72 0xcaa666c6b3041a 0x17ba195c58b0e52 0x3a1a669c5350942))) (q (q (w 0x1c2444d4cf78e26 0x162c39489ce9137 0x180467b49cf8a6e 0x162c3948d9f0f1e) (w 0x27442e08dc68c03 0x1c4c609843a99ef 0x226a689cd8d1d0e 0x162c394878f0c02)) (q (w 0x170456446018a6e 0x37845b38e729137 0x55c2688d449593 0x276429e83e309ee) (w 0x2d2a5b3c10b07c6 0x2d2e6e8871307c2 0xdc41ba865d1b85 0xdd6524867b0e52)))) (q (q (q (w 0x2d2c1ba8d7b125d 0x398449f43758b32 0x2bbc375492f9d06 0x2e1268dc3b5052a) (w 0x346c0d5890313e2 0x1c4c33d879f0d22 0x29241a58dd10ea2 0x945a5892f0b4e)) (q (w 0xdd61ba85991af6 0x24d2160c2c1048d 0x16641ba8b4b1af6 0xf601e821886eb) (w 0x1b32497c1a518b1 0x27c66178a4f04f6 0xa0c6208845186d 0x28a25a5c04519c6))) (q (q (w 0x362c1e64a2986fa 0x23a43d881c30d22 0x17a42f2849b0b3e 0xa5461586cc879b) (w 0x248c3b983cd125e 0x159c4f38db50e72 0x3e8451589f30cde 0x1ca4492891d1256)) (q (w 0x217c3948f1c879b 0x2f7c6ab88fe925f 0x70c52e4b859326 0x1a244f48b8517bf) (w 0x1ca42cc87910cde 0xf344978df912c2 0xe221e6c37510be 0xcee6b18b8f0676))))) (q (q (q (q (w 0x13ca497c751196d 0x1e3c38983e10a7a 0x30de1ba894a9857 0x23da615c7291855) (w 0xbb25efc72917be 0xe0c6158bdf1af6 0x1e3c3a88b8f0f46 0x30dc2f28b170ace)) (q (w 0x217c1e685a70e52 0x1ca4582878e97bf 0x2aa425f8a34960b 0x2a4211818107da) (w 0x123424d88ed0112 0x159c2ca85e10876 0x28bc1f08861160a 0x28be0d285a7004a))) (q (q (w 0xe0c0d48a5d11ed 0x1d445c787a3121e 0xbb42cc81a50f1e 0x10ea52ec5a70e52) (w 0x17c6bc4b05999a 0x28bc6bd8a5c9857 0x217c1e683751296 0x246a1e6c94117be)) (q (w 0x30dc1a583cd16d2 0x2f7e3948b6694bb 0x1b4a620c1a50b32 0x31663498ddd204a) (w 0x6ac4828c4114b9 0x295252ec3cd14ba 0x3c744954a559af6 0x3b942f24c418e52)))) (q (q (q (w 0x1e3c33785670d9a 0x2d9a515c75f1456 0x2d9e3948599036a 0x24fc136835319ad) (w 0x28ac2cc8d7b0e06 0x2da41d983310706 0x29fa381c2ad0e52 0x6ac2cc878f17be)) (q (w 0x1ca46208703034a 0x1c0e61b8a5d079a 0x1e3c2ff8dc513cd 0x37e43b9875f136e) (w 0xdd439487030c76 0x2d2c282437594ba 0x3e246ee84c70a0e 0x179c2b3848f0d86))) (q (q (w 0x2da440d85e51ef6 0x32b415680250eda 0x243a361c5a70c86 0x308c3498a2f14aa) (w 0x1b0c0d581a50b4e 0xdd448d85990e52 0x251c1e68a5d186e 0x2e3c4978ddc86eb)) (q (w 0x1fdc57a8ca0879b 0xe1c0d58a871142 0x131c283811f1516 0x15ee7c3857a8d87) (w 0x2daa381c0692041 0x169c4fa492f80d2 0x358c13a833a927f 0xf8c40c433ba09a))))))) (q (q (q (q (q (q (w 0x30aa1f1c3e11b0e 0x3c5c374842503b2 0x1a441f683e10cba 0x3e242638f710a0a) (w 0x27d42f285e7091a 0x1b0433d8caf0b4e 0x175c1ba80250eda 0x9ec3504a2b9236)) (q (w 0x1147d846a18f3e 0x306a517c5050a0e 0x1d4063819902d6 0x11f421d800f015a) (w 0x6e46d3838f184e 0x4743de88ff06ee 0x131c283894114ab 0x123c24d8f890a96))) (q (q (w 0x159c012876d195e 0x42c27a4a5d891a 0x2bd61f08a7f8a7a 0x192c0ec8c3d0849) (w 0x8725a5c3e119aa 0x243c810820500d2 0x21144478af51696 0x2e3c363828307f2)) (q (w 0x9ec1f680451946 0x2a2c7b885050a0e 0x27d47c484c70eb2 0x179c2b3848d14ba) (w 0x246c012876d0bca 0xea2102c5d706ea 0x1d407380c7057a 0x10ec00781410152)))) (q (q (q (w 0x12346d38c2714aa 0x15ec31685e911fe 0xddc35381b908fa 0x1db43de89170b32) (w 0x16942d3859f004a 0x42d43f242838b42 0x32bc5b38283108b 0x1db451582050b4e)) (q (w 0x8162eb83750e7e 0x10ec00783ff17e5 0x1a9c0dc8c5f08fa 0x167c3de8b8506ee) (w 0xa5434888450b4e 0x159c22586d50d96 0x32bc36084950bd2 0x81421e8f7b0b4e))) (q (q (w 0x175c1ba873f0eda 0x1e141f142059236 0x26dc1f085ff0c0e 0x2562141c63b0e52) (w 0x1ca43e9867b1cd2 0x190c320894b108b 0xdd448d82050c76 0x129421d42058bae)) (q (w 0x3c1c19d4a2b8962 0x1bcc349899b1ee2 0x2fba52ac5a7171e 0x169c3498a55092a) (w 0x10ec08e8d3694ab 0x133c1cb82bd0a0e 0x1ca427d83a9097e 0x328c1ba4a5d8b32))))) (q (q (q (q (w 0x5241ba4af58bae 0x47427641498bae 0x358c51081f90706 0xbb44918693209a) (w 0x1d40518a5d022e 0x11f46d38c27001e 0x24040d4837711d2 0xf840d285d709fe)) (q (w 0x834386863489db 0x3c06884fb080a 0xbb40fa81f1022e 0x11f42ff8cd50c96) (w 0x23a61f08729121e 0x1d452e80e70d9d 0x309c23e800f0072 0xbb447b89371b4e))) (q (q (w 0xddc47481a907c2 0x36ec4a446cf834a 0x7d41f680d1001e 0xc3428286890c06) (w 0x1c6c25f84d1133e 0x13ec7bc870d0e26 0xddc52a86cf022e 0xf840d2872909da)) (q (w 0xdd43de8af50292 0x5261028b670bae 0x522276c64b0c0d 0x192c35c41498b32) (w 0x31c2128bf3057a 0x3c054807507fe 0x28ac6d38c270876 0xddc35388ff08fa)))) (q (q (q (w 0x169c48b81a90b32 0x1f4c1f081490b3e 0x6942eb83750f7a 0x5264a08b67040a) (w 0x1c342678b05001d 0x11f408b84fb01a2 0xdc476c8db90f0a 0x17fc1768607067a)) (q (w 0x1dcc14189b707c2 0x175c1ba87290fa6 0x256a068c63b034a 0x24743218641108a) (w 0x8140a4863b01a2 0x42aa068c5d706ea 0x40840ec8c9b00d2 0xf8478b86f70242))) (q (q (w 0x20f448b85050a16 0x229445789f508c6 0x943b68f290af6 0x240a0a4cf7b0bce) (w 0xd2c181814705f2 0x3de402f879301ce 0x181c21281d90e22 0xfb41f0865d1e2e)) (q (w 0x19ec0a484c70a0a 0x17942b387290f72 0x246c4a585e7091a 0x5265b385d706ea) (w 0x54128902b00d9 0x243c30f821d0432 0x8a036c3ed1696 0x95412880691096)))))) (q (q (q (q (q (w 0x21ec42487ed07ae 0x1b408f839110da 0x19bc02286cd04f6 0x131c3c985070a0a) (w 0xecc7c4834b0662 0x1d7c48d82ad16d2 0x126c24787e50f2e 0x159c24681490d82)) (q (w 0x1db42f285e71ef6 0xdd439f8729004a 0x2d9c06883a30bae 0xd2c17c887e8047) (w 0x3de44cf80e7022e 0x3c5c30381d90e22 0x19ec2cc83e10cba 0x252c2d387290eda))) (q (q (w 0x8ec43a839080db 0x125419889f1183a 0xecc1a5875f148a 0x1b041568b690fca) (w 0x16942d0891b00da 0x1ca43b680230b4e 0xe8c2eb83750e7e 0xf847d5402381a2)) (q (w 0x5260d5890480db 0x2412102c62b0875 0x9560d5825196ce 0x7da011c0d10046) (w 0x267c08a811706fe 0x3c5c30387111ef2 0x1ca433d859907c2 0x3bf2141c0230c76)))) (q (q (q (w 0x10ea17ec71d05fa 0x1e1417e8303899e 0xbb419e86071b8a 0x1d7c2ff873919aa) (w 0x1dcc3f289b707c2 0x1cfc3948b670506 0x3441d185d706ea 0x24c2011c0230c76)) (q (w 0x1f4c6c440d18fa6 0xbf63498f708507 0x23b21c8c93112c1 0x1f4c71f43d78392) (w 0x28441f08e8488c7 0x13ee32f867b08c6 0x14f4301c6650855 0x135e09b84d707c2))) (q (q (w 0xf8429e808d0c05 0x1db465784488c07 0x1ae67be83b48cbf 0x338232fc65f12b5) (w 0x3444a046cf8f7a 0x1ee414183908fdb 0x1b8633586e08723 0x2192422c01d03c1)) (q (w 0x1e5c3b68caf1262 0x22c5c18c0090cb 0x15ea43fc9f30386 0x1fea452c6cb0896) (w 0xefa474c0ef01d2 0x22942f443bf894a 0x25846578d88914b 0xf8421249018eda))))) (q (q (q (q (w 0x14141f689038cca 0x24c60458f89098e 0x24de37b85010c41 0x21fe4a0887f11d9) (w 0x51426480ef1f19 0x142c1f985070282 0x219424d887e93e3 0x179c2f2848d0ace)) (q (w 0x29d2432c0230e52 0x32941ea82d116f6 0x159c3b689411296 0x3bc65343d58bca) (w 0x17942838141098e 0x1ca41ea45079ef6 0x3dc442d43d58046 0x21fe19d869310da))) (q (q (w 0x3dec1ea848f12a2 0xbb44a488650bce 0xfc28343d596ce 0x27c40a2850b0922) (w 0x21400744918bce 0x3cf42f2450780f6 0x1db449888ec90cb 0x12347bd8023004a)) (q (w 0x123c3948ee30bca 0xf5443289318bce 0xa544bb48658ebe 0x3dc43618691076a) (w 0x252c49f866b1f12 0x4842468f7b12a2 0x942f385e50922 0x944011876d0426)))) (q (q (q (w 0x254486489308923 0xf54432892d0922 0xf565b382ed1292 0x408400a88771155) (w 0x12460a081470a06 0x1b0e2d085a50af5 0x2292367c6cf1281 0x1242432c5a10b4a)) (q (w 0x3a483c4491908e 0x2192248c49101de 0x24dc24885a1183a 0x252c36786910923) (w 0x84c012876d0fda 0x1b3e128859f0046 0x25423f6c9011325 0xf542d3892d0d9e))) (q (q (w 0x219649d894a8d9f 0xf5443bc5a712a1 0x1294848486590ca 0x1a9c33283e10876) (w 0xa54476808b036e 0x1b0c225843d0daa 0x2d9c17684ff0bd2 0x1ca43af8ee30b3e)) (q (w 0x8c1ea88650d9e 0xed2353c76d004a 0x12543638891150e 0x1db424886970d4e) (w 0x16940118213004a 0x94436783d50b42 0x24b41ea887710ca 0xf565b382ed1292))))))))) (q (q (q (q (q (q (q (q (w 0xf52248c07b04ed 0x199454b46a786fa 0x1b0c38c8d248d87 0xf5439481eb0d4e) (w 0x7ac66a43d58046 0x25243498bee8d4f 0x12341888ca505da 0x27a406383c7143e)) (q (w 0x169c46f80730146 0x11f41678951001e 0x23b42cc8cfd184e 0x1ca43b6894110be) (w 0x6ac0d28b670046 0x1ce12883d50352 0x1e5c068865f1221 0x34601180730c7a))) (q (q (w 0x1cc31e82831325 0x1f4c224802287ab 0x1d3c257836a8893 0x19ec1f0846317c2) (w 0x1db43e98449142e 0x8c039863b0c7a 0x244457784d686d7 0x218421d44498c7a)) (q (w 0xf8425184af09af 0xdac4838a1109f6 0x1cc01180250892 0x34606883d486d7) (w 0x3444ad839112c1 0x1cc31e836b0b4e 0xdae176890e81a3 0x27ac23b812b081d)))) (q (q (q (w 0x14f40468603084e 0xc7431d84ff07c2 0xf8460284268723 0x352c29e808d01fe) (w 0x8c224c63b07ab 0x1cc011839100e6 0x25621c8c0d106d6 0x3441b583910892)) (q (w 0x1fb2068c0730046 0x3dc21b5c0730c7a 0x12342bd86ed0d22 0x27d42f385e51ef6) (w 0xb443e9836b0b4e 0x18ec01180250eda 0xac039899d00e6 0x252467e80d1026e))) (q (q (w 0x250406881370056 0xd2c35c85e881a3 0x19ec7418bcf0ace 0x1cc31d87b90ebe) (w 0x185c51a436b81a2 0x3dec2bd84c71ee2 0x25442d3893f1e56 0x94406880250eda)) (q (w 0x18f44a5836b00e6 0x94409b802b1292 0xf8478b40d180e6 0x946068802303d6) (w 0xdc41888bd50d85 0x18f44ad836b83d6 0xe441b589588723 0x18f4488436b8d4e))))) (q (q (q (q (w 0x1a9c4ce4391921e 0x1cc01180d104a2 0x2f9443087e881a3 0x9461f0853d0c06) (w 0x1c5c1288283120d 0x18ec39483e10c0e 0x946011867b00e6 0xa6227dc7d31405)) (q (w 0x13ec47782d30976 0x19ec12881a907c2 0x1cc31d802309fe 0xaa14cc0d1034a) (w 0xa64128813716a6 0x954068402b8046 0x4ec5f2402b8056 0x218421384770876))) (q (q (w 0x1ca429e808d0c06 0x2674039413b87c2 0xf5417642518056 0x18ec011825106d6) (w 0xe42128c02b00e6 0x112412ac63b0276 0xac06882510356 0xbb214cc02300e6)) (q (w 0x6ac12a82990d4e 0x8c068802b04a2 0x3c6c3c9402380e6 0xae38887291ef2) (w 0x18f44ac40738b32 0x76403940d192b6 0xae0ec802a80e7 0x33541ea81eb05d9)))) (q (q (q (w 0x3c5c039860684a3 0x24d433d83e10cba 0x282039c0230e52 0x1ca433d83e10cba) (w 0x1ce0398599022e 0xcda050c9a3169d 0x1d840508d8d0376 0x3a0478787110e26)) (q (w 0x1cc2c587290cf6 0x1ce03987d11af6 0x7ec3ad82a518d9 0x41345c783cd0676) (w 0x14e4618843a8143 0x9562c589d10d0e 0x12741da80b5043d 0x30bc44f825704a6))) (q (q (w 0x395c2218de310b6 0x1a4c1568f711bba 0x21846478d12816b 0x162c48e87d507c2) (w 0xa6601189210a6a 0xcee3dd8a9d173d 0x183c3c98edf1231 0x39c38b8713175e)) (q (w 0x13640e28b3086d7 0x19bc3438ddd0876 0x218419d892b06d6 0xa641f08d9b1b3a) (w 0x2484492858b0a6a 0xa6603980230e52 0x87a19dc6f920a9 0x216c129889f201e)))))) (q (q (q (q (q (w 0x1b4c2218de3185e 0xdae3498f711bba 0x2d021c8c023128d 0x13c21043cd899e) (w 0x1f5419543d58856 0x954483444992b6 0x30fc21d425599fa 0x28226cc961122e)) (q (w 0x1b2c24685ef0b3e 0x95426c80a18d26 0x1ca43c5866f0d0e 0x14d41f088610ee6) (w 0x11242c58d9b0e26 0x1f5453f890684ab 0x9562c583e104aa 0x10ea195c32b12b5))) (q (q (w 0xf844308cf719a6 0x1ca43c586870a6a 0x162c224cd9b0e26 0x284579896089b3) (w 0x1e2c337832b09b2 0x1c4c29a87730e52 0x21fa050c58b1b36 0x10ec282843d07de)) (q (w 0x7142f88b310b3e 0xdac15788ef0972 0x2843ea908512b6 0x1dcc011876d04aa) (w 0x12fc29a83e110c2 0x10ea050c58b1b36 0x1ca43c58687191e 0x1c4c29a83e110c2)))) (q (q (q (w 0x9561c8858b1b36 0xcae1f08a7f1221 0x3ff226ccb67122d 0x19bc307879304be) (w 0x1ca417484d91bba 0x245a26cc2ad07c2 0xcac26c80b51496 0x1dcc01180250eda)) (q (w 0x366c38b87131b3a 0x254205ac0a10b16 0x2d44a582ad06d6 0xe4405082550f76) (w 0x8c3b687730532 0x142a039c94900e6 0x3d2a050c12107e6 0x74480840b58992))) (q (q (w 0x2434332813a84ab 0xbba09dc0730046 0x19d46ee42998fa2 0x3e4441f82a910b6) (w 0x6ec59841ff83fe 0x218438b833d0876 0x14d41f086651b36 0x4ec2c582ef8e52)) (q (w 0x1c5c361413b80e6 0x2b42195c1eb1b36 0x162c29a86651712 0x1cc1c889410faa) (w 0x8f616d823c86d7 0xe442c587bb0891 0xe9462c444992a2 0x8f43fa8f6d1196))))) (q (q (q (q (w 0xd4c0478ddc89b3 0x1bc44e084d90552 0x8f40ff86230df2 0xcd41dd408f8d26) (w 0x3a406b82f50782 0x1862154c00305ba 0x23c11d829d13da 0xfbc28082a9011f)) (q (w 0x5941098b371442 0x23a154c6931ee2 0x23e3498f7107de 0x27042d6838703fd) (w 0x189c31086f1144a 0xaa408f823d011e 0x252c34981651ee2 0xa64109876d0892))) (q (q (w 0x4ec1b580730722 0x162c195892c811f 0x23e039808f0722 0x141c09dceb70855) (w 0xf846cd886109a2 0x162c047863b0a6a 0x1ca047c0730722 0x8c4be858b05de)) (q (w 0x1c646844023811e 0x2fc447540738e1e 0x1814186408f86d2 0x7d41f5860e83ff) (w 0x26fc1428232847b 0x3c594824717a6 0x8ce38782e305c2 0x27341f1878506e9)))) (q (q (q (w 0x1ca41f0860705da 0x8c32582510bfe 0x3adc202842084a3 0x36744308105001e) (w 0x7d41c8858b0a6a 0x33541f0864b04a2 0x1f4c4ae40238046 0x14a428a41058f96)) (q (w 0x196431a42518b7a 0x14ac51c42998802 0xbbe3528c028553 0x1452195c7dd1c11) (w 0x2b2c27043358e0a 0x12bc35f825886d3 0x7da1b5c243086a 0x15f42f843758cfe))) (q (q (w 0x170c25443918b72 0xf8e22386768777 0x16c21f5c7531a69 0x16c10744498e02) (w 0x2efa254c6310c5e 0x1c2c56b436186c2 0x15fc70b44d98dfe 0x254c011895489f7)) (q (w 0x14a41fd85148a03 0x343400745078b76 0x14a42dd8d3a8a73 0x145438b86388af7) (w 0x1cec7a045b18e7a 0x197e2da84fa8c73 0x57219ac6ff0669 0x1cec1284675825a))))))) (q (q (q (q (q (q (w 0x14a42df8a6884a3 0x1c2461046a78faa 0x15ec3f989da8d73 0x16a434c87a48d8f) (w 0xf362c283cc8d9f 0x101e35784071d4d 0x9965d682650a09 0x1d3e1ab834f1eed)) (q (w 0x1ee639d85bd20e1 0x1e443c9875f0fc9 0x1d8c1b28e988fd3 0x210c02d889c86cb) (w 0x1cf41fe82ee8fdb 0x20fe1ac8cea8fe7 0x304242fc56b0865 0x1394270803b002e))) (q (q (w 0x3f5a432c141028e 0x145243bcb3d192e 0x251243fc70f0e36 0x144aa480d901a) (w 0x214c4698678913f 0x22ae324860c914b 0x1b2a475c355075d 0x69c5c949019b2e)) (q (w 0x1bd4409860a9233 0xd5417c82f503b2 0x940118964923b 0x24ae3348a84924b) (w 0x24c62e685c70875 0x1c843068dd51635 0x14b42fb49358cb6 0x25de2258eb8926f)))) (q (q (q (w 0x18e2289c5130b5d 0x1a1c30746398b7a 0x26fe3af8f149347 0x3ba24e0c5911c69) (w 0x68439d84830912 0x56482d8326939b 0x27b6076905c93a3 0x3b44f8c4c509c1)) (q (w 0x2c4241819a81db 0x16245d440b18a2e 0x1f242de89368907 0x24de64582b28b13) (w 0x27ce3118d270c41 0x2e443188a391745 0x27d639a87210c92 0x17ca501c58d0be5))) (q (q (w 0x6ec4994a118afa 0xa6639e8298942f 0x1fdc26385ab0b0d 0x3bc07980e90aee) (w 0x13346cd4587915a 0x21ac3bc4a1f8b1a 0x24ca435c66f0ed6 0x289625c81c50b26)) (q (w 0x2916296812d1511 0x1fda525c1e105e5 0x1af252ac0eb01e2 0x297631a862f0516) (w 0x27ce44a888913e5 0x2b5a534c0950305 0x1b5253ac6610e42 0x14ec2794a85855e))))) (q (q (q (q (w 0x40dc13a8f769513 0x27fa54ec6271c6e 0xb1c75349ff83ae 0x194c38887650ece) (w 0xb1e3e28dcb0d46 0x35d2284c6f30a11 0x2adc56b4acb8e62 0x7dc0148424956f)) (q (w 0x2b5c303826308a2 0x2bbe34c8bac95a3 0x1f0466e4af3a0ca 0x15043e08f2095eb) (w 0x2ca603a80c2960b 0x1cac38a87830611 0x2d2e2b985e88f07 0x3c225a7c3e115ad))) (q (q (w 0xf8473d4b538fb2 0x2dae0e78c5c96cf 0x23aa5b3cb671551 0x173c6c64b7b855a) (w 0x120424285169707 0x2e266f68d08970b 0x343a5c9c5850875 0x93c1da4b9f8e62)) (q (w 0x13445cf4ba984ae 0x1794232849e973f 0x6d43be449f8bd2 0x2ebe0518d168efb) (w 0xd060c283410319 0x17ba5dfc5b51ced 0x24725efc4a70fae 0x1453b863b07a6)))) (q (q (q (w 0x1c842ff88aa97c3 0x2f962e48d8c9157 0x13da5f7c4012161 0x16348184bf18b0a) (w 0x10ac2568ad89807 0x27ea602c3e517f6 0x92c17c4c218a5e 0x1f1464f4c23849a)) (q (w 0x15c466485e8984f 0x1a163428b1e9857 0x382a58fc44f0875 0x41c0ab4c3187ce) (w 0x30f634c8cce986f 0x2e3a61fc28f048d 0x222442d8cef0eb2 0x326c4f94c41910e))) (q (q (w 0x4c400749f398c6 0x317663d8d1498b3 0x30a2259c4b30875 0x10046884c5f81d6) (w 0xaa419a870107f6 0x1cdc29487c10b7a 0x1bb41338c3e8553 0x2a9a61fc33f0dde)) (q (w 0x17446654aa78e46 0x31ee1578fc098db 0x2e725f2c5cf17c9 0x2c540dc8bb1057e) (w 0x2e6e3908b9a962b 0x8925d8c6911759 0x16e317863100b6 0x1412071c0e3068d)))))) (q (q (q (q (q (w 0x353a112cbad178a 0x31b21a3c65d095e 0x30047134bc58e76 0x19f418742bf857e) (w 0x31b60968e769803 0x11dc4dcc9c31371 0x14cc63649c388f6 0x133428a4c6d8e6e)) (q (w 0xc3a645c7370a4a 0x1c5c53a4c8f8cfe 0x326e29d8aa907c2 0x10e423b8c8b0b39) (w 0x35343bf4c9f889e 0x1e4c36b878e9943 0x1c1438b8dcf0e26 0xafe3e982be8f1f))) (q (q (w 0xe32651cadb0875 0x33ec210438d8e76 0x32962918e1b07c2 0x229e26f88a709c1) (w 0x10ea1c6c7bd0719 0xfb43104ca79b4e 0x18e415187b8995b 0x192c14586348547)) (q (w 0x1af439e84010bfe 0x30d44f9428b8d6e 0x1ade054843a8c73 0x38623dcc73b1925) (w 0x1ee24f9c4bb0cd6 0x1fca3dcc6a90b9a 0x1a843d147f38c8e 0x1ddc2a48bac8d43)))) (q (q (q (w 0x1d4c4d28ab50662 0x324e39d8cde8a93 0x27a22a4c1ab0a91 0x32be06081a1012a) (w 0x32de26881031df9 0x240e03d83ff1205 0x3a666c1151395 0x334e7068cf501b2)) (q (w 0xe222a4c5490bc9 0x9ec8748a4f06ae 0x21cc3a987a3175a 0x161456a4cdd9122) (w 0x31605180c495ab 0xaf460d8b9d1655 0x2cae3b28d10857b 0x2a22658c7c71961))) (q (q (w 0xa3c5674a898e46 0xa3e3af87af1d76 0x14946d98cd319e5 0x4cc70f4cd3899a) (w 0x149e29384f699bf 0x2f405b84990121 0x24a419189148123 0x18d420988aa816f)) (q (w 0x17fc33082270456 0x4b44f540bd8e6a 0xcfc12d82808933 0x2c4c37a883e8503) (w 0x12c62588b289253 0x6dc60d83931985 0x43a413d850e93d7 0x16ac7b889a50d42))))) (q (q (q (q (w 0x1cbc6bb450f8ea6 0x2be657c800e9987 0x2be657c81f5001d 0x268a576c4d315d9) (w 0x1cbc0fa843b07d2 0x16562ca879287d3 0x181a4d1cbeb180d 0x117a5f5c72d1b1a)) (q (w 0x115c6c24c079d2e 0x11c46c2445788ba 0x1cd45e9840507ba 0x2b3222ec5ff0c92) (w 0x9cc362846f0a9a 0x112c1d787a30f42 0xd5455a87531a6a 0x1cb41f08c8e84e7))) (q (q (w 0x1e86257842a88e3 0x110c52747a387b6 0xed41d8877f04e2 0xc22647cda5192e) (w 0xc1439781f51ab6 0x1c9c3dd828e99c3 0x93c3bc4ce38b26 0x2eb2675c357075e)) (q (w 0x83a67ac9a504f6 0x18cc24580530512 0xa260b5819e80a7 0x352a3b9c773136d) (w 0x172463649b78c9a 0x2d260e48b4898db 0x273a19ec7270679 0x1f3430049cf8f9a)))) (q (q (q (w 0x8f6397823c8c03 0x24aa2c4c1d70b11 0xe4c1b2492b863e 0xbbe32382ee86cb) (w 0x2fba1c9c72116a5 0x17344e14b538a52 0x2b562678ad49387 0xe522cac7290b29)) (q (w 0x174c4e643958fa6 0x2fbe1408c3e939b 0x327a4dcc5cd1371 0x17fc4fa4c3f88f2) (w 0xaf60e782bc93eb 0x1422a8c5511225 0x14c44e8405181d2 0x27460428c049227))) (q (q (w 0x301604685430851 0x3c02c9029084d 0x274407380050c76 0xc740ae8fb502be) (w 0x1431d8025011a 0x17c202cc1d70a86 0x30640ab841915d6 0x101400780fb215e)) (q (w 0x75c2a183ed07fa 0x16400284c10ee6 0x34243868b76863b 0x3407d812700e6) (w 0x143b985ff0c76 0x29dc0738a6080e7 0x3c03c842707a6 0x150c31d831d00e6)))))))) (q (q (q (q (q (q (q (w 0x109a02cc059000a 0x41c1f281571832 0x1431d80590106 0x3a02cc1d70a86) (w 0xc4446640738922 0x262a006c073001a 0x404006431d8c7a 0x21413b400d80e6)) (q (w 0x27e4212400d801a 0x2b6444184ad2042 0x440428bfb07b2 0xf4c002863b004a) (w 0x50c2f18b6280e7 0x29dc26084e1088a 0x224404c885084ef 0x16b417383330706))) (q (q (w 0xca41b9819d0ea6 0x24b44a789511296 0x167c09084c1004a 0x14142358cdc8833) (w 0x15b43a984190f3e 0x24b44a7895106e6 0x36406d82770242 0x74c039811b0196)) (q (w 0x29dc26084e1088a 0x136c01288b101ce 0x1644828059001a 0x36c865841880e7) (w 0xc08d827701b2 0x74c5178ae30022 0x11142b3805909b6 0x13040738a7709c2)))) (q (q (q (w 0x254420c8aee8197 0x9dc06c80db2196 0x74c00880030236 0x11142b3805909b6) (w 0x15b4065894b14ee 0x39c2708025129e 0x144ce86130982 0x2d8c23489a681b3)) (q (w 0x3641ec88832042 0x253c309856d0196 0x29dc2708445133a 0x28642608025000a) (w 0x84c00680e700e6 0x944a740738746 0xc2348ae28197 0x3665b18277134e))) (q (q (w 0x3c202829108b5 0x284c0b481e70dfe 0xd2c43581870c16 0x47c19483730dea) (w 0x74c2ff80d90242 0x94496899d18d2 0xf4c03980050c76 0x15b427184450ace)) (q (w 0x1304270800d0196 0x24f2039c059120a 0x1ca06cc91501e6 0x2b74006805910f2) (w 0x40a448e400d800a 0x166002863b01e6 0xf4c26e888b1475 0x97c0c6407386aa))))) (q (q (q (q (w 0xd0212fce970682 0xd0213bc76b1f4a 0x371486d42918f66 0x1c043a089d68653) (w 0xdce4ce80048683 0x31a40f383411b01 0x12e413b829106e6 0x301453685670942)) (q (w 0xf4c1f6859f09be 0x4740a68b63134e 0x18ec2608ae514a2 0x150c012800d000a) (w 0x5365ff80f7011a 0x24e45f0831d1321 0xf4c213840501a2 0x3ec0838a77001e))) (q (q (w 0x18ec07b814d01ce 0x150c012800d000a 0x3460e08bff011a 0x21c407bcbe11281) (w 0x3600680d10196 0x3e92068c0b91259 0x1a3c0dd80e70ace 0xf4c1ee8a7709be)) (q (w 0x1cbc0f580b90c12 0x26742ff863b0982 0x24b40028bff004a 0x3acc4a7400d801a) (w 0x945b183f109be 0x3c42aa90210982 0x84c32288bb1192 0x1400686130d82)))) (q (q (q (w 0xf4c53b80b907a6 0x1ce402d414d8172 0xc5c48b86a3184e 0xf4c720830a80b7) (w 0xc341a58fec8523 0x16c48a8a7701ce 0x19bc0a68291062e 0x36e451e83d30466)) (q (w 0x1cbc0f580b91986 0x12dc002863b004a 0x2d8a02dc5ff001a 0xfb41e98a770406) (w 0x2e600688d90c3a 0xca4163414d920a 0x309c110889c8407 0x1642af89408467))) (q (q (w 0x88c4968025129e 0xa46006814d00b6 0x2c7475985ad04c9 0x9449680f3129e) (w 0x996002863b0982 0x1b0410986451176 0xa444a88613000a 0x1431d81d90466)) (q (w 0x53402d800d096e 0x18ec10189508467 0x8cc56985ff000a 0x16b42824203801a) (w 0x1d4c2a5903f10b6 0xfb41fe894f0876 0x26c2148c4c1004a 0x1f741688ba1044e)))))) (q (q (q (q (q (w 0x16453b894107a6 0x3cc25b8025129e 0x16c49682910412 0x5341198ad30406) (w 0x1b041098645118a 0x89e3098005001a 0x1d4c53b903f0db9 0x3cc1138265129e)) (q (w 0x21ec45d8025125a 0x1b041098645118a 0x16c3098005001a 0x2b4a02dc203029a) (w 0x320a6c67d180e 0x150c43c4203a0d2 0x28bc2cf81bb0be2 0x40fc309800d096e))) (q (q (w 0x15b42b38a770ea6 0xc3a113c4c109be 0x28bc37f8fdf0cde 0x184c002863b044a) (w 0x896260908d0bfe 0x1bfc6b88375061d 0x214c12682168467 0x18c4199826d03f2)) (q (w 0x19bc36b8fed0952 0x302481d894083f3 0x7dc12482590d22 0x1bf411981f90c16) (w 0x8400b82030c8a 0x159c46188930022 0x10cc44a889115c6 0x167c2d588a710b2)))) (q (q (q (w 0x18ec11383d3044a 0x3425b86c1000a 0x40fc02d85ff0c26 0x7e6260908d0ea6) (w 0x16ac45385670655 0x2d42101c4c10b3e 0x80c51782250ada 0x1d4c81f908d03f2)) (q (w 0x184c00684b70982 0x14a0fcc025129e 0x1a942e1822587fa 0xf746004227896e) (w 0x16042dc87488467 0x29da132c4b704b3 0x33e00180cf15c6 0x213c853833301a5))) (q (q (w 0x224c46a86fd019e 0x225442e885b1122 0x184c00686c11282 0x1d4c81f908d0a96) (w 0x150c72740d38982 0x28bc10180d28523 0x184c00684b70a96 0x13048468753207e)) (q (w 0x10ec352822481a7 0x1431d8a2f0b3e 0x40fc309800d096e 0x896260908d0ea6) (w 0x42847ef82570a1d 0x32c84680d3044a 0x7e4174872f0466 0x184c00686c10982))))) (q (q (q (q (w 0x34b466d40d380b6 0x10bc2b690a11fbe 0x89c21d41f98982 0x16c00680050c76) (w 0x1cbc2c8814c844b 0x12dc11283dd0466 0x2d9202dc05b001a 0x16c4a887c50eca)) (q (w 0x229a02dc00d01a6 0xa42069d03f211a 0x229c28285670b3e 0x246c46c908d07da) (w 0x25243a98641207e 0x940028905129e 0x16c00684b70982 0xcbc5d2414d8a96))) (q (q (w 0xa346048ceb0742 0x1d4c0ce819b0706 0x1bf406790a68337 0x2d8c30b86151812) (w 0x250402c819b023a 0x16e40dd816d0656 0x252400684b7000a 0x152c260908d1122)) (q (w 0x253c2c08753207e 0x16c4a8814d004a 0x343e28264819f 0x302c48740cf819e) (w 0x159c148414d8c82 0x2e943a790cc8337 0x2244066869f10b2 0x8963cc8bac819b)))) (q (q (q (w 0xb4443c80f71259 0x254207bcad303d6 0x2542113c00d0f8a 0x18ec1a380cf1042) (w 0x8ce113800d000a 0x17040d38a5f0f61 0x250421d88ed0d52 0x99600680cf12a2)) (q (w 0x245c21d85c10dc1 0xb4416980f704ca 0x33c0068233052a 0x3de48d82270196) (w 0xa9a113c2d316d9 0x33441b423386ae 0x10ec11388ed0466 0x24b40dd81eb15a6))) (q (q (w 0x423406784b700b2 0x1b040fc8753207e 0x16606584c1001a 0xb441018bb10459) (w 0x2522066c4b70fba 0x246c066894100b2 0x1d4c81f800d00b6 0x241426080cb211a)) (q (w 0x19044a4405981ee 0x16c0028059019b 0x10ec2b388e080b3 0x1f7c1e983dd09be) (w 0x8941f688d921a2 0x16c00684c10a0a 0x1642a180cb019e 0x12dc0cd40f7800a))))))) (q (w 0x66e2cf8059001a 0x3d5c3a98a950fbd 0x1e42078461114e 0xf4c30e90d11cfa) (w 0x7e407b819b09be 0x1b0431d84c109fe 0x32c02d800d096e 0x3de00280590a86)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,66527433515093),(3,69827377356839),(5,1040455223477985427),(6,1080987613747929173),(9,88253540411941717050294276),(13,1013431976714248337),(15,4169432591649823129647),(17,139102516093015),(18,16979255381),(21,626468994877572400713565511733),(30,727940178934465571109608914953),(40,29139474259987),(41,589329584920774334878307631272),(44,1013393487162957909),(45,1040455217101594709),(54,120960574496916),(57,70122309606510825361022997),(71,9445872497403442348197),(72,5435965562736259462538561948024836),(76,572024230469156911),(77,37783101322570959925256240),(80,463922444504342535),(85,14905541237437054328885),(88,549710667369788644338594611334),(89,9445746395516713402528),(90,51682885181459),(91,9298280511169976664088),(92,8301796025627084251221),(94,1121523313224786057),(97,7674566190327542120583),(98,7674638256168252833927),(101,8322211925),(102,126451958226985),(103,1013430320802488405),(104,127006747729972),(105,314474553411769481620798218322),(108,9297969744653746610197),(111,9187550532977523703905),(112,12081062043),(113,5152356035465265054679993249333403),(114,968371786755506323),(118,50583239565331),(123,1013376443524767829),(124,3099287203109908037636),(127,14295441555),(130,1157564208629350464),(140,117110136283270),(145,77682782190776389461254313),(154,963853893275631753),(157,8560302679978654859400),(164,83569393803297),(165,16711884896),(166,5192893615155299844362989327425560),(167,37782068160772245918105604),(169,14905541204448148529184),(178,4058752127208035393543),(184,1126021967399051411),(185,51683154124822),(190,77380144799411771899764896),(192,66800826099900788803485832),(200,1004423675800354956),(205,8301579820957254213717),(209,1116994423688986677),(216,8302034753247485034656),(234,140754200477921),(241,10805051408),(247,101167217877125),(252,563011532180086869),(255,73753219640495810817704084),(258,9408965512753275568303),(264,126455716831366),(274,38388006931717495716503634),(276,5192923329041194570895914067009712),(279,31133160660864922755940356),(281,562985690569318417),(286,1062973771169046661),(288,220455974060076),(296,1148541614467727558),(298,1013431976714764433),(300,140752589643984),(303,623988277804270927761212965012),(313,4686036000755103023157),(315,623994324093756124721187127444),(318,32989308690452),(320,12819341489),(321,139104395894977),(324,999903583431557262),(325,1144046262788219086),(327,77380661434359821083853020),(329,69825095983126),(332,1040455773166313638),(337,140204712927447),(339,292766964148019217),(340,9408961005856053010647),(348,252569087675446006927650267140),(350,990898032773046412),(351,139104395731121),(352,1085469776657350801),(363,9445881489759759958176),(367,4648867771589668995111),(371,563017031214342189),(373,623994323909180582197724250245),(374,1139537711398584407),(375,1108018014988132550),(381,4612100396326712680473),(382,572019281995980887),(385,117112150016204),(386,846777897163456660),(391,1099010816069132484),(397,1085463728806428817),(410,1103503968993730758),(411,9335137992517053178016),(412,288265014660677676),(413,468430990323638319),(414,139103792021709),(417,851279296895164548),(418,37783101318059662709833774),(419,140753663271088),(420,132504305901737),(432,1085473625753428145),(433,9335178535360133824685),(434,1139516821147631763),(436,414377898989232148),(437,76775681921134051743604901),(438,4685909891720541315093),(445,1116994422614433833),(448,1135012671898681519),(453,174830805057599),(454,1148557007630491841),(455,12953575550),(456,8302021240249244057760),(457,1121531563320475841),(458,139104395731132),(462,1148539963320828054),(468,1139531663681945745),(470,391835709717291015),(477,8302025743848468381841),(479,932341890627543176),(480,88253983147315782721110020),(486,17114554581),(490,1044953874766004359),(491,10805780496),(495,8560262142083711697029),(497,1639371844329447468),(500,9335070434673412186245),(501,572025879401078837),(515,9408884439714182652111),(518,8560329705974398263431),(537,224306412503116),(544,572024227247915055),(548,134702926627003),(553,9187586561773535666329),(555,136904701485197),(558,136904701485191),(561,76473450484245892672528553),(566,38387453479846891496267846),(568,132506655039661),(569,136901614182424),(570,14765711573),(574,990909028627644563),(577,9445746394417000456352),(579,102266461036689),(587,563003284902903825),(588,7969961819877632319624),(591,101553901355201108105232400),(596,74357719601440902301991080),(600,923325894273106055),(601,1085491219885859022),(606,7121289988698641997972),(613,14351972260597132320786),(619,9335025395928359600324),(620,9298271534214540787908),(630,1099008066954477764),(632,72845455256526777146785932),(634,990910679573102740),(637,9445872500154973249752),(638,9261364524272049627284),(640,9335016377178527531072),(643,1108009217821393103),(644,67625804152854),(648,52896740328292604724740232),(649,3542202753600629358668),(651,999917878962077846),(654,140202229817479),(656,1139534415213011092),(659,604181237950603191449312477208),(668,8560262142083242016902),(676,38388006895683750760710169),(680,73752777004186639807741976),(681,53332421533776),(682,1842018978516606982),(686,4649007398023202455628),(688,628941247698974383220416757902),(689,127008694296791),(701,1153045214095073440),(707,8214690355266556165292223898001429),(708,9408852905719489896601),(714,9335178530960543686844),(728,71939609662750368669941926),(729,1148553160883421371),(746,4169459613796068098093),(766,26106183779),(768,1139547610023633084),(769,117111948386457),(773,129757942939812),(776,1148557009107034335),(780,4685981960860726730799),(786,3837386691973973352455),(788,140204444541135),(789,1148555360443424943),(790,508960090381033489),(793,1071984270166769830),(795,1126006022332702901),(796,21103786617748996635670169237431427104),(807,1148554810352263394),(811,131406270963909),(815,9445872500154771898583),(822,619044377583625476291826188443),(826,7969961814928219381896),(833,1108018014988288207),(834,9445818460806594298029),(838,1139541011611467950),(848,110621398517234025747955790),(851,139103322169537),(853,1153061708514443439),(858,65287897906426778783719557),(859,119860458823823),(860,1130522268155822230),(861,5172633493308612027649046307143830),(865,124259109511332),(867,9445746393866840514580),(871,572019281593229374),(877,33854018585804027250196524),(882,9445818464106941382829),(897,15089828488003660734473),(914,1134960438250479636),(928,9224371956932157210771),(931,932333093527847048),(934,1153058409375531192),(942,4686035998007800537120),(949,138554573168781),(951,12953329760),(958,122060555886739),(961,9482766002593493065876),(966,1148557009912398040),(967,626470506219363903182596628668),(968,1153060608667254972),(970,382838957635182617),(973,88253540411943916274876420),(976,8892375597402568556680),(977,8892375597403105501320),(980,1112523263144820949),(984,1153061708313116862),(988,1148557009375387855),(1007,9371981909726180876393),(1012,5132063721736688662495436910100668),(1013,213856219611140),(1014,140203907670151),(1015,6641512482404785905749),(1016,218254266122244),(1017,132506655056079),(1018,213858904293420),(1019,222652312633348),(1020,3318039),(1021,224851335888900),(1022,563017029805252677),(1023,1112492474403037332),(1024,70124929399977854955749424),(1025,3252489),(1026,3318025),(1027,144128933447737351),(1028,3318029),(1029,3186959),(1030,16980295892),(1031,1099010815397568681),(1032,77077913330979720920457388),(1033,1067421839351357493),(1035,3252503),(1036,76473118397796776538341508),(1037,571992889958408224),(1038,3350807),(1039,14905541204448148553760),(1042,3318043),(1043,3350811),(1046,3318049),(1047,633902378359595182179548192902),(1049,3219749),(1050,3252517),(1053,3350821),(1054,3186983),(1055,562979093835259945),(1056,3252519),(1057,140203907670214),(1058,1315075283132653589),(1059,3350823),(1060,216057927548972),(1061,468400752277233669),(1062,217707194990636),(1064,222105241501740),(1065,224854020571180),(1071,15053106167432971141196),(1072,1139531116745236676),(1073,490941842641690628),(1074,27808430148951556166459412),(1076,3350845),(1080,83568588398613),(1082,3350847),(1083,2535529008627654552108231844962350),(1084,98966247743509),(1085,3219781),(1086,3252549),(1087,999917878962077875),(1088,3318085),(1090,3187015),(1092,3252551),(1094,3318087),(1096,222657145061452),(1098,217709342736460),(1099,27381252195),(1100,1139538264241578153),(1101,1148557008704381135),(1102,140203907670182),(1103,7896071221203576725568),(1104,3318097),(1105,74357830281905344559308966),(1106,4575283464424686731308),(1109,136904701411492),(1110,3318109),(1113,9371594577066536214561),(1114,3318111),(1115,1315075283132653581),(1118,9003002018649833898118),(1119,18135842856281025699545094),(1120,132506251894917),(1123,140202833862860),(1128,141304224751680),(1134,77380661380308375593943209),(1135,95119098388615),(1137,4169432557562009690129),(1138,7047444454062500708488),(1140,1842001386330562566),(1141,562985691710398512),(1152,2292179711696996144672912345350188),(1153,959381083732123783),(1156,119305065365528),(1161,614083246332713362876699689108),(1164,292766963879583761),(1166,8560172024452035813396),(1170,1139533859148005463),(1172,4612194960922965811241),(1173,9187564022331767816328),(1175,238713322386694149),(1176,140202699579596),(1177,1013430876867526816),(1178,75264524619575474135564420),(1179,19344953156848290564997136),(1181,140204713058517),(1183,572010484829118496),(1211,4021822604766240997454),(1229,463924093772251215),(1230,131956831363177),(1231,1139548160517644476),(1232,382835107532316694),(1233,1080969473349263401),(1234,69827377741886),(1235,51682885672982),(1236,779213455983067284),(1237,563009333223923780),(1238,69825297276990),(1239,9335151509363718848605),(1241,10268852361),(1242,38386973832974677137629204),(1243,127007888580741),(1244,77380661366789332052598982),(1245,9224227824150016016556),(1246,1067415241476603952),(1247,140204713058492),(1248,1013431976446238880),(1249,9445881502405955821775),(1250,4538191810746502094868),(1251,38387564205351728073662512),(1252,51682885394454),(1253,117107988676740),(1254,9408807865323961450646),(1255,1139547610023633044),(1257,1121515067759722629),(1258,1148536666665402521),(1260,10268893316),(1261,123709488226454),(1262,9002984002601855647877),(1263,833250051756654632),(1264,828761848916770969),(1265,6789122479188201341063),(1266,382845004546236437),(1267,139103053717710),(1268,12953575596),(1269,869292044929081486),(1270,1787975784867209222),(1271,9371508992729892266037),(1272,50583239294995),(1273,1153054011731288209),(1274,75264487748621270187884710),(1275,1148557007965921461),(1277,1139547611097399511),(1278,139102718173331),(1279,77077323035185857238147225),(1280,4169450606599229415441),(1281,9445746397715736731808),(1282,4464621033075656753200),(1283,999917325045055623),(1284,1153058408301527209),(1285,8560262142083242074247),(1286,128105990062120),(1287,292763115857379348),(1288,77379554490088964776173728),(1289,1099008066618687657),(1290,106115288473640),(1291,123709823836368),(1292,101709120864280),(1293,9076843046387410722982),(1294,1040450275608510614),(1295,15101255893),(1296,572017632124526614),(1297,118210855846020),(1298,139103322169489),(1299,1139529467276443853),(1300,139100905013300),(1301,14631444625),(1302,123709487784071),(1303,30831076793430702073430092),(1304,9408979022453518598337),(1305,508966138500735024),(1306,572010484829143110),(1307,14905478154053499658272),(1308,9408961008055076266200),(1309,563009333223759925),(1311,118761551667348),(1312,999883789940473998),(1313,9445818456959310561440),(1314,123709488152729),(1315,96113661366432238636785710),(1316,1153060609002799292),(1317,88253798679875045894193156),(1318,4686017992406457778224),(1319,3320765255823988736044),(1321,139100570427539),(1322,1824004580007124998),(1323,7305658333200229924999),(1324,9445881489759491457177),(1325,1153060609606779061),(1326,628947897750361596845895565510),(1328,972861642084778119),(1329,1139529467276443796),(1330,121510666346702),(1331,14832804046),(1332,6936754982421592703121),(1333,101715093651496),(1334,1044953874564694152),(1335,105015844151461),(1336,15089828479207433445385),(1337,1153060607593439420),(1338,9298280541413392875716),(1340,1108004270019068039),(1341,118761551667347),(1342,10402971780),(1343,120960574849177),(1344,9445854497302006636713),(1345,9445881518900375175340),(1346,4169450606598088368145),(1347,1819489987679658030),(1348,1121517267790217412),(1349,69825498669118),(1350,1153058410314866857),(1351,8744603462786767601812),(1352,16980353230),(1353,46733808001044),(1355,127558517170340),(1356,140204712566880),(1357,77379554463061318557016224),(1358,1416267481563174159102674012708660366977482796),(1359,8892199939422498898056),(1360,17114587340),(1361,604184865207704409450334044293),(1362,120960776315013),(1363,1153058410315260117),(1364,118761551708308),(1365,117108257235078),(1366,99515802632324),(1367,563003285440167968),(1368,1153058409375523029),(1369,1148550411634450625),(1370,69827377725500),(1371,76171329727821077353734340),(1372,1099005867595538637),(1373,136901614051380),(1374,136901613223960),(1375,136905708208312),(1376,25692699171557777468342276),(1377,10268876934),(1378,7969822190145161461893),(1379,4686035998007666155573),(1380,1153061708514320556),(1381,8117553797861740028052),(1382,33854018585810625662386222),(1383,9445881522749001547998),(1384,41875631369449485897393687779014410405),(1385,16174915748),(1386,137453853434069),(1387,76171329727821077353693380),(1389,16980336855),(1391,16980091054),(1392,8818584112559427944598),(1393,405366852517666820),(1395,1783487578738401321),(1396,69827377856604),(1397,122601385640006),(1398,76473634987712128990503090),(1400,136905708282040),(1401,4686036006805034360880),(1402,1148554809278431448),(1403,68010268698603397404262560),(1404,8560307180827153940614),(1405,963839046244278292),(1406,7895769466833128038425),(1407,495453140528291910),(1408,382851601616109593),(1409,4612122903329531928601),(1410,1148554809278431392),(1411,1153058410315186389),(1412,4612194960922965778464),(1413,37783101264002721608179737),(1414,16711884884),(1415,4132561606655657492524),(1416,140204578291884),(1417,563017031214440493),(1418,140753663172792),(1419,508960090515308561),(1420,130300517498972),(1421,1121526065158439108),(1422,414377898519330836),(1423,121510666313934),(1424,572010484829167686),(1425,4132561614353581309996),(1426,436871705521209361),(1427,81919790981188),(1428,936836693155217543),(1429,633902378211994207992644591822),(1430,8744680032226770059404),(1431,414377898519330841),(1432,1013430876934627488),(1433,8560307184677793996933),(1434,563009333223923732),(1435,4058752127208035762198),(1436,12685058222),(1437,68725651431484),(1438,563000536661000252),(1439,77380587498732848476881044),(1440,140202498285778),(1441,9003056067342383816868),(1442,382843355278901268),(1443,382835108740366361),(1444,990895282383364229),(1445,563003285104599072),(1446,1153054010859258016),(1447,76171329727821077353767116),(1448,108308070047826),(1449,1085494518890553540),(1450,563003286044188704),(1451,9408965512754617868478),(1452,1148553160883396798),(1453,14905541230836763238432),(1454,727940178934488086356751859717),(1455,508960090515693600),(1456,572019281593229344),(1459,70125667490454022611173508),(1460,508942496047636512),(1461,7637821338010592051336),(1463,1148544912465641617),(1464,7674638263316085088398),(1465,563000534983155732),(1466,9371909852130196578344),(1467,945853788350218387),(1468,136902151184436),(1469,4612194960923569856553),(1470,79172421296209),(1471,1153058410180321382),(1472,999919526551486614),(1473,1004422578101199045),(1474,1076479072627450006),(1475,609139345669368582630597296297),(1476,74357498236005667501834391),(1477,999903581149773966),(1478,990912327162527892),(1479,572024230469492830),(1480,136904701427878),(1481,121510330745036),(1482,8117414164280642797713),(1483,9076811514592278274246),(1484,139103322218702),(1485,140754200355000),(1486,12953559214),(1487,972894630655205523),(1489,1144046262788087982),(1491,238718270792957957),(1492,59927746158624),(1493,9445872500154570481824),(1494,69827377872990),(1495,52292129844532700326723719),(1497,77380144799408473029337248),(1498,9445746394416664912032),(1499,9445746396066469306528),(1500,972878685320454277),(1501,1040455223410622617),(1502,136904701575352),(1503,9076811514592278274198),(1504,9002857885867424759941),(1505,1126004373065261234),(1506,140203907539137),(1507,9445881507353825239200),(1508,563009331411722260),(1509,95668787273879),(1510,105014636109975),(1511,1153060609606951100),(1512,70126184012817578937352326),(1513,9076843046387410083975),(1514,1022420481855627428),(1515,4575080795294830805029),(1516,1022418282630906004),(1517,9445872510601608790190),(1518,9408852906269715513494),(1519,75264524615086170844102863),(1521,936845490254913671),(1522,122609976647877),(1523,8560329700476370092167),(1524,4685981960860727042096),(1525,8707908162163903733966),(1526,8117414159882596286597),(1527,9445818460806795747517),(1528,9002997515050207035540),(1529,1071978770998018193),(1530,127008492937429),(1531,8892371098751481217159),(1532,6494006103054195196039),(1534,9445746397716005191873),(1537,1013431976244936864),(1540,69827377872958),(1542,77380144655275690485457056),(1543,1130537662727880868),(1544,3136320334185749331972),(1545,140754468946125),(1546,382843355748802580),(1547,31131979875570177766735876),(1549,106115355779217),(1550,1837530776884428881),(1551,123315119582654135588864081),(1552,139104932995287),(1553,29140346839060),(1554,14429888659),(1555,77077913376038260135559344),(1556,387322213545590788),(1557,563003285440143392),(1558,12953329680),(1559,4575283472122610548780),(1560,1013428677710028948),(1561,53332421550148),(1562,572010485097603104),(1563,7969714099905612546181),(1564,1148557009375387838),(1565,140204712845505),(1566,2576175538829833489089161882615852),(1567,76171514123198172359172303),(1568,98834371735454046510235724),(1569,684600475848933441),(1570,67623992074276),(1571,7969930302377627287687),(1572,1148538315932745878),(1573,1148536666665402575),(1574,122609976590540),(1575,14967038156),(1576,936845490254913669),(1577,9408979023552426025150),(1578,1121466133787828321),(1579,1067415241476603984),(1580,118207634522244),(1581,3136216737647807332357),(1582,1040453574210543748),(1583,25995041180809694357274628),(1584,1121528813467713696),(1585,508960089911697440),(1586,4685981960860727042128),(1587,122060287959175),(1589,1099005315826131108),(1590,136903896260761),(1591,1139531666433941652),(1592,972895730905170070),(1593,68725651243067),(1594,9408965508355497582782),(1595,114361021644945),(1596,4169432591651031081001),(1597,4169432557562143907857),(1598,69827176046639),(1599,3763397025106856566790),(1600,9408979022453853921468),(1601,81915763957768),(1602,8191286718314249896081),(1603,1153061705292939440),(1604,161083554308100),(1605,1121518367436087494),(1606,3542180230654153293840),(1607,309512818435974972918651650080),(1608,1108007568553975958),(1609,9408924967162288283820),(1610,68725651152941),(1611,68725651284027),(1612,382828510462550021),(1613,9298280541412520460436),(1614,1135029716073300092),(1616,8560172045896539406396),(1617,139102651007180),(1618,9335097456271780651216),(1619,139102852333713),(1620,96114288681857373589422126),(1621,9445746396616225030304),(1622,896276805966422114),(1623,549703714607479820272136208520),(1624,9408924972110560370878),(1625,15973802199),(1626,140203907670231),(1627,14765695123),(1628,572024229395554336),(1629,572025876515348512),(1630,14967038078),(1631,414377896640176147),(1632,127008023158934),(1633,1085495068713197741),(1634,69826370846779),(1635,141304223629408),(1636,68725181653069),(1637,1148553161084747969),(1638,14295408774),(1639,37782363340203724858834988),(1640,563000534983155748),(1641,1121518367771648213),(1642,15503892644),(1643,567488191557648428),(1644,9408947493957323702462),(1646,38388006882170751916015677),(1647,9076798001593970188423),(1648,846777897163325574),(1649,1148557009711014110),(1650,8560329700476840444040),(1651,16175022289),(1652,292756517445337105),(1654,1824027674583752780),(1655,1783495277937418316),(1656,2804215871770080878596),(1657,1121517267924459668),(1658,69827377741871),(1660,138544975421525),(1661,119861197504711),(1662,140204712829121),(1663,1044953874564259973),(1664,562985690770808864),(1665,1108004270019068111),(1666,8560262145932203794567),(1667,8560262141533486194824),(1669,8560293671679284527240),(1670,1044953874766020741),(1676,8117490733720645304465),(1678,9445881521099734130863),(1679,6493974569610130817159),(1680,1148554810352271576),(1681,1144046262788169902),(1684,200665972908036),(1685,4132561606656395673604),(1687,8264704341708907126809),(1688,130300517253180),(1689,1148538315999994054),(1690,563017030878896181),(1692,14905541230836763295776),(1694,1153045214162182304),(1695,572025879736934494),(1696,1035950524204638342),(1697,9187451443338951557268),(1698,84122438541444),(1699,1153027620096901289),(1700,7969822201690503454853),(1704,118207768879236),(1705,1148557008704118973),(1706,9335174032858675683512),(1708,106115020243097),(1710,689131017068421254),(1711,7969822190145161461895),(1712,972878684850626695),(1714,84122774061188),(1715,118761685311583),(1716,117112082473108),(1717,77380661434358719827263676),(1718,6789122479188067106948),(1719,1044942874816946247),(1720,135805256892580),(1721,103916332499109),(1725,140754468642997),(1726,139102516609205),(1727,572007736318550042),(1729,6789122479188201316485),(1730,136905037242564),(1731,120960574726297),(1736,572019281391935567),(1737,16711868600),(1739,34156250045217882449068076),(1740,7121298999747664085137),(1741,123709823819986),(1742,123709823819924),(1744,9445818463007429894320),(1745,12147925126),(1746,563000535318634528),(1747,16980222097),(1748,9445818456959444770976),(1749,52232909922324),(1750,68726725247027),(1751,1153054010859249824),(1752,132506252402881),(1756,127558516908165),(1758,990910679573217428),(1759,9445818456959444811991),(1762,1148545463832297679),(1768,1153060609606951132),(1769,9445881516150522241214),(1772,436871705521192977),(1774,4686017992406793510960),(1778,1787953244006555652),(1780,8560253137630484283478),(1781,129757943079076),(1783,66498889919009148279898245),(1785,77078356174465470442569943),(1787,1148557009375518910),(1789,1148554810553671896),(1792,436884902143926289),(1793,140204444623064),(1794,140754200477912),(1795,140754200355032),(1799,136904701567144),(1800,9076798001593970114695),(1801,9187577559523157352663),(1802,1139543212446990500),(1805,139102651064525),(1806,508960090515251217),(1808,77681453772958617790742664),(1810,8892375597402702774408),(1812,118761685901447),(1814,9445881521099398504638),(1815,15101255815),(1816,15101239444),(1819,572025879736934462),(1825,9003002018649833898131),(1826,1148554809747972277),(1827,118761551200403),(1830,9445872495206566863053),(1832,1013431976446263501),(1833,1135039063399170237),(1834,9224385468831423414426),(1835,4169459613797343305769),(1836,127008022667411),(1837,7674768869354546274440),(1838,8892253978219376681096),(1841,140204713058485),(1842,9445881516150992003248),(1845,122602056712224),(1850,1108005919353659542),(1851,9076798003793396162710),(1852,508960088569397265),(1853,8560239617486827618436),(1854,8892375602351109079176),(1855,7969822190145161576583),(1857,140204713058524),(1859,9335065929974743187652),(1860,9335178535360133562461),(1867,98967322140813),(1869,140199880671404),(1870,1148550408278778001),(1876,1837528577726980174),(1878,88859885128367218314510342),(1880,563003285440069692),(1882,123709689569486),(1883,15101280465),(1886,563017029805056045),(1889,17114325164),(1890,563000534513369133),(1893,972878684850651272),(1894,129757941899301),(1895,436900846270357521),(1901,14430150804),(1902,563012080190726176),(1905,626473226744648405331644784657),(1907,77078208587000982171091128),(1909,4686036006804967399511),(1910,572025879535558743),(1912,563003285574426644),(1916,14295908505),(1918,120960574963860),(1920,1148554809748136129),(1921,8744801644812892143752),(1922,73753035303674857689481352),(1926,1153054010859290777),(1927,1139548160853287132),(1931,139104395755684),(1932,81917643235364),(1935,9261364524271848161428),(1943,122609573044256),(1944,436884902009765913),(1946,4612122914324513988628),(1947,633902075796053850299794063534),(1951,3837386660635610390535),(1953,77380144848956864553394321),(1956,9445818456959444811989),(1967,65289927187903518518485139),(1970,9445818456959444689056),(1971,508963937866604583),(1974,18135842874295424141901830),(1979,38386900045993434027507756),(1980,1022438075987951764),(1981,53332622811168),(1984,572025878327337013),(1986,68723436593188),(1992,2140029502325107515398),(1994,572010485164728352),(1996,572017632325853246),(1997,495453140528029734),(1999,140202699604172),(2001,292763115857453076),(2006,563003285440184340),(2007,572025878663061566),(2009,459421593857802316),(2011,4685981958661636489264),(2012,1099010816069091524),(2013,382835107062530056),(2017,73753182904654541010337960),(2018,549493036447842323),(2020,76774980796219570276008071),(2021,7969682573058617966726),(2022,3579051192005664382998),(2024,31131795439656287464644612),(2025,4612122914324849532953),(2026,38386973868998523199995908),(2030,436884902143983641),(2031,68726725238869),(2032,999917878962077849),(2038,69827377856572),(2039,1139546509908025497),(2040,50583374045252),(2041,162179173105668),(2042,2576175538225075449395465706487852),(2044,572010485164728400),(2048,572024229798355023),(2049,68725584339012),(2051,27203967257159742552965124),(2053,69826370871355),(2056,8302034753247350358161),(2057,27203967239144244062134293),(2058,3837206520499544596488),(2059,490945691066671136),(2060,16980304085),(2063,15053106176229332729888),(2064,1842020078028251140),(2065,68726724976693),(2075,4612235519711716900941),(2076,1010196855158192875277879296077),(2077,1819524072808636460),(2079,563017029469773901),(2085,554003234286264358),(2086,4685981958661636603942),(2087,4575080794195117850668),(2089,2140029502325107499012),(2090,468430992672546863),(2091,563017030140862524),(2095,391835709247488007),(2096,3837242549296160636935),(2098,508963938873499696),(2099,2231322579063310783879495375011844),(2101,1837538475210555468),(2106,4612176961917619044372),(2108,123616465476733266517180420),(2109,4612194982365254754352),(2114,1157564200911634496),(2116,441403896880578610),(2117,572025878461669447),(2118,572025877991931983),(2119,123710025187532),(2124,3837206520499544596516),(2135,15101305038),(2144,4021858607171692167176),(2146,626471413061253009550160543838),(2152,1085491218543575193),(2156,572019281391763503),(2159,37480242588286357860892692),(2162,722988416932649641539545645060),(2163,5922721114836959459402475278508036)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2598907 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x34a05cc0b900b1 0x5343e287df0ea6 0x1304002859f0336 0x2e44918059026e) (w 0x1b040fc805b01ee 0x28ba02dc0cb001a 0x137c21d857508c2 0xfb486883d307ba)) (q (w 0x13040fc805b0a0a 0x32c067800d0d82 0x18c2006c0f700b2 0x1ce43888b1104fe) (w 0x16e7d986fc80b3 0x236c21985ab0d41 0xf7421d40b9a0d6 0x33e5a987f30ac6))) (q (q (w 0x3de3aa854d0ef5 0xff43598d230841 0x25520a6c65501be 0x66e4ae8953001a) (w 0x192c101c3e50c19 0x17fc3258a1a844f 0x102c177422d8e7a 0x133c007843b15ae)) (q (w 0x13d427c8b9f08b2 0x25c25842658bfe 0x2e7404a8188851b 0x390a148c39713d2) (w 0x196c70942958206 0x940118966858f 0xc5e45286ca85df 0x32aa18ecdab0a25)))) (q (q (q (w 0x26243e685370b26 0x25cc012896705de 0x5fe0bf86008653 0x1f347268329139e) (w 0x259c17789890a6e 0x17e2194c973004a 0x164c3e6832902fe 0x259c17789890a6e)) (q (w 0x26244e78973004a 0x25cc01282ef12ce 0x6ec56d8af682ff 0x10ea194c17f0b26) (w 0x5fc19485bb0b6a 0xcae2df817e8653 0xca419581bb1381 0xca4294817e8653))) (q (q (w 0xca6234908a82ff 0xcae23384651759 0x189a197c8690865 0x203213dc27504f6) (w 0xd0627f83338046 0xdce2e581b51701 0x7521bac5b91421 0x30da1d0c7c10e6e)) (q (w 0x1f040ea43f18106 0x2e2457041d58e66 0x103e54d8e7c8817 0x33ea20cc63f17d1) (w 0x5b472a445b9382 0x133c2be8d9a88cf 0x11ae0d488fc88d3 0xb443e3839b11b9))))) (q (q (q (q (w 0x12862d3904c8923 0x12c63b285cb0f5d 0x276226ec1dd0ff5 0x161477e450f9772) (w 0x33541f08ad08a9b 0x12a22afc72d0bfe 0x14c473f45bb8c8e 0xeb42aa45e3825e)) (q (w 0x13040d5843309c2 0x51a2aac5a10b4a 0x2d2a300c1410e06 0x16942d08433183a) (w 0x169c67a4615a03e 0x18766668eda8c2f 0x2aba313c7c51e91 0xb3416046458356))) (q (q (w 0xb360dd8bb48583 0xb1a32ac7010f55 0x2247e542c78e42 0x2a5a044c5170806) (w 0x100e38b8e7b0052 0x3d0a359c5711fe1 0x19dc7ef46dd8cfe 0x13c2370c8d30866)) (q (w 0xe1c3fa44f1812a 0x12fc57587b48e07 0x1a2c5f547498e26 0x1d3e3af87e68d17) (w 0x1ad2044c5310111 0x1c1c3c946b5820e 0x1dce64785e88e0f 0x15cc2f084430eed)))) (q (q (q (w 0xb5425d8be28bc3 0x157e325855e8f33 0x1c043b4880f170d 0x20461b47698bfe) (w 0x2eec0968c5d064e 0x10e621c8b2a8f67 0x24da22dc52908b5 0x1f7e36586d3049e)) (q (w 0x1f641e58361079d 0x1ec414086ea86c3 0x10ec2e086a9094e 0x19ec5e7857f0b1e) (w 0x5f21e5c75f1e1e 0x17fc2dd417d8b82 0x25ca2ddc7390d46 0xdc449645c19bee))) (q (q (w 0x1fce22287fc86e3 0x1ff62ff86471985 0x203e39c87650f5d 0x2f0a410c5851719) (w 0x27a4144483785ca 0x357a427cc1b0592 0x49c5bb485980f2 0x2ee442c800f01f6)) (q (w 0x6fc55f870d0e1e 0xd8242cc5470642 0xc543ec8c0d13d2 0x10e21b0c92d1296) (w 0x1cdc702485b8b8e 0x1c96012872490bb 0x4544ee486b81e6 0x24ac1438d729107)))))) (q (q (q (q (q (w 0xcfc5f7841f153e 0xb4450483cf07a2 0xcfe33387d9063e 0xe521e7c0f31e69) (w 0x250c57e894f06ee 0x2a5c0188934883f 0x14ec33383e11552 0x107c553870b0e1a)) (q (w 0x252c19f87d905d2 0x14bc1c9433f86c2 0xcfe4a5833f0e6e 0x27a41cb867f1e6d) (w 0xcfc4824361876e 0xbc410b433f90b2 0x15645da80b2872f 0x52c25b8c610bf2))) (q (q (w 0xcfc3ec8947076f 0x3a19fc1b91296 0x16e4233441f9c5e 0x324438780e488cf) (w 0x396098810302d2 0x2a9437f8d0314cd 0x319c072800f1106 0x288a072c523099a)) (q (w 0x5c63b285c702e2 0x34aa387c35118e5 0x35140ab4883888e 0x171c73b488b87e2) (w 0x178c00748938e76 0x10822f1cd491ebe 0x1fcc69548a787fe 0x1ddc58e84e503ba)))) (q (q (q (w 0x15c437d86f31d8a 0xb747e246f39f5a 0xb2e16586849163 0x15662fb85590bf1) (w 0x36fa342c66f1d99 0x14d461848bb8b6a 0x25cc00689669187 0x1fcc2618b22918b)) (q (w 0x94c17c48c989ca 0x23561ac8fed119b 0x1bca46cc5a31645 0xdb477846f381e6) (w 0x23766ac892c91b7 0x25ca470c5671df9 0x24944b842ef85de 0xddc1ca894a9247))) (q (q (w 0x24ae2b98ff4924b 0x254249ac52f1289 0x79c304866f07d6 0x17fc44c894f0e42) (w 0x250418c892d0c92 0x250a1f5cbbd063e 0x28e44a38fd30d86 0x79c44c894f07d6)) (q (w 0x11cc32485ff0e42 0xc7c4a08319125a 0xf9c34743eb977a 0x17fc39088ab0c12) (w 0x3c0c34743e78c92 0xf8458d46058c0a 0x250c1f3822b0c0a 0x1e344a3894f1fa6))))) (q (q (q (q (w 0x19242ff87211472 0x250418c892d08e6 0x8ae1f58bbd063e 0x15f42678f1909ed) (w 0x381c3f181d90e42 0x250418c892d06aa 0x8ac4a78bbd063e 0x15f44098bea8afb)) (q (w 0xc64496894f0ea6 0x8ac4a8831f1282 0x88c3188b910902 0x17fc39a8649177a) (w 0x10344fe800e8afb 0x17fc2be82ed128a 0x2ef418c83230c92 0x37438e457d936e))) (q (q (w 0x10342668cf3001e 0x1e043c282ed128a 0x26dc2be860907ce 0x19242ff87210e6a) (w 0x2ef418c83231c0e 0x342c28a40dd87d6 0x2f4200828b09aa 0x10345de8735001e)) (q (w 0x2e1205ec6490bfe 0x384576843b031e 0xcc017818b031a 0x1e144a380df017a) (w 0x1a3c3e6880d0f0e 0x1cd4455860908aa 0x381c32485ff0e42 0xc6406e822b07d6)))) (q (q (q (w 0xa64406402f977a 0x2ef4017822301ba 0xd5417c40338bfe 0xbc0ec8033129e) (w 0xc8c06e894310f2 0xc7c4a08319125a 0xb64179402f977a 0x7643b484cf0e3a)) (q (w 0x1a944a1860917d6 0xd5406f8fd30dae 0x1f2c3eb894f128e 0x11cc4968941005e) (w 0x1c8439a8319063e 0x2ef470386490bfe 0xce0fb83e6805f 0x1f0c05eceed12a1))) (q (q (w 0x381c5de8137064a 0x37c348894f005e 0x3f0a06ec6490bfe 0x38649683551a62) (w 0x26a43048267151d 0x2dcc07380e1036a 0xd544a1866d0ae2 0x3864a0894f125a)) (q (w 0x2d3a0c7c68b0875 0x63e2ff818f086e 0xcc34784591665 0x1e9c070818f1f86) (w 0x1c8439a87e30c52 0x17fc06f802f1c0e 0x37448283210c92 0xce5de8945128e))))))) (q (q (q (q (q (q (w 0x1a4401987bf0179 0x19242ff894701be 0xce4a789451c0e 0x42c13b825f0c11) (w 0x83a06ec1cd0b1a 0x27d45d18d231416 0x19242ff87350952 0x63e70387c10fae)) (q (w 0x1a3c22c80e30311 0x90c1c08fc30ed6 0xc940e680dd031e 0xcc3eb87db0f82) (w 0x19242ff87210e6a 0xce0178bbd1c0e 0x22ac18082ff0319 0x1dac347845908aa))) (q (q (w 0x5b4598843a81bb 0x6ec0c6818708ae 0xff4205805281c7 0x16442c085ed0876) (w 0xc0417f80e30bd6 0x17fc39087350c12 0xc540178e070c92 0x2b82029c1bb177a)) (q (w 0x12a44fa86bd1796 0x6ec02980dd0486 0xbc32485ff0e6a 0x381c3e08bbd062a) (w 0x5bc00740538066 0x116422e818b048e 0x22ac56b876b03e2 0x137c07383d31b0a)))) (q (q (q (w 0x15c426087211de2 0x2ce432485ff1b72 0x251c3f180df0d62 0x19242ff894300a6) (w 0xc544a2894f1c0e 0x3612029cbbd0066 0xf846dc830104ca 0x17fc390873519aa)) (q (w 0xcc0298bbd0c92 0x13dc2678bea80a7 0x18242b389430602 0x1b5c35285e516aa) (w 0x251c2d380df0356 0x14c3df87d712a2 0xba418a8abd1282 0x17fc39089450066))) (q (q (w 0x253c7038bbd0c92 0x2032019c02f1c1e 0xcc01784db1c1e 0xcf40a684d6805f) (w 0x1e343e585ff07c2 0xcc3e689470c92 0xbe01789431c0e 0xce29d852f1019)) (q (w 0x52c0174053805e 0x24b47e9894081bb 0x2e6c5408a8d08e6 0x14c4a786490e6a) (w 0x21e457d40e381ba 0x24120a6c5470a5e 0x48c0a6416f9fa6 0x253c017894301c6))))) (q (q (q (q (w 0xbc29d80dd00a6 0xe8c5bf832481c7 0x1d0c07187210c26 0x14ec0174123805e) (w 0x5343f78942829b 0x251409189410642 0x14bc029894f01ba 0x14bc0174123805e)) (q (w 0x250c070816e830f 0x1e9c4a08187029a 0x1cd40918b9b0f86 0x37c029894f0e42) (w 0x38c32485ff01ba 0x15c458640e1925a 0x37c3488eec8247 0x254406e86490bfe))) (q (q (w 0x24d4029894f01c2 0x13045a840e1805e 0x10f42aa85e4829b 0x246c2ff814d14ea) (w 0x14c4a18187128a 0x151c48281ab01c6 0x2542071c0dd005e 0x6ac071864f0eba)) (q (w 0xbc4a18547120a 0x17fc06e8053129e 0x250429d8187128a 0x391405e40e3805e) (w 0x3840c3894501c6 0x3742ff80df0d22 0x48c029894f0c92 0x374029894f005e)))) (q (q (q (w 0x14e1a68794805f 0x2f640d8a8702a5 0x37617a80e91ed9 0x2e02039c0731679) (w 0x14ac32f40df8b96 0x33b45ad40e18f9a 0x2a9414a800e81c7 0x5361ab88528247)) (q (w 0x103a0a9c6010c29 0x1c4007416f896e 0x5ca0c3c1570d6a 0x149427941738b42) (w 0x10a20c5c723099a 0x63e21386330cae 0x15c41aa807316e5 0x8ae57a895080e7))) (q (q (w 0x2fc212fc12d18e1 0xff45b74265899e 0x9de5e98be684cf 0xa3a14cc78d129d) (w 0xe7c0cf42d98f6e 0x2ce453442ed814e 0x4040b482ed1d36 0x33fc146800e8203)) (q (w 0x60c04a8e9a85ff 0x3adc686430185da 0x12c02b818e862b 0x1c6c27581fe8097) (w 0x63e3ac851280af 0x7fe35785cd159d 0x872190c6990689 0x2f1c85743818d92)))))) (q (q (q (q (q (w 0xf9e2a087c1160a 0x253a18cc3191259 0x4c428c43eb9f02 0x1f343a2440b89aa) (w 0x11a409d440d8e3e 0xc6c35f413b87c2 0x6940d488ef13e6 0x2f440048b668637)) (q (w 0x350c38689b308a6 0xf843308547005e 0x1cdc5cb440f81fe 0x10f62cc8aa4886f) (w 0x24b222bc73b0871 0x1b0419f445d86de 0x34f485785f288e7 0x12a63ed81c70a82))) (q (q (w 0x16e421d84ad0599 0x71c2a08d3d0952 0x16dc21c44a98fb6 0x18da21cc02f0e66) (w 0x4d4063436f86de 0x12b65f28cd2826b 0x324a26bc7cf10b9 0x1d4458c44eb8cfe)) (q (w 0x24b227bc7ab0dd6 0x174c64245559782 0x16de3808f1e8afb 0x97e1fd853104bd) (w 0x17a42f2844311b1 0x319c62c85168bd7 0xb5616a8c768bdb 0x17ce23485350361)))) (q (q (q (w 0x2a0a08bc1171259 0x1f8c70246058ba2 0x426084892c8c53 0x18aa318c35516e5) (w 0x24b231bcc4b0e26 0xa040cc42e385c6 0x1c04607428182f2 0x193e81b84328c93)) (q (w 0x195e34d8c7d0da5 0xb9c1a882db01b9 0x271c1d9465f8ea6 0xc4e189892c8cdb) (w 0x377230fc61f1469 0x92c622468b84a6 0xd4c5d483b51a6a 0x2dc40ca82908497))) (q (q (w 0x258a148c9e90592 0x1f344b585290682 0x12e42c981c50bea 0x170c2dc8ca68593) (w 0xeec65342c98592 0xb242dc81c50b26 0x7142c982c92022 0x16243e489c2838b)) (q (w 0xde61bc892c8593 0x24b20f2c1e51259 0xc2c4964307860e 0x7be0f7892c8617) (w 0x24b2184c3091259 0xc3449641118222 0xc16182892c861b 0x24b208dc2e90235))))) (q (q (q (q (w 0x44c49643bb8e5e 0x3f607e892c8227 0x24b2086c10d1259 0x1cc449645c38e56) (w 0xc46188892c8beb 0x24b20f4c1e91259 0xd9c49642e185c2 0x7ae0f5892c86cf)) (q (w 0x24b20f8c1f11259 0xba419241f583ea 0xc9e1748326864b 0x24b20fbc2e903ed) (w 0x296c496437d86fa 0x1afe59c892c8d4b 0x24b2229c4531259 0x2f6449646c997aa))) (q (q (w 0x1c76612892c8dd7 0x24b2395c9f71259 0x361c496472f967e 0x1cd66d1892c8e63) (w 0x39ea3a1ce631259 0x3a74496474585d2 0x1da66bd892c8ebb 0x24b208cc1191259)) (q (w 0x2a6449647819c8a 0x1e1e408892c8f0b 0x24b23d3ce9b1259 0x278449647b78ffe) (w 0x1fbe556892c8f9f 0x20623ffcd7d1259 0x294c496481185d2 0x20666dc892c9027)))) (q (q (q (w 0x24b2047c08f1259 0x12f4496423d847a 0x21761748912897b 0x24b21a1c2e90685) (w 0x2e7c49647838f06 0x22661748e9690f3 0x362455cacb1259 0x2be449640d985d2)) (q (w 0xfa61f4892c91b3 0x24b2489ccc31259 0xba42af493599c2 0x100e17484028abf) (w 0x1eca2f1c5e31259 0x1ff449642e985d2 0x406080892c8f67 0x24b2180c3011259))) (q (q (w 0xdbc496405780ae 0x1ff658084e286df 0x259a00bc017002a 0x89a496c96b005e) (w 0x192c40882278bfe 0x6ca408cc6b0bfe 0x316c17c493791c6 0x3bc5d3493981ea)) (q (w 0x1ed43a787b0927b 0x944b9474f8e72 0x2e543d3492d925a 0x14a467249918d7e) (w 0xb841b3830c9353 0x107e38e841e9363 0x26de6cb81dd20cd 0x36a475b856308ad)))))))) (q (q (q (q (q (q (q (w 0x17e222bc5bd0bee 0x14a48578bb71d6a 0x1c5c55445f78af6 0x10ac027811911b2) (w 0x1832027c8790842 0xd3c0a641198dd6 0xd3e2e88fe0829b 0x19642d88bcd0f69)) (q (w 0x1c4c28b8dc50d5e 0x100439e85150e2e 0xc0417686be8b63 0xc0655289ca85db) (w 0x17e626685231895 0x1c5c08783430c1d 0x33ea087c4f309ea 0x3d921a1c57f0b1e))) (q (q (w 0x15ac591457f8376 0x1dec3bc90010ae6 0xdc41ca458f8ea6 0x1fc47bd88948cb3) (w 0x253a375c0ef0272 0x13ec21d43418682 0x13ee294857b1756 0xba22bdc4d308cd)) (q (w 0xba6296802f0b7e 0x27fa46cc1db2181 0x16262de8589089e 0x19f61ee867d1f71) (w 0x19da434c86911a5 0xd543bd8d350896 0x234e65c8a4e8cef 0x182a4e1c065043d)))) (q (q (q (w 0x35a24e3c66503d6 0x44439683090e36 0x255422e89550626 0x1974673842a939f) (w 0x275e330807293a3 0x3b3a3c4c7890d1d 0x27cc37688f3091a 0x388419346ed8cd6)) (q (w 0xc9c0af49dd82b6 0x27741cd81938326 0x183c134803693bb 0x27743da403783e6) (w 0x27a40c941f3905e 0x3e1475e8a9c8327 0x253c28686930ea6 0x133425f89451292))) (q (q (w 0x4740e5815684d3 0x183c0ec895104d2 0x1c5c01b85670d1e 0x8c4a242698e5a) (w 0x18ec4a58269129a 0x1c4c26681f307da 0x2aac007806d0e1a 0x108c240847f07fe)) (q (w 0x198432e864b086a 0x26cc301853d0856 0x3b2a0f9c3e101fe 0xffc55581f3064e) (w 0xf84211842b0cc2 0x14f407f89b30c06 0x8f43c4830c83e7 0x1b401b81f303ea))))) (q (q (q (q (w 0x10d41ff8aab001e 0x108c38b871b0e5a 0x26cc29e842b0cba 0x133c53283e101fe) (w 0x7ce37a877880db 0x1b61f0806d14fd 0x79c67384510d1d 0xf8439686c31426)) (q (w 0x8f603684cf0e2e 0x2532134ca61001d 0x8f4266810b081e 0x108e23b843a847b) (w 0x16842d187b512f5 0x1dc41a285570326 0x86436a81611ece 0x72c157888b0306))) (q (q (w 0x252c1a5853d1236 0x1eac4a8443599a2 0x1f9c4d18a050d26 0x252c39f8a0d12b2) (w 0x143421a88ec8a1b 0x1cfc6688f8506aa 0x10d644c81d90c76 0x3f4430d87710df9)) (q (w 0x8641ac86d50da6 0x25fc47a82af19a2 0x18ec21a892112fa 0x2662008c1d90022) (w 0x3fe444581930f6a 0x25e44c185e9034a 0xdc347860f0022 0x12fc389870d0a7a)))) (q (q (q (w 0x159c39f848d1366 0x11ec2308eb709d2 0x1c5c56b8479094a 0x11dc2af872d07c2) (w 0x133c227843b0946 0x8f4266806d01fe 0x26cc29e84e904d2 0xa6c00f401181fe)) (q (w 0xf840088a7e803f 0x109c22884228023 0xf8439686651426 0x26cc26787170a7a) (w 0x108a01bc06d01fe 0x64e38b8427067a 0x279c228810f0b29 0x133c389872d0876))) (q (q (w 0x1cb40878792847b 0x23ca087c7130b32 0x8c48f8975150a 0x263c54288fa84d3) (w 0x43c3378269124e 0x198432e823d094a 0xf8400881930c76 0x12344d984cd0a7a)) (q (w 0xdc07f84cf00da 0x1eac7db89968023 0x12342cc88dd0fce 0x263c47d82af1312) (w 0x268c7db410f924e 0x24844be897f130a 0x3fe445989608327 0x123446e81930bd2)))))) (q (q (q (q (q (w 0x23ca0c9c9450ace 0x8c491891f1c02 0x1f9a11ec3a30fce 0x8f44e7802311ba) (w 0x64c3d587b50706 0x109c31d864b021e 0x11ec252847708f2 0x113c207843b0946)) (q (w 0xdc00887310222 0x13344d9806d1d6e 0x1c34389871b099e 0x4629e80ff07c2) (w 0x3be201bc4a5188d 0xb440fb40118022 0x2b4c1a382cb0062 0x162c491406d8cba))) (q (q (w 0x9c2018aa881ff 0x1b2013c3e1010a 0x389421d406d8f8e 0x1d14007867d00f6) (w 0x2a9414a8717099e 0x19741f0872d09e6 0x3c2518902821f 0xf84268843b0e8a)) (q (w 0x128c45341118cba 0x272c55441938876 0x165c2c281930222 0x8f61f0865d021e) (w 0x161411e802713a1 0x9e32e83e1021e 0x1c5c0c98819001d 0x45c51f8aa904ca)))) (q (q (q (w 0x9c43c865d0e5a 0x3fe447f402787c2 0x6a4479843b079a 0xf347fc8916821f) (w 0x43e087890b0876 0x10ec26781170a99 0x4408785e88327 0x337445f410f8a46)) (q (w 0x1d4c800861711aa 0xf3477e88ff01ce 0x2842a584cf0ae6 0x23cc47b843b11fa) (w 0x159c0c985db0352 0x33742c7423d8a46 0x245c3a9900111aa 0x133c77e80e7079a))) (q (q (w 0x10ec48785730ad6 0x176c0c9823d122a 0x159c36080111236 0x12ec25784a3021e) (w 0x245a11ec027091a 0x10ec2f385a7079a 0x169c47f42659216 0xf345ba8dd911e6)) (q (w 0x133c77e80e70bce 0x43c11e82650ace 0x123425784a30976 0x10ec00880270a46) (w 0x3bf2087c4a3095e 0x1ac2c181a91906 0x247c21d88f30e2e 0x19ec01186071216))))) (q (q (q (q (w 0x441f0872d021e 0x12ec01385230cba 0x7da087c4a3095e 0x159c77e81930062) (w 0x253c317870d15d2 0x2544337867b0db2 0x3354421830f08e2 0xf84396810f0bfe)) (q (w 0x105425184af0cba 0xf444a04031804e 0x1d4c7f68d350696 0x64e2d38944821f) (w 0x253c08781a50bce 0x1b6436f86330446 0x2544337867b0dc6 0x34466a8843061e))) (q (q (w 0x148c32e83e10e5a 0xc40138415091a 0x169c6a3895481a3 0xf4418d8906821f) (w 0x123408785e7034a 0x1b7c37187970946 0x3fb41a587531a6a 0x423466e410f8cde)) (q (w 0xbdc37d81930dda 0x3bf4073810f1432 0x34d42b385730ad6 0x84c0088ae91fda) (w 0x764013852301a2 0x19bc3a9803103d6 0x43e36f86d90dc6 0x39c47b88d51255)))) (q (q (q (w 0x159c2f38f790352 0x64e7fc85a71dda 0x23cc0d48e6b15a9 0x64e3888f850326) (w 0x24ac7bc80e711a9 0x243c7fc8eed0b0a 0x10ec7c281931216 0x44396810f0c0e)) (q (w 0x12ec24685230cba 0x3441f084a3095e 0xc40f581d9004e 0x43e0d488ec81a3) (w 0x23820c9c3cd0875 0x64a111ccd101ce 0x3444a884a3095e 0x64e11182f881a3))) (q (q (w 0x2b52087c10f1209 0x43c2f342238b3e 0x2a5c388843b0446 0x123432e801101a2) (w 0x34625184af0976 0x23ca087c46b1229 0x43c011890b0352 0x271c0158606821f)) (q (w 0xf84396867b1e2e 0xf344cc402b8cba 0xac4bc843b0b4e 0x12342f485e70ace) (w 0x43c01884a3095e 0x9c29184bb01a2 0x128c18189470022 0xae0138535095e))))))) (q (q (q (q (q (q (w 0xc60138535128d 0x34616887c7068d 0x91a087c3550325 0x174c24585b3015e) (w 0x19f421d40af8d52 0x88e38887650327 0x8f633f81f10c15 0x9962e9870b19b1)) (q (w 0x2512088c4cf0221 0x19bc37486911dda 0x25444a782d115d2 0xac01385230cba) (w 0x39945c942698062 0x197413487c701a2 0x118a068c2d10ace 0xac32e80d10cf6))) (q (q (w 0x253c087894081a3 0x197430581d9021f 0x3442cc83e109ce 0x28ec4a04269804e) (w 0x1664134866f129e 0x1ed2068c56701a2 0x2a84761843b0d52 0x253c57489510b0a)) (q (w 0x1c44337867f0ace 0x2b4c78b8a970c16 0x9a632e83e11ae2 0x169c3a985e119b9) (w 0x11840b089511afe 0x10ec1a581830f8e 0x161466881b9162a 0x8c4a7810f0b2e)))) (q (q (q (w 0x76444c89450346 0x148c00880d104d2 0x139c2b380310a76 0x253a068c02709de) (w 0x254401185a70a92 0x148c0088945120a 0x34401385670062 0xc240f5832c821f)) (q (w 0x1e1c647834b061a 0x17a42cf85a50b42 0x25040d58ec30bca 0x1aac3d34161920a) (w 0x1f1c1f0865d047a 0x68c2cb8aa08347 0x251449d894f02c2 0xc42b384ef0a46))) (q (q (w 0x1cb400880270a76 0xf8432e80d1047a 0x187c77640d1821e 0x190402f89510436) (w 0x246c4a48425015e 0x7640f5868307fe 0x12fc2688303001e 0x2a5c33e88190e1a)) (q (w 0x8f408b8f791dfa 0xac32e83e10e5a 0x2514011894f01a2 0x43e01880270a46) (w 0x28d44a88ec30e91 0xa421283ed0902 0x12fc18181110cfe 0x2a5c303867d0e1a))))) (q (q (q (q (w 0xf843968f791dfa 0x2514068802b0cba 0x43c01880270a46 0x6840368aa081a3) (w 0x10944f480550ac2 0x246c08e805f0692 0x6a46ec8141028e 0x25040dc879911da)) (q (w 0x454081891d001e 0x253c08780d101ce 0xf844a289050046 0x14d4291865d0022) (w 0xae018802b004e 0x9c015853b1299 0xae0818e46804f 0x2882018c075006d))) (q (q (w 0x45c6ce40378d26 0x18041d688e880db 0x2bfc28240d18c2a 0x43e2d2869507de) (w 0x17ca01bc5a7006d 0x4460dd858d0b8a 0xe220b0c7c51ba5 0xc3205cc0b910ea)) (q (w 0x32ec46941a383e2 0xed42b9856b049e 0x2ad469a81ab0882 0x34620f8c75306aa) (w 0x16b45c7424f8b2e 0xa5675b85ee84d3 0x3e4216cc73305b1 0xd3413e430f808e)))) (q (q (q (w 0xd1e3b2857a8637 0x6321a4c38721b1 0x2cba1a6c0930226 0x1ff21e8c0f320ea) (w 0x181c30483d303b2 0x4bc0aa43ed81e6 0x3d9c825440380e2 0x285a207c6930cae)) (q (w 0x10fc8094415896e 0x2192211c4df09c2 0xc3221ac4e5087e 0x1cdc206443f964e) (w 0x26e2231c5290cc2 0xc32235ccfb0d52 0x1a4c31c447181ce 0xdbe3b1836e88ef))) (q (q (w 0x2f20e2c1c511e1 0x7da240c92f0fee 0x3dda245c097175e 0x34fc81b900b070e) (w 0x1d4c58986931c6e 0x1a742d6846c895f 0x1f943b4446d8656 0x13462b88b34899f)) (q (w 0x25ea273ccf91285 0x2542274c96f004a 0x2512277c94f15d2 0x14f64a1850d801a) (w 0x1004128454d928e 0x158679f84808abf 0x1ba0f5c1eb1235 0x1e2a2bdc1250006)))))) (q (q (q (q (q (w 0x14422c1c75f0f76 0x3e7c3da4511814e 0xcdc0c9458b96ae 0x164c6e887110ec2) (w 0xcde0dd87d10e4e 0x12f211cc2391235 0xc22086c10d03ea 0x12f607e82e30776)) (q (w 0xdc439584591901 0xb8c18544598b86 0x239412340fd81fa 0x163e35980ca8617) (w 0x35b22cac12b13c5 0xc4c25e8313037e 0x190c002410d821a 0x43622e810c8627))) (q (q (w 0x1225ec6410009 0x1dc48d45b38c7a 0x436084810c80ef 0x18063ed87c31309) (w 0x246a301c6631235 0x39640074235846a 0xe6424885ba8c37 0x191c6e282228733)) (q (w 0xe643d687110e02 0x88e3e386a30e72 0x2c7a1ccc3311989 0x60c5b580c90ab6) (w 0x24c1de83c3031a 0x60e29682c88193 0x63a164c46f0db5 0xf410f418f8886)))) (q (q (q (w 0xef63388c64807b 0x23d2221c58d00d9 0x2432248c8e70356 0x16ba2adc1a7035a) (w 0xccc4a245bb9b56 0x28c4f58cae8667 0xddc5a4800f00e2 0x1fa230fc77d0392)) (q (w 0x91c160825d0e4e 0x5e40b588e50182 0x29040d081770a5a 0x1c405184031ac2) (w 0x7241938d83001e 0x5e6096861f0efa 0x29040d0817711c9 0x3f2402a818700e2))) (q (q (w 0xb6428b86b5001e 0x4b40e4871f0a66 0x102452b40558efa 0x1c45c5843b050e) (w 0x63400780a7012e 0xdf4084834d0752 0x1df430f805502f2 0x1560968adb0392)) (q (w 0x2b7c561807111c9 0x7240cb8189030a 0x19243c940a7812e 0x122c3c887e50e3e) (w 0x30400481090502 0x113422884b50146 0x1c404b81c90186 0xdf429983268013))))) (q (q (q (q (w 0x240c8840314c2 0x3040cc816b090e 0x4b40e480710146 0x29c04b85bf0ba2) (w 0x2656d85cf0876 0x14cc1be8511064d 0x360c35a8b4900fa 0x61453e812d0392)) (q (w 0x7240048ac30752 0x2b6c2e7843b012e 0x2b0c0a88d1e8013 0xddc15e8191078e) (w 0x10ec04b80a70012 0x2656d81c90b9e 0x237c0b581770615 0x2402a8a410342))) (q (q (w 0x4ac0e4810b101a 0x281a03ec0a300e2 0x2532053c0a30012 0x29c40683330a7e) (w 0x1c6038807d14c2 0x42c4a6853f1179 0x1c440683330e52 0x24c28883a880fb)) (q (w 0x1540078087020e 0x1c403e80090efa 0x246a004ca910392 0xb941b240558cd6) (w 0x1f6295843680e3 0x24b2043c7c10871 0x156c24840a785de 0x30e0db828c8183)))) (q (q (q (w 0x5f2083c73b10b5 0x14d4241412b8f8a 0x5de39c81fe82a3 0x115a0bcc5cd0b61) (w 0x14b42c4417d8a52 0x61e5aa80ca830b 0x326a0c8d03f0195 0x18fc63c4197804e)) (q (w 0x72629885e28333 0x18da0ffc7bb0795 0x1cec30242818e76 0x15e2fa8056851b) (w 0x7a160c7271021 0xeec08c401f8c7e 0x7e60fc80ca8233 0x1d3a16cc1b9109d))) (q (q (w 0x1a6c19042ef805e 0xc863a984408617 0x2642176c1b705d9 0xfbc236434d836e) (w 0xf2e46d80ca86cb 0x5a17fc1b705fd 0xc8c48d401781e2 0xfbe334891a8647)) (q (w 0x246a161c2c31235 0x79448d42c5858a 0xade15b891a83cb 0x246a167c2cf1235) (w 0x193448d42d185a2 0x1026332891a8807 0x246a21bc6531235 0xc4448d431f863e))))))))) (q (q (q (q (q (q (q (q (w 0xb4e169891a8623 0x246a110c2211235 0x22c48d42bb8576 0x236046891a8117) (w 0x246a040c0811235 0x7a448d407b80f6 0x81e103891a83d3 0x246a104c2091235)) (q (w 0x79c48d420b8416 0x7b60f6891a83cf 0x246a042c0851235 0x8c448d43198632) (w 0x8de11b891a8463 0x7da107c213041d 0x84c19641f78426 0xc961098324865b))) (q (q (w 0x11c2109c213064d 0x23647f6432783b2 0x3adc210443986b2 0x7ac30644418a52) (w 0x98c0fb444d8776 0x1c8458d860d08a3 0x1834228860688af 0x11b6191874a88a3)) (q (w 0x11c639087370a66 0x120e298808d084d 0x83a243ca1514b1 0x8cc40f420f850e) (w 0x1cb43074233834e 0x122e46a8338850f 0x1202248c7331dcd 0x3dc3b944b5875a)))) (q (q (q (w 0xbda07bc5e908ca 0x14460778143002a 0xf622adc6fb1581 0x26a22c4c4e3088a) (w 0xb741e045b1896e 0xe7c35882ee8b9b 0x178e31587a6873f 0x17d652a89f10fed)) (q (w 0x1462106c20d0459 0xf22208c51f0822 0x195c52743c98622 0x1d4c2b985a90bb2) (w 0x243c42c89588bb3 0x15c451d4605805e 0x55c109808c8c3f 0xf94175415782b2))) (q (q (w 0x154214462f83da 0x16fc4b14633811a 0x98401681f68c6f 0xa1a016c60f08be) (w 0x211417a42619ef2 0xa1e1a882db1f0a 0x14e222fc8331092 0x17fc145847b04ee)) (q (w 0x100439e8cb30c96 0xfc022814284ef 0x14e6013896488f7 0x29b2307ca671549) (w 0x16140b8463980aa 0x5c62fc860f1a66 0x11c22c2c7170cf9 0xc946c944718c06))))) (q (q (q (q (w 0x19363998e048c93 0x39c0798edb12c9 0x198e38986ba8ca7 0x1c5c279856716e5) (w 0xf544ab8355156e 0x381433083e10f86 0x45c08a8103001e 0x1c8c6fd873301ce)) (q (w 0x29b2332c76d1302 0xc7c6c946698c96 0x19fe2cf8d3e8cd7 0x1a0e301831f0e95) (w 0x1e821b5c36b03ed 0x114234ac3dd0cba 0x1dc56146b38e2e 0x8d20aec15902ba))) (q (q (w 0x9f2108c2390422 0x1374219427d86a2 0x13761a286711f0a 0x3022248c3ef0921) (w 0x2a2235ac3870d3e 0x1c8c33083e10d66 0x2862d380a08d67 0x248c22c838d0875)) (q (w 0xb441cd83c888b3 0x1ee45488e828793 0xf7e67383de8d87 0x13ae21d85c709d5) (w 0x13412381e50471 0x8a41ca404d840e 0xafc0f2c6470cf6 0x10dc10488a2840f)))) (q (q (q (w 0xd601a81f68453 0xafe02a81eb0c15 0xe564608a2d001d 0x1622e3c6ff0ca9) (w 0x1663518c270dca 0x61608381850875 0x1ac412381e71685 0x1ec438087670876)) (q (w 0x19562ff87af101e 0x10ea36cc1830309 0x5843d786db8eca 0x13602682308dc7) (w 0x280a118c375211d 0x1ba62e283758a6a 0x16f464982cb09d5 0x1541688e651b42))) (q (q (w 0x13ae013894a8597 0x79c04a82c504d5 0x1a240f3860884d7 0x20400741e78e4e) (w 0x8e203bc0770103 0x254a12ec25d04c6 0x144a24263913e 0x23b2376c943058b)) (q (w 0x20d446740098012 0x37c21d470d83c2 0x3c444140df939a 0x31d2395d0031fbe) (w 0x1c441468ec30dae 0x174422682bf047a 0x153c844428d80aa 0x1340408238857f)))))) (q (q (q (q (q (w 0x4243e789b10576 0x29ac1dd80fd00aa 0x1a14272404d83d6 0x3cc040cb2f09a2) (w 0x304c46340fd8ae2 0x11363af87bb19c6 0x253a0bfc17f1315 0x10ea226c73b089a)) (q (w 0x3140638097014a 0x31619b894e814b 0x10ea19bc70d0ced 0x72c16b44b18962) (w 0xb5e3de8a1506ee 0xf1c16182b70f4d 0xc4422e839b0372 0x15cc3ba89008a9f))) (q (q (w 0x72c56246778ad6 0x1b5e361894e8d0b 0x25044a3899d00e6 0x2b0c0ab470d8c76) (w 0x14c40abc51d025a 0x14c439f81568e63 0x1b0c4af4157836a 0x4b4449843a8e8b)) (q (w 0x1b4a3a4c53104be 0x1aec14e81b716fa 0x2684507811d19ae 0x241443881ab00a6) (w 0x1a4435dc3830f2e 0x174439d838318ea 0x5c01d806e8e9f 0x268451b8147100a)))) (q (q (q (w 0x39e448281ab01e6 0x1d3e3af894b0e9e 0x1d864828fd3129d 0x251c0ab89410e9e) (w 0x15bc64483c08e9f 0xb7426289f109c6 0x51c00b803b1852 0x1d8e0d580f31342)) (q (w 0x1d123b8c4ff120a 0x1543b8890701fa 0x1c340ab874f128e 0x1cfc0e6873081fb) (w 0x94c678470d81fa 0x24e417c8c150aea 0x3cc1aa82fb1792 0xa8c482894f04a7))) (q (q (w 0x1d1675b89328547 0x159c3a7c1bb068e 0x3f438682a28ee3 0x138425f85068547) (w 0x1cec3a78567215e 0xa8c386890701e6 0x6d442e40fd81fa 0x3f607e89428547)) (q (w 0x335c3ab83371f09 0x9f45878bc8866f 0x141c07783368a0f 0x117c42b82b5092e) (w 0x92c79883b104e2 0x32a15ac3550356 0xcde4bf897500e6 0xec605380731315))))) (q (q (q (q (w 0x18ec19b863d12fa 0x26fc4a742c5858a 0x218a19bc34b06aa 0x7e42c7861f1336) (w 0x1b044a280cb0982 0x251c1d883371272 0xb1607e82c500aa 0x23431981cd02dd)) (q (w 0x5be3e284b70a86 0x253c0b782531215 0x18ec31e897503fe 0xb14462800d0dda) (w 0x10ea07ec94101fa 0x5be0de83730afa 0x250a0dec68904d5 0xcec66b40fd81fa))) (q (q (w 0x18ba0ffc27d05ea 0x8143d342538812 0xdf46d381bd15b6 0x3b8c476875f0e76) (w 0x3f43af85c3128e 0x126c1eb4205929e 0x1db44a384e70bd2 0x72653581c9034a)) (q (w 0x18bc18682e3001d 0x10240f583bb0072 0x39c07580f1029e 0x23b421a834b0116) (w 0x318c316846501ee 0x139c0d58aaf16aa 0x1db43608905128e 0x3c607e82050392)))) (q (q (q (w 0x252c07bc743129d 0x3a0e4c0f101fa 0x4bc094821103d2 0x4240ad412f94d6) (w 0x2342988a6b025e 0x10d4395855c825f 0x2d542328cc91b4a 0x4bc4828c430356)) (q (w 0x1db4002894709ce 0x1e5c0e4894b00aa 0x3c64a080f101fa 0x1c5c21d8913015d) (w 0x4cc28f8c490836 0x1c74511800f0bda 0x2b4c2e8828d07ca 0x2be02a873b03d6))) (q (q (w 0x15742378c570fd1 0x1bb2097c5670ad2 0x160422d40f181e2 0x22c12a81d10852) (w 0x10fa0adc5290972 0x182c30483d30e32 0x74633781c98776 0x7a419a887f0619)) (q (w 0x6ec20f873508b6 0x14a42de8e2f068e 0x1afc140843a83d3 0xd1c0dd81e91382) (w 0x10ea0f4c5290b7a 0x14a42c8858108d6 0x8162de87c51b7e 0x3c607880fd03d1))))))) (q (q (q (q (q (q (w 0x1e9c21d86a90dc9 0x1714355857f04b2 0x25d43e284b700aa 0x3c607886ec83d3) (w 0x3f407880af1339 0x2cf41e98ca0815f 0x9ae4ce80f08423 0x108a026c04d1209)) (q (w 0x13040fc8b5508ca 0x25142b881ab0c8a 0x253c360804d128e 0x9ac05780fd0e86) (w 0x18f40f4404d9282 0x2bc026800d118a 0x1364a180fd01e2 0x72c3428d5102b9))) (q (q (w 0x2be2988a15011a 0x252c31e86ed009a 0x16543178d6481e3 0x1c940df80e702aa) (w 0x25f405780a712e6 0x2854046840901e2 0x1b644a240a7809a 0x13405387c9001a)) (q (w 0x253c2738080814f 0x21c44828c3b0103 0x134053840901e3 0x41c6b540a7928e) (w 0x3f63de838d0e4e 0x29c0aac99d0dd9 0x74e0e9817c814f 0x29c3e4800d128a)))) (q (q (q (w 0xdc407e40a7809a 0x7461a581d081fb 0x29e02680a70a9d 0x73c04b839b01bd) (w 0x5045388146812f 0x29e053894281bf 0x1f1c16884871209 0x3c20f4c04d014e)) (q (w 0x29c02a8947026e 0x1532135c1e9009a 0x7a4135894510d6 0x7a4165850c83d3) (w 0x250c02680a70f8e 0x11743e383c883d3 0x13602680a703d2 0x318c2f3812f0bd1))) (q (q (w 0xf9430d40a78e7e 0x82c20084030906 0x29b421d412f845a 0x2342988d3302f2) (w 0x26ea0bcc4010806 0xe7c761871b15be 0x2a4421d8b410b96 0x253c3af81e7067a)) (q (w 0x100c2ff80731b8a 0x7a64a08947009a 0xc5426a804b001d 0x158c200855f17ba) (w 0x7a429e826b8a52 0x32d40f4c04d0806 0x10dc0394281809a 0xb160658944851b))))) (q (q (q (q (w 0x134162828d128d 0xa064a0828103d2 0x1643728ec30f59 0x1f143518739096e) (w 0x1340f484370502 0x7a6201804c80b3 0x5dc3938a911461 0x100c07841778f7a)) (q (w 0x251c026817900b2 0x387416788f281e3 0xe6c629859f190e 0x1ef46a982d71216) (w 0x32c4a7897112ea 0x3c402c804d0e72 0x2e7441b800e82f3 0x7b42028b11048e))) (q (q (w 0x8d431a82c3056e 0x8de2ff8739046e 0x11241728227001d 0x88458882471786) (w 0x8245ce83c70586 0x72c1c782370416 0x18ec0468a150f2e 0x3c402c804d0dda)) (q (w 0x21c4040890481e3 0x251c3b6804d0806 0x1da078c17901e2 0x1de0ac815f024e) (w 0x3c2093c0f309a1 0x3c602c804d0446 0x17fc203839b0ca9 0x143439c87c90b7a)))) (q (q (q (w 0x7a4026805901e2 0x19bc1e989aa80b3 0x7ac1dd86090c1a 0x15543f740f18bfe) (w 0xb84183415f8612 0x1ec042800e82f3 0x3c620180f083d3 0x8a43d3420b8ae2)) (q (w 0x88639c85ff0f66 0x3b0c3d386b10b15 0x1ce42ff81e7067a 0x1344a784030ebe) (w 0x164026820b00b2 0x1844147420b928e 0x170c44d8b990b06 0x16402687390f76))) (q (q (w 0x371421d42278416 0x159c0dd818902da 0x1dac22a8e5301e2 0x7ac1dd86090c1a) (w 0x16402685ff0806 0x8841058227129e 0x1664a18059009a 0xa7441d828710a5)) (q (w 0x6ac79886150496 0x6d439840f186aa 0x82e1d181568313 0x3f7466b86970d75) (w 0x241465e8fa300a6 0x1d7c3cb894910e2 0x190c10582ad0e76 0x5544a3894b00b2)))))) (q (q (q (q (q (w 0x1cfc0c487608417 0x415466b41898746 0x190c1898b7b12e6 0x261c25e89748443) (w 0x76c37887570442 0x15c41aa8cd10ef6 0x1643cb8189129e 0x13920c4c9470416)) (q (w 0x23ba105c2f71d9a 0x30ec4a042219b4e 0x944a28189044f 0x6260c489408453) (w 0x6fc096866313a9 0x14c43cb838f0e76 0x130c4db42378ba2 0x27c433986710dee))) (q (q (w 0x134413e8fad163a 0x190c273894f10e2 0x62402c8229046e 0x251c4a5894902aa) (w 0x60c3e481848313 0x6220abc18902ae 0x21c40ff4183889a 0x1e5c1aa892916f6)) (q (w 0x16432081831282 0x1f240e9415782ae 0x25244a581570312 0x14c41a7415582aa) (w 0x415a0abc1550802 0x24120c1c3510eae 0x1e4a0c2c11d1f9a 0x2a4421d839d0d1a)))) (q (q (q (w 0x3b8c4768267036e 0x2b7c200851f0e0a 0xe7c3af873915b6 0x5542e881850746) (w 0x1d8402c81570c86 0x89c4a7418582ae 0x192c0404185830a 0x6143b6890510e2)) (q (w 0x252c4a3815502ae 0x554325826a8103 0x16418989450102 0xfa400740819296) (w 0x319c449871709aa 0x1744096825f13aa 0x556040894f0a62 0x95c33c886906bd))) (q (q (w 0xcc463a86910d9a 0x2da463183b30706 0x190c0aa8149055a 0x55e3af808100b2) (w 0x55e0ab80810f09 0x55a0c2ca330939 0x34a461941578ba2 0x123c12b8c2f0cf2)) (q (w 0x1ec20c4ca050d9a 0xe0c0c48691193a 0x3cc47ee8c9918c6 0x24544c587e70356) (w 0xe8c15681571306 0x16432187970e7e 0x1fc007415782aa 0x1e9c04a87471652))))) (q (q (q (q (w 0x369c21d862b012b 0x123424d88ef03c6 0x1e5c053871d15b6 0x170c3af86430e76) (w 0x204514805909fe 0x18ac2528094814f 0x2b6c3af8da70876 0x6a4477871d012b)) (q (w 0x3f439d80a7034a 0x55c0408155120a 0x4214083845881fb 0x55c07e879712ae) (w 0x288c70840fd8102 0x1fc0644107801e 0x3f607e894e8193 0x1b343378a910f25))) (q (q (w 0x55e17786910d5e 0x2da41d9834b0706 0x190c15683a301fa 0x1d7c04085c300b2) (w 0x30c133843a83a7 0x2b6c3d381ef001e 0x304196839f0e3a 0x1cfc1d181d303c7)) (q (w 0x3f40aa808100b2 0x6a404a88ee83a7 0xcb40538813034a 0x1cfc0e9890502ee) (w 0x55439d808100b2 0x55a04ac5d101fa 0x2da41a583a30ebe 0x190c15683b30706)))) (q (q (q (w 0x1cfc1d185d103c6 0x170c07e815500b2 0x5dc4ab40a78102 0x253c07e8095014e) (w 0x8641938daa812b 0x1c542ae8cd704ea 0x167c23287af0e02 0x17942f4834b0706)) (q (w 0x3b746158b690766 0xab439d84ff0f2e 0x29e2b88643192e 0x6b4096808911d9) (w 0x1cfc1d187e7014e 0x16404080950eda 0x1f9c05381ab120a 0x2543b6873f0746))) (q (q (w 0x29e2e8808100b2 0x29c040810d1281 0x7f4032838081fb 0x3ac2ae814f1fbe) (w 0x1e5c48288651932 0x17a424a848f09fe 0x25242b886430bca 0x17404b8bf881d7)) (q (w 0x288c09980750146 0x366464380c9001e 0x1c74176816b1836 0x12fc083405d88ba) (w 0x17407381131f5a 0x6a41c788ed0e3a 0x69439d80810f2e 0x2504075805d920a)))))))) (q (q (q (q (q (q (q (w 0x16404a80a701fa 0x19bc27640978ba2 0x15748018fdf07a6 0xeec24784950bca) (w 0x2043cb85e90bfe 0x25c04a857109fe 0x52402e8940812f 0x174404a809701fa)) (q (w 0x44c5f6830c80bb 0x17602e8946812b 0x14b42de89c10e91 0x25e02e81c100ba) (w 0x29e1dd83790345 0x1c4c3b2845b04a1 0x7bc2f140c98b7a 0xcb41a3841f0876))) (q (q (w 0x270406487c90e76 0x20439f852902fa 0x25c02e85bd00b2 0x25e39a89348103) (w 0x252c02e81bb0101 0x20622e809680bb 0x164189805d1289 0x222a02ec9431296)) (q (w 0x6d4084871d0a62 0x172c0b682ec8193 0x53442590e681d7 0x18540a983571076) (w 0xab47ee81ab1e62 0x17044a740fd8c86 0x251461c894e821b 0x32c1c1813380ba)))) (q (q (q (w 0x187c0ed8882829b 0x3d459d84df19a2 0x1b041aa857116e6 0x251c0a6805900ba) (w 0x54e65a8948829f 0x14c43a4858513a9 0x556482805d0776 0x1b8413a883b21c9)) (q (w 0xd5c615846519ae 0x6ac64c8aaf16aa 0x5542b88c971e62 0x16402e86c10f2e) (w 0x54a0aac14d029e 0x16402e81550c82 0x2d641fe819282ab 0x1a8c42185ff0776))) (q (q (w 0x1bb432089490e72 0x5540abc05d00b2 0x53e4a3814f0706 0x1e5c4a08cbd1995) (w 0x53c0aac05d0e76 0x32d45e2895882d7 0xbc416f821682ef 0x6bc3bf883f00c6)) (q (w 0x64461584470dea 0x163c07a89ed07b2 0x55c2b8886b0e4a 0x21cc437887b105a) (w 0x5ac4a2838b10da 0x5341c180590f2e 0x2f144b84063829e 0x88c4be8641000a))))) (q (q (q (q (w 0x1640a7806312ae 0x111c587406380ba 0x3ac41f1877e81eb 0x1c0433e414d8ae2) (w 0x1ebc3b2843b0e22 0x5843e2873b0b7a 0x1720b0c05d029f 0xe0c0a740c5818a)) (q (w 0x18c006805d128a 0x39740518d5c80c7 0x1d7408081a102de 0x32f40a488ed025a) (w 0x4cc1aa89471c02 0x1e5c1d983af034a 0x14031805d00b2 0x28e02e8bc51282))) (q (q (w 0x13c2099c6d700b9 0xd342ce8195089e 0x42407582ed0486 0x52465e88ed1d86) (w 0x6941aa89471c02 0x1643cb83b3075e 0x2502075c76d00ba 0x4cc0758797071e)) (q (w 0x83a051c0a300c6 0x2512075c89d0fda 0x1dda051c0050146 0x28a099c77b04ae) (w 0x1f1437140c5818a 0xc1a0a4c5bd0e76 0x1d9c27b832d14de 0x171c2b3852d0e2a)))) (q (q (q (w 0x1aa40958bb30f56 0x5241a3843b094e 0xebc0d2834b1eca 0x1743e2873f0766) (w 0x16f439d83a300b2 0x18c05180c511d6 0x31605185d70a9a 0x28c00281611289)) (q (w 0xe3c06289408147 0x172051c0a30f2e 0x164051864102a6 0x17419b83ae818b) (w 0x3ac0ab406380c6 0x31406680630257 0x18e02c80a300ba 0x164320817700b9))) (q (q (w 0x3360668058818b 0x210c716847f0db5 0x25043e38cb11566 0x33402e805901d6) (w 0x18e05180630293 0x60c30f80f51d61 0x251c361894f06aa 0xa8414b805d0d82)) (q (w 0x172051c05900c6 0x127a051c0a301ee 0x232c0a683ab1856 0x325c42887f51142) (w 0x28c4a380f58ae2 0x16415582970542 0x554031805d0d82 0x33606680a38dda)))))) (q (q (q (q (q (w 0x3254155829701e9 0x3ac08640f58ae2 0x1740658cb50c26 0x312075c059019a) (w 0x28c02e86c101ea 0x18e075805900c6 0x33402e80730255 0x3ac02c80a30c76)) (q (w 0x251c051814900c6 0x164102805c80b3 0x340202cc0590a7a 0x1644a1405d8542) (w 0x33ea031c0e500b3 0x183c0b88a2314f6 0x162051c5f90a46 0xcb43ff40c5804e))) (q (q (w 0x174403140cd8e7e 0x113c1808dbc80c7 0x100466084210096 0x12e1ed8523099a) (w 0x6dc72e86b7018d 0x31c255843a818f 0x1e92063c2d31cba 0x413a072c79f138a)) (q (w 0x2f5c17b40eb8732 0x6d433a40f585ea 0x180c38f8df281ef 0x4364a689510e6e) (w 0x305417c802115c5 0x2d844488b5a8257 0x5260d5856f0ad2 0x2414019860308d9)))) (q (q (q (w 0x253439b814d8e3e 0x5264a5810d0292 0x2532063c1b7018d 0x1c1a0a4c1491842) (w 0x2ae421d414f8e2a 0x1bbc37387110d5a 0xaec33d8dd115b6 0x33ec683843a82a7)) (q (w 0x5260a4894282ab 0x62c6698adb1705 0x5262b3894d0292 0x1c5c0f68c590a31) (w 0xf74343833d0c16 0x274a0abcc670e6e 0x1cb42934161810a 0x12b40c5416b8216))) (q (q (w 0x5c65f2818a82df 0x2c1c1ed89310fc5 0x5ba0bbc7370c06 0x524273816f8ace) (w 0x19ec1f64149929a 0x1e3a0bec5ff0c8e 0xbc4a441838ca2 0x385401a8b1a8317)) (q (w 0x196c33d8dd10e22 0x25340b78942806b 0x64e1d186488323 0x182c388836303ed) (w 0x10ec1ee8687067a 0x4b4330825f07e2 0x64c2998adb036a 0x6442b38cf90e3e))))) (q (q (q (q (w 0xd20a4c94d0292 0x1f5c45d40358f96 0x16f414a41918966 0x3812043c7c1010e) (w 0x5820cac7370a5e 0x319c0ab800f19f6 0x5861bf81bc82af 0x2bc20d0c149128d)) (q (w 0x68e39b83a3064a 0x682043c52b010d 0x31b422d41a38346 0x6be0e685bf148a) (w 0x80a0d1c1a10346 0x1c44390860303da 0x3c2698467037b 0x1cdc2058e2f1d6e))) (q (q (w 0x6ec29585bf0be2 0x78e046867483a7 0x159c0d081a303a5 0x14ac2df82948343) (w 0x3864a780e10f9a 0x21c2f78bdf0321 0x21e29587c10b7a 0x16fc0dd8adb0361)) (q (w 0x159c0a489810323 0x5244c085290342 0x12dc49941a38342 0x26042b384148363) (w 0x17da0e9c1a10292 0xe8c0e987e10376 0x68c3cb81491302 0x1dc44cb41a38342)))) (q (q (q (w 0x5240d089810346 0x2efc38484668293 0x17c475b81a189a6 0x5c20d1c5bf025a) (w 0xe4c4a941718ace 0x5c639b814902e2 0x74e4ab857112bd 0x5244fd81710726)) (q (w 0x1c4455c41718e6e 0x313c340878b0dde 0x90c01a83ef0576 0x41438f856717b6) (w 0x74c4a941ed8292 0x14940f681ef88e6 0x54a0b8c14902e2 0x2f6c121803507de))) (q (q (w 0x524082871f0ace 0x159c0b88cd303de 0x369c62740358292 0x4162cf8e1d11de) (w 0x19242058adb02ad 0x241c39b8661020a 0xbfc0aa410592b6 0x14bc082895682a7)) (q (w 0x41429784d6820b 0x1b4a01ac149006a 0x139c4a34105853e 0x1d3201ac03502de) (w 0x25320aac52f0c06 0x24c08d4035806a 0x91403882bd0752 0x6e41bb8d99078e))))))) (q (q (q (q (w 0x24e34d8c3c80e3 0x3c26981bd0ac9 0x38bc3a2840b02da 0x46e29587370376) (w 0xd44a685bf0ace 0x1f6c2958bfc82af 0x16fc01a894d0ace 0xc943a5416f806a)) (q (w 0x134c2b284170e02 0x1d14499816d00fa 0x1f629587370376 0xf9421580291001) (w 0xa424686d28053 0x1f20b6c52b0cc2 0x25644ad80e10cfe 0x5240ab816f12c2))) (q (q (w 0xd44a68087005e 0xd44a682c70ace 0x78c03ec531006b 0x257401a81cb13be) (w 0x105c01640878292 0x1e4c38886b908a2 0xb621d83dd0d0e 0x159c03e8def04be)) (q (w 0x5244ae81cb06ee 0x2b6c01a812d0e4e 0x5aa03ec087132a 0x1f42b8896b099a) (w 0x4dc2b384ff1302 0x159c0d1407d806a 0x257403e852d03ae 0x250203ec0350292)))) (q (q (q (w 0x52401a807d10b2 0xd441ac884c806b 0x1fe465f812480fb 0x51c4d08b5b0076) (w 0x10ea043c0f30356 0x68421d40e19cea 0x94a0a4c52913b6 0x14a40c84157810a)) (q (w 0x20c1b5416b8b26 0x5be32e869515a6 0x14c425183fb0c65 0x16fc4e0814882e3) (w 0x5260e6852d025a 0x16a42d1801f149d 0x355200fcd3f077a 0xbec4b24191863e))) (w 0x343 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,66527433515093),(3,69827377356839),(4,139102046593040),(5,1040455223477985427),(6,123703179010133),(8,1745049),(9,88253540411941717050294276),(11,382835107062423557),(13,1013431976714248337),(15,21104030014091880691423025306486013993),(17,139102516093015),(18,16979255381),(19,1974485),(20,574469467897120213072031318064),(21,14497259667),(22,2821376419762430647578475519107868439844659241),(23,2040039),(24,972891332120027271),(25,16980582617),(26,118205553811509),(27,4685981958111478079510),(30,88859885123836129285840932),(37,8560329701576352112845),(38,1148544363044741160),(39,8560262144832692584500),(40,29139474259987),(41,382841706414252057),(42,16175145000),(43,8744716073670656098356),(44,17114497145),(45,36876001039406278252265522),(46,562985690569449504),(49,17114521721),(54,123709823819828),(56,5131994387421347923152502808256565),(57,8559852253486671994933),(59,7969822190145161560104),(61,9195020328),(62,1783494176009527342),(64,106115221209140),(66,9195003944),(67,2576145823432486353704049720074265),(68,999917325045121169),(69,9731907624),(70,10268778536),(71,9445872497402972512308),(72,5435965562736259462538561948024836),(73,314474553079813658336079331372),(74,73752592410659409078820916),(75,103366442139700),(76,572024230469156911),(77,37783101322570959925256240),(80,4685936918815997894663),(81,140202162692295),(82,65894131807253458274287751),(83,97868145918004),(85,14905541237437054328885),(87,118210453250088),(88,549710667369788644338594611334),(89,9445746395516713402528),(90,51682885181459),(91,9298280511169976664088),(92,21103766315527213498263997697036337198),(94,14905541204447678767136),(96,1008889889078911009),(97,13758505095),(98,17114734713),(99,1085487366695616552),(100,118207768870964),(101,8322211925),(102,76472417268375395028598825),(103,132506655138007),(104,309519165554809374606010613785),(105,314474553411769481620798218322),(108,9297843628468399939605),(110,18135842874295424141959174),(111,15089828483055858384913),(112,9076770979995937505430),(113,314470925711986937148620578848),(114,38387453479834795056046100),(117,38387970060725903742582828),(118,50583239565331),(120,309519165554809381203885752345),(122,37479061875050856176795668),(123,972895729361297544),(124,3099287203109908037636),(126,2535600816101699329332411036409881),(127,9335047914476721348704),(128,9408839364679943987252),(130,4169459613797343158289),(131,9076798001593969688708),(132,10268876852),(134,1139528911681421352),(135,4169432591650964299855),(136,17114603733),(137,10000310324),(139,14295408692),(140,8560172056894273388596),(141,9187491980684071460904),(145,1098999269854716038),(147,4612172460519162552345),(149,27203967239144243458383892),(151,127008022667304),(153,68727664771117),(154,4340950691436439894696506841768078),(157,1044958823105339528),(164,15101255833),(165,16711884896),(166,1139547611431501848),(167,1139540462862303411),(168,1153045213960839328),(169,70125741290960356308557960),(170,1153058408234418216),(171,1135039057425899560),(173,8560302682177610588200),(174,7969822190145161576488),(175,9002857885867223072820),(176,139099831935016),(178,4058752127208035393543),(181,16980386007),(182,616562149574171692366178353200),(183,628946386224080125192646860841),(184,1085485721589063720),(185,53332421566486),(187,41875732781495086193502684355319300136),(188,9002857887516893413428),(190,76473561187227775055339545),(191,126458937704550),(192,66800826099900788803485832),(193,76473450461721297935818940),(194,6815169433920674243140822487138320),(195,436900846740611104),(196,1382810917752065132032530784992476247068377092),(197,2039910),(199,314473948469262345536983933006),(200,9335174032858675683368),(201,9187446906194487582761),(202,17181909207),(203,1135044009590882452),(204,508963389318750249),(205,9150598488138068787264),(208,554661215280408353074579939353),(209,8302025743849005252761),(215,136904298913945),(216,1085491220020125856),(226,1139534415010627600),(228,71335183493280218613456948),(232,70123748560647611488903220),(233,9298167925025503092800),(234,17114800353),(242,9445872508951670038704),(243,1139538264241578024),(244,9799016488),(245,11073388584),(248,4686035998006323879961),(249,68726724984883),(250,11074052148),(252,61578758774869),(255,2555893126505803441505386583392276),(259,1153060609002889409),(260,127005338427432),(261,71335183060891221059059732),(262,127008022847623),(264,8560027909265772159036),(265,1116998273119723561),(272,1139523418552008720),(274,38388006931717495716503634),(277,1121520017039097982),(278,15503909030),(279,31133160660864922755940356),(280,77379554494590914934702240),(281,122106193817057960447385617),(282,8560118003803140194344),(284,8560118009300698333224),(286,1085495066699866164),(288,220455974060076),(293,562985691106353184),(295,7859236316688711581841),(298,1013431976714764433),(300,140752589643984),(302,8744801627218558124072),(303,14430101657),(304,8707854111820072910996),(305,7896161332229927927872),(306,1148548762098589886),(308,4686022496006085206095),(313,4686036000755103023157),(315,9372026980363111424146),(317,468430990793498671),(318,68723436593172),(321,139104395894977),(324,999903583431557262),(325,1144046262788219086),(328,8117504247270386958481),(329,69825095983126),(332,1148554809748160636),(337,74961333780833955101179957),(339,292766964148019217),(340,9408961005856053010647),(346,311998672964286343848768372761),(347,106114751782952),(348,252569087675446006927650267140),(351,53882311630898),(352,1139537712472424501),(354,14362312789),(355,136905372737751),(356,33854018585813373099032620),(358,1153045214162190541),(359,106114751537192),(360,132504104607784),(362,1085481872358785169),(364,999905232027787406),(368,12550823988),(371,563017031214342189),(372,69823768085957487877103669),(373,623994323909180582197724250245),(381,4612100396326712680473),(382,572019281995980887),(385,117112150016204),(386,846777896022474804),(387,9002857885867223318580),(388,9002857885867223187508),(389,38388006967750691788636218),(390,9002857882567748780084),(391,2619698892536864374823),(392,106115287646248),(393,544997683157966889),(394,8560302679978654875781),(395,2515298598550982951010975776882732),(396,136901613223976),(397,35738087759892),(398,29017724939481407440912404),(399,136902151184424),(400,572025876515356719),(401,136901614051368),(402,864792843481686057),(404,69827377619015),(405,69827377635407),(406,1116998273120534569),(407,174278633439308),(409,16980295801),(412,288265014660677676),(414,139103792021709),(415,16711688304),(416,8322490455),(417,1139534415615680711),(418,37783101318059662709833774),(420,572019281391788079),(432,633902075796035834799290048697),(434,572025879065714767),(435,12685107252),(436,414377898989232148),(438,4685909891720541315093),(439,139101174456372),(440,139101174472756),(442,1153045214564884640),(445,1116994422614433833),(446,16980090932),(455,12953575550),(456,8302021240249244057760),(458,1085491219684073618),(459,18438074320190232779202568),(460,69826370838587),(464,140204444491991),(470,391835709717291015),(475,9445854494552757633120),(477,2007092),(479,932341890627543176),(480,88253983147315782721110020),(485,572010484829167641),(486,17114554581),(487,4612122914324513988633),(488,4612176957519572533273),(490,1044953874766004359),(495,72846340902935088788996229),(499,140204444491936),(501,1134976931260276789),(502,73753182904654534634020889),(504,972865490711134341),(513,15638257704),(516,1908776),(517,1108007568621101203),(518,9335174032859749687512),(519,4685981958661636489263),(520,9076798001593970106518),(524,4685981960860659482665),(527,123709487611956),(529,27808614647920792477220889),(537,224306412503116),(538,27808430162463454560198676),(539,132506789404712),(540,38388006927186405009727496),(542,139102718173317),(544,8560302679978587766980),(545,15101239348),(552,73753035303663857673084969),(553,9187586561773535436852),(555,75264192578182144141467689),(557,8302034752147771941024),(558,12953559092),(561,139104932864215),(563,137454054760658),(564,15101288661),(568,136903627317288),(569,16712081601),(570,14765711573),(571,2576145825548512420449066393706528),(573,39034340671495),(574,990909028627644563),(576,314456416978594864540265103366),(581,314474551271816547086828421140),(584,9408961008055679909928),(588,7969961819877632319624),(592,38387564205356127261220902),(596,16711950529),(599,38388006967746843095261249),(600,9445881518898026217662),(602,314463066513378650913555816466),(613,14351972260597132320786),(615,628950013665729852574159863860),(620,9298271534214540787908),(622,20771479616322655425964912011175411718),(627,138552692973661),(628,1144053407936053374),(629,1745008),(631,139654889046108),(634,990910679573102740),(637,9445872500154973216928),(638,9261364524272049627284),(640,9335016377178527531072),(643,309518862548492140661449261076),(644,67625804152854),(647,972878685320454295),(648,238718269719232517),(649,3542202753600629358668),(651,999917878962077846),(654,140202229817479),(656,1139534415213011092),(668,132506184319060),(670,123709421158521),(676,38388006895683750760710169),(678,117661972242528),(680,73752777004186639807741976),(681,53332421533776),(684,9445746396066469249184),(685,3136185211349763145732),(688,21103604058719614348968641140684431378),(689,127008694296791),(701,688374454119786135678038908934),(702,9408771827179080302737),(707,8214690355266556165292223898001429),(708,11953909041263882174468),(709,9408965512754617745598),(728,8892375605650248097928),(729,544997684231725141),(731,1130524467044843668),(733,105784551419031454325784596),(742,88253983147310283820785668),(746,4169459613796068098093),(748,21104030014091880470053096371689832492),(752,563017030140936269),(757,314470623923262907256576245792),(761,1013431976714739872),(762,14942277077601376845828),(764,140202162692303),(766,26106183779),(768,1157562006384918624),(769,16712015912),(770,136896043286552),(773,129757942939812),(778,15053106176229332672544),(779,572025878663061551),(780,4685981960860726730799),(782,14430150790),(786,3837386691973973352455),(787,9408924968812025708757),(788,628949711471195467458880929984),(790,508960090381033489),(792,563000535318700052),(795,1013432525932642388),(796,8892303533760746422312),(802,4612122914325856264217),(806,140754603155672),(807,1010196855490247782702537982030),(809,8265109671721878888469),(811,4686022496006152257583),(812,139104395730996),(815,314474553079579449162203340806),(818,631417127851395147917498974304),(820,1040450274937323656),(821,136903627644968),(822,314470925970241356379577516064),(827,20771479603947184743181294286099922988),(830,134156593676493),(831,1004372544281518183),(833,9187586568370605531176),(837,38387859393793699971702821),(842,132505648341128),(848,110621398517234025747955790),(850,1153060609606778932),(851,139103322169537),(857,9187469457732225376297),(858,572025879065534511),(867,9445746393866840514580),(868,1022420481855488052),(871,572019281593229374),(878,9445818460806795600017),(884,1153061707440627872),(885,16118796218247631296296920847959080966),(886,117661972242536),(889,37783064370525569305354265),(897,14352138882237063446572),(903,68725651234869),(910,14429610036),(914,53332153114644),(919,77380587498732847335899188),(922,10000318516),(928,9224371956932157210771),(930,1013430877068910752),(932,140202162618521),(945,29319624348477141540995097),(948,140754468642868),(949,138554573168781),(951,12953329760),(960,1148554809747972148),(961,9482766002593492795444),(966,1148557009912398040),(970,382838957635182617),(973,88253540411943916274876420),(977,8892375597403105501320),(979,140199410892852),(980,1112523263144820949),(987,1112492474402766900),(999,828757999954894900),(1007,2292184663456304618860934349520912),(1012,5132063721736688662495436910100668),(1013,213856219611140),(1016,218254266122244),(1017,68727664648261),(1018,213858904293420),(1019,222652312633348),(1020,3318039),(1021,224851335888900),(1023,139102516609076),(1025,3252489),(1026,3318025),(1027,144128933447737351),(1028,3318029),(1029,3186959),(1030,16980295892),(1035,3252503),(1036,127558516514868),(1037,571992889958408224),(1038,3350807),(1040,986405429000274068),(1042,3318043),(1043,3350811),(1049,3219749),(1050,3252517),(1053,3350821),(1054,3186983),(1055,562979093835259945),(1056,3252519),(1059,3350823),(1060,216057927548972),(1062,217707194990636),(1064,222105241501740),(1065,224854020571180),(1068,16711688345),(1070,614083246332623287035660238901),(1071,15053106167432971141196),(1072,1139531116745236676),(1074,27808430148951556166459412),(1077,436896998315434009),(1080,83568588398613),(1083,2535529008627654552108231844962350),(1086,3252549),(1087,999917878962077875),(1088,3318085),(1089,504463086280081412),(1090,3187015),(1092,3252551),(1094,3318087),(1096,222657145061452),(1098,217709342736460),(1099,27381252195),(1104,3318097),(1106,4575283464424686731308),(1109,8117553797861739757620),(1110,3318109),(1112,549493036447866899),(1114,3318111),(1115,1315075283132653581),(1119,18135842856281025699545094),(1121,123709353992340),(1122,8486515701484524347494),(1124,20771662165442471441007148269803241492),(1126,490925348289355796),(1128,141304224751680),(1130,572025875709927444),(1137,4169432557562009690129),(1140,1842001386330562566),(1141,562985691710398512),(1156,119305065365528),(1161,1085495068713132084),(1164,292766963879583761),(1170,16980123760),(1175,238713322386694149),(1177,1013430876867526816),(1179,5841613771736172951134364904988697),(1180,46733271146501),(1182,238718270792998917),(1183,572010484829118496),(1211,4021822604766240997454),(1230,131956831363177),(1231,1139548160517644476),(1232,382835107532316694),(1234,69827377741886),(1235,51682885672982),(1236,8560329705424642769032),(1238,69825297276990),(1239,9335151509363718848605),(1240,1098981124422664244),(1241,10268852361),(1242,38386973832974677137629204),(1246,1067415241476603952),(1248,1013431976446238880),(1249,3837138962656105013255),(1252,51682885394454),(1258,1148536666665402521),(1259,9187041551992796749877),(1260,10268893316),(1266,382845004546236437),(1267,139103053717710),(1268,12953575596),(1271,9371508992729892266037),(1280,4169450606599229415441),(1282,4464621033075656753200),(1287,292763115857379348),(1290,106115288473640),(1294,1040450275608510614),(1295,15101255893),(1297,118210855846020),(1298,139103322169489),(1299,1139529467276443853),(1301,14631444625),(1308,9408961008055076266200),(1313,9445818456959310561440),(1314,123709488152729),(1315,96113661366432238636785710),(1316,1153060609002799292),(1317,88253798679875045894193156),(1318,4686017992406457778224),(1319,3320765255823988736044),(1326,628947897750361596845895565510),(1329,1139529467276443796),(1331,14832804046),(1333,101715093651496),(1337,1153060607593439420),(1340,1108004270019068039),(1348,1121517267790217412),(1349,69825498669118),(1352,16980353230),(1353,46733808001044),(1355,127558517170340),(1361,604184865207704409450334044293),(1362,120960776315013),(1368,1153058409375523029),(1369,1148550411634450625),(1370,69827377725500),(1371,76171329727821077353734340),(1373,136901614051380),(1375,136905708208312),(1379,4686035998007666155573),(1380,1153061708514320556),(1382,33854018585810625662386222),(1387,76171329727821077353693380),(1389,16980336855),(1393,405366852517666820),(1395,1783487578738401321),(1396,69827377856604),(1401,4686036006805034360880),(1402,1148554809278431448),(1409,4612122903329531928601),(1411,1153058410315186389),(1412,4612194960922965778464),(1413,37783101264002721608179737),(1415,4132561606655657492524),(1417,563017031214440493),(1418,140753663172792),(1419,508960090515308561),(1424,572010484829167686),(1426,436871705521209361),(1430,8744680032226770059404),(1431,414377898519330841),(1432,1013430876934627488),(1435,4058752127208035762198),(1442,382843355278901268),(1443,382835108740366361),(1446,1153054010859258016),(1453,14905541230836763238432),(1454,727940178934488086356751859717),(1455,508960090515693600),(1460,508942496047636512),(1465,563000534983155732),(1468,136902151184436),(1479,572024230469492830),(1494,69827377872990),(1501,1040455223410622617),(1503,9076811514592278274198),(1508,563009331411722260),(1512,70126184012817578937352326),(1529,1071978770998018193),(1530,127008492937429),(1531,8892371098751481217159),(1537,1013431976244936864),(1540,69827377872958),(1544,3136320334185749331972),(1546,382843355748802580),(1547,31131979875570177766735876),(1549,106115355779217),(1550,1837530776884428881),(1551,123315119582654135588864081),(1552,139104932995287),(1553,29140346839060),(1556,387322213545590788),(1557,563003285440143392),(1558,12953329680),(1562,572010485097603104),(1567,76171514123198172359172303),(1568,98834371735454046510235724),(1574,122609976590540),(1575,14967038156),(1576,936845490254913669),(1578,1121466133787828321),(1580,118207634522244),(1582,1040453574210543748),(1583,25995041180809694357274628),(1585,508960089911697440),(1587,122060287959175),(1590,136903896260761),(1591,1139531666433941652),(1597,4169432557562143907857),(1598,69827176046639),(1599,3763397025106856566790),(1605,1121518367436087494),(1606,3542180230654153293840),(1612,382828510462550021),(1617,139102651007180),(1618,9335097456271780651216),(1620,96114288681857373589422126),(1622,896276805966422114),(1625,15973802199),(1627,14765695123),(1628,572024229395554336),(1632,127008023158934),(1635,141304223629408),(1638,14295408774),(1639,37782363340203724858834988),(1640,563000534983155748),(1642,15503892644),(1643,567488191557648428),(1647,9076798001593970188423),(1652,292756517445337105),(1654,1824027674583752780),(1655,1783495277937418316),(1656,2804215871770080878596),(1658,69827377741871),(1661,119861197504711),(1662,140204712829121),(1666,8560262145932203794567),(1670,1044953874766020741),(1678,9445881521099734130863),(1680,1148554810352271576),(1687,8264704341708907126809),(1692,14905541230836763295776),(1695,572025879736934494),(1696,1035950524204638342),(1715,118761685311583),(1719,1044942874816946247),(1720,135805256892580),(1736,572019281391935567),(1737,16711868600),(1742,123709823819924),(1748,9445818456959444770976),(1749,52232909922324),(1750,68726725247027),(1751,1153054010859249824),(1752,132506252402881),(1762,1148545463832297679),(1772,436871705521192977),(1778,1787953244006555652),(1780,8560253137630484283478),(1781,129757943079076),(1793,140204444623064),(1794,140754200477912),(1802,1139543212446990500),(1805,139102651064525),(1806,508960090515251217),(1812,118761685901447),(1815,15101255815),(1816,15101239444),(1819,572025879736934462),(1832,1013431976446263501),(1835,4169459613797343305769),(1836,127008022667411),(1837,7674768869354546274440),(1850,1108005919353659542),(1854,8892375602351109079176),(1859,9335065929974743187652),(1860,9335178535360133562461),(1876,1837528577726980174),(1878,88859885128367218314510342),(1883,15101280465),(1889,17114325164),(1901,14430150804),(1909,4686036006804967399511),(1910,572025879535558743),(1918,120960574963860),(1920,1148554809748136129),(1922,73753035303674857689481352),(1926,1153054010859290777),(1931,139104395755684),(1943,122609573044256),(1944,436884902009765913),(1971,508963937866604583),(1979,38386900045993434027507756),(1980,1022438075987951764),(1984,572025878327337013),(1986,68723436593188),(1994,572010485164728352),(1996,572017632325853246),(1997,495453140528029734),(2001,292763115857453076),(2006,563003285440184340),(2007,572025878663061566),(2013,382835107062530056),(2025,4612122914324849532953),(2026,38386973868998523199995908),(2030,436884902143983641),(2038,69827377856572),(2039,1139546509908025497),(2041,162179173105668),(2048,572024229798355023),(2051,27203967257159742552965124),(2053,69826370871355),(2058,3837206520499544596488),(2059,490945691066671136),(2060,16980304085),(2064,1842020078028251140),(2065,68726724976693),(2075,4612235519711716900941),(2076,1010196855158192875277879296077),(2077,1819524072808636460),(2089,2140029502325107499012),(2090,468430992672546863),(2095,391835709247488007),(2096,3837242549296160636935),(2098,508963938873499696),(2108,123616465476733266517180420),(2109,4612194982365254754352),(2124,3837206520499544596516),(2135,15101305038),(2146,626471413061253009550160543838),(2159,37480242588286357860892692)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2598907 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b6c316815311dd 0x319c205800f010a 0x1cdc29781910c06 0x17940d48220810b) (w 0x255c042859f189e 0x14bc39b8191120e 0x2ac434187e2810b 0x180c29787370e46)) (q (w 0x1cdc335862882a7 0xc52042c0850a5e 0x102c2c0800f19f6 0x16fc71789c10236) (w 0x180c29787370376 0x11e46454085810a 0x21844f38ca519f6 0x133451383e108ea))) (q (q (w 0x250a08dc6030a5e 0x251c08d8087810e 0x1cdc01a814d021a 0x251a086c4ff129a) (w 0x54c4828951010e 0x253404284ff021a 0x10341f54087806a 0x21404389510c06)) (q (w 0x25342978737006a 0x5dc27940859296 0x21e0518a671916 0x28e18f87c302a9) (w 0x180c3c682a9010d 0x13342fc80a30a5e 0x28c4a040878e46 0x14bc30182988147)))) (q (q (q (w 0x3f4c0438942821b 0x180c1548947021a 0x253404280a3120a 0x333461f83d4810b) (w 0x1f6c192408794ce 0x14bc39b8d931c0a 0x14bc4688e048147 0x21a086c94f0e6e)) (q (w 0xf8476d86610a5e 0x21e3b685d708ea 0x29e4007867f0815 0xf74714843a8237) (w 0x134c26a8457001e 0x1234628811b0e2e 0xd441ac88ed003e 0x250c43883cf1bb2))) (q (q (w 0x19843f183c50786 0x14bc39b8d931c0a 0x62c3b6863f0bae 0x254408680871296) (w 0x28c4a3401f920a 0x7e042894d003e 0x7c4a681930109 0x38143e18324803f)) (q (w 0x7c29787371b26 0x3c1200fc94d010a 0x1c5c26a89b307ba 0x146a042c9d50e92) (w 0xcf438b85fb195a 0x4b412f8c6d0876 0x14bc330895118aa 0x175c3f1863f0e6e))))) (q (q (q (q (w 0x216439b852f1c0a 0x253c2318946810f 0x1f8a043c94b010e 0x21c3b68859035e) (w 0x62c39b852f1c0a 0x1984390808508e2 0x7e4a6801f0a5e 0x216360833f1281)) (q (w 0xf7a043c94d003e 0x51c0078cfb00be 0x39d4633840b0a2e 0x5042f2811d0b3e) (w 0x199c39b896d01b2 0x28e61081ab0a5e 0x28c7e98f8112dd 0xb1c0d040a3804e))) (q (q (w 0x21c051894f004e 0x253400f8c21006a 0x24547c08916810f 0x1b0419f89071842) (w 0x253400f8035010e 0x2534333852f1a42 0x5bc21d4035803e 0x11c4299825f18da)) (q (w 0xd42998e03005e 0x2eb200fc94d003e 0x4aa01ac6990b5a 0x22fa043c0f306aa) (w 0x33d419c40a3a0be 0x13f206cc5ab134a 0x6a4403410d8e02 0x4ae2c686268237)))) (q (q (q (w 0x1d4c55a89770ef1 0x1a1c344809c82a7 0x5563e486e8813b 0x5de38f87a9160d) (w 0x6464b08859122d 0x24420c9c0111209 0x3c0448341a18022 0x24120d7c6610022)) (q (w 0x7c4a241bd90b2 0x5de30181768397 0xf8443080310875 0x166421e86b283af) (w 0x25b20f1c94d0a76 0x30c0eb41ed901a 0x25442d38e1d11da 0x166409186030f1a))) (q (q (w 0x25144a3853b0e46 0x2ada0ebc94d003e 0xf842158a890e2e 0x253a0f7c53b0e46) (w 0x3fbc0a641d783ae 0x25140658909120a 0x53600f81d7129a 0x42c29f81b500ed)) (q (w 0x75c0a68915016e 0x1aca03bc1e3129a 0x1dc4a740b7954a 0x251406581ec80ef) (w 0x1de4a58077003e 0x14dc3e6859302ed 0x253c29b8593016e 0x32c4a1894d00ee)))))) (q (q (q (q (q (w 0x1c3a03bc01f128a 0xffc533414d8ad6 0x7a40f7842717a2 0x180c01783e10056) (w 0xa24123402b8a76 0x253400f802a82ef 0x1fc2015c0770eda 0x36b4284893d0242)) (q (w 0x1c3c42683450eee 0x75e2d080d10bb6 0x25420f1c1390a15 0x7b64a086611e02) (w 0x7be4a681cb0b4e 0x7bc0f68d3f0315 0x1dc585894d00ee 0xee40cf41ed8056))) (q (q (w 0x5ec55f8e05015a 0x165c0cb84d9199a 0xf8405b866114ce 0x167c3b681b90a76) (w 0x2614300864c815b 0x1364332862882f7 0x2dc3308597032e 0x7b429d876d07c2)) (q (w 0x67e4a680770056 0x2b40178d3f12f9 0x7b429d819f02f6 0x252c015894d00ee) (w 0x169c0d78190815b 0x6bc69f819082f7 0x251c4a2817b0c0a 0x253403b80ad003e)))) (q (q (q (w 0x2c2401880c082f7 0x299c2cb8197199a 0x14ec3b683e1016e 0x2534015817b0022) (w 0xc605681a100ee 0x253429b80b70055 0x10ea015c0310b1a 0x21ac4c240318722)) (q (w 0x21ac4a140ad92de 0x8ba05bc1cb0056 0x3062b985db016a 0x1d4c2ba8f77171d) (w 0x2de05b894682f7 0x2dc4a081bd1299 0x6460158942816f 0x15d43a98269010d))) (q (q (w 0x572043c2fb0ada 0x1da0aec3230a1e 0x251c0c8894d13ae 0x12a44a040b7816e) (w 0x65e05b894d0323 0x24142a281cd02b9 0x67e0ea896e82bb 0x8aa0d0c0870315)) (q (w 0x250c0d082fb0ace 0x1c842a841a18a82 0x72c0d0815c835f 0x65c05b802b129a) (w 0x3504210415d80ee 0x16e421d83dd0186 0x23dc061c4b904aa 0x6ec2b38ce91662))))) (q (q (q (q (w 0x259c17d80f30cc2 0x1504015802f003e 0x65c0ae80b7129a 0x21c4a141a180ee) (w 0x1dc01581cb0342 0x30c47f4087832e 0x6ec57a8b310cc2 0x159c6748541005e)) (q (w 0x21c0cf82fb01e6 0x1dc0ae802b003e 0x21e05b894d032e 0xe1c3a98b1302f5) (w 0x62c55a8e37070a 0x2542061c3551286 0x30c0d781cd07ce 0x65c2a08087128a))) (q (q (w 0xac03b894d003e 0x9c015c94b016e 0xcfc013895280ef 0x21e4a6802b0d82) (w 0x2de01584731299 0x94061c1d309c1 0x2dc0e580f30982 0x15045a640b7810e)) (q (w 0x2dc4a6802b0376 0x1f5c3ec80c2816f 0x9426080f3016e 0x72c015894d010e) (w 0x1de03b8942804b 0x72c0128d2f0195 0x6ec0a58a42810f 0xac4a682fb0ace)))) (q (q (q (w 0x940e580cb1fa6 0x250a012c077010e 0x943eb8087004e 0x22fa012c94d0056) (w 0x9448240878642 0xac042894c804b 0x25144f780ca810b 0x380a00fc077003e)) (q (w 0x2534042801f0a8e 0x7e012802b128e 0x3c342ac85910165 0x1f5c25b8545039a) (w 0x2534012802b003e 0x9612685d4803f 0x17f437e85530995 0x1e7a015c1e11062))) (q (q (w 0x26203bc6990b52 0x2522042c29b202a 0x1a2c17c40b78e7a 0xbe2061c01f1846) (w 0x188a0aec79520a6 0xb6c0bdc621061e 0x62e07582f50df2 0x30e34980250185)) (q (w 0x65e4a285211285 0x23ac14e86c502f5 0x1fc20bdc6f903fe 0xce20cfc84116ba) (w 0x9f471b88d504f6 0x364090865e8343 0x6be3a982e70526 0x161a0dec1f305e9))))))) (q (q (q (q (q (q (w 0x10e47f6903b0896 0x72e1aa8273156a 0x74e4c6806312e5 0x25140eac06312a1) (w 0x5f6393817c83db 0x7be4cc806312f1 0x1a820bfc17f12f9 0x8720f9c8d719de)) (q (w 0x1e3a98c7d000e 0x26920fbc7dd1629 0x9f419c8c090592 0x7c44a341fd91aa) (w 0x2584031895483ff 0x25c403189848407 0x23142e2812a840b 0x253a095c01f131a))) (q (q (w 0x1a742dd420f8506 0x214460489a5116a 0x7144a742178672 0x866199894e838b) (w 0x6f61ac88cd0379 0x2512103c7d3040d 0x2a2a110c9491966 0xacc36a8c1d0672)) (q (w 0x21444528ced1c3a 0x88e424885710a6 0x1e943658ea90c59 0x1a4411042278fbe) (w 0x125419c82270453 0x88e4298223085a 0x179409f81390091 0x33b410083f5057e)))) (q (q (q (w 0x22142fe8c1d013e 0x126c24a880b107a 0xac41888391076 0x37400e80e903c2) (w 0xb6c3ca82f305ea 0x3aa00ec75b00ee 0x76111801d0452 0xae45281850da9)) (q (w 0x124c52787591951 0x229436586cd0566 0x126424886d10ae 0x10bc1c485af0f49) (w 0x8843488049085a 0x214c42488b910da 0x65c4a34049803a 0x1e5417a894f01ce))) (q (q (w 0xb6c11086910732 0x5da00ec01d0092 0x6e42ff81e713d2 0x1214244894f0806) (w 0x252411086bd0093 0x7413687970d82 0x27e0928510803b 0x51a06ecc1d0da9)) (q (w 0x4120c2c1410076 0xc09241058936 0x219c1ae82f4832f 0x26454588910dea) (w 0x1ba0f3c23f0d9e 0x17744018147030a 0x7b400f420199de 0x7a200ec01d0447))))) (q (q (q (q (w 0x16fc28a842909aa 0x1cf429485631d6e 0x2502113c4010806 0x126c336401d803a) (w 0x15ea115c2b1162e 0x8de0a08147030a 0x22940718c1f0d95 0x1b2a11fd00b10a6)) (q (w 0x8a411f8495202e 0x19c2e642438356 0x1fe44028237024a 0x20d40c281470282) (w 0x7160e2896480cf 0x2fd44b880ff0be5 0xc5a11bc94f038a 0x36ac2d7842d08ca))) (q (q (w 0x8de2cf801f046e 0x9160e28bf51289 0x6940d3823701c9 0x213445c822900ce) (w 0x5fc18d885310a2 0x10404840678486 0x1061588061028a 0xd2c1d289bd2189)) (q (w 0x279c5238a4b0f4a 0x167c24287290f4a 0x1a444a78245038a 0x10641a804100c3) (w 0x20d402081a700c1 0x213440487f710da 0x1a4480588511092 0x3cc07780e90442)))) (q (q (q (w 0x106121817f00ce 0x7b2030c003013d 0x63a020c01f0082 0x1b4c83280991fba) (w 0x186434d8349070e 0x1041118067853a 0x24944ac401d803a 0x83c4a040419316)) (q (w 0x27e00e894b0123 0x254c16887d303c9 0x74020894b013e 0x22c063409f929e) (w 0x63e0be894a818f 0x74020809f129e 0x25646d8897c8083 0x2fd470d8c4e813f))) (q (q (w 0x83e0be894283cb 0x31ba067c0cf128d 0x5042f280e70ace 0x33045fa811d0b3e) (w 0x1094797851e8447 0x159c1a583d30306 0x35407682f509c6 0x5c08e8c2905ba)) (q (w 0x51c0a0818500be 0x10dc111894301e6 0x251405b894f0802 0x2de0d5894b1292) (w 0x3b64ba822712fd 0x51c02f85b1128d 0x36ba0c1c0f3086e 0x60c0d28947198e)))))) (q (q (q (q (q (w 0x3b44a781e51286 0x7405b817f128a 0x38c5af401d8082 0x10661a8c631122) (w 0xa2c4a082090091 0x1b04031822d1966 0x5f44a94049803e 0x24944a940b7840e)) (q (w 0x3b637a80f481c7 0x2464a58091016d 0x173c2e4804b0875 0x2444a7404b97ea) (w 0x250a024c9490092 0x12402580918ec6 0x1264a4801d0c76 0x1b1a07aca1f128d))) (q (q (w 0xa2c4a089470faa 0x3d44a180f31966 0x5fe00f80630d82 0x5fc4a581e5016d) (w 0x3eec08e8a1c816f 0x26a4271805f097e 0x110475b80f307a6 0x14a450f85631286)) (q (w 0x100431d80b71306 0x20c438183b280bf 0x1bc2ad83c10562 0x51c402803b002e) (w 0x14c0798b5b0282 0x251c0ad88ec80a7 0x88434880e50b3e 0x250c0798053034e)))) (q (q (q (w 0x31a029c63b01ea 0x83c4a5406f95b6 0x17c029894f01ea 0x7b400e89490092) (w 0x4ea00ec945003e 0xd0400e404983d2 0x1abc132401d803e 0x86400f40539b8a)) (q (w 0x2de201804a80bf 0x824244848502ed 0x17fc1168cb314ba 0x1b0420084030e7a) (w 0x250449289e90372 0x252400f80630492 0x3d6079894281cb 0x36ac2bc887d1151))) (q (q (w 0x1a443cf844507b2 0x1bd40ef8369182a 0xbe40d589430442 0xd4c27f8a0f05ea) (w 0x252405b80e501ea 0x7c27f81ed003a 0x764160401d929e 0x7410c40e587a6)) (q (w 0x10c1cb401d803e 0x1c614880708277 0x3cc59780e509c9 0x2b6c515807081cb) (w 0x23b461680e50ace 0x25044a180f31bb2 0x1c600f873f06f6 0x15a41ae8077065d))))) (q (q (q (q (w 0x2504353894681cb 0x88a038c1e500e2 0x56e50f89470356 0x2f44a18041031d) (w 0x74038815b0356 0xe9c0c240419292 0x13144d682f50fe2 0x10bc2d790df0df6)) (q (w 0xf401581dd085a 0x213445088b51082 0x190c156806710a2 0xae00f831b19d2) (w 0x5f44bf8a2511f1 0x13fc67481c50056 0x4ec240402b82b6 0x69c1558919028a))) (q (q (w 0x3cc07481c500d6 0x1c40ad80410056 0x7c0f6801d1292 0x1a47f9402b89fe) (w 0x190c10f803d1386 0x76c11d801f054a 0x252c0be80e2807b 0x76c02881e5007a)) (q (w 0x3cc407981c4807b 0xa847d1815b054e 0x744a4803d06a6 0x2fa00ec94f0056) (w 0x1ac0d482af0936 0xb6c22280e48057 0x2cbc5a282f90dea 0x86201ec0f305ee)))) (q (q (q (w 0x12d200ec01f003a 0x1062d381ab016a 0x62a033c3bf0875 0x1a4c00f863d0186) (w 0x9ec23d83f680e3 0x125424781e71882 0x18f40618071081e 0x1c600e80f5003e)) (q (w 0xbd4105834b1d11 0x1c9c1f6871101e6 0x1e4c1a58938817b 0x11142b3856915c6) (w 0x1bec80084e309c2 0xfb438880bd0dea 0x3cc4a587270cf6 0x6a403788ee817f))) (q (q (w 0xd2c4d7406f9296 0x19ec17a820b07da 0x5c01d855b0e4e 0x249403789a1028e) (w 0x252c071805501e6 0x7c0f6901900e2 0xee00f8341128a 0x7c01190191289)) (q (w 0xbd2038c94300df 0x51c37c82150312 0x7c320847718c6 0x3960ee80f30d26) (w 0xa6c20784950311 0x3ae349864101d6 0xda437a85db171d 0x77407280eb05ea)))))))) (q (q (q (q (q (q (q (w 0xf607980c3007a 0x13fc00f864100e2 0x2fa038c01d0076 0x1c4071894b0cba) (w 0x258a038c01d00de 0xf600f8641007a 0x1bac5c781fb01d9 0x43c17e8f99016a)) (q (w 0x169c05084a1006e 0x1a4c00f8641007a 0x13fc03881ec806f 0xdc492403d803e) (w 0x16401e826309d2 0x7c01d864100de 0x40640484037803a 0x13a201dc03709fe))) (q (q (w 0xec02f403d80b2 0xd4c24a823e8077 0xab43498b69140a 0x158202fc01f0c82) (w 0x1be00f864100a2 0x19ec0c2855b0179 0x250c4a580f30cba 0x206c497805f2032)) (q (w 0xec01b801d0356 0x2f40798a9280e3 0x197433d896307a6 0x25d40ec80271e2e) (w 0x206c020805f00de 0xdc00e80710356 0x75400f401d8076 0xf401181ec806f)))) (q (q (q (w 0x7600e801f006e 0x3cc2ad8013168d 0x17d406a85888027 0x20c441c87eb1102) (w 0x61400b80f30026 0x4e0798141028e 0x7c10c816b128d 0x287c4b7401d803a)) (q (w 0x253a01bc063130a 0x544118401d803a 0x29201dc53506ea 0xf6628800f00ea) (w 0x2524201804b1289 0xc2c2ec8ae88097 0x17e60489a51516 0x6140a08817032d))) (q (q (w 0x4142ee8cef0402 0x1a6c32b9037175a 0x9f43a9805f0672 0x16a46c8406f91aa) (w 0x1fcc0108ae31106 0x49c1e884c309ca 0x12c4a18fad0ae2 0x8600e875311aa)) (q (w 0x84079804b1285 0x1c613e848a8043 0xce444a8de51f09 0x17841738077035e) (w 0x269403880ef0ea6 0x24fa03ac6170b4e 0x2462d3832903c6 0x244566814d0171))))) (q (q (q (q (w 0x26942f0807100ea 0x842d386171dda 0x740f8801d0ea6 0x1d600f81ed0043) (w 0xb3c0458a2b1cb5 0x6a406f8614814b 0x2acc4a580a511da 0xf3402981b90876)) (q (w 0x100c4a889410736 0x408408d87fa8173 0x252c47681a90c2a 0x14c21d8ab3014a) (w 0x25041e6838f0372 0x3bc074840312a2 0x8403a89490172 0x1644b74053803a))) (q (q (w 0x1d443580530173 0xad2029c01f0042 0x1d402980bd81e2 0xb52010c01d0042) (w 0x10246f540538976 0x1ba05fc66f00eb 0x13ac037c01f0c7a 0x512061c01d0042)) (q (w 0x9ec2ee8045007e 0x7847c28339081e 0x33b467788390fe2 0x38dc5c782e7206e) (w 0x1d4c00f863d0d26 0x30c07780e909d6 0x49a01fc01d0042 0x250c7d685711192)))) (q (q (q (w 0x400407a88d500de 0x8401f801d0ea6 0x2fa01fc01f03da 0x3e14811804583b2) (w 0x7c466b801f0172 0x2c0c798824b04e2 0xfc1aa81ab1fa6 0x15ac55a403f803a)) (q (w 0x23a43f8843300fa 0x26942f0807101de 0x185c2d381f1016a 0x1be3a980a12002) (w 0x188c2f2826f0135 0x214c75686970a06 0xbe417b83590df2 0x6144239021002a))) (q (q (w 0x18f430a8141028e 0x217a00ac01f04fa 0x2d40b1407d8ae6 0x168426387550aae) (w 0x26c1a280dc8137 0x209442a82b300fa 0x28642988510fea 0x19dc7b38f9b05e9)) (q (w 0x7c13e863d0bbe 0x29403340bf8d2e 0x23b41e682cf0116 0x21ac05c894112a2) (w 0x1bc00f81a9034a 0x74010803f002a 0xfcc37b8624802b 0x40844749079028a)))))) (q (q (q (q (q (w 0x3bc00f863d0c2a 0x304285406781d2 0x8ba052c1730bb6 0x59459b88e92072) (w 0x5cc07480ef0c7a 0x30600f80670272 0x2841a283590efd 0x29438780c10d2e)) (q (w 0x19c0d4813902e6 0x43c00e801501de 0x7c010803f0c7a 0x19e01380b8802b) (w 0x252c00f886b00de 0x8401f801d002a 0x8401f806f017a 0x33044a24015803a))) (q (q (w 0x47400989491286 0x71c01d40218282 0x2e44b8897b0f92 0xc5462e4037806e) (w 0x14a420085bf007f 0x1644c2897b0ac6 0x80c201803709b6 0x22dc1e8403783a6)) (q (w 0x16bc19586d10176 0x6cc5d682791b56 0x20ac63e869b0132 0x205c41988491172) (w 0x50c0928815103a 0x1d4c0018001002e 0x882000c27d037a 0x1c4230826d0d7a)))) (q (q (q (w 0x15d46048bad0a26 0x6f43cb856d0126 0x1b0400f803704fa 0x13943388cf08007) (w 0x40018ae9165e 0x740de804b1286 0x8400f8015006e 0xe04f89728003)) (q (w 0x252c00180cf1289 0x259a000c0150002 0x9da001c973143e 0x36c44a9400b8016) (w 0x25c405b8964802f 0x18dc01f402192fa 0x287c2b184010a52 0xc0c233843a806f))) (q (q (w 0x14d44618b31021a 0x38c44b1403f8b1a 0x840018403006e 0x407380f3002a) (w 0x207403081e08003 0x221c44782f71066 0x11ec82a83f70df2 0x6f40d080710652)) (q (w 0x7b400f863d1c6e 0x287c00b4003803e 0x1f744a04017928e 0x4c0d289471b52) (w 0x85c34f8bad0b3e 0x25140de827d002e 0x2612009c0031296 0x4c03182031b62))))) (q (q (q (q (w 0x7c001894b128a 0x251450f86528007 0x54001801381ea 0x1532000c001003a) (w 0x3fb433781d900ea 0xe00f84ff05f2 0x163429a847d0091 0x6e4001834b0806)) (q (w 0x7c27f854d1292 0x66c3f0803a8007 0x1e5c4a380030376 0x7c27f876d0e7e) (w 0x5544a840038d82 0x4444b040178372 0x251c00680b9002e 0xdd2001c01f0006))) (q (q (w 0x25043ee89430ede 0x33d42cf8947001a 0xc4a5801f03fa 0x251c0068066802f) (w 0x7c001894b002e 0x5e0dc803e8007 0x5c3f081bb0075 0x15343cb801f0e7e)) (q (w 0x7c27f876d128e 0x54000800301ce 0x251a00bc6c1003a 0x7c00b80b91c62) (w 0x400180f301ce 0x250a00bc01d002a 0xc079801709d6 0xe0008015003a)))) (q (q (q (w 0x140c37c85110f35 0x23a442981a120aa 0x2254219865f106a 0x34fc173903702ca) (w 0x18f471b82fd0d26 0x5e00f83650ea6 0x13fc010c0270a99 0x5e00b894b003e)) (q (w 0x251c01bc11112a1 0x5c00f85b30172 0x5c010894a802f 0x400184ff003e) (w 0x250a000c015003a 0x193a001c945143e 0x4841fc401791d2 0x16ac26382930a0a))) (q (q (w 0x24e40ae40218862 0x22b4010857701e6 0x2ac1738671111a 0x1d4c1908ab51fda) (w 0x11417c403f86aa 0xd5471880e71792 0x251c00f800d0172 0x18f4257403f807e)) (q (w 0x39c7184045803e 0x6f40bd82f48093 0x18f41aa8bc90636 0x1244a3404b803e) (w 0x16cc02280b90096 0x367201fc01f007e 0xd5455a80498ace 0x344a1804b81ce))))))) (q (q (q (q (q (q (w 0x842bb4061803e 0x6f4429888f115e 0xc8400680610636 0xd5455a8fed0896) (w 0x264a030c1ff003e 0x2fdc09540678222 0x40c0f4800f00ce 0x2e429a8e31022a)) (q (w 0x19e00f84ff001a 0x24e4c280c512fd 0xfc00f806100ce 0x18600e80150002) (w 0x23c2024c0e70091 0x161c2a58233018e 0xd94024896902a6 0xd5455a8fed0896))) (q (q (w 0x12601f801f001a 0x1ad418d81bd161d 0xd5455a8fed0896 0x8cc06388f480cf) (w 0x25fc0a985870a96 0x112c03380f30092 0xd5455a8fed06ca 0xdc05c4049807e)) (q (w 0x24c00f800d801a 0x7c01f80610092 0xde00e8001002a 0x4e01b80150025) (w 0x15425b87a30061 0xec59881e90fc2 0x163471881bb0206 0xc840ae40318a6a)))) (q (q (q (w 0xfe1aa8939037a 0x1db439f80311285 0xfc00f87970746 0x251c00e80010026) (w 0x7c01b81ed002a 0xed40d2803a8003 0x9c4ba87e1055a 0x1db439f83a306aa)) (q (w 0x4e50f801f0f2e 0xf545c7864b12e5 0x163460181230b3e 0xf84234872d1d6e) (w 0x71c01d87dd1296 0x4c4aa85350ea6 0x4e50f801d0002 0x333c32182ad15e5))) (q (q (w 0x6f418d83210a0e 0x7c07986310aea 0x250200ac94306aa 0x1cfc4a5837b03ee) (w 0x4192018c001003e 0x85c81b831d0536 0x6f43a986931a7e 0xde00f864304fa)) (q (w 0x1b0401b800b1291 0x14a42eb87970062 0xc0798015128a 0xe00e80010026) (w 0xb7406a81a100b5 0x22243f8814107ee 0x40dc2d18cef0bba 0x195c0348065175a))))) (q (q (q (q (w 0x17c19c80070d36 0x1dc321827d037a 0x251c009c01f0ea6 0x17a00ac1ff09d6) (w 0x19bc13040318672 0x3e14811856703b2 0x40dc7ea40378e1e 0x1c34d8065175a)) (q (w 0x25c41f080370062 0x1d4c00f82e70c86 0x3bc07484eb1db6 0x1e0ff801501ce) (w 0x4a00ac6f31285 0x251c0f8801501ea 0xc00e8001000e 0x1e1aa80868007))) (q (q (w 0x22c43fb8069033d 0x214c4268e37112e 0x9f4321807110a2 0x1d4c173905f000e) (w 0x40dc6464013803e 0x1a6c32b85ad00d6 0x3640098cf5010a 0x190c82f827d000e)) (q (w 0x4e3a9801f05ce 0xbc414d90990131 0x118455a8ae9068a 0xdc21d856701b2) (w 0x12c1f084691b3a 0xb9c00980e71186 0x7c3a984eb0c86 0x6f400340158bae)))) (q (q (q (w 0x14f400f4007a0be 0x4fc0e5403b89fe 0x190c1aa804516d2 0x5401d403f803e) (w 0xeb41788936802b 0xd1441487f11fda 0xb9c32187f5109a 0x3bc00f80350ea6)) (q (w 0x5a01dc03f01d2 0xec042869b00ca 0x54001401781b2 0x7f200ac01d0002) (w 0x1c4a3861700de 0x3cc29c897e800f 0x2b3444480208077 0x1bc04885e103e6))) (q (q (w 0x1d4c30b8eed0b4e 0x5a003c0070076 0xb9c32183e1006e 0xc4c4b280350ea6) (w 0x4c00f803f01ce 0x1b148304013800e 0x408c0b9850b09ba 0xc405a8139027e)) (q (w 0x169c0208faf00e2 0x4c06886171dda 0xd43a982e70c86 0xc00a801f000e) (w 0x7b4001c001003a 0x1bd41734007803e 0x340034013907e 0x2b2006c01f0006)))))) (q (q (q (q (q (w 0x13ac00ac01f00b2 0x5e0018007001a 0x2722010ca2b0079 0xbcc66881390bb6) (w 0x1b143bf403185f2 0x28c09c80c1014a 0xc40ee80130536 0x2fc051403581a2)) (q (w 0xee068801316e6 0x190c01a8c170439 0x34401881dd0026 0xec4a44035803e) (w 0xdc01a89488077 0xec07380e9027e 0xc40ec83e119aa 0x5400b894701a2))) (q (q (w 0x40038003001a 0x26c1a24031803a 0x90403e88230eee 0x1bd437c819910a6) (w 0x7c321810f0026 0x305c573821c806b 0x190c0a1811f0fe2 0x41ea01bc01f20be)) (q (w 0x35a01dc433183a 0x209c3fd81670992 0x85409e81730076 0xd449e82f7006e) (w 0x16940eb4035821e 0x305c63f80470a16 0x4fc10f821b0536 0x3bc07482f10272)))) (q (q (q (w 0x87c0cf8ae6806f 0xae201dc01f0c86 0x1bec01d8069027a 0xee82f805105ee) (w 0xec0ec8cd51291 0x4c321905f006a 0x34401b801f01a2 0xc400983510c86)) (q (w 0x5400b801f128e 0x40038003001a 0x343462c4001803a 0x6c42c08cfb0a2e) (w 0x16fc71781bb1ca2 0x2412001c4b70a52 0x4c405840018002 0x1304112400782d2))) (q (q (w 0xa002c0cb000a 0x14a400540038cba 0x360e682e88017 0x40068a151775) (w 0x1c248578740801b 0x252400689448027 0x42c000400d928e 0x5e0088000802b)) (q (w 0x13fc00b854d003d 0x1644a8401d801a 0x269a018c01f002e 0x2c842d3872513ca) (w 0x184c00e80359286 0x764a28031002e 0x14c4096825f01c1 0x4097801c8063))))) (q (q (q (q (w 0x5c0268950803b 0x250a01bc01f003a 0x742d38949000a 0x153401b801f002e) (w 0x164a2801f002e 0x1cfc00a812d0545 0x560028001003e 0x8ac51186391295)) (q (w 0x2421d80fb035a 0x97c56d885d07e2 0x1cfc4a7812d036a 0x7c002808d0a62) (w 0x1427f81ed0002 0x2b1c4a14009803e 0x1427f800903da 0x264a0801f002a))) (q (q (w 0x331c24682b11499 0x6c27d85f111da 0x29140e085bf0686 0x14b427f800d003e) (w 0x253c0008005128e 0x1c2c551400d8012 0x2efc00784170dfe 0x2c43a2893301b6)) (q (w 0x38bc1a1885d0036 0x4b4296801f0e7e 0x452285bf0382 0x24006895712be) (w 0x7340d1400d800a 0x8142968593002b 0x7c000800d03de 0x3600284ff0012)))) (q (q (q (w 0x2ad429685670029 0x140008355128e 0x540a48956802b 0x1400680090002) (w 0x7c00284ff03da 0x14c434a8ca28013 0x244ce8171011a 0x4002801d003e)) (q (w 0x2174000400d929e 0x104200ac01f0e7e 0x39f42da81290026 0x1cc2698947072a) (w 0x1a540b889430876 0x2674298808d0022 0x7c00e80050002 0x250400680090c76))) (q (q (w 0x1405780008013 0x3dc00040058012 0x1400f873f0426 0x3ec0da80148013) (w 0x1e400780010252 0x14c400080090106 0xee41b040098002 0x5d4209819d0932)) (q (w 0x319c28b800f08a2 0x1bfc38585c91546 0x5bc32e80310876 0x14c400f8063000a) (w 0x97c00481bf025a 0x2a44016400d8002 0x141bb83f115b6 0x240df812d0a62))))))))) (q (q (q (q (q (q (q (w 0x253c393800104be 0x224003800e800b 0x34fc2cf83f118ce 0x344a58949000a) (w 0x40df812d0a62 0x7c27f81ed0012 0x39644d98668800b 0x1cf401884010a62)) (q (w 0x10ea000c0050002 0x2512002c821049e 0x5c01a40078002 0x5c02c8951000e) (w 0x5c000854d003e 0x1e5c2674001803e 0x267a003c0010bae 0x29e2004c00106fa))) (q (q (w 0x187429184091ae2 0x40f584cd07c2 0x1cfc2eb84ce801b 0x91a009c0010746) (w 0x1e5c0094015856e 0x5e29a8e868027 0x1a443108d6f0d95 0x23cc761808b0b16)) (q (w 0x18f4009897b1402 0x1b22009c02312ea 0x4c28083710622 0x1c5c2fd801712e2) (w 0x19bc34486870e22 0x1d46b88de9152e 0x136c01383e10812 0x253c011800d03d6)))) (q (q (q (w 0x40644a7400d8002 0x5e00080cc8027 0x272003c73f000d 0x24010871b012a) (w 0x16dc1e18efd031a 0x1da465b81b91156 0xeec2cc87ff022e 0x1c000837107c2)) (q (w 0x5a003c94f004e 0x25ec008800d19fa 0x4c4a78023000e 0x3fc000806c800f) (w 0x8c009800712e2 0x13d2003c94d129e 0xdf4531800900ae 0x4340008599022e))) (q (q (w 0x260008599022e 0x2adc38b811709f1 0x361f08661009e 0x253c003853b0011) (w 0x264d88246800f 0x12008c6c90c11 0x4d2002c00108ba 0x2a42be82d90202)) (q (w 0xf340028a2b0ba6 0x41cd8117039e 0x3de42cb868e800b 0x1c3b68117014e) (w 0x1d454b80010e32 0x2cb2009c3e10812 0x192c3038ad70ed6 0x1c3b683bb07c2))))) (q (q (q (q (w 0x117400081170bfe 0x6e0008442802f 0x40f580270025 0x159c6b385488027) (w 0x1c23a861d0a46 0x251c000894503da 0x30b400b401d8326 0x169c7758e1d1292)) (q (w 0x2504013894b000e 0x6407c40178002 0x238c6ec83ad023e 0x40d48b250056) (w 0x6400288ec8033 0x3f44a0801712a2 0x136c013894b0c86 0x400384ff026e))) (q (q (w 0x64c4a3801d0026 0x3a002c94d0036 0xeec00640138816 0x400280070eda) (w 0x16002853b004e 0x41dd8e890391 0x19ec70a871106fa 0x8440e88ae8800f)) (q (w 0x4b4064400d8002 0x5e48289450002 0x13043a981f901a5 0x250c10c833309ce) (w 0x254436084ff000a 0x6600b800500b2 0x26743e782090469 0x143768409011a)))) (q (q (q (w 0x453581eb09fe 0x250c189894a8037 0x5c00c801b003b 0x29a00bc905000a) (w 0x6600089130e32 0xeec12d825d0021 0x4600081eb0472 0x1a00bc0171299)) (q (w 0x1e000805503d6 0x6e002894309ce 0x6c0068007129d 0x7ac002894303da) (w 0x26d2003c00100aa 0x250c4a8801b86da 0x3044803401f80b2 0x57c65c80e70072))) (q (q (w 0x1e4c0a787510f06 0x15bc1be867b1492 0x30d41dd856709ce 0x8e00080051286) (w 0x174615888310ed 0x326440d894f09de 0x6ac2f285a9186a 0x3c66f8a90804f)) (q (w 0xc240fa871b029e 0x19ec1be83050f6e 0x10d4073871d004e 0x17942f4859f0b52) (w 0x7b44a28c990046 0x1b04003832d1286 0x6ac1d180590776 0x1400b801f026e)))))) (q (q (q (q (q (w 0x173c08340078002 0x1c2434381130876 0x1a943f48a730e5e 0xeec38e8adb06fa) (w 0xa1400440238002 0x2fcc05483bf0302 0x5840db8cfb1456 0xeec56d8a910b36)) (q (w 0x26000808b03d6 0x142b3802309cd 0x2439740238bae 0x219469c80e70696) (w 0x16a467688ed129e 0x1794316800d0b3e 0x1f940f584090046 0x318c2eb89450746))) (q (q (w 0x1c4a1894b03da 0x6ac0028059003e 0x2522004c001002e 0x25c106866f0832) (w 0x139c011808f0fd2 0x175c00283bb0ace 0x5c09b832d1296 0x94527400d8002)) (q (w 0x342f285a90f3a 0xab41a58fdd070a 0x2440d8b690c86 0x25144a58c3518c6) (w 0x1c3f2894303da 0x175c1d181ab003e 0x1e0028059002e 0x14a004ccb90bd5)))) (q (q (q (w 0x6a44a288ed0e3a 0x2ba412b80090796 0x253c2738753156a 0x1644a886c1002e) (w 0x144a180071282 0x1c4a086590002 0x41b740098002 0x2b6c38e8020801b)) (q (w 0x70c0068c1b0002 0x8e40088014801b 0x204183807b05c2 0x10240f583bb08ba) (w 0x1c4a080010622 0x32640218c5e802b 0x6a463d8dd9164a 0xe6471b8228803f))) (q (q (w 0x33b4433835b0662 0x2ba42a481330ce2 0x253c2738753156a 0x25140038941001a) (w 0x1644a8801f11da 0x252c00a801d0c86 0x5c00289430012 0x562003c94d0002)) (q (w 0x151c08481b513b2 0x1c2c40c80011576 0x1c330854708a6 0x38a462640098002) (w 0x19f440c800f18ce 0x12c2006c0010776 0x19f44898ec31592 0x241200ac0010776))))) (q (q (q (q (w 0x308440640098012 0x5e0038005129e 0x76000836702f1 0x543d387111a39) (w 0x3e544a240158002 0xc642488d9312a2 0x1db427380070776 0x23b200fc001000a)) (q (w 0x1b7c48c842b00fe 0xf94186860b0696 0x29e400781f50226 0x1c7400687190e2e) (w 0x65439b865b0776 0x7c00080070a5e 0xcfc00b89410356 0x23b2006c009000e))) (q (q (w 0x39c0a386dd00d6 0x5411e80190836 0x25443998e030f7e 0x7c00689450036) (w 0xcfc4a189410356 0x1c32d8009000a 0x364a58001002e 0x1ec20e87350231)) (q (w 0xbaa00ac00103d6 0x1cd40fa83e500fe 0x1c743f1851d001e 0x433081950a5e) (w 0x8d413f8246802f 0x7400a82390022 0x2afc00081eb0776 0x1ccc00086610632)))) (q (q (q (w 0x25141628eeb12a2 0x252400683191b26 0x1c0028943005e 0x18fc72b40118002) (w 0xcc3c6895118aa 0xbc4a48661129e 0x560068011000e 0xa44768d05001d)) (q (w 0x1c7400a848d0936 0x144a182c50c7e 0x3462a8011055a 0x253c019878d12a2) (w 0x1c01789490cc2 0x1684211400f8002 0x13042478571030e 0x1b042eb8017128a))) (q (q (w 0x23b43b681ab0746 0x3c00386450936 0x3400480051286 0x251477582c48013) (w 0x250c6c9802f1292 0x25045bc800d000a 0x3600080070012 0x250400386610f01)) (q (w 0x400689510012 0x26000830c800f 0x7d2006c0010775 0x422e400f8002) (w 0x5600087348023 0x252a000c001083d 0xe00389470006 0x5e0dd82590165))))))) (q (q (q (w 0x251c0dd87d7076d 0xc2a6894d1296 0x116a001c007000a 0x1c5438d887f08ce) (w 0x400a800f0012 0x16fc0e3800d0022 0x55a004c5291c5e 0x38bc000801502d6)) (q (w 0x1c4a380030d82 0x7b41d0894c8003 0x13fc003894712a2 0x1f841668016801f) (w 0x5ac39f87970a52 0x251c3608e57091a 0x461d186930c7e 0x253439b816d0025))) (q (q (w 0xab42df8e2f0022 0x1a4c000863f0a52 0x251c3cb800b1292 0xc00786c1000e) (w 0x400489408003 0x2eb2000c007128e 0x333c3bb86711eee 0x38dc1c383851626)) (q (w 0x2544349875304d2 0x340a586611472 0xbc4a48947058a 0x15344a68943128a) (w 0xc00380050002 0x42a6894d0322 0x28007128e 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.H1 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h27 h28 h44 h58 h59 h64 h78 h79 h91 h100 h114 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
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
  have u17 := (R (R Z3985 u27 27) u91 91)
  have u81 := (R (R Z3986 u27 27) u91 91)
  have u33 := (R (R Z4051 u27 27) u91 91)
  have u97 := (R (R Z4052 u27 27) u91 91)
  have u53 := (R (R Z4059 u27 27) u91 91)
  have u117 := (R (R Z4060 u27 27) u91 91)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u131 := (R Z3340 u205 205)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2598907 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3352,(R u1 Z3 1),(R u1 Z3 1)⟩,(R (R Z958 u17 17) u27 27),(R u100 Z1799 100),(R u114 Z2579 114)⟩,⟨⟨Z181,Z3639,Z181,Z181⟩,(R u85 Z1157 85),(R u101 Z1996 101),Z2793⟩,⟨⟨(R u78 Z491 78),Z3922,(R u78 Z491 78),(R u78 Z491 78)⟩,Z1328,Z2181,(R u121 Z2931 121)⟩,⟨⟨(R u78 Z715 78),Z4138,(R u78 Z715 78),(R u78 Z715 78)⟩,Z1548,(R u78 Z2359 78),Z3186⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3445,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1016,(R u100 Z1865 100),(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z3694,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,Z1193,(R u100 Z2042 100),(R Z2829 u53 53)⟩,⟨⟨Z521,Z4025,Z521,Z521⟩,Z1439,Z2250,(R u121 (R u114 Z2974 114) 121)⟩,⟨(R u79 Z775 79),(R Z1601 u91 91),Z2383,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3501,(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z1907 37),Z2656⟩,⟨⟨Z400,Z3774,Z400,Z400⟩,Z1218,(R u57 Z2067 57),Z2859⟩,⟨⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R (R Z4050 u27 27) u91 91),(R (R (R Z588 u28 28) u44 44) u140 140),(R (R (R Z588 u28 28) u44 44) u140 140)⟩,(R u85 Z1481 85),(R u100 Z2266 100),Z3091⟩,⟨(R u79 Z810 79),Z1648,Z2416,Z3296⟩⟩,⟨⟨⟨Z146,Z3599,Z146,Z146⟩,(R u85 Z1108 85),Z1958,(R u114 (R u100 Z2687 100) 114)⟩,⟨⟨(R u65 Z449 65),Z3868,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u121 Z1268 121),(R (R (R Z2140 u44 44) u58 58) u170 170),Z2900⟩,⟨⟨Z618,Z4078,Z618,Z618⟩,Z1527,(R u101 Z2317 101),(R u121 Z3137 121)⟩,⟨(R (R Z906 u17 17) u50 50),(R u114 (R u100 Z1752 100) 114),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3312⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3378,(R u65 Z19 65),(R u65 Z19 65)⟩,Z969,Z1809,(R u114 Z2589 114)⟩,⟨⟨(R u100 Z185 100),Z3645,(R u100 Z185 100),(R u100 Z185 100)⟩,(R u85 Z1167 85),(R u101 Z2000 101),(R u114 Z2797 114)⟩,⟨⟨(R u78 Z497 78),Z3929,(R u78 Z497 78),(R u78 Z497 78)⟩,Z1337,(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z2935 121)⟩,⟨⟨(R u78 Z721 78),Z4151,(R u78 Z721 78),(R u78 Z721 78)⟩,(R (R Z1574 u15 15) u27 27),Z2366,Z3204⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3469,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1026,(R u100 Z1869 100),Z2630⟩,⟨⟨(R u79 Z335 79),Z3745,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1197,Z2046,Z2840⟩,⟨⟨Z542,Z4032,Z542,Z542⟩,(R Z1443 u91 91),(R u100 Z2254 100),(R u121 Z2978 121)⟩,⟨Z795,Z1614,Z2390,Z3240⟩⟩,⟨⟨⟨(R Z113 u131 131),Z3517,(R Z113 u131 131),(R Z113 u131 131)⟩,Z1076,(R u37 Z1912 37),(R u114 Z2675 114)⟩,⟨⟨Z405,Z3800,Z405,Z405⟩,Z1222,(R u57 Z2080 57),Z2875⟩,⟨⟨Z595,(R (R Z4058 u27 27) u91 91),Z595,Z595⟩,Z1496,Z2272,Z3101⟩,⟨(R u78 Z814 78),Z1654,(R u79 Z2421 79),Z3300⟩⟩,⟨⟨⟨Z155,Z3604,Z155,Z155⟩,(R u85 Z1112 85),(R u37 Z1969 37),Z2691⟩,⟨⟨Z462,Z3900,Z462,Z462⟩,Z1288,Z2150,Z2908⟩,⟨⟨(R u79 (R u78 Z645 78) 79),Z4120,(R u79 (R u78 Z645 78) 79),(R u79 (R u78 Z645 78) 79)⟩,Z1533,Z2330,(R u121 Z3150 121)⟩,⟨Z923,(R u114 Z1757 114),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3317⟩⟩⟩,⟨⟨⟨⟨Z35,Z3417,Z35,Z35⟩,(R (R Z988 u81 81) u91 91),(R u100 Z1846 100),(R u114 Z2593 114)⟩,⟨⟨(R (R Z272 u5 5) u14 14),Z3661,(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,(R u85 Z1171 85),Z2020,Z2806⟩,⟨⟨Z501,Z3936,Z501,Z501⟩,Z1431,Z2207,(R u121 Z2939 121)⟩,⟨⟨(R u79 Z754 79),Z4163,(R u79 Z754 79),(R u79 Z754 79)⟩,(R (R Z1579 u15 15) u27 27),(R u78 Z2370 78),Z3208⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3488,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1037,(R u37 Z1879 37),Z2642⟩,⟨⟨(R Z349 u69 69),Z3752,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1202,(R u100 Z2050 100),Z2850⟩,⟨⟨(R u79 Z551 79),Z4039,(R u79 Z551 79),(R u79 Z551 79)⟩,(R u21 Z1449 21),(R u100 Z2258 100),(R u121 Z2982 121)⟩,⟨(R (R Z799 u14 14) u15 15),(R (R (R Z1629 u28 28) u64 64) u160 160),(R Z2406 u15 15),Z3261⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3524,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1081 21),(R u101 Z1934 101),(R u100 Z2679 100)⟩,⟨⟨(R u1 Z417 1),Z3816,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1226,(R u121 Z2100 121),(R (R Z2883 u64 64) u184 184)⟩,⟨⟨Z605,(R (R Z4064 u27 27) u91 91),Z605,Z605⟩,Z1507,(R u37 Z2284 37),Z3105⟩,⟨(R u78 Z818 78),Z1658,(R u79 Z2427 79),Z3304⟩⟩,⟨⟨⟨Z172,Z3610,Z172,Z172⟩,(R u21 Z1131 21),(R u37 Z1973 37),Z2767⟩,⟨⟨Z474,Z3907,Z474,Z474⟩,Z1305,Z2158,(R u57 Z2923 57)⟩,⟨⟨(R u78 Z651 78),Z4124,(R u78 Z651 78),(R u78 Z651 78)⟩,Z1539,Z2341,Z3167⟩,⟨(R u114 Z927 114),Z1783,Z2483,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3427,(R u1 Z41 1),(R u1 Z41 1)⟩,(R (R Z1011 u28 28) u148 148),(R u100 Z1851 100),Z2606⟩,⟨⟨(R u78 Z290 78),Z3668,(R u78 Z290 78),(R u78 Z290 78)⟩,Z1188,Z2027,Z2814⟩,⟨⟨Z505,Z4017,Z505,Z505⟩,Z1435,Z2219,(R u121 Z2943 121)⟩,⟨⟨(R u79 Z771 79),Z4167,(R u79 Z771 79),(R u79 Z771 79)⟩,Z1588,(R u78 Z2374 78),Z3225⟩⟩,⟨⟨⟨Z88,Z3495,Z88,Z88⟩,Z1041,(R u101 Z1895 101),Z2646⟩,⟨⟨(R Z375 u136 136),Z3757,(R Z375 u136 136),(R Z375 u136 136)⟩,Z1214,(R u100 Z2055 100),(R Z2854 u117 117)⟩,⟨⟨Z566,Z4046,Z566,Z566⟩,(R u21 Z1458 21),Z2262,(R u121 Z3036 121)⟩,⟨(R u79 (R u78 Z806 78) 79),Z1639,(R u79 Z2412 79),Z3292⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3557,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1103 85),(R u101 Z1939 101),(R u100 Z2683 100)⟩,⟨⟨(R u65 Z434 65),Z3823,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1235,(R Z2112 u97 97),Z2888⟩,⟨⟨Z614,Z4072,Z614,Z614⟩,Z1518,(R u101 Z2304 101),(R u57 Z3117 57)⟩,⟨Z883,(R (R (R Z1735 u33 33) u36 36) u50 50),Z2437,Z3308⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3632,(R u100 Z176 100),(R u100 Z176 100)⟩,(R u21 Z1143 21),(R u101 Z1986 101),(R (R Z2778 u50 50) u53 53)⟩,⟨⟨(R Z484 u14 14),Z3914,(R Z484 u14 14),(R Z484 u14 14)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2167,(R u57 Z2927 57)⟩,⟨⟨(R u78 Z703 78),Z4131,(R u78 Z703 78),(R u78 Z703 78)⟩,(R u78 Z1543 78),(R Z2353 u14 14),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z936,(R (R Z1788 u33 33) u36 36),Z2487,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3353,(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R Z960 u17 17) u27 27),(R u100 Z1800 100),(R u114 Z2580 114)⟩,⟨⟨(R u100 Z182 100),Z3641,(R u100 Z182 100),(R u100 Z182 100)⟩,(R u85 Z1158 85),(R u101 Z1997 101),Z2794⟩,⟨⟨(R u78 Z492 78),Z3923,(R u78 Z492 78),(R u78 Z492 78)⟩,Z1331,Z2188,(R u121 Z2932 121)⟩,⟨⟨(R u78 Z718 78),Z4139,(R u78 Z718 78),(R u78 Z718 78)⟩,Z1553,Z2361,Z3188⟩⟩,⟨⟨⟨(R Z61 u130 130),Z3446,(R Z61 u130 130),(R Z61 u130 130)⟩,Z1017,(R u100 Z1866 100),(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R u79 Z331 79),Z3697,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1194,(R u100 Z2043 100),Z2837⟩,⟨⟨(R (R Z533 u15 15) u27 27),Z4027,(R (R Z533 u15 15) u27 27),(R (R Z533 u15 15) u27 27)⟩,Z1440,(R u100 Z2251 100),(R u121 Z2975 121)⟩,⟨(R u79 Z776 79),Z1606,Z2385,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3503,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1060 85),(R u37 Z1908 37),Z2665⟩,⟨⟨Z401,Z3793,Z401,Z401⟩,Z1219,(R u57 Z2070 57),Z2862⟩,⟨⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R (R Z4054 u27 27) u91 91),(R (R (R Z589 u28 28) u44 44) u140 140),(R (R (R Z589 u28 28) u44 44) u140 140)⟩,(R u85 Z1487 85),(R u100 Z2267 100),Z3097⟩,⟨(R u79 Z811 79),Z1650,(R u79 Z2417 79),Z3297⟩⟩,⟨⟨⟨Z147,Z3601,Z147,Z147⟩,(R u85 Z1109 85),(R u37 Z1959 37),(R u114 Z2688 114)⟩,⟨⟨(R u65 Z450 65),Z3870,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u121 Z1271 121),(R (R (R Z2141 u44 44) u58 58) u170 170),Z2901⟩,⟨⟨(R (R (R Z639 u5 5) u14 14) u15 15),Z4114,(R (R (R Z639 u5 5) u14 14) u15 15),(R (R (R Z639 u5 5) u14 14) u15 15)⟩,(R u78 Z1529 78),(R u101 Z2320 101),(R u121 Z3138 121)⟩,⟨(R (R Z908 u17 17) u50 50),(R u100 Z1753 100),(R (R Z2457 u44 44) u176 176),Z3314⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3382,(R u65 Z21 65),(R u65 Z21 65)⟩,Z972,Z1810,(R u114 Z2590 114)⟩,⟨⟨(R u100 Z186 100),Z3647,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u85 Z1168 85),Z2009,(R u114 Z2798 114)⟩,⟨⟨(R u78 Z498 78),Z3930,(R u78 Z498 78),(R u78 Z498 78)⟩,Z1338,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z2936 121)⟩,⟨⟨(R u78 Z722 78),Z4152,(R u78 Z722 78),(R u78 Z722 78)⟩,(R (R Z1576 u15 15) u27 27),Z2367,Z3205⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3471,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1029,(R u100 Z1870 100),Z2636⟩,⟨⟨(R u79 Z343 79),Z3746,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1199,Z2047,Z2841⟩,⟨⟨(R u79 Z543 79),Z4033,(R u79 Z543 79),(R u79 Z543 79)⟩,(R Z1444 u91 91),Z2255,(R u121 Z2979 121)⟩,⟨Z796,Z1620,Z2394,Z3258⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3519,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1077 21),(R u37 Z1913 37),(R u114 (R u100 Z2676 100) 114)⟩,⟨⟨Z406,Z3810,Z406,Z406⟩,Z1223,(R Z2086 u33 33),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z597,(R (R Z4061 u27 27) u91 91),Z597,Z597⟩,Z1500,Z2276,Z3102⟩,⟨(R u78 Z815 78),Z1655,(R u79 Z2424 79),Z3301⟩⟩,⟨⟨⟨Z158,Z3606,Z158,Z158⟩,Z1128,(R u37 Z1970 37),(R u100 Z2692 100)⟩,⟨⟨Z463,Z3901,Z463,Z463⟩,Z1293,Z2152,Z2909⟩,⟨⟨(R u79 (R u78 Z647 78) 79),Z4121,(R u79 (R u78 Z647 78) 79),(R u79 (R u78 Z647 78) 79)⟩,(R u78 Z1536 78),Z2332,(R Z3155 u117 117)⟩,⟨(R u114 Z924 114),(R u114 Z1758 114),Z2464,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3418,(R u1 Z37 1),(R u1 Z37 1)⟩,Z989,(R u100 Z1848 100),Z2594⟩,⟨⟨(R u78 Z284 78),Z3663,(R u78 Z284 78),(R u78 Z284 78)⟩,Z1180,Z2021,Z2811⟩,⟨⟨(R u78 Z502 78),Z3937,(R u78 Z502 78),(R u78 Z502 78)⟩,Z1432,Z2214,(R u121 Z2940 121)⟩,⟨⟨(R u79 Z756 79),Z4164,(R u79 Z756 79),(R u79 Z756 79)⟩,(R u79 Z1582 79),(R u78 Z2371 78),Z3209⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3489,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1038,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2643⟩,⟨⟨Z353,Z3754,Z353,Z353⟩,Z1203,Z2051,Z2851⟩,⟨⟨(R u79 Z556 79),Z4040,(R u79 Z556 79),(R u79 Z556 79)⟩,(R u21 Z1452 21),Z2259,(R u121 Z3026 121)⟩,⟨(R (R Z801 u14 14) u15 15),(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2408 u15 15),Z3262⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3525,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1083 21),(R u101 Z1936 101),Z2680⟩,⟨⟨(R u1 Z420 1),Z3817,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1227,(R u121 Z2102 121),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨Z607,Z4068,Z607,Z607⟩,Z1511,(R u37 Z2287 37),(R u57 Z3106 57)⟩,⟨(R u78 Z819 78),Z1712,(R u79 Z2428 79),Z3305⟩⟩,⟨⟨⟨Z173,Z3611,Z173,Z173⟩,(R u21 Z1133 21),(R u37 Z1974 37),Z2768⟩,⟨⟨Z475,Z3908,Z475,Z475⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2164,(R u57 Z2924 57)⟩,⟨⟨(R u79 Z656 79),Z4126,(R u79 Z656 79),(R u79 Z656 79)⟩,(R u78 Z1540 78),Z2343,Z3168⟩,⟨(R u114 Z928 114),Z1785,Z2484,Z3322⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3428,(R u1 Z42 1),(R u1 Z42 1)⟩,(R (R Z1013 u28 28) u148 148),(R u100 Z1855 100),Z2607⟩,⟨⟨(R u78 Z291 78),Z3670,(R u78 Z291 78),(R u78 Z291 78)⟩,Z1189,Z2031,Z2815⟩,⟨⟨Z509,(R (R Z4018 u27 27) u91 91),Z509,Z509⟩,Z1436,Z2220,(R u121 Z2944 121)⟩,⟨(R u79 Z772 79),(R u79 Z1589 79),(R u78 Z2375 78),Z3227⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3496,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1044 21),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2647⟩,⟨⟨(R Z376 u136 136),Z3765,(R Z376 u136 136),(R Z376 u136 136)⟩,Z1215,(R u100 Z2056 100),(R Z2855 u117 117)⟩,⟨⟨Z567,Z4047,Z567,Z567⟩,(R u21 Z1462 21),(R u100 Z2263 100),(R u121 Z3037 121)⟩,⟨(R u79 (R u78 Z807 78) 79),Z1641,Z2413,Z3293⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3559,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1104 85),(R u101 Z1940 101),(R u114 Z2684 114)⟩,⟨⟨(R u65 Z437 65),Z3825,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u57 Z1242 57),Z2117,Z2894⟩,⟨⟨Z615,Z4075,Z615,Z615⟩,(R Z1521 u14 14),(R u101 Z2311 101),(R u57 Z3118 57)⟩,⟨Z894,(R u100 Z1749 100),Z2439,Z3309⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3633,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u21 Z1144 21),(R u101 Z1987 101),(R u114 Z2790 114)⟩,⟨⟨(R u78 Z486 78),Z3915,(R u78 Z486 78),(R u78 Z486 78)⟩,Z1316,Z2168,(R u57 Z2928 57)⟩,⟨⟨(R u78 Z704 78),Z4132,(R u78 Z704 78),(R u78 Z704 78)⟩,Z1544,(R Z2354 u14 14),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z943,(R u100 Z1796 100),Z2488,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3357,(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R Z962 u17 17) u27 27),(R u100 Z1801 100),(R u114 Z2586 114)⟩,⟨⟨(R u100 Z183 100),Z3642,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u85 Z1159 85),(R u101 Z1998 101),Z2795⟩,⟨⟨Z495,(R (R Z3924 u27 27) u91 91),Z495,Z495⟩,Z1335,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z2933 121)⟩,⟨⟨(R u78 Z719 78),Z4140,(R u78 Z719 78),(R u78 Z719 78)⟩,Z1557,(R u78 Z2362 78),Z3198⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3447,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1020,(R u100 Z1867 100),(R (R Z2618 u59 59) u179 179)⟩,⟨⟨Z333,Z3742,Z333,Z333⟩,Z1195,(R u100 Z2044 100),Z2838⟩,⟨⟨(R (R Z538 u15 15) u27 27),Z4030,(R (R Z538 u15 15) u27 27),(R (R Z538 u15 15) u27 27)⟩,(R Z1441 u91 91),Z2252,(R u121 Z2976 121)⟩,⟨Z777,Z1608,Z2387,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3505,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1066 85),(R u37 Z1910 37),(R (R Z2670 u36 36) u50 50)⟩,⟨⟨Z403,Z3794,Z403,Z403⟩,Z1220,(R u57 Z2074 57),Z2863⟩,⟨⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R (R Z4055 u27 27) u91 91),(R (R (R Z590 u28 28) u44 44) u140 140),(R (R (R Z590 u28 28) u44 44) u140 140)⟩,(R u85 Z1490 85),Z2268,Z3099⟩,⟨(R u79 Z812 79),Z1651,(R u79 Z2418 79),Z3298⟩⟩,⟨⟨⟨Z149,Z3602,Z149,Z149⟩,(R u85 Z1110 85),(R u37 Z1960 37),(R u114 (R u100 Z2689 100) 114)⟩,⟨⟨Z455,Z3872,Z455,Z455⟩,(R u121 Z1280 121),(R (R (R Z2143 u44 44) u58 58) u170 170),Z2906⟩,⟨⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z4115,(R (R (R Z640 u5 5) u14 14) u15 15),(R (R (R Z640 u5 5) u14 14) u15 15)⟩,Z1530,Z2325,(R u121 Z3143 121)⟩,⟨Z920,(R u114 (R u100 Z1754 100) 114),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3315⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3384,(R u65 Z25 65),(R u65 Z25 65)⟩,Z981,Z1811,(R u114 Z2591 114)⟩,⟨⟨(R u100 Z187 100),Z3649,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u85 Z1169 85),Z2011,Z2799⟩,⟨⟨Z499,Z3931,Z499,Z499⟩,Z1339,(R (R Z2196 u59 59) u171 171),(R u121 Z2937 121)⟩,⟨⟨(R u78 Z723 78),Z4153,(R u78 Z723 78),(R u78 Z723 78)⟩,(R Z1577 u15 15),(R u78 Z2368 78),Z3206⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3473,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1032,(R u37 Z1873 37),Z2639⟩,⟨⟨(R u79 Z344 79),Z3747,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1200,(R u100 Z2048 100),Z2842⟩,⟨⟨(R u79 Z545 79),(R (R Z4034 u27 27) u91 91),(R u79 Z545 79),(R u79 Z545 79)⟩,(R Z1445 u91 91),Z2256,(R u121 (R u114 Z2980 114) 121)⟩,⟨Z797,(R (R Z1627 u28 28) u160 160),Z2399,Z3259⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3521,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1078 21),(R u101 Z1932 101),(R u114 Z2677 114)⟩,⟨⟨(R u1 Z408 1),Z3811,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1224,(R u121 Z2093 121),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨Z599,(R (R Z4062 u27 27) u91 91),Z599,Z599⟩,Z1501,(R u37 Z2278 37),Z3103⟩,⟨(R u78 Z816 78),Z1656,Z2425,Z3302⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3608,(R Z163 u36 36),(R Z163 u36 36)⟩,Z1129,(R u37 Z1971 37),(R u100 Z2693 100)⟩,⟨⟨Z469,(R (R Z3902 u27 27) u91 91),Z469,Z469⟩,Z1294,Z2154,Z2910⟩,⟨⟨(R u79 (R u78 Z648 78) 79),Z4122,(R u79 (R u78 Z648 78) 79),(R u79 (R u78 Z648 78) 79)⟩,Z1537,Z2335,Z3158⟩,⟨(R u114 Z925 114),Z1765,Z2475,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3424,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1001,(R u100 Z1849 100),Z2597⟩,⟨⟨(R u78 Z287 78),Z3665,(R u78 Z287 78),(R u78 Z287 78)⟩,Z1182,Z2025,Z2812⟩,⟨⟨(R u78 Z503 78),Z3938,(R u78 Z503 78),(R u78 Z503 78)⟩,Z1433,Z2217,(R u121 Z2941 121)⟩,⟨⟨(R u79 Z764 79),Z4165,(R u79 Z764 79),(R u79 Z764 79)⟩,Z1583,Z2372,Z3210⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3491,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1039,(R u101 Z1889 101),Z2644⟩,⟨⟨Z371,Z3755,Z371,Z371⟩,Z1205,Z2053,Z2852⟩,⟨⟨(R Z562 u91 91),Z4041,(R Z562 u91 91),(R Z562 u91 91)⟩,(R u21 Z1455 21),(R u100 Z2260 100),(R u121 Z3027 121)⟩,⟨(R u79 (R u78 Z804 78) 79),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2409,Z3263⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3545,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1084 21),(R u101 Z1937 101),(R u100 Z2681 100)⟩,⟨⟨(R u1 Z421 1),Z3820,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1228,(R u121 Z2106 121),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨Z612,Z4069,Z612,Z612⟩,Z1513,(R u37 Z2290 37),(R u57 Z3111 57)⟩,⟨Z821,Z1730,Z2429,Z3306⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3612,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u21 Z1140 21),(R Z1983 u167 167),Z2769⟩,⟨⟨Z479,Z3909,Z479,Z479⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2165,(R u57 Z2925 57)⟩,⟨⟨(R u79 Z657 79),Z4129,(R u79 Z657 79),(R u79 Z657 79)⟩,Z1541,Z2346,Z3178⟩,⟨(R u114 Z929 114),(R (R Z1786 u33 33) u36 36),Z2485,Z3323⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3430,(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R Z1014 u28 28) u148 148),(R u100 Z1859 100),Z2610⟩,⟨⟨(R Z296 u69 69),Z3689,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1191,(R Z2033 u36 36),Z2823⟩,⟨⟨Z512,Z4019,Z512,Z512⟩,Z1437,Z2221,(R u121 Z2945 121)⟩,⟨(R u79 Z773 79),(R u79 Z1595 79),Z2376,Z3231⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3498,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1046 21),Z1905,Z2652⟩,⟨⟨(R Z378 u136 136),Z3769,(R Z378 u136 136),(R Z378 u136 136)⟩,Z1216,Z2057,(R Z2856 u117 117)⟩,⟨⟨Z570,Z4048,Z570,Z570⟩,(R Z1470 u157 157),(R u100 Z2264 100),(R u121 Z3039 121)⟩,⟨(R u79 Z808 79),Z1645,Z2414,Z3294⟩⟩,⟨⟨⟨Z139,Z3560,Z139,Z139⟩,(R u85 Z1106 85),(R u101 Z1941 101),(R u114 (R u100 Z2685 100) 114)⟩,⟨⟨(R u65 Z440 65),Z3854,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u57 Z1245 57),Z2135,Z2896⟩,⟨⟨Z616,Z4076,Z616,Z616⟩,(R Z1524 u14 14),(R u101 Z2313 101),(R Z3129 u53 53)⟩,⟨Z897,(R u114 (R u100 Z1750 100) 114),Z2444,Z3310⟩⟩,⟨⟨⟨Z178,Z3635,Z178,Z178⟩,(R Z1154 u151 151),(R u101 Z1988 101),(R u114 Z2791 114)⟩,⟨⟨Z488,Z3916,Z488,Z488⟩,Z1322,Z2169,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R u78 Z705 78),Z4134,(R u78 Z705 78),(R u78 Z705 78)⟩,(R u78 Z1545 78),Z2356,(R (R Z3183 u58 58) u190 190)⟩,⟨Z946,(R u100 Z1797 100),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3328⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3359,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z968,Z1808,(R u114 Z2588 114)⟩,⟨⟨Z184,Z3644,Z184,Z184⟩,(R u85 Z1166 85),(R u101 Z1999 101),(R u114 Z2796 114)⟩,⟨⟨(R u78 Z496 78),Z3925,(R u78 Z496 78),(R u78 Z496 78)⟩,Z1336,(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z2934 121)⟩,⟨⟨(R u78 Z720 78),Z4150,(R u78 Z720 78),(R u78 Z720 78)⟩,Z1562,(R u78 Z2365 78),Z3199⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3449,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1023,(R u100 Z1868 100),(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R u79 Z334 79),Z3743,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1196,Z2045,Z2839⟩,⟨⟨(R u79 Z539 79),Z4031,(R u79 Z539 79),(R u79 Z539 79)⟩,(R Z1442 u91 91),Z2253,(R u121 (R u114 Z2977 114) 121)⟩,⟨Z794,Z1609,Z2388,Z3239⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3506,(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z1911 37),(R u114 Z2674 114)⟩,⟨⟨Z404,Z3795,Z404,Z404⟩,Z1221,(R u57 Z2076 57),Z2869⟩,⟨⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R (R Z4056 u27 27) u91 91),(R (R (R Z591 u28 28) u44 44) u140 140),(R (R (R Z591 u28 28) u44 44) u140 140)⟩,(R u85 Z1493 85),(R u100 Z2269 100),Z3100⟩,⟨(R u79 Z813 79),Z1653,Z2420,Z3299⟩⟩,⟨⟨⟨Z152,Z3603,Z152,Z152⟩,(R u85 Z1111 85),(R u37 Z1961 37),(R u100 Z2690 100)⟩,⟨⟨Z459,Z3895,Z459,Z459⟩,(R (R Z1282 u81 81) u91 91),Z2144,Z2907⟩,⟨⟨(R (R (R Z642 u5 5) u14 14) u15 15),Z4117,(R (R (R Z642 u5 5) u14 14) u15 15),(R (R (R Z642 u5 5) u14 14) u15 15)⟩,(R u78 Z1532 78),Z2329,(R u121 Z3144 121)⟩,⟨(R u114 Z922 114),(R u114 Z1755 114),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3316⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3412,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R (R Z983 u81 81) u91 91),(R Z1817 u97 97),(R u114 Z2592 114)⟩,⟨⟨Z247,Z3651,Z247,Z247⟩,(R u85 Z1170 85),Z2019,(R Z2803 u117 117)⟩,⟨⟨Z500,Z3933,Z500,Z500⟩,Z1340,Z2201,(R u121 Z2938 121)⟩,⟨⟨(R u79 Z751 79),Z4162,(R u79 Z751 79),(R u79 Z751 79)⟩,(R (R Z1578 u15 15) u27 27),Z2369,Z3207⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3475,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1036,(R u37 Z1875 37),Z2641⟩,⟨⟨(R u79 Z346 79),Z3749,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1201,(R u100 Z2049 100),Z2849⟩,⟨⟨Z547,Z4035,Z547,Z547⟩,Z1447,(R u100 Z2257 100),(R u121 (R u114 Z2981 114) 121)⟩,⟨(R (R Z798 u14 14) u15 15),(R (R (R Z1628 u28 28) u64 64) u160 160),(R Z2404 u15 15),Z3260⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3522,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1080 21),(R u101 Z1933 101),Z2678⟩,⟨⟨(R u1 Z414 1),Z3813,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1225,(R u121 Z2096 121),(R Z2882 u184 184)⟩,⟨⟨Z601,(R (R Z4063 u27 27) u91 91),Z601,Z601⟩,Z1504,(R u37 Z2281 37),Z3104⟩,⟨(R u78 Z817 78),Z1657,(R u79 Z2426 79),Z3303⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3609,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u21 Z1130 21),(R u37 Z1972 37),Z2753⟩,⟨⟨Z473,Z3903,Z473,Z473⟩,Z1296,Z2156,Z2911⟩,⟨⟨(R u78 Z650 78),Z4123,(R u78 Z650 78),(R u78 Z650 78)⟩,(R u78 Z1538 78),Z2340,Z3166⟩,⟨Z926,Z1782,Z2482,Z3320⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3425,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z1010 u28 28) u148 148),(R u100 Z1850 100),Z2600⟩,⟨⟨(R u78 Z288 78),Z3666,(R u78 Z288 78),(R u78 Z288 78)⟩,Z1187,Z2026,Z2813⟩,⟨⟨(R u78 Z504 78),Z3939,(R u78 Z504 78),(R u78 Z504 78)⟩,Z1434,Z2218,(R u121 Z2942 121)⟩,⟨⟨(R u79 Z766 79),Z4166,(R u79 Z766 79),(R u79 Z766 79)⟩,(R u79 Z1587 79),(R u78 Z2373 78),Z3211⟩⟩,⟨⟨⟨Z87,Z3493,Z87,Z87⟩,Z1040,(R u101 Z1891 101),Z2645⟩,⟨⟨(R Z374 u136 136),Z3756,(R Z374 u136 136),(R Z374 u136 136)⟩,Z1213,(R u100 Z2054 100),(R Z2853 u117 117)⟩,⟨⟨Z565,Z4043,Z565,Z565⟩,(R u21 Z1456 21),Z2261,(R u121 Z3028 121)⟩,⟨(R u79 (R u78 Z805 78) 79),Z1637,Z2411,Z3291⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3546,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1085 21),(R u101 Z1938 101),Z2682⟩,⟨⟨(R Z429 u137 137),Z3821,(R Z429 u137 137),(R Z429 u137 137)⟩,Z1231,(R u121 Z2109 121),Z2887⟩,⟨⟨Z613,Z4070,Z613,Z613⟩,Z1515,(R Z2299 u173 173),(R u57 Z3112 57)⟩,⟨Z822,(R (R (R Z1733 u33 33) u36 36) u50 50),Z2435,Z3307⟩⟩,⟨⟨⟨Z175,Z3613,Z175,Z175⟩,(R u21 Z1142 21),(R u101 Z1985 101),(R (R Z2776 u50 50) u53 53)⟩,⟨⟨(R Z480 u14 14),Z3911,(R Z480 u14 14),(R Z480 u14 14)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2166,(R u57 Z2926 57)⟩,⟨⟨(R u78 Z702 78),Z4130,(R u78 Z702 78),(R u78 Z702 78)⟩,(R u78 Z1542 78),(R Z2351 u14 14),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R Z930 u81 81),(R (R Z1787 u33 33) u36 36),Z2486,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3441,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R Z1015 u28 28) u148 148),(R u100 Z1862 100),Z2613⟩,⟨⟨(R (R Z324 u5 5) u15 15),Z3690,(R (R Z324 u5 5) u15 15),(R (R Z324 u5 5) u15 15)⟩,Z1192,(R Z2034 u36 36),Z2824⟩,⟨⟨Z516,Z4024,Z516,Z516⟩,Z1438,Z2222,(R u121 Z2973 121)⟩,⟨(R u79 Z774 79),(R u79 Z1599 79),Z2382,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3500,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1050 21),(R u37 Z1906 37),Z2654⟩,⟨⟨(R Z379 u136 136),Z3773,(R Z379 u136 136),(R Z379 u136 136)⟩,Z1217,Z2064,(R Z2858 u117 117)⟩,⟨⟨Z576,Z4049,Z576,Z576⟩,(R u85 Z1475 85),Z2265,Z3052⟩,⟨(R u79 Z809 79),Z1647,(R u79 Z2415 79),Z3295⟩⟩,⟨⟨⟨Z141,Z3598,Z141,Z141⟩,(R u85 Z1107 85),Z1957,(R u114 Z2686 114)⟩,⟨⟨(R u65 Z447 65),Z3866,(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R Z1256 u17 17) u27 27),(R (R (R Z2138 u44 44) u58 58) u170 170),Z2899⟩,⟨⟨Z617,Z4077,Z617,Z617⟩,(R Z1525 u14 14),(R u101 Z2316 101),(R u121 Z3132 121)⟩,⟨Z900,(R u100 Z1751 100),Z2450,Z3311⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3637,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u85 Z1156 85),(R u101 Z1995 101),(R u114 Z2792 114)⟩,⟨⟨Z489,Z3917,Z489,Z489⟩,Z1325,Z2170,(R u121 Z2930 121)⟩,⟨⟨(R u78 Z709 78),Z4137,(R u78 Z709 78),(R u78 Z709 78)⟩,(R u78 Z1546 78),Z2358,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R (R Z957 u17 17) u27 27),(R u100 Z1798 100),(R u121 (R u114 Z2516 114) 121),Z3351⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
