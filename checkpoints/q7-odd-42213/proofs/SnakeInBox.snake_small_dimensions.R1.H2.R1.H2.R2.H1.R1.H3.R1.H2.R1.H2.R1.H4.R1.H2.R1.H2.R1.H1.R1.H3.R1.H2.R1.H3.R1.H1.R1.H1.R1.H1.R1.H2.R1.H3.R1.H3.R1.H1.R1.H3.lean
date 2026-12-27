import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s1561417 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 109963242962996) (lf 57349) (lf 57349)) (lf 483375) (lf 14027448519) (lf 208915598884972)) (node (lf 110512261111941) (lf 12148170899) (lf 990910679573102740) (lf 3490077)) (node (lf 117110136348821) (lf 139100905906333) (lf 12913153249393756454942) (lf 3539285)) (node (lf 8191210140077751713934) (lf 13490512007) (lf 1958123) (lf 86871887822876))) (node (node (node (lf 1409359877) (lf 15301640259) (lf 1409359877) (lf 1409359877)) (lf 7315234853) (lf 5436448841) (lf 17248936159)) (node (lf 113810124972175) (lf 846776247694688404) (lf 999917878962077846) (lf 3260715)) (node (lf 118208171532435) (lf 4228358193) (lf 193520556818512) (lf 3539297)) (node (lf 29140078370853) (lf 12101532530700077006856) (lf 1067481769849749676) (lf 10940039198))) (node (node (node (lf 2617319431) (lf 125358553464916) (lf 2617319431) (lf 2617319431)) (lf 3154436111) (lf 1008921229322158224) (lf 3227907)) (node (lf 7674638256168252833928) (lf 4228341787) (lf 14832853203) (lf 3375425)) (node (lf 87421711769747) (lf 1613893) (lf 1876195) (lf 3482023)) (node (lf 125906229436549) (lf 12175328519692063703106) (lf 974899) (lf 548899))) (node (node (node (lf 1122313) (lf 16912449643) (lf 1122313) (lf 1122313)) (lf 3288703017) (lf 186922681647172) (lf 3244301)) (node (lf 1946329107) (lf 4094074925) (lf 139103053717709) (lf 3424585)) (node (lf 8117414157133615890572) (lf 125908377247941) (lf 15235342503) (lf 3539325)) (node (lf 26940786647049) (lf 12249124497688531337228) (lf 17248755897) (lf 1925283)))) (node (node (node (node (lf 1106053) (lf 125356405981236) (lf 1106053) (lf 1106053)) (lf 1417379) (lf 14966972615) (lf 208915598770236)) (node (lf 9887652997286160605188) (lf 33538661720085) (lf 12618104422856248672326) (lf 3309861)) (node (lf 2080563219) (lf 1135011022429847708) (lf 15101321431) (lf 3473751)) (node (lf 123156108132496) (lf 7896134315035445444742) (lf 8389501029) (lf 98966515908636))) (node (node (node (lf 4630683653) (lf 1597547) (lf 4630683653) (lf 4630683653)) (lf 12685025453) (lf 5436416017) (lf 140754267521214)) (node (lf 44531361898505) (lf 7986470935) (lf 15101272279) (lf 3391797)) (node (lf 117657878806662) (lf 175926021685296) (lf 23623114832) (lf 3424613)) (node (lf 55528088969221) (lf 119311039013063) (lf 1958095) (lf 13087522846))) (node (node (node (lf 4765048839) (lf 123159664394326) (lf 4765048839) (lf 4765048839)) (lf 11879702695) (lf 6107603027) (lf 3318163)) (node (lf 1812127763) (lf 12685107355) (lf 14698569883) (lf 3506497)) (node (lf 1286173) (lf 46734143692805) (lf 13134568226422340206628) (lf 3391859)) (node (lf 3154452519) (lf 1925325) (lf 811091) (lf 13422362659))) (node (node (lf 2751537157) (lf 401449) (lf 121510599237843) (lf 3227925)) (node (lf 3557007381) (lf 8389107757) (lf 9298167940976811344076) (lf 3195211)) (node (lf 10551960982613777367054) (lf 7822338331541218279556) (lf 15168225446) (lf 10939924496)) (node (lf 10920940892388331929608) (lf 14027432077) (lf 17181638840) (lf 11274838056)))) (node (node (node (node (lf 1204359) (lf 13422362691) (lf 1204359) (lf 1204359)) (lf 1925295) (lf 16040714383) (lf 141304224653533)) (node (lf 86321394720901) (lf 1387137825643986964) (lf 12618104422856248573974) (lf 3375401)) (node (lf 253975) (lf 4228341791) (lf 122610245099679) (lf 3211615)) (node (lf 319523) (lf 44535120453641) (lf 68726792429645) (lf 116558702215196))) (node (node (node (lf 13221568645) (lf 117661166649416) (lf 13221568645) (lf 13221568645)) (lf 15906218149) (lf 114912858284177) (lf 2105597)) (node (lf 114908697059469) (lf 1396180759026647062) (lf 15101272265) (lf 3522869)) (node (lf 18790662164) (lf 565315) (lf 9445746397716005191888) (lf 3211631)) (node (lf 88255274378863047984037892) (lf 972891882211819716) (lf 7315726385) (lf 123155906297886))) (node (node (node (lf 11208302727) (lf 138552827412566) (lf 11208302727) (lf 11208302727)) (lf 11745419407) (lf 14430150867) (lf 3449251)) (node (lf 12013707411) (lf 16845889723) (lf 139103053766869) (lf 3227973)) (node (lf 121508719730843) (lf 97926090784102505085681668) (lf 130307497435301) (lf 3187075)) (node (lf 11745435815) (lf 1794243) (lf 2056419) (lf 14362001443))) (node (node (lf 40134926016521) (lf 97318390276241) (lf 117112149942421) (lf 3424537)) (node (lf 5704687637) (lf 68723570745373) (lf 9298167940976408625308) (lf 3391821)) (node (lf 105014166282391) (lf 47834058006599) (lf 7047258153) (lf 13087408144)) (node (lf 101716168335497) (lf 15906611405) (lf 2072827) (lf 117659019165736)))) (node (node (node (node (lf 1597587) (lf 14362001475) (lf 1597587) (lf 1597587)) (lf 3288703013) (lf 5436465225) (lf 1153060609606779068)) (node (lf 112711552966797) (lf 101716973625493) (lf 122609976533143) (lf 3506473)) (node (lf 712727) (lf 4228341791) (lf 14967038111) (lf 3440993)) (node (lf 1368227) (lf 12101532530700077023300) (lf 139104127590573) (lf 10469859356))) (node (node (node (lf 13221666949) (lf 15772221512) (lf 13221666949) (lf 13221666949)) (lf 1433647) (lf 123709085556881) (lf 3162371)) (node (lf 6493974569610265067656) (lf 1531963) (lf 8255168603) (lf 3473719)) (node (lf 50029859676187) (lf 1614019) (lf 9445746397715736690848) (lf 3342703)) (node (lf 99517145063557) (lf 972891882211803272) (lf 1657385142991847472) (lf 11274616867))) (node (node (node (lf 11208417415) (lf 138553498501216) (lf 11208417415) (lf 11208417415)) (lf 3288719401) (lf 14430134419) (lf 3547567)) (node (lf 12013756563) (lf 4094124085) (lf 123709890928797) (lf 3293511)) (node (lf 8117288054694580748428) (lf 112713432342661) (lf 1062975421309026468) (lf 3416479)) (node (lf 1384489) (lf 7315529805) (lf 1859763) (lf 15301640227))) (node (node (lf 110510650499207) (lf 3557187603) (lf 990910679573217476) (lf 3244315)) (node (lf 117108525670547) (lf 139100906021021) (lf 53332690001999) (lf 3391829)) (node (lf 8191075032088930599054) (lf 118211393167559) (lf 909419) (lf 123154966773776)) (node (lf 828755251310133384) (lf 6376005711) (lf 2056379) (lf 15771959336))))) (node (node (node (node (node (lf 155655) (lf 116560312827956) (lf 155655) (lf 155655)) (lf 876591) (lf 14966989007) (lf 1711436586065690684)) (node (lf 110512261177481) (lf 12550824083) (lf 1761367) (lf 3522847)) (node (lf 117110136283269) (lf 851282596235411612) (lf 12913148743045081579550) (lf 3359063)) (node (lf 88521357631633) (lf 14430101703) (lf 1925347) (lf 10469269532))) (node (node (node (lf 2483101701) (lf 15302418532) (lf 2483101701) (lf 2483101701)) (lf 7315365933) (lf 6510223437) (lf 17248936127)) (node (lf 927837190414786694) (lf 846777897163456660) (lf 999917328870719638) (lf 3309867)) (node (lf 118208171532423) (lf 175926021685296) (lf 193520556818512) (lf 3342691)) (node (lf 55528357437477) (lf 114912455614661) (lf 1135037413930401964) (lf 92369580261406))) (node (node (node (lf 4764803079) (lf 14227955796) (lf 4764803079) (lf 4764803079)) (lf 7449468967) (lf 1008921229187940496) (lf 3252619)) (node (lf 1204243) (lf 8254873627) (lf 16846135515) (lf 3408193)) (node (lf 102815008792731) (lf 46734412161093) (lf 1876069) (lf 3506545)) (node (lf 6641602578041397330052) (lf 1695949) (lf 1007715) (lf 1597475))) (node (node (node (lf 2751537159) (lf 16913358972) (lf 2751537159) (lf 2751537159)) (lf 3288703017) (lf 186922681647124) (lf 3293453)) (node (lf 3556941843) (lf 4094074909) (lf 121510330736797) (lf 3457353)) (node (lf 1302559) (lf 117111747289221) (lf 16040648871) (lf 3383707)) (node (lf 10920688686960707141640) (lf 14027432133) (lf 2097368) (lf 16912449571)))) (node (node (node (node (lf 1204357) (lf 12080472116) (lf 1204357) (lf 1204357)) (lf 1532077) (lf 16040714439) (lf 141304224768221)) (node (lf 9887797121270329483268) (lf 11363464594523139899412) (lf 12617996332616565440534) (lf 3211559)) (node (lf 188435) (lf 1135011022027194524) (lf 15101321423) (lf 3490135)) (node (lf 123156108116112) (lf 1646665) (lf 7315693645) (lf 10469531676))) (node (node (node (lf 78582687194285503361908741) (lf 16912449603) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 15906250925) (lf 6510223377) (lf 140754267390142)) (node (lf 44533509398537) (lf 1396149972701069334) (lf 14564384969) (lf 3424565)) (node (lf 117658348609670) (lf 21475344432) (lf 123710025179345) (lf 3457381)) (node (lf 55528894341157) (lf 119310502125705) (lf 1958063) (lf 109961766567966))) (node (node (node (lf 79187223900077411688054791) (lf 125358687682646) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 12819243183) (lf 5704933395) (lf 3326211)) (node (lf 5570224147) (lf 16845873339) (lf 9224371956933029675162) (lf 3522881)) (node (lf 15944730714125) (lf 55530236715013) (lf 13134550210374361710628) (lf 3506547)) (node (lf 2751782919) (lf 1695939) (lf 811059) (lf 13423108168))) (node (node (lf 4899020805) (lf 3288670225) (lf 119311307530437) (lf 3277077)) (node (lf 5704491029) (lf 8389107741) (lf 8265136760400524181660) (lf 3244363)) (node (lf 105014166282395) (lf 8412634141899923931268) (lf 15973531814) (lf 92368640737296)) (node (lf 10920940892388331913224) (lf 14832738501) (lf 2056315) (lf 13087604776)))) (node (node (node (node (lf 1335431) (lf 13423370312) (lf 1335431) (lf 1335431)) (lf 1925307) (lf 8781650092566125265038) (lf 141304224653501)) (node (lf 95118293082253) (lf 101716973740197) (lf 119311441748167) (lf 3408169)) (node (lf 5838725143) (lf 516143) (lf 14967070879) (lf 3318163)) (node (lf 417827) (lf 57729259986953) (lf 68726792429613) (lf 117658213859356))) (node (node (node (lf 11074117765) (lf 123158724870216) (lf 11074117765) (lf 11074117765)) (lf 15906349229) (lf 123709085573265) (lf 17249050849)) (node (lf 114910844559503) (lf 1396180759831953430) (lf 1008925627905638600) (lf 3359031)) (node (lf 153933104447496) (lf 581699) (lf 8302034753247350751392) (lf 3244399)) (node (lf 88255274414894044026257412) (lf 936859236700815496) (lf 1657385143260479568) (lf 125354929586206))) (node (node (node (lf 13355786375) (lf 125359358771296) (lf 13355786375) (lf 13355786375)) (lf 16040583343) (lf 14698586323) (lf 3457285)) (node (lf 14161191059) (lf 12550824091) (lf 121510733455517) (lf 3342661)) (node (lf 121506840682637) (lf 97926681079912863791333380) (lf 129757741859012) (lf 3219847)) (node (lf 11342766215) (lf 1053962173398220994) (lf 2056403) (lf 14362632278))) (node (node (lf 4899282953) (lf 97318457409680) (lf 121510599237829) (lf 3473689)) (node (lf 46732801187861) (lf 95509714816837451367415836) (lf 1826911) (lf 3457357)) (node (lf 87421577519247) (lf 47833655336967) (lf 57731139051561) (lf 109960827043856)) (node (lf 101716168319113) (lf 15906480269) (lf 16980599003) (lf 123156577386536)))) (node (node (node (node (lf 873787397950718084) (lf 14362894422) (lf 873787397950718084) (lf 873787397950718084)) (lf 4094042157) (lf 6510223439) (lf 1139548160517701820)) (node (lf 1171471) (lf 846777897163571364) (lf 999917878962176198) (lf 3522857)) (node (lf 5838659603) (lf 12819325087) (lf 14966972575) (lf 3473761)) (node (lf 1466531) (lf 12101424440460528091144) (lf 130307497500845) (lf 15771861020))) (node (node (node (lf 13221798021) (lf 138551887888456) (lf 13221798021) (lf 13221798021)) (lf 3288719399) (lf 1008921229322191048) (lf 3187075)) (node (lf 7674566190327676371080) (lf 4228358203) (lf 6376087579) (lf 3506487)) (node (lf 10404369013426501156891) (lf 1630403) (lf 9445746396616225063072) (lf 3408241)) (node (lf 125906229469349) (lf 647245) (lf 1657384043480219696) (lf 11275624488))) (node (node (node (lf 13355901063) (lf 15301697636) (lf 13355901063) (lf 13355901063)) (lf 3288719401) (lf 14698569875) (lf 3358983)) (node (lf 14161240211) (lf 4094124061) (lf 139103322218701) (lf 3342663)) (node (lf 8117414157133615939732) (lf 125908377215173) (lf 129757741613220) (lf 3441021)) (node (lf 22542605918217) (lf 7315497029) (lf 1728691) (lf 15302156388))) (node (node (lf 110512261111943) (lf 483379) (lf 990910679573217428) (lf 3277083)) (node (lf 117110136283283) (lf 103915996946589) (lf 53332690001951) (lf 3424597)) (node (lf 8191210140627843104918) (lf 13893181639) (lf 876643) (lf 125353990062096)) (node (lf 828759099802173576) (lf 6375989319) (lf 16846119099) (lf 138549740404776))))) (node (node (node (node (node (lf 548871) (lf 117659824472116) (lf 548871) (lf 548871)) (lf 10994736881380318609442) (lf 16040730831) (lf 208915598884924)) (node (lf 756683911430455428) (lf 837768498751226002) (lf 65427317907527) (lf 3178789)) (node (lf 810733704834072708) (lf 1135011022429913260) (lf 123710025195735) (lf 3408215)) (node (lf 123705863954589) (lf 13893165191) (lf 2056427) (lf 10940022812))) (node (node (node (lf 4630585349) (lf 876611) (lf 4630585349) (lf 4630585349)) (lf 7315234829) (lf 53331750395921) (lf 16846282943)) (node (lf 927837191354310790) (lf 4228276263) (lf 119311441764553) (lf 3326251)) (node (lf 86871553228934) (lf 175926021685296) (lf 23623114846) (lf 3375461)) (node (lf 29139809902597) (lf 119310502125765) (lf 1957999) (lf 98966650126366))) (node (node (node (lf 2617368583) (lf 15772319828) (lf 2617368583) (lf 2617368583)) (lf 4228243471) (lf 1728595) (lf 3260675)) (node (lf 1543675923) (lf 12819341499) (lf 14832853147) (lf 3440961)) (node (lf 120407194837147) (lf 55530505183301) (lf 59930162274341) (lf 3539313)) (node (lf 8412490009117514285188) (lf 1679555) (lf 1007699) (lf 1335363))) (node (node (lf 4899020807) (lf 401453) (lf 1531270608053633044) (lf 3457297)) (node (lf 5704425491) (lf 8389107765) (lf 139103053717661) (lf 3490121)) (node (lf 52231030431771) (lf 125907840311429) (lf 15973761222) (lf 86871082516496)) (node (lf 10920940892388331929636) (lf 14832771277) (lf 2097336) (lf 16912769148)))) (node (node (node (node (lf 1335429) (lf 15772057652) (lf 1335429) (lf 1335429)) (lf 1433763) (lf 13893165199) (lf 141304224768189)) (node (lf 9887797121271134814221) (lf 1387141674136125476) (lf 12618104422856248672278) (lf 3227943)) (node (lf 5838659603) (lf 1564735) (lf 15101321375) (lf 3539287)) (node (lf 1335331) (lf 44535120453701) (lf 8389501005) (lf 13087506460))) (node (node (node (lf 10000343173) (lf 16913031292) (lf 10000343173) (lf 10000343173)) (lf 12684992677) (lf 101553310987325458780586000) (lf 140753462083774)) (node (lf 10035244958226898321416) (lf 1396180759832051750) (lf 15101272277) (lf 3473717)) (node (lf 1543675913) (lf 21475328048) (lf 123709890961617) (lf 3539301)) (node (lf 55528894275589) (lf 119311039013061) (lf 16040714415) (lf 116558836432926))) (node (node (node (lf 9597689991) (lf 14362173526) (lf 9597689991) (lf 9597689991)) (lf 16040468655) (lf 6107619411) (lf 3350935)) (node (lf 82814444134824463330082835) (lf 12819325107) (lf 139103322218715) (lf 3547567)) (node (lf 1279055281468424212) (lf 55531042086981) (lf 13134568224772871192612) (lf 3252619)) (node (lf 3154436103) (lf 1794255) (lf 679987) (lf 14227767331))) (node (node (lf 2751602697) (lf 401425) (lf 121510330785989) (lf 3375385)) (node (lf 3556941829) (lf 68723570810925) (lf 9298167940976811344028) (lf 3293515)) (node (lf 122606352326811) (lf 8412670172895966150788) (lf 130857051930790) (lf 98965710602256)) (node (lf 101716168335525) (lf 15906480325) (lf 8389615707) (lf 109962437656616)))) (node (node (node (node (lf 1597575) (lf 14227767363) (lf 1597575) (lf 1597575)) (lf 1053944579064430754) (lf 1712209) (lf 1153060609606910172)) (node (lf 112710479126669) (lf 101716973740181) (lf 122610110881991) (lf 3424553)) (node (lf 188423) (lf 516127) (lf 14967038159) (lf 3375457)) (node (lf 811043) (lf 44535120437257) (lf 110016824868412175078228012) (lf 123155772080156))) (node (node (node (lf 13221601413) (lf 125357748158536) (lf 13221601413) (lf 13221601413)) (lf 15906218125) (lf 123709085556937) (lf 2105569)) (node (lf 114909770817677) (lf 12416622761) (lf 1794139) (lf 3408183)) (node (lf 18790662152) (lf 680003) (lf 9445746397716005191840) (lf 3285391)) (node (lf 99517413531813) (lf 972888033719779464) (lf 1657385143260479536) (lf 10604077086))) (node (node (node (lf 11208351879) (lf 15033262176) (lf 11208351879) (lf 11208351879)) (lf 16040452239) (lf 14295916691) (lf 3482023)) (node (lf 10403111059) (lf 9224227824150620029082) (lf 139103053766813) (lf 3211591)) (node (lf 121508719763613) (lf 117111747322053) (lf 129757741858980) (lf 3375485)) (node (lf 11745419399) (lf 1679437) (lf 2056371) (lf 15033172003))) (node (node (lf 79791760605864921497911300) (lf 1466419) (lf 119311307415701) (lf 3490073)) (node (lf 83418980840616371454885892) (lf 103916399665309) (lf 53332690034775) (lf 3244369)) (node (lf 105014032031887) (lf 12027628456416746422278) (lf 7047028777) (lf 116557896908816)) (node (lf 828759099802173604) (lf 1695823) (lf 16980598971) (lf 125355600674856)))) (node (node (node (node (lf 1089541) (lf 15033172035) (lf 1089541) (lf 1089541)) (lf 7315267629) (lf 5436465169) (lf 1153060608667254972)) (node (lf 87420906365063) (lf 846777897163571348) (lf 999917878962176150) (lf 3195179)) (node (lf 5838725143) (lf 12819226783) (lf 8265145767599913156766) (lf 3490145)) (node (lf 1859747) (lf 12101532526851584983048) (lf 139104127393965) (lf 138548935098396))) (node (node (node (lf 1105927) (lf 117661971955796) (lf 1105927) (lf 1105927)) (lf 4228259887) (lf 941365585509941392) (lf 3195139)) (node (lf 7674638247921714299016) (lf 4094124083) (lf 8255135771) (lf 3522871)) (node (lf 10404369013426366930962) (lf 1728707) (lf 1859683) (lf 3441009)) (node (lf 125905424130181) (lf 745549) (lf 1007735) (lf 12080021539))) (node (node (node (lf 13356032135) (lf 15772450916) (lf 13356032135) (lf 13356032135)) (lf 3288719377) (lf 8043744303020015894674) (lf 3383707)) (node (lf 7748434236364146507923) (lf 8389107771) (lf 123709890863261) (lf 3375433)) (node (lf 8117414157133615939724) (lf 117111478853765) (lf 16040878279) (lf 3473789)) (node (lf 26940786663433) (lf 5167947789) (lf 137454121795762) (lf 1925155))) (node (node (lf 92918464454789) (lf 417811) (lf 972894631594852500) (lf 3293467)) (node (lf 99516339626117) (lf 139100905971885) (lf 52232909938719) (lf 3473749)) (node (lf 8191210140627843104910) (lf 14430052551) (lf 1007723) (lf 9664552976)) (node (lf 828759099802157192) (lf 7449862223) (lf 2072701) (lf 12080144436))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 123157382692916) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1433773) (lf 14027448463) (lf 1711436586065690684)) (node (lf 900812293645844612) (lf 1482805) (lf 52232641372183) (lf 3227941)) (node (lf 1237015) (lf 1135011022429913244) (lf 15101321435) (lf 3424599)) (node (lf 123705863938193) (lf 14430036103) (lf 1941613) (lf 92369446043676))) (node (node (node (lf 2483200005) (lf 1925187) (lf 2483200005) (lf 2483200005)) (lf 11879686309) (lf 6510223433) (lf 140754267521246)) (node (lf 1187857) (lf 4228177943) (lf 14564384981) (lf 3375413)) (node (lf 117658348609682) (lf 21475344444) (lf 193520556818512) (lf 3391845)) (node (lf 55528894308389) (lf 110514274869385) (lf 1648378493627121710) (lf 10603749406))) (node (node (node (lf 2617434119) (lf 138552693194836) (lf 2617434119) (lf 2617434119)) (lf 7449600047) (lf 5839167571) (lf 3293443)) (node (lf 1812111379) (lf 12685107379) (lf 16846151899) (lf 3473729)) (node (lf 102814874558611) (lf 55531042054213) (lf 13134568226422340206660) (lf 3359091)) (node (lf 1368103) (lf 1794253) (lf 1007667) (lf 1597603))) (node (node (lf 40134925950983) (lf 3288670225) (lf 186922681532436) (lf 3358995)) (node (lf 1946329093) (lf 4094009373) (lf 139103053652125) (lf 3539273)) (node (lf 10551960982613777399830) (lf 125908377182341) (lf 15973761190) (lf 9663963152)) (node (lf 10920940888539839889416) (lf 15906513101) (lf 1769656) (lf 98967321215016)))) (node (node (node (node (lf 1597573) (lf 138550545711156) (lf 1597573) (lf 1597573)) (lf 1532079) (lf 16040845519) (lf 139105067180253)) (node (lf 9887797121271134789636) (lf 1387141674136125460) (lf 12618104419007622332438) (lf 3309863)) (node (lf 2080563207) (lf 516155) (lf 14967070935) (lf 3162463)) (node (lf 303139) (lf 40136939708425) (lf 8389500973) (lf 109961632350236))) (node (node (node (lf 11074084997) (lf 116561655005256) (lf 11074084997) (lf 11074084997)) (lf 11611185293) (lf 123709085573321) (lf 137454927200446)) (node (lf 10035389090457605750792) (lf 1396180759832051734) (lf 14564368585) (lf 3506485)) (node (lf 153933104447496) (lf 1597507) (lf 141302345474257) (lf 3309933)) (node (lf 88253503491431971867082756) (lf 119310502109321) (lf 16040714415) (lf 117658348077086))) (node (node (node (lf 10134560903) (lf 15772336214) (lf 10134560903) (lf 10134560903)) (lf 12819226791) (lf 5839151123) (lf 3416479)) (node (lf 10134659219) (lf 12819325083) (lf 123709890977949) (lf 3178821)) (node (lf 1279055281468375052) (lf 55531042021381) (lf 13134568226422339960868) (lf 3449251)) (node (lf 10846892702916925472774) (lf 1925327) (lf 13651140118577370775602) (lf 14228414548))) (node (node (lf 4899086345) (lf 97318524493969) (lf 121510330785941) (lf 3408153)) (node (lf 5704425477) (lf 68723570810909) (lf 9298167940976811278492) (lf 3342667)) (node (lf 88521357582479) (lf 1630279) (lf 7047258185) (lf 9664225296)) (node (lf 101716705222823) (lf 13758931085) (lf 8389615675) (lf 116559507521576)))) (node (node (node (node (lf 1335443) (lf 14228676692) (lf 1335443) (lf 1335443)) (lf 1417261) (lf 53331750412361) (lf 1153060609606910140)) (node (lf 112711552835717) (lf 103916265447589) (lf 118211661586583) (lf 3457321)) (node (lf 5838659591) (lf 4228243487) (lf 122609976598687) (lf 3408225)) (node (lf 1351843) (lf 57729259970569) (lf 139104127590605) (lf 125354795368476))) (node (node (node (lf 11074183301) (lf 13422649416) (lf 11074183301) (lf 11074183301)) (lf 8707709976289488437388) (lf 114912724066449) (lf 17249050849)) (node (lf 114910844690577) (lf 12416614568) (lf 6376087635) (lf 3424567)) (node (lf 18790645768) (lf 811075) (lf 9445746397716005126304) (lf 3309935)) (node (lf 125905692598437) (lf 972891882211819656) (lf 1657385143260282928) (lf 138549069316126))) (node (node (node (lf 13355835527) (lf 15772418144) (lf 13355835527) (lf 13355835527)) (lf 1450033) (lf 14698602707) (lf 3514795)) (node (lf 12013723795) (lf 1548349) (lf 139103322218709) (lf 3227975)) (node (lf 6936696433977169445004) (lf 125907840344261) (lf 125909249589412) (lf 3391869)) (node (lf 783718705347707014) (lf 5436448837) (lf 1859795) (lf 15033720928))) (node (node (lf 92918464454791) (lf 434227) (lf 121510330671253) (lf 3522841)) (node (lf 99516339626131) (lf 139100906021045) (lf 53332690034719) (lf 3375445)) (node (lf 105014031999119) (lf 12027664488512300269574) (lf 893035) (lf 117657408552976)) (node (lf 792726454291169416) (lf 5436465223) (lf 2056411) (lf 11275165736)))) (node (node (node (node (lf 872488965) (lf 15033983072) (lf 872488965) (lf 872488965)) (lf 4094009381) (lf 53331750395977) (lf 17249034479)) (node (lf 96217938927759) (lf 828761849185206420) (lf 972895731106496662) (lf 3244331)) (node (lf 5838659591) (lf 105015844126878) (lf 1843297) (lf 3514795)) (node (lf 1351717) (lf 12101532530700077023240) (lf 1135037413930598604) (lf 10603487262))) (node (node (node (lf 1543577607) (lf 123159530176596) (lf 1543577607) (lf 1543577607)) (lf 4228243495) (lf 1008921229322190992) (lf 3219847)) (node (lf 7674638256168252850312) (lf 8254890043) (lf 14967087323) (lf 3277117)) (node (lf 10404369013426501148690) (lf 1859779) (lf 13060772240729089523746) (lf 3457393)) (node (lf 125906229502117) (lf 745551) (lf 974931) (lf 12080930868))) (node (node (node (lf 7305658333200028598407) (lf 138553766936676) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 401455) (lf 1744981) (lf 3178761)) (node (lf 1220629) (lf 68723570860085) (lf 139103322218653) (lf 3408201)) (node (lf 8117414155484147122316) (lf 125907571875973) (lf 16040878247) (lf 3506557)) (node (lf 57727112241161) (lf 7315496973) (lf 974935) (lf 1335403))) (node (node (lf 110510650499205) (lf 12550840499) (lf 990909030104334484) (lf 3391773)) (node (lf 117108525670533) (lf 139100905971869) (lf 52232641437727) (lf 3490133)) (node (lf 8191210140627843072142) (lf 118210990497927) (lf 1941739) (lf 138548129792016)) (node (lf 385069) (lf 6375989263) (lf 68727732019261) (lf 13087703092))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf02432c315064d 0x14a4292842309ea 0x21a63a7871890cf 0x6e4151486b8ce2) (w 0x111c246486d81fa 0x8b4117815690df 0x18042e2846090e3 0x19543ad86fd10e7)) (q (w 0x153c394872b0ca2 0x19562c483470ade 0x1cec43ac7590e4d 0x12442df848a90ef) (w 0x19b432e87030917 0x13ec43cc1350923 0x21f627d848a90f7 0x21fe13b80f1051d))) (q (q (w 0x1c0a440c5150935 0x221636e88838ec6 0x19b4443c7630d65 0x9dc09882af1113) (w 0x1d5a446c0f11117 0x224638b888f8eb2 0x224e0318069000d 0x159a051c2550145)) (q (w 0x46409848958bb2 0x22662e98626912f 0x123444dc8830cd9 0xaba44ec06f026a) (w 0x1734246489f8b8e 0x3e400d48a18b82 0x228e23c847b0072 0x1852452c277055d)))) (q (q (q (w 0x111c23148a78be2 0xa840f9829c9153 0x22b61ae847c9157 0x3a414748af8206) (w 0x22ce2e682e31163 0x229a43ec11310f9 0x22de40788b58c62 0x200a45cc2b50bcd)) (q (w 0x19fa45dc801095e 0x1d8c37b467f8eb2 0x1d6436148bd8e06 0x23063a986e8917f) (w 0x1c52461c5f10c31 0x1d1c2e748c58ec6 0x18c42f147478cba 0x1aaa464c859118f))) (q (q (w 0x146424e48cb8e9e 0x1e944018451119b 0x221c35348cf900a 0x234e3ac86f891a3) (w 0x231438148d58e2e 0x23661be856891af 0x1b2446dc71f0e39 0x1aa246fc52711bb)) (q (w 0xb0c09f48e1917e 0xdf424f42c3897a 0x238e3a786fa897b 0x185a472c7590e2d) (w 0xdfc25048e78be2 0x74c02f48e98a32 0x23b63b186c091d7 0x1b02477c6331185))))) (q (q (q (q (w 0x23ce15688f1910e 0x852291c4bb0a45 0xd5424048f5836a 0xa2e13b828a91ef) (w 0xcaa47cc6311075 0x195c34048fb91e2 0x1a8c38986ec8d03 0xa7247ec2050782)) (q (w 0x3ec00d48ff8502 0x81432686a49203 0x240e17f86188d4b 0x241626984e307a5) (w 0x241e1da83e3076d 0x1aba484c7590d51 0x243637f890b8e3e 0x243e39587410df9))) (q (q (w 0x14a2488c54b08ca 0x2384196491391aa 0x245e4898466922b 0x179248cc71f0dfd) (w 0xad42f2491b8c62 0x247e2f984ca923b 0x812490c4d507a5 0x74c0fd49238d46)) (q (w 0x249e26f8902924b 0x24a625f83eb07a5 0x1ea63d087a90035 0x24ae1c1837b1061) (w 0x24b614282cd0c5d 0x18ba497c8f1064d 0x24b415a81d7049e 0xf4c26185dd01ae)))) (q (q (q (w 0x66423d847d07d6 0x181447c492d9072 0x1acc3ad82b10b7a 0x1a9c355865d0ca2) (w 0x200413b82e3051e 0x6c07f81030f1e 0x41c49680df019e 0x11440e38199093a)) (q (w 0x1d6a496c5e30bce 0x24c614788cb9196 0x24ce07482ef0c0a 0xab2451c9051145) (w 0x146435987ab062a 0xa3c2de86a70cba 0x71c17782771266 0x24060818900920b))) (q (q (w 0x11f406f89051002 0xf4c27083eb1076 0x1144451878f097e 0xa2a49ac1991072) (w 0x24560d38269122a 0x7bc0f682370429 0xb8c48a87ed03a2 0x241441d85f50c1a)) (q (w 0xd841f683ef106a 0x20042ee84c707a6 0xe400d80fb01a2 0x24d423d847901be) (w 0x178c49688a30f1e 0xe2441784510bce 0x1740cc833b1072 0x1822306c5610ac6)))))) (q (q (q (q (q (w 0xbc15049058b12 0x13841f283090772 0xf4c00d83550902 0x24562ed845308aa) (w 0xa04496c4c30bb9 0xd741aa801b07a6 0x240448a847d08f6 0xd5407f8480922b)) (q (w 0x11541e9801b09c6 0x23da49ac8a308a6 0x114c1e988f789c6 0x24e6261862e926f) (w 0x219449dc8e1051d 0x24fe134832c927b 0xee24a0c5551095 0x130c277494380c2))) (q (q (w 0x11f423d88a306c6 0x11f4494847a928b 0x251e2aa88409253 0x6c08189450c5d) (w 0x114419d84990242 0x219447882aa8933 0x22fc3ab4949862a 0x252e3048327117f)) (q (w 0xa324a6c26d0659 0x1d3c362494f9196 0xfb42d149518d2a 0x24ee49d832c92a7) (w 0x17724aac35b0aad 0x40449b49578bf6 0x81c10789151146 0x179c0cc82b503ae)))) (q (q (q (w 0xc343174915895e 0xa3a4acc2ad126f 0x1944355895b84ee 0x109c294495d8eb6) (w 0x228a4b0c71712bf 0x66419d838908a2 0xadc2f3496380ba 0xcb24b3c1d912cb)) (q (w 0x1d3c383496985d6 0x25ae3a786e08e0f 0x17c4313496d8e32 0x1ade3a786b692df) (w 0x1a7c4b8c74d0c81 0x8c42d14973800e 0x7f24bac5530aae 0x25de2d1822b0462))) (q (q (w 0x8520a3c14702bd 0x1d3c34a42fd85fa 0xbf24bdc73d12f3 0x25c437542fd85ee) (w 0x18124b8c3c1000e 0x18124bec64f0eae 0x1aca4bfc5291122 0x1c5429448c5918a)) (q (w 0x23d647a829e9303 0x260e32e86b30561 0xd9c4ba49859302 0x262613b828c930f) (w 0x15224c5c74d0dd5 0x1c5c294498d8b86 0x1be43ac86de931f 0x264e13f82149323))))) (q (q (q (q (w 0x15524cac5970aa5 0x9dc15649978b2e 0xbe418082149333 0x248627389208603) (w 0x192a4cdc1a70a95 0xa0406e464b8c9a 0x155c11589528c9b 0xad40dd855503fa)) (q (w 0x26762fb85dc92a7 0x2c2d1820b050a 0xf4c4ba845706d2 0x17e42ee499f92a6) (w 0x173415649a18506 0x17242a349a388c2 0x1be43938461134b 0x6640eb47278c9e))) (q (q (w 0x154a4d4c05d134f 0x14924d5c4610682 0x1c7c38549ad8e2e 0x14924d8c6bb135f) (w 0x177c24449b38e2a 0x26cc32e8703136b 0x3dc47f49b3888e 0x26de436801b11ff)) (q (w 0x118a4dcc5f30bb9 0x167410a49bb81e6 0x18642f985f507a6 0x167649083010c3a) (w 0x149a472c8e50d51 0x22442944921884e 0x26fe3aa8604937b 0x14944e0c8dd064d)))) (q (q (q (w 0xad44d988049387 0xdbc2f185e5092a 0x66412781d709e6 0x235429249b380ba) (w 0x271e172887e938b 0x272637f86570d5e 0x1acc32e86a7138d 0x118c2df85cd055a)) (q (w 0x3c418684f3138a 0x271e24a85e2938b 0x26ce0e389c51365 0x19444e2c75b0c01) (w 0xa3a4e5c4630df6 0xa3a4e6c27705ca 0x111c4da48e591ca 0x26d42c4884a936b))) (q (q (w 0x1d5c30085870aa6 0x1c5c32e864f0e06 0x12cc1d285250e2a 0x18a42f585e3092a) (w 0x147c1b784f31366 0x26ce22f85610ac6 0xa3c4e7c8e1064d 0x3c413b82e513a3)) (q (w 0x16fc15649d39012 0x1acc078827708c6 0x194437d87550cba 0x257c40049d58eb6) (w 0x2754402837d13af 0x27563ab864f0e2e 0x161c2c4855513a5 0xaca4eac9d50c02))))))) (q (q (q (q (q (q (w 0x197435985df0232 0x16244e949d98eaa 0xe942ab89d90c02 0x7b44ea84830966) (w 0x178c2f281d7056a 0x18b42f5830d049e 0x66428f89b30c4e 0x15842b1805d038e)) (q (w 0xb9440449b388be 0x18142c385890aa6 0x235c29249d38c02 0xc7a4ecc87d13ab) (w 0x189c31685f9049e 0x178c25783890812 0x276e02e833b107a 0x189a4eec9c70c59))) (q (q (w 0xc7c16889c7938e 0x58c4ed89dd049e 0x276e25385e285a3 0x180c2c38589128d) (w 0x189c32785eb0eae 0xb9419385190d86 0x7b44ed88030f5a 0xc3412781d7056a)) (q (w 0x1740cc85e513ba 0x161c2c4894093bf 0x193c3ab86031283 0x201417283270d86) (w 0x93c0eb82b503da 0x189c31685eb061a 0x179425783890812 0xb444ef883d0bc6)))) (q (q (q (w 0xb4602e81990676 0x197435985df1331 0x277e17283270d82 0x1db43c480930179) (w 0x4d4193806f05d6 0x1acc32e866d0d82 0x20042ef81190566 0x7bc0f889e193be)) (q (w 0x93c10a81d7056a 0x189c31685f9061a 0xf3c20684010812 0x71c0cc833b0712) (w 0x1794168848300ba 0xad44ef88ba93c7 0x13cc316824f03ae 0x1aec32b870b0916))) (q (q (w 0x178c0e381990566 0x277e08c85df0bca 0x122a4f2c183017d 0xc3431684f313aa) (w 0x278c1c5811913be 0x1584168805d06de 0x7bc0eb42d18ac6 0x17e410a49d58492)) (q (w 0xb464d982d093bf 0xcb44d9c8bf0c05 0x9a40f449e385ca 0x1b9432b869913cf) (w 0x1cc2ba8427073e 0x27ae4d882b093d3 0x27b608c82770916 0xb944f7c58f0c05))))) (q (q (q (q (w 0x21ee089887a93e3 0x1b924f9c88f0cdd 0x27de34c89f58e3e 0x11824fcc6590ced) (w 0x3ac3c449fb868e 0x27fe471875a93fb 0x161c1a0860108ce 0x118a500c5550aae)) (q (w 0x1bfc3028a038b8a 0x1abc32886570eb6 0xb94502c87f0d56 0x1a504c0f1140f) (w 0x212a505c6430c82 0x28362c385890aa6 0x4da507c4b30bc5 0x15cc1ce4a1180e6))) (q (q (w 0x28560a1817a9427 0xac250bc5891069 0x1b409a4a198b8e 0x1acc37d89a29437) (w 0x1d543ad865d0ca2 0x284e0398a129347 0x287640083471011 0xb7450fc6a50e71)) (q (w 0xf6c3004a2185d2 0x1e1c039878e9447 0x14a44348694944b 0x1a6e32c869a90d3) (w 0xe6a35ec6590d79 0x6a513c52912da 0xa744368a298502 0x28b60e882149457)))) (q (q (q (w 0x28be2138575073d 0x9dc1484a3180e6 0x4b41584a3381e2 0x19643584a358b9a) (w 0xd3c1a48834946f 0x25ce4b982049473 0x180251dc0eb026d 0xfb41b44a3d8b0e)) (q (w 0x254c2aa85570062 0x25b42944a3f8376 0x10ac43481e29483 0x27a43b9826900da) (w 0x109c0378a2690d3 0x2f443487ed0ed6 0x17e410a82510492 0xf241f183ef0bba))) (q (q (w 0xda404384590502 0x67c0dd81bf0036 0x154c2aa83410076 0x71c0cc836f0676) (w 0x109c3f64a2780ba 0x92405e88690a52 0x8541f983e704a2 0x71c0cc85f90b46)) (q (w 0x1d5c32787170afe 0xa042ee85eb0c02 0x70400d808708b2 0xdbc19d819f037e) (w 0x161c2fe805d0332 0x75c10385a29487 0x28fc521855707da 0x66419d8a270afe)))))) (q (q (q (q (q (w 0x155a513c5fd00ba 0x28243f34a438682 0x27a45048800948b 0x11644d04a45948a) (w 0x6f40db801b042a 0xd042e289d2948f 0x1d5c37c891708c6 0x274e29487170c9e)) (q (w 0x85400d82d7028d 0x6f41f883f30c12 0x155c4ba85870462 0x28d2524c5fd0aa6) (w 0xd04230839b0b7e 0x37c07587891492 0x1be43ab86e113a6 0x197432786510d66))) (q (q (w 0x14a438a87170e32 0x2824400880d084e 0x291402e81990676 0x29140e8836f038e) (w 0x15840e3836f144e 0x8124e9c37d08be 0xc4c3218a278d3e 0x19400382ad0c82)) (q (w 0x1f6451c8331038e 0xb7409b834710b6 0x112c30086050446 0x118c2df85c50b9a) (w 0x1acc37c87570ce2 0x1c6432e864f0ca2 0x245c29487150e2e 0x17ac4ac4a35884e)))) (q (q (q (w 0x1d6c30085bd0b8e 0x1bec32e86510d66 0x16fc4e549598dee 0x17143004a458b7a) (w 0x292637b875508c6 0x292e2e385cd1395 0x1c5c29284f312b1 0x71c37c864f149b)) (q (w 0xfc20d8970949f 0x1c5c09b81310a52 0x18043ab864f0cde 0xd342e284490896) (w 0x293c23384631472 0x16243e488371022 0xdf42b18a35106a 0x28e62e18546946b))) (q (q (w 0x28d2527c6eb0781 0x223c36f4a3593a6 0x16241a383990c02 0x1e5c3c7856f084e) (w 0xbec17a821494a3 0x28ae15a8a2b05eb 0xa8c14e81b91451 0x294e45f86089453)) (q (w 0x18bc18685891295 0x268c304494b90ba 0x294418685bd0b12 0x1e5c3c7862f068e) (w 0x268e16b894b05ea 0x16142ea82cb11e9 0x125451489a30597 0xcec0e882b50bce))))) (q (q (q (q (w 0x1740e3819906de 0x181247ac37d0ac6 0x1be43ab84610b8a 0x91c2d349a38c9e) (w 0x1b0c39d832b0b6a 0x17b430087570c9e 0x1cc420d84230782 0x190c375863d0c7e)) (q (w 0x1d0439f463f8c82 0x16ec39fc71b0dd7 0x13cc3174a518a52 0x14942f5830d14ab) (w 0x1b1438c86010656 0x1a5432786510eae 0x18fc44981e90d26 0x285c2b8826914a2))) (q (q (w 0x20dc3e488350fda 0x2904517463f9022 0xe6234ac073084e 0x25b62b7852912da) (w 0x1fd4520c427068e 0x23d40e3863f0d2a 0x37c1be856306de 0x25b231fc0eb01ca)) (q (w 0x20044048a1d084e 0x274c5048a350c7e 0x245a31fc37d06de 0x15bc1cc469581e2) (w 0x18c442f48f5868e 0x25b452088f892db 0x271e2f889c691f3 0x290442f49d39076)))) (q (q (q (w 0x23e44e9836f138e 0x175415048f986de 0x28d60a284ca93a7 0x4da52bc5f70a26) (w 0x158c47c4a5980c2 0x166c2aa48f986fa 0x7b41e9821514b7 0x189c0eb85f70bf2)) (q (w 0x17944ee8495049e 0x1740cc833b0bc6 0x155c1f6899e94bb 0x6640f681f10aaa) (w 0xda4018899e94bf 0x267e2aa855707da 0x6dc00d89a10429 0x179c249899f037a))) (q (q (w 0x1fec0e889a194be 0xcec41d886313d2 0x1740e3819906de 0x297e1c1837d0ac2) (w 0x298622f88f90c62 0x298e35487590cdd 0x29844e34a65826e 0x117c2b188f914be)) (q (w 0x297e43a86de91f3 0x1e3a530c1830181 0x21d43494a6781d6 0x16ec32c874494d3) (w 0xbc04346598d96 0x29ae116829c810f 0x1b8a536c0f10521 0x29be33986e38e82)))))))) (q (q (q (q (q (q (q (w 0xa124fec0f113f9 0x29bc09b40d981b2 0x109c215877294e3 0x29d6362832a94e7) (w 0x29de039806f0ed5 0x28be0398a71145d 0x224a538c86b0a51 0x155253cc6430c82)) (q (w 0x18fc47c4a7b8b32 0x23e6469866e8c7f 0x18e40034a7d88ca 0x5140c046398c76) (w 0x26de15a89b68c77 0x1c0c32e866d0269 0x177c08c848f14ff 0x2144223836f1503))) (q (q (w 0x87c1964a838c7e 0x1904321869f040a 0xac413d827d1126 0x197432b86c10d76) (w 0x8e424787030e16 0xdbc0eb85df0232 0x218402e81c70332 0x784223882b0fc6)) (q (w 0x37c23141e18ff6 0xac413a829f150b 0x197432b86f70d76 0x46424787030e16) (w 0x2a0c0f082b50bbe 0x111c0e3836f033e 0x1fea0f0c63f10a2 0x744541c32d04d2)))) (q (q (q (w 0xa743ce82d705ea 0x66409880df01d6 0x15c442f4a8790c6 0x10dc0f289751513) (w 0x81405f82610746 0x190c3ce869f0306 0x20ec3bf864101d6 0x94412481310f6e)) (q (w 0xc54039806d1126 0xad43fd81d70626 0x9d413d827d150e 0x1b0435d82b30562) (w 0x197432b866d0d22 0x46424787030e16 0x71c0cc836f0bbe 0x218c430856100ba))) (q (q (w 0x184223882b0fc6 0x111c1b781e11502 0x1a9a0f0c63f10a2 0x1d0434b4a819106) (w 0x78c543c6730d2f 0x225c44d848e9517 0x2a3622385df0232 0x78440780f106de)) (q (w 0x123a0f0c63f10a2 0x46413b89eb93d6 0x88c47e4a8f8bbe 0xc4c30086050aee) (w 0xf5c0c985c704f6 0xacc19884f909ea 0x118429285290562 0x1bdc38a87550d76))))) (q (q (q (q (w 0x1c0c385865d0cae 0x111c2ef8119091e 0x276627d89d88447 0x29524efc58513bd) (w 0x1c7430285250bd6 0x1b2432786570eae 0x88a52ac32d0d86 0x4c2111c1c706de)) (q (w 0x3ac548c46311f2 0x63c0c98a6c9527 0x1c3c3a8865e94db 0x1124012850300ea) (w 0x118c23383f90856 0x45409b85250a52 0x19bc38b86fb0222 0x1acc32786510562))) (q (q (w 0x180432e87570eb6 0x1bee5068a49148a 0x1be43278a0d1499 0x292a387c5c508c6) (w 0xe2c38786fb141a 0xad42f384b3074a 0x158c0e3851f03b2 0x2824402845f0ac2)) (q (w 0x1bee31f81e10446 0x4c409b810b1125 0x18041a08a0c8e1f 0x193c37c875708ce) (w 0x190c320870f0cde 0xba416e82050d3e 0x1f4440c826914aa 0x13cc4d6470f909a)))) (q (q (q (w 0x1be431787518c9e 0x1c3c2e285eb08c6 0x75c3f88239049e 0x158c02e81990df6) (w 0x18fc0f082230ac2 0x66451581d68df7 0x26b61a084608e1f 0x212c2c385c51355)) (q (w 0x1be448286090c0a 0x11244d649058eae 0x20641ec83c1141a 0x16f450c43d9909a) (w 0x14a41ff83d90c02 0x1acc38c804b0a4a 0x19c432e86510cb6 0x1c08a81350cda))) (q (q (w 0x192432086ed1126 0x81434f86a30c86 0x1d5c48282e905ba 0x21343e888190df2) (w 0xffe08a813487b3 0x190c3208893000e 0xba416e82050d3e 0x193c33786c3127e)) (q (w 0x8e40e887f107b2 0x3bc07587930e1e 0x201437d80df01ca 0x1f44426884f1412) (w 0xdbc19d82231032 0x18fc2b0805d038e 0x1d3c33841e183c2 0x4c41ecc6c50447)))))) (q (q (q (q (q (w 0xaca321c32b0c83 0x2a32328c5df062a 0x1734158467181d6 0x1be631881e08d3f) (w 0x93c37dc5f10c51 0x66448e81d71127 0xc344e7490580ba 0x17c4171862910fe)) (q (w 0x20140e8859d0f26 0x4644278905056e 0x17942b181990676 0x1be42f184b306f6) (w 0x147c22f863f03c2 0x18fe0cc89d48b3b 0xaae15985c10555 0x71c37d82b3861a))) (q (q (w 0x1be42b186b30b3a 0x13cc292459d83c2 0x158c38a896f0b83 0x78437c859d0cba) (w 0x20f4257838883c3 0x158c449459d8676 0x224e53182908df3 0x75a482c06b026d)) (q (w 0x1be602e81990df2 0xcb4476c8ed0e05 0x2756204896e9357 0x2836241833b0712) (w 0x177c4f684f312dd 0xad4506838b1176 0x1740e3836f0df2 0x17942f181e10ac6)))) (q (q (q (w 0xdf4257883c8df3 0x147c4e384b2941b 0x178c37c8a0d0ac6 0x27542ce4a1983c2) (w 0x158c02e8a19094e 0x18c40f085e30df2 0x275603081348df3 0x20c250cc4510939)) (q (w 0xee2515c7f113d2 0x23942934a4d882a 0x3a41718277084e 0x27b62ef89ec91cb) (w 0x17419d837b1229 0x13441e949158ac2 0x114423e847b07d6 0x295619d8389094e))) (q (q (w 0x6a54ac4af0bcd 0x176c140847f0062 0x6d4114829f03fa 0x6a54bc9011452) (w 0xa7c2ee81b908aa 0x13bc54b89931202 0xf0c1e683cf0e1e 0xb2c25384af0712)) (q (w 0x74415a8a290bce 0x66402e89010ac2 0x27943b542cb8676 0x194403787a3079f) (w 0x195c33686bb026a 0x464381870b0cba 0x4d403783ce8e17 0xac4359865d0cda))))) (q (q (q (q (w 0x21f424787a30b9a 0xa7c04383090e16 0x1fb419d890106de 0x18ba1e7c1190bbe) (w 0x10341e7870f8baa 0xcec1c484090802 0x1c3c14e43cf8fe2 0x83c1278249079e)) (q (w 0xe2420489a9040e 0x158c0e385e7094e 0xcec0cc805d1202 0x147c16587f9122a) (w 0x1a7c24743cf8df2 0x197438586b31327 0xa844c084ef010e 0x174c2ea842708f6))) (q (q (w 0xf3420084090c5e 0xe242ef81190786 0x147c1b7833b0fe2 0x24e41e9470b8fda) (w 0x24a423d847d07d6 0x158c19d838308a2 0x5f43d149398ff2 0x11ec0aa815113b2)) (q (w 0x1024184862f0ba6 0x24e43f883890e16 0x81c1078251049e 0xf3c2f081d70c7e) (w 0x1fec3fc82d1122a 0x24042b181c706de 0xb2c19d819900ba 0x155a0aac51f0df2)))) (q (q (q (w 0x173424742d186ce 0x1acc3818992879f 0x1b0449f47038bbe 0x28ac08c87030cba) (w 0x1be416581c706de 0x245416b81550a3e 0x228c184470b8422 0x1c2c1c184a708a2)) (q (w 0x1be402e81990676 0x1c2e108820f040e 0x177414084990249 0x12741f583d30986) (w 0x1144494847b08fa 0x158c28f8383094e 0x17448086f90ac2 0x844127833b0332))) (q (q (w 0x158c2f0862c8933 0x17419d83890812 0x228e01d801a8ff3 0x12042ed84550542) (w 0x11fa494c90108f6 0xa8c2ed82811146 0x240449487f9053a 0x93c19d819900ba)) (q (w 0x12643858211122a 0x2fc0a980bc8ff3 0xa840cf808710d2 0xdbc3fc84ef0e1e) (w 0x6644808563038e 0x55428f86f90596 0x1c2c124824f04a2 0x102420083cd0786))))))) (q (q (q (q (q (q (w 0x245419d84990712 0x4d20a9c05d0422 0x1266196815587b2 0x75a385c0730269) (w 0x66428f82cb02a6 0x1c0a0a9c6f900ba 0x1b0432e870f8232 0x1fe613482eb065a)) (q (w 0x20f41be89e9105d 0x211c0e3836f0ff2 0x1fe637c81e102a6 0x109c417870f1419) (w 0x197432b871d0a52 0x71c1b786c10d92 0xfe4433465783c2 0x197438a85290a4a))) (q (q (w 0x25fa433c1190e06 0x20bc31784270bd6 0x219c41e8a0d092a 0x81435186490dda) (w 0x99412f830d061e 0x179c32b832d064e 0xbac3fc87ef056a 0x1f342b181c706de)) (q (w 0x54c4238843102a 0x26da32bc6f903c2 0x1fe60cc81d105ea 0xcb417482dd0409) (w 0x197432486c10d46 0x46443387030dda 0x9a4417837d107a 0x20543e6836f13d2)))) (q (q (q (w 0x78442381c71086 0x1fbc0eb82390df2 0xcec32b87910ff2 0x54c422805d0332) (w 0x67c4a3415383c2 0x180c14685870b12 0x197417286a70eaa 0x2a3c08c85c50e06)) (q (w 0x116c4ce464984ee 0x1a8e17286028caf 0x1922433c0ed026d 0x200c2b081c706de) (w 0x1be40f0884702a6 0x20bc1b789e88c93 0x69c2b981e690d3 0xdf40e388689147))) (q (q (w 0x21a60f08649107a 0x1740cc833b1341 0x4444c14929908a 0x146429387ad0e2a) (w 0x24bc4cc493989e6 0x17ac49c862f061a 0x180a49cc2770b7a 0x20f41728939137a)) (q (w 0x109c49488410b12 0x20bc43487ef03a2 0x192441e837d0706 0x158c0e388471006) (w 0x54c37c81e10ac2 0x167449a83888c93 0x213c02e81990676 0x180c0cf89408b3b))))) (q (q (q (q (w 0x5040ad4869851a 0xe24257893482b7 0x24a602e81990676 0x24d614785c70c09) (w 0x193c18686c3064d 0xa3c2f586a90c5e 0x24e607482e51266 0xa3c49c87510d51)) (q (w 0x258a3a8c0e905ca 0x24a6494837d094e 0x2c07c836b08f9 0x17740f682850aaa) (w 0xe2425384510bce 0x24e602e81990676 0x7b427985551295 0x12bc2ce85e713da))) (q (q (w 0x16140eb893906fa 0x84410983c90afe 0x71c0cc836f1252 0xb942b0856300ba) (w 0x16f42ef88688427 0x1acc35487571332 0x1b04361865d0c9e 0xf261728277064e)) (q (w 0x14a438784271255 0x1d5c32e864f0e2e 0x17ac1b786050eaa 0x71c1e4830d0c5e) (w 0xe0c17285610ac6 0x54c0f082130812 0x19744c042138c92 0x167608c84270e06)))) (q (q (q (w 0xe0c1bd87930f1e 0x26fa327c1c706de 0x4642e287030cba 0x1e023abc36f151e) (w 0x41c088849d0a32 0x8dc1f8847890d3 0xf4c183809706c6 0x17dc2fc89df0036)) (q (w 0x146424e862f0242 0xaac18683150f02 0x260432e86b310d2 0x18fc15b81d103da) (w 0x11443c785e7084e 0x1d5c3c9837d094e 0x66419d879b0c9e 0x1be42b1805d038e))) (q (q (w 0x84c172864902a6 0x25e13b85630ea2 0x4c433a890b051d 0x13cc24e81070427) (w 0x1e7417180e911ca 0x129c228883b1252 0x9dc324837d0706 0x2602327c6f910c6)) (q (w 0x24a41bd883b084e 0x197435388b30f3a 0x214454781190e06 0xdbc04b88630c9e) (w 0x25e32486f9038e 0x193e24588d70a4d 0x4d232ec67f0cdd 0xc6c317475194de)))))) (q (q (q (q (q (w 0x20142ce88008eaf 0x54c1b781c7012e 0x25122cec37b0706 0x18bc098801b01be) (w 0x233c28c81070242 0xc9c432830d0f4a 0x1c7c36686c90cee 0x109c294871d0e42)) (q (w 0x120c28f819905d6 0x203c40684a708a2 0x25c40689290f12 0xcec1c484a70c1a) (w 0x7840a986f90ac6 0x78602e86490b3a 0x20242c482eb0c11 0x18420a83b906b6))) (q (q (w 0x19b438a81350a52 0x1c0c3c487630eaa 0x203c40681191252 0xdbc0e38097100a) (w 0xdf42ce81530df2 0x25e32481e1095e 0x54e3af86af1269 0x1a420f0c8dd0a51)) (q (w 0x25ba2cec6b30ec6 0x177c4f5460d8c62 0x19de4e7828c8c93 0x1c42359c5890c01) (w 0x140e28183c11182 0x1d5a164c2c90609 0x1b2419643058bf2 0x1be6294871d0e3e)))) (q (q (q (w 0x123a38ec26d0856 0x1d7c35947579362 0xc1c105830a8f37 0x78c0368778860f) (w 0x155c1f9819f017a 0x1acc429830b8aa6 0x1d8c3aa869104d2 0x216442481190e06)) (q (w 0xea41d283ab0fe6 0x178c1e983890962 0x18b42f585f70812 0x93c37d89dd0c52) (w 0x71c0eb821104a2 0x18fc19d836f0332 0x1554429421180ba 0x1d5430185870b12))) (q (q (w 0x46417287030ec6 0x2012406c849100e 0x18b418689e10792 0xe242048401081a) (w 0xcec1b7880d0962 0x111c42343c98bc6 0x203c42884ad151e 0x277c2f183c910b2)) (q (w 0x6640e385eb0be2 0xa3a1e4c05d06de 0x23c4155440d91a2 0x12c42f148698656) (w 0x189c20483891183 0x7440f881ed0792 0x25c31f8211123a 0x17419d85630ac2))))) (q (q (q (q (w 0x21244f68806919f 0xf2431384f3119e 0x17431f836f038e 0x7b40f881d1123a) (w 0x15842b180970422 0x18fe44481308793 0x20fc08880f10556 0x146428487b1100e)) (q (w 0x23964988602919f 0x162413b80f105ca 0x201c41f885910a6 0x17ac52e85e30952) (w 0x71c46786270b0a 0x277418689c713b6 0x233e25485e28b0b 0x24741e483830b09))) (q (q (w 0x25c2b185610422 0x15d40f442118bca 0x250c0f143c984d2 0x180c2e284648b0b) (w 0x155c1f685549217 0x7a44fb839c9263 0x1c0a49ac073068e 0x7a408c86910ec6)) (q (w 0x25064ff84609273 0x24e24a1c69b03c9 0x212441980730aea 0xdbc0e3838306f6) (w 0x25c108863504d2 0x1e54494883e9273 0x25c42b80e901e2 0x1906320832c9253)))) (q (q (q (w 0xb9413b89291275 0x18c442c893904d2 0x24ee04b82110c6a 0x21e04383f30179) (w 0x10a42ab85530ef2 0xe741cf8341082a 0x214c34c871f0dca 0x17dc49a81e907a6)) (q (w 0x18bc41f80730aea 0xdf424a84a71066 0x76442b833b06de 0x214c1858974926b) (w 0x111c32485c70d66 0x1d8c41f87550d22 0x24541d583a9074a 0x21241c481190e1e))) (q (q (w 0x158419d836f126a 0x24e413488570ac6 0x75c12782510492 0x7640e3863110b2) (w 0x24ec403805d0332 0x93e04b82110c6a 0x154c0cf83e70b09 0x6a185c9750aae)) (q (w 0xd5c1af83d30cae 0x171c35988530616 0x1a44223864904ea 0x24543b1883f0eaa) (w 0x21241c481190e1e 0x17419d836f0332 0x24e413488570ac2 0x201c0e3863110b2))))))))) (q (q (q (q (q (q (q (q (w 0x25c10886351276 0x21c2a9430b849e 0x11f2043c9750aae 0xd1c41f890108a2) (w 0x10a43bc808710a6 0xe741cf8341082a 0x7a434c871f0dca 0xdf441980730aea)) (q (w 0xcec1b7824f0616 0x92413488570ac2 0x71c31881d704a2 0x201c02e819903b2) (w 0x25c10886351276 0x24a420682b0810f 0x21640e382e504ee 0x84431a80970c62))) (q (q (w 0x20fc338879483af 0x75c40382cb0ff2 0x17419d836f0232 0x1fcc2ef88570c62) (w 0x84431a8097010e 0x67c40641d786f6 0x9dc547828d0b8a 0x1d8c353880705ca)) (q (w 0x92642481190e06 0xad4127c4b30bcd 0x21240eb82490596 0x21642b0836f038e) (w 0x18d404387f30c62 0x119a0ebc0970422 0x12542c4834712b2 0x1e542f3885301d6)))) (q (q (q (w 0x1fe415a8a3f107e 0x17419d81c70596 0x216442b85630ac2 0x20cc04387f30c62) (w 0x84431a81d706fa 0xd1c4854249812e 0x291c4cf42518b12 0x215c41f825110a6)) (q (w 0x18d4419863110b2 0x1ec408388cc84a3 0x129c22888650262 0x17419d819904a2) (w 0x19bc3ad86ff0c6a 0x1d643a7871f0d86 0xa3c35486ab0d5e 0x201c17282771252))) (q (q (w 0x18c442c85610492 0xe0c04387f303a2 0x84431a81d706fa 0x172c2a44087812e) (w 0x1ca4108c29103af 0x1d6c366874f0d62 0x129c2f342498ec2 0xb2e03981e884a3)) (q (w 0x3ac454430b8aea 0x15862a085688753 0x8522c2c09302c1 0x26441d046578b56) (w 0x1aa622c849e8ce3 0x1aae43788bd08c5 0x1ac6039806d0ee5 0x179a372c50d0c55))))) (q (q (q (q (w 0x297c1ce46ff8962 0x1c3e442839c8e07 0x1cf23b9c4a90bcd 0x1d3c39447f98e9e) (w 0x1d3e48785468e53 0x141628284cf0a69 0x153a406c5890c05 0x1d0439548cd872a)) (q (w 0x1b863fc86e08e57 0x1c421483a10b76 0x1fe61b7856880e3 0x50c16a4901838e) (w 0x242e02985688287 0xa6a487c5d10c51 0x10a41d049158bb2 0x24d62ec829e9253))) (q (q (w 0xc22325c64b000d 0xe041db4309841e 0x24ee535829e9273 0x16ea365c6cd0d95) (w 0x28420949458852 0x4ac0088126928f 0x4ae2a08564824f 0x1552355c4470d55)) (q (w 0x294c194494b8456 0x1b3434143298b12 0x20ec175878e8d07 0xabc186862a8d9b) (w 0x1b424acc5c70bd6 0x1b461a983c11316 0x18aa4b1c5890b1a 0x25fe4ef82150636)))) (q (q (q (w 0x260641d834710bd 0x262e019822f0389 0x262a051c4110145 0x66c142498b832e) (w 0xe2619d8388850b 0xdb222ec33d08b9 0xce41b4436d8672 0xdae19c836a86d3)) (q (w 0x16822cfc57f0b3d 0x15fc2d145a18afe 0x7160cb81c48b47 0x3620e1c1970385) (w 0x15dc2ca40d985a6 0x73e0c881ce85a7 0xdda1a9c33106a5 0xccc1ba43778666))) (q (q (w 0x6be0c781ae86eb 0x169a1a8c33106a1 0x15ec29f45958af2 0x6c60c781b08a7f) (w 0x23a20d9c18f0365 0x1ec49245a78246 0x264625585e691d3 0x25da328c11d0ca1)) (q (w 0x9ac038457f8afe 0x9ae2bb896280e3 0x1a4acc5bd12b1 0x18f400346478c8e) (w 0x1e32280068c7b 0x12a015c6530055 0x199c066404b8cb6 0x191634e8204819b)))))) (q (q (q (q (q (w 0xf02102c6a10409 0x1bb41e046538dd2 0xf0637783c08cb7 0xf82333c6f107c1) (w 0x1c8c29f43e18de6 0x1a763a485ce8a7f 0x12a2e7c74b0b9d 0x1d8c066404b8ec6)) (q (w 0x199e3ac8666819b 0x199234ec7590d39 0x1d0401546658e82 0xf863a083e08057) (w 0x18f233ac71f0ce9 0x1d4c322463d8ea6 0x194e3a986528c8b 0x1a1a334c74d0cd1))) (q (q (w 0x1d3434646878e9a 0x1a863a686d68d1b 0x812003c735000d 0x1c4c33142058e6a) (w 0x19f6389867c8cc7 0x191a36bc7130db1 0x1c4c32d46478e26 0xf2e1e5801a8cb7)) (q (w 0x6a19ec33d0035 0x1f0c00d43398672 0x1ba6414801a8db3 0x6a197c32f0035) (w 0xcfc00d433b8676 0xf161e2801a867f 0x6a1e8c3d10035 0x208c00d46ed8fd6)))) (q (q (q (w 0x1bc6409801a8ddf 0x6a379c8170035 0x206c00d4713905a 0x1c8e40f801a8e3f) (w 0x6a39ac7ff0035 0x1e3400d47418ee2 0x6600c83d28037 0xf4a3a4c7c707a5)) (q (w 0x541e9400f801e 0xf4e3f08748802b 0x1b6206cc19b01b1 0x1f7c37446d9831a) (w 0xcbe3e2832e8dd3 0x14fa19fc19d067d 0x1eec376453f832a 0x1bbe3ed86ee8ddb))) (q (q (w 0x1bca378c7cb0de1 0x1f9438946f38f9e 0x1c7e3e9871e8e27 0x1cd2391c7d70e45) (w 0x1da43a047358f7e 0x6e3c2801a8e83 0x9aa038c57500e1 0x69c108426b8662)) (q (w 0x1ca40eb828c8423 0x180c3b0875b146e 0x1ca60d385710b12 0x1d2618a811d055d) (w 0x523a5c6bd055d 0x18623a6c5070a16 0x1d662d087538466 0x1d8e13685891289))))) (q (q (q (q (w 0x25bc3158253063d 0xdcc50547698be2 0x1dc6246848b089e 0x1e3627f84fd0cb5) (w 0x1f0e17282eb0f11 0x1eaa3acc7590c29 0x1cac2a447c7862a 0x170c3f5c6ad0fc3)) (q (w 0x15c4394828d0fff 0x1ca42e38589034e 0x204e16b832c8e53 0x162440bca530659) (w 0x170c300481b84d2 0x207e43a888f0a92 0x208e225844912e1 0xcac2da82470d49))) (q (q (w 0x17b436586eb0782 0x208a414c7010dfa 0x3ac233482d8836 0x258e21383a0928b) (w 0x119a4bbc0eb122d 0x267e09b899d91f2 0x4c4189810b12e5 0x204436589f90656)) (q (w 0x20b24d0c8370f92 0x119c2318529069a 0x18c4d087010e42 0x1f24408826900d2) (w 0x108c528482d906e 0xaec47e49a18b16 0xcac22481a3047e 0x118c0f581e9065a)))) (q (q (q (w 0x88c46986970d8a 0x26c609b866f0ce6 0x112403183f912e1 0x149429480c9003e) (w 0x5340a78463026e 0x19fc469822311b6 0x190436186c50d92 0x9a407589a1065a)) (q (w 0x20643e882ff0f26 0x32616b8571109a 0x21424b8c0631045 0x32616b80c91036) (w 0x208c23188290e8d 0x29144d8806900c6 0x9a42b88a491496 0x17c431548298b12))) (q (q (w 0x26fe0858a0a936f 0x271e20d84230781 0x14924e7c0e7026d 0x9fc0a149d989ee) (w 0x4d415381e88287 0x15dc2bc85b4854f 0x6440c781e493bb 0x116409080dc83cb)) (q (w 0x37607b81410502 0xa9e34d89f9054d 0x25c6231806912e1 0xb4a4f0c0eb026e) (w 0x1182169c65b0e5e 0x6a42a281cb1046 0x192a397c1eb03d2 0x4d407780e5022a))))))) (q (q (q (q (q (q (w 0x39409849e5826e 0x18c32549e98216 0x27a64f489e500d2 0x42c4f5c27d055d) (w 0x27de28c89b693db 0x42607281090261 0x118c2e685bf055d 0x19bc33688d3110e)) (q (w 0x16e2506c1110262 0x17341574a298b4a 0x37c0cf82a09457 0x291e2fa8618947f) (w 0x25c607589711361 0xbce17982050d7d 0x88c09b8a3f03d5 0x1c33546bf92f2))) (q (q (w 0x42c0708130947f 0xa9c53c8a2694a7 0xb9c195830f0626 0x1a6c0f286cb065a) (w 0xcba529c9f914a6 0x186252ec0fb0206 0xde44404a5f87e2 0x29e637083a094d7)) (q (w 0x191a54bc10308f5 0x106c2944a9981c2 0x27864d089e11537 0x15160f585450b75) (w 0x2a7603984270742 0xe8254fc0910181 0xac2550c073068e 0x161c2d94aa38396)))) (q (q (q (w 0x3c21880c0954b 0x2e2553c09100fe 0x2aae04e8aa98126 0x4d2556c4230a51) (w 0x1f62087c063021e 0x2abe0c781950a92 0x26fa558c3fd0b65 0xdf424d49bf822a)) (q (w 0x2ad622884a51567 0x151a55bc111055d 0x20844158ab98b12 0x218255dc331066e) (w 0x2af62bb857d0c06 0x17b415f86a5138d 0xafe30486010a52 0x1f8c55fc589103d))) (q (q (w 0x282a560c18f0fb2 0x12ec4e34ac381ca 0x3ac0a685250a52 0x16e41fe8526958b) (w 0x2b1e4ee89c70782 0xafc564c57d0c01 0x2b2e2f78604857f 0x2b3619a833108c1)) (q (w 0x1272567c0290a9d 0x1522252c451094a 0x8ec1554ad18af6 0x15dc564423d847a) (w 0x2b4e10d86089593 0x2b562c8834d0e4d 0x180256bc2dd1595 0x16441eb8ad99472))))) (q (q (q (q (w 0x28fe51f80f495b7 0x2b7603480ef026d 0x118c233834d1045 0x12c3364adf959a) (w 0x2b8628c862a8097 0x1eda571c5cb055d 0x6a45674ae58a32 0xa842ea8618959f)) (q (w 0x2ba61be856495cf 0x180a568c57715a1 0x180a575c5930436 0x31451f4a399472) (w 0x2bbe01d833895db 0xc4616e8311064d 0x2bae2c9898d15d5 0xffa578c0df0541))) (q (q (w 0x32c23143ff80c6 0x5437740cb81ca 0x2b4a579c00f0032 0x1a40f54ad3843a) (w 0x2a1c0f54af58352 0x65c5774af7826e 0x11f41f584ee95df 0x23e04780ac95f3)) (q (w 0xeda056c0190675 0xba44b94afb882a 0x2b740878109062e 0x27e4195832d0622) (w 0x25ce29287210d96 0x248a57ec86b0269 0x1c7a57fc25904c2 0x213c00c800f002a)))) (q (q (q (w 0xcac4a881e8909f 0x1182580c1c90626 0x1b141934b038892 0xf6409b4b058446) (w 0x2c264fc8adc960f 0x14a2585c9f90269 0x1b8c1d04b0d91b6 0x5bc05e4b0f8ce6)) (q (w 0xdf41db416f8182 0x11f41f5836a9623 0x2c07d8b1388f6 0x5400c86f0962b) (w 0x289448184e7001e 0x143c28a8a0d01d6 0x49258bc8390be2 0x2c5424e849b00b6))) (q (q (w 0x282a58cc451094e 0x426087810915ba 0x2bba087c3410739 0x3c1b54b1b802a) (w 0x2c7623d847d07d6 0xc9a58fc5d10acd 0x96458049b39366 0x4d444482aa84b3)) (q (w 0x2c864698acc9603 0x2c02591c6db06ed 0x14643d64b258222 0x2ca628c87c6964f) (w 0x2cae22884a708f5 0x2c92596c5190f55 0x23742924b25862a 0x18c447348dd8656)))))) (q (q (q (q (q (w 0x2cc65438134965f 0x18c44db4b3383d2 0x55c0b980ba966b 0xb5c36684150306) (w 0x20ec2c4881b14a2 0x29520b9c57104d2 0x11f401a81730706 0x127402d86f10206)) (q (w 0x1ac40308b190936 0x2c5403988351072 0x2cb201ac4a708a2 0xc5446e417380e6) (w 0x20bc01a84f302e6 0x20b201ac07304d2 0x206c1748a271586 0xc3c1898b351076))) (q (q (w 0x1f240318069061a 0x5ce0398811106e 0x20ec2c382ff165d 0x76c2ca8abf0b6a) (w 0x2b7c09682ab0392 0x1ce45638a25077e 0x1bac46d89e913c2 0x1b2444388d30446)) (q (w 0x1b0436186c50d8e 0x1a40ec81730656 0x204441b87c900c6 0x9a42b889a100e6) (w 0x20ec3188b1682e7 0x13cc5948b2d12e6 0x2044134803502e6 0x1cc41a87c9106e)))) (q (q (q (w 0x134c366403583b2 0x29543628b1d065a 0x40c11183831656 0x16c08386f1026a) (w 0x129c58a849b093a 0xafa0b9c83908a2 0x20ec2c4881b05d2 0xa9c59a87210ec2)) (q (w 0x9a440887c9061a 0x16d215fc57104b2 0x2b1c1df872f0b2a 0x1bac46d89e50e72) (w 0x1b24469822312f2 0xcac36186c50d8e 0x5cc41789a1057e 0x9a440888370f92))) (q (q (w 0xd441a857104b2 0xcac088815482e7 0x9a40b98b29165a 0x161c3934173806a) (w 0x1bac54e42bf965e 0x1b14363897912d6 0x20b6153832a8e5f 0xa9c41cc72112bd)) (q (w 0x236c4af49e584d2 0xcaa52ac6c9144b 0x15d41348a5513ca 0x20b201ac173006a) (w 0x9a429387210d96 0x2796200843a82e7 0xa6a212c4250a51 0xdda14dc19b032e))))) (q (q (q (q (w 0x21ac2934a558daa 0x128c2eb856890d7 0x21ae4358134953b 0x1c9a561c387093d) (w 0x40c00d4b178b12 0x48c3c04b198202 0x2b258ec1011632 0x2712056c37906fe)) (q (w 0x23f414085ed0d7e 0x1e403f82590f52 0x105420d8b1100c2 0xb7417489a114a2) (w 0x1edc2c4881b05ae 0x1ed43d384ab0c62 0x1ecc13485710f3e 0x1afe175881a86ff))) (q (q (w 0xce21bfc37f0ec9 0x2b624e2c019002a 0xcac3618875111e 0xd042b882690b12) (w 0x1144255810108fa 0x106c50f85949623 0xaac2dd85b50392 0x1b0436388870dd6)) (q (w 0x162416e82e90656 0x1e0c40d857104d2 0x44418a8b110f32 0xd5426989c4943f) (w 0x218c080847d1656 0x12ac45787e50f3a 0x134c579486388a2 0x40423e8b2b06aa)))) (q (q (q (w 0x218c50f885d0f2e 0x1144255863114d6 0x106c510859490c7 0x16ec2da81c91036) (w 0x1bac1558aaf13ba 0x1b0c363888710ea 0x9a42c4832b0d82 0x44418a89c58ae2)) (q (w 0x27a44ec8ac6943f 0x1b2411186eb11b6 0xcac4d086c50d8e 0x20ac18a857104d2) (w 0x276650f88470fc6 0x27a4510c9c70a51 0x1b2427b822311b6 0xc5419589730d8a))) (q (q (w 0x2084420896d04d2 0x18c44ec885b0fb2 0xd41bf886309ef 0x1b0444382ae90c7) (w 0x2766310856a92e7 0x71c563c37d156a 0xcac36088870556 0x2c46088831504d2)) (q (w 0xdfa594c0fb0675 0x20ac4f04b119622 0x15c44e289dd108e 0x1b1411186c311a6) (w 0x1b2446d86c70dd6 0x1b0444382ab0322 0x28324eec2690656 0xc544ee884101d6)))))))) (q (q (q (q (q (q (q (w 0x218c58881110c62 0x22ba1bfc03506fe 0xd641dc486388a2 0xa824eec43706b3) (w 0x66c0cb82d7163a 0x1bbc19d881b0d7e 0x218c24d81210e26 0x12960b18451094a)) (q (w 0x269a4f0c5191565 0xdf42b48b118b56 0x2c760ec830d0c5e 0x1282595c5ed0c01) (w 0x2c744e2810706fa 0x14a41a08a4c965b 0x234c46d8a4d88c2 0x2c7419586c30d92))) (q (q (w 0x1dfc389807f166f 0x175c22c8b2d108e 0x14644f085d3088a 0x205a4f0c2690b4e) (w 0x2cda596c2e90b1e 0x2acc2e984450bae 0x1dec06e86ef00fe 0x9a44f088410f2e)) (q (w 0x18c425585a70a32 0x14642d38631094a 0x278601a84ab06fe 0x162440bc2eb102d) (w 0x1c8454d8970966f 0x20ac4d08a530e02 0x2cdc42388610fc6 0x2b124b8c2690ae2)))) (q (q (q (w 0x19fc11188db13d2 0xcb436186c50d92 0x2084420896d05d6 0x9a44b8885b0fb2) (w 0x169c31884a513c2 0xdfc01a84ab0a32 0x129603c83b686ff 0x19fe483836d0769)) (q (w 0x15924b6c0fb1631 0x175c4b8c5691622 0x27a61118a7493c3 0x119a4eec07f13b9) (w 0x13c0424a7591aa 0xedc483843e9537 0xdf424f8a9b158b 0x29c0ec851f14d6))) (q (q (w 0x29e255886308a2 0x218e1db80310761 0x294254dc36d0761 0x99c2b8842b0b12) (w 0x18c427b87b30f6e 0x29e1bf8035014e 0x88c3628b1d0655 0x13de2eb85d3026a)) (q (w 0x13da588ca710269 0x1284083849b04ce 0x169c1be806d0956 0xdfc05384ab0a32) (w 0x3ec23e40a7806a 0x13de52f8b2e86ff 0xd425580a70bc5 0x169e22c833c806b))))) (q (q (q (q (w 0x1d1252fc09502c1 0x21442c485bb054e 0x28a43164b198c62 0x5cc15384f30e8a) (w 0x1cbc195830d1632 0x15cc039842704d2 0x5ce01a884b1062 0x11ec4c585db0541)) (q (w 0x104a316c10102c2 0x146c050892b0b52 0x134c528884f082a 0x1ddc0c1862d09c6) (w 0x15c41c581d900da 0x104e425858904d2 0x223c3b086c31059 0x29444e385ed0c02))) (q (q (w 0x12bc20982590d4a 0x9a42b881730fa2 0xb5c35f87930b12 0x212c40d82e905ba) (w 0x104e01a8819109a 0x16244e585c31051 0x27141898a268c5b 0x18b4072812d1416)) (q (w 0xb7403480631046 0x106c4d0881b05d2 0x15c4134858914a2 0x4d44f986008c5b) (w 0x23f407789bf0bda 0x18b412c89b1144e 0x20f44d08a510836 0xba450f87af0826)))) (q (q (q (w 0x9a42c4881b05ba 0x213440c87d10ae2 0x96601a884b10a2 0x2372209c4af0bc5) (w 0x1bec4b7830d09e6 0xc3c18982f28c5b 0x1b2c529832b065a 0x18b42d285b50e8a)) (q (w 0x13dc2c385a1042e 0x12bc41e80c9165e 0xa1c31885f10bc6 0x5cc42688190fa2) (w 0x212c2b882590bfa 0x1eba064c03504d2 0x19409a41738222 0x18b616b8af085e7))) (q (q (w 0xcb2397c3910269 0x2b3440a482985d2 0x44418a82ae905b 0x16441a6887291bb) (w 0x5a2439c88f11a6 0xa7a0b4c111062a 0xe64408492b833e 0x4c24d0c3330662)) (q (w 0x143c24d49b18cde 0x27ce11081ae938b 0x287e08883150555 0x1594514c0870acd) (w 0x13c41e384ec94a7 0x13c61ad81c489db 0x16ca04dc09b017d 0x1d8a578c7090dd6)))))) (q (q (q (q (q (w 0x28e2214c42914f2 0x164430347638b12 0x242e028890a8c0f 0x12323b1c2e50ec5) (w 0x294253cc52511ae 0x14a258cc26d0856 0x13c239fc5b90e7e 0x10541d944f186ba)) (q (w 0x18e43678352963b 0x26f64de8608966f 0x2ce62b280970acd 0x154a59dc5410aa9) (w 0x2cfe2c38b3d8a82 0x12025a0c4ab0fd9 0x25125a1c4af09e2 0x150459c4945868e))) (q (q (w 0x12ac1be83b0968b 0x28662538a18968f 0x119a5a4c883091d 0x113453c4b4b868e) (w 0x22443044b4d89ea 0x2d3e2c6889192be 0x2b4e1748ad30659 0xab225bc4b708c5)) (q (w 0x123a156c1910326 0x15042ee4b518232 0x1abc33a813096a7 0xb8c074821296ab) (w 0x2d5e17287288427 0x2d6623c803908f5 0x3ac4cec99d0261 0x257c46a8acc96b7)))) (q (q (q (w 0x2d44590870491ab 0x2c862ef8333066a 0xad409a80730fd1 0x2d265a486c096bb) (w 0x2d425afc6311055 0x2d862ef83350666 0x4745b1c4fb14f1 0x3fc1ae848096cb)) (q (w 0x16a41bd856496cf 0x64007832e96d3 0x2db6079828e96d7 0x11f25b7c55108fd) (w 0xdf41da4b7186b6 0x2a6e4318a9a96e7 0x2dd618e85ab0df5 0x266e19b83311335))) (q (q (w 0xcb24a1c9430e59 0xc743724b778d96 0x23ba5bcc6370be2 0x18dc4934b7b89be) (w 0x2df651b872c924f 0x102424f4b7f8522 0x3c45464b81893a 0x2e1615a87e89707)) (q (w 0x2e1e23d83eb08f9 0x7da57ccaf908f5 0x71c5c4c19f04ae 0xb94547828d065a) (w 0x2d743fe8b8b84ee 0x1b2c03985e70fd2 0x27e409a8061146e 0xcd42ef8b510e1a))))) (q (q (q (q (w 0x22025aec1190666 0x1b2c5c54b8d8706 0x27e409a8061146e 0xccc19a8b510e1a) (w 0x2e2e3fe81190bbe 0x241a5c7c973064d 0x11745a94b9186fa 0x2e5631a85e29727)) (q (w 0x266e4cd81a716fd 0x16e24d805b0939 0x2dfe25480351039 0x1ff413b80f11335) (w 0x16a4cdc82116fe 0x11925bfc451094e 0xcc419a80f11392 0x17fe2ff85469393))) (q (q (w 0x525cbc1d30ac1 0x127c250840308ae 0x16425583b7120e 0x12a45ca4b9980a2) (w 0x2e7631085e29737 0x20525cfc059093d 0x16ca4cdc4a71336 0xad45c5487790ee)) (q (w 0x2aec2b887e91743 0x20845a8870510ea 0x20ac2ef83350666 0x2e8e2cd81c29577) (w 0x1cc1ce888516a1 0xccc15a87e90aea 0x22162ef8331066a 0x11925d2c1850a69)))) (q (q (q (w 0x2e9e198833501e2 0x1914279821712fd 0x1d24187864f0f4e 0x109c51881cf0d16) (w 0x1f0441387c50b56 0x1c243718005104a 0x1c3435e82af047e 0x177c199833516a2)) (q (w 0x174452940058232 0x1f0603781348f4f 0x2d82412cba11529 0x2c8440a4ba19106) (w 0x11ea412c8251643 0x2e5a5d4c4c9098a 0x9dc34e4b978702 0x2eb622a847a9757))) (q (q (w 0x2dae413801516d5 0x155a5d7c2350b45 0xba44f74bb18a82 0x2ece11985a293df) (w 0x178a297c52f0bc5 0x18d42f24bb58c6e 0x12c44088885176f 0x1c144698ba70ffa)) (q (w 0x177c199833516a2 0x12b440a84a91032 0x145474885972a 0x2d1448e87fd04ee) (w 0x1b744d0856f1042 0xccc40884271742 0x16442881d066a 0x1ff42578b831029))))))) (q (q (q (q (q (w 0x14199891d0bc6 0x178c257882c800b 0x20b65b0870511a6 0x15d44d08ba10db9) (w 0x1fa44168811084e 0x16442881d000a 0x169436ec2690b71 0x266c4fa8743168a)) (q (w 0x109c19985751462 0x221440e84ab1022 0x247434a87fc905b 0x2044213882d0fd2) (w 0x276c2f188150956 0x207419880051032 0x1bac2db4005910a 0x34c485832e8d2b))) (q (q (w 0x2d0c23c83b9006e 0x25d411883f107ce 0x20541ad8955167a 0x20ac4138acd104a) (w 0x18c42f38abb0a82 0xb941464825800a 0x1c144698824905b 0x20945ae8810904b)) (q (w 0x209600286311056 0x2c824cdc3f10901 0x20945b049a1952a 0x209600289a10bc2) (w 0x2e2a4d0c9131599 0x1fa4410854112a6 0xe6c2ba856f00c2 0x2d8438486e30732)))) (q (q (q (w 0x20ac4128811084e 0xcc441383330c62 0x20960028885103a 0x209e25388d51029) (w 0xcb414680971711 0x188413b82e50936 0x208415a8b450ffa 0x28c42b780610fd2)) (q (w 0x28dc4b583990736 0x257c39087190d96 0x235440a845104a2 0x209c00283310666) (w 0x207441288191022 0xa1c15b4097910a 0x37c5868152904f 0x272440a845116e2))) (q (q (w 0x12ac442881d05ca 0x54e04b88251032 0x16c1f8850f16d5 0x11e414c8a5d0ab6) (w 0x11441ad8a6b16e2 0x16c4d0881480b7 0x54c3fe405b8956 0x12ac2f3881d00b6)) (q (w 0x221404b88251032 0x162417289bc80b7 0x221440e805b1042 0x1ff40538b8482a7) (w 0x20742f3805b02a6 0x25c2558005110a 0xd202dc8251032 0x1fa415b89710a82))))) (q (q (w 0xdf41db808300f2 0x1dbc40884ab0bce 0x16c20a842b084e 0x209440c8885103a) (w 0x25c45cc8568806b 0xe4151405b86fa 0x15544cb83690c26 0xad40dd82510aae)) (w 0x73 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,2097219),(3,14794586003383372529668),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(21,128450877253388956818538501),(26,1024067),(28,636377653200402804079133630633),(37,84929621543246900267909127),(45,1053966572048687272),(56,486428896494166033),(67,1630375),(71,45199187730642313031055823870435065860),(77,7674638256168252801039),(81,131401304367238),(86,579421832775745762476176982148),(100,1026920227353051177),(101,186922681163795),(102,124824616366432827151122451),(108,12081062043),(110,968373436358566035),(132,119996218156275477900443679),(135,12101951378659562012680),(147,14362591383),(149,15973785798),(161,75564874335441879479607453),(163,66497856896835771314626700),(170,21542125576),(173,66497856775239681491239059),(180,157236471259150),(183,62870636590030026458628232),(185,117658348077079),(215,10773132750418941878276),(216,10773348923201055662084),(217,10773348927599370608644),(225,810742502202318980),(226,1026915284316102788),(231,1324083581899038726),(235,13134568226422339821604),(240,21542740048),(242,1333122667527872547),(258,14794766160564486242338),(264,881506399244266231986032812052),(265,29140413816854),(273,3449113),(286,170427591024662),(292,115154169283443240294711316),(295,1008923978503880888),(296,14430150840),(300,9298185933376967065641),(309,37782953658532082641051652),(322,102266662445202),(325,1387141674136010772),(333,103366442524835),(339,15975348776831556067336),(341,170428463366166),(342,170432221659171),(345,170437120409622),(351,126039851594060299825225796),(353,1270082716897075218),(356,1135011022027194523),(357,10920940906132697063462),(360,1031448573777313925),(361,2515288693821595319438654726225964),(377,153936527015943),(378,8633927506343123763357),(382,9335106447525834768546),(384,9335106447525364908189),(386,130856783405215),(387,138551150149788),(388,1135011021691650204),(389,1333105625097642022),(392,175930249535519),(404,563005482919755824),(407,80273342496835),(412,887298196832829572),(413,896305396087570564),(414,950348591616016516),(415,124804368744580),(424,11953868503918762827780),(425,11953940561512800755716),(428,7969930301278451204229),(436,954875284611965060),(437,1026932878649892996),(438,1026937276964839556),(442,1468216364308684806),(443,1468220762757849094),(447,7969952822025031950483),(452,963883583378350214),(468,186922815889437),(480,15053020595190753755202),(482,923326993851793540),(484,1333105624627855368),(485,932334193106534532),(487,12618104419006816870422),(488,986377388634980484),(489,119860593524899),(492,2629913),(496,15680218895398507937804),(511,18790817799),(518,1400652473018236948),(521,17181614281),(530,193520556679185),(532,37782769240628192398680072),(558,981902380739747986),(581,1540282755446259734),(584,1265563178176659478),(588,32988570238984),(594,7969930299079226695815),(603,1531276106215890964),(606,972895731106521238),(630,1135030266232471708),(632,7859218307238809895077),(635,1153060609606656188),(641,262472003637517751443241058334),(642,77379554476576516559077533),(657,1585320401255923739),(663,123709890953425),(671,224307083763778),(674,7464659626082869573744483188940808),(688,15369552038),(703,9298226478423836270728),(706,66497856833787026402869393),(714,201218077605934),(718,2548009),(719,138554371768524),(720,130307430383788),(721,138554371571884),(723,968389929234120836),(736,23624147041),(743,15790962431127678763058),(767,881451091441421184915596673085),(771,14020088513049668460604),(774,16980492510),(790,815249400095285269),(796,14351864145614343290884),(797,67103463518287554891923598),(798,14499438098204019703812),(799,20871036948),(800,32988570238996),(801,34088081866772),(802,14499618255385133416482),(803,14942159955973048942596),(804,3210102802481169088534),(805,15089733908562725355524),(806,7748447747163028619411),(807,3579091736498750930966),(808,170430141087775),(809,14499618272979467206722),(810,563005484463366180),(811,1076488966285656226),(812,1445714860993806384),(813,14942340130748496445506),(814,2335001),(817,3318029),(818,3481873),(819,15385070990219155111948),(820,3252501),(824,12581147876616525348872),(826,3514649),(827,279256165802983460),(830,3318043),(831,68916741666347340694356100),(832,3514653),(833,3547423),(835,3252517),(838,3252519),(842,1914090322020401200),(843,3481897),(845,3547433),(846,15385134061506068627506),(847,1396180761241239574),(848,3252551),(849,1711436586065690677),(850,15089914065743839068194),(852,972895730300797075),(853,4353854987594887249940),(856,109960826789897),(857,208915598884965),(859,3449143),(862,3547447),(863,68726255067165),(869,3547457),(870,1135017067729715261),(872,2150183033198643116711202311913476),(875,3318087),(876,80273342496803),(878,1657385142991847465),(880,3023177),(881,3481929),(882,1153058958661370015),(884,80273342496875),(885,3481969),(886,756685010740740136),(887,1026900988382969956),(888,900800198816596040),(889,954843394345042004),(892,53331683147824),(893,140754468847806),(895,15101141176),(897,13171443683126738976776),(899,3449175),(901,153936527171606),(903,12654934849062871531528),(905,1134987379439861884),(910,6510051345),(911,963850593599782998),(913,1008886589873487968),(915,15385071003414905397316),(916,563005482785480745),(917,3481957),(919,1261052430784192534),(922,810728206269186100),(927,495453140125614128),(928,657604719426961424),(931,15237560108916392214578),(932,1396180761509773343),(933,1950123513998622742),(934,1053966022829768839),(935,12581165904211053658180),(936,22078996488),(937,9445872513899875238061),(939,11474406286437630132246),(940,9445872513899271258316),(945,114861087508177387602346037),(948,1153060607727452318),(952,65969876167093161302309371872576454660),(953,15101255864),(966,122407650373614628820762655),(973,235303877951589),(979,2056430),(980,711649014467035166),(992,153936527015953),(993,98966516506685),(995,109961766567999),(1008,15680218908594258329636),(1013,11400574283493642354724),(1020,15167963207),(1023,11400641839687277518884),(1030,1711436586065633340),(1033,21476384816),(1035,68726724886557),(1037,68726255222825),(1039,15385147566807795408932),(1041,2150145892881844370974053398265860),(1043,12416516149),(1044,175930249445421),(1046,1387177408264028196),(1052,28991823945),(1063,981902380337037398),(1073,972891882211819653),(1074,21475328031),(1075,153935184723973),(1076,34088081997846),(1077,436900846270332936),(1078,6936804533563372576901),(1079,12618104422856248696854),(1080,6383316631413488566420),(1081,1878069770868924493),(1082,3416421),(1083,1607845547359404112),(1084,423386198426435592),(1085,436896997308620808),(1086,1540284404713701407),(1087,169330495422517),(1088,972895731106570438),(1089,3383639),(1091,3383607),(1092,2547993),(1093,531458844447129620),(1094,531471489435082774),(1095,3416445),(1096,563009333559369788),(1097,1265540635704983572),(1098,15973376166),(1099,18791194644),(1100,140753462083795),(1101,2810137),(1102,35666780058375670506635281),(1103,1396183512369315862),(1104,1540282755446104086),(1105,89464237222577360865640456),(1106,1396180759832076310),(1107,140754468831452),(1108,186922815889428),(1109,6936791021115222950025),(1110,7969952822025367224453),(1111,7969952822025367494789),(1112,1387141674136125469),(1113,169330361147421),(1114,16980476124),(1115,1062970470419103796),(1116,14496997545),(1117,977380080823631924),(1118,2810197),(1119,3121473),(1120,17181712585),(1121,140754468700348),(1122,2892087),(1123,2072792),(1124,123159798841440),(1125,3121461),(1126,881445952805698026144964837385),(1127,17181712599),(1128,2548021),(1129,3416405),(1131,2892119),(1132,124259243991206),(1133,3514721),(1134,170432221560863),(1135,176478126587984),(1136,2629941),(1137,3449173),(1138,37783433354932895502188564),(1139,140754468831420),(1140,905324691983769735),(1141,7305671843998910709895),(1142,2810177),(1143,139103322210492),(1144,2629943),(1145,1445720355733127206),(1146,12101519022650443767878),(1147,7969952819276588228756),(1148,2793753),(1149,20871364656),(1150,2150158270771006118241827568320546),(1151,846777897163399315),(1152,15167184935),(1153,9445872513898734067869),(1154,153936526999557),(1155,972890232944377992),(1156,3416373),(1157,15167725703),(1158,2793781),(1159,140753462124734),(1160,257522057164249056065618214932),(1161,22884917328),(1162,1022420481855627428),(1163,436895898468384788),(1164,3514709),(1165,2072760),(1166,17181352105),(1167,9335052421375286984858),(1168,193520556818505),(1169,14905446625006743552034),(1170,828759099801927815),(1171,1139548159779184797),(1172,12101532526851450347528),(1173,828761849185075237),(1174,1017935026519163058),(1175,20871364668),(1176,125909249663140),(1177,563017027187785757),(1178,1022418282630906004),(1179,137454927200319),(1180,972891882211311751),(1181,828761849185280148),(1182,270245118056062996),(1183,21475328041),(1184,209462670016580),(1185,13171443669380897226788),(1186,1531279404348022813),(1187,71939277558301698171330705),(1188,270243467983314966),(1189,1031448571361468580),(1190,21475328017),(1191,1715904446934171684),(1192,2629929),(1193,76170960743396705706516616),(1194,1031448573777617060),(1195,1017933926403367090),(1196,1396256636872384534),(1197,169328817643540),(1198,209460992057364),(1199,23623114825),(1200,27918082121),(1201,12101532540045925842952),(1202,14496989352),(1203,14496989225),(1204,175930249445405),(1205,3449161),(1206,959366236432547868),(1207,140754468847838),(1208,124258102870150),(1209,1445720355733127190),(1210,9298212981371668365508),(1211,436895898468384797),(1212,3449129),(1213,3023145),(1214,229256563998780),(1215,77379886531457549583270047),(1216,9298185943824139460677),(1217,1860051520645808150),(1218,4353868494543129985046),(1219,76170960743396707854286981),(1220,169328817643556),(1221,125355601207437),(1222,13134635782615975370788),(1223,27918082128),(1224,14430052536),(1225,103374595089849083842838550),(1226,1139536614974398660),(1227,1139536614974398628),(1228,1396180759832076326),(1229,8744729585569586774164),(1230,46733807763476),(1231,46733807747080),(1233,1878069769795043388),(1234,13134568226422340083780),(1235,95668787273862),(1236,109413085282471),(1237,23018831920),(1238,186930197864530),(1239,3514711),(1240,27917467668),(1241,563017030878871612),(1242,1540282755446382662),(1243,140754468716734),(1244,1139534965237235890),(1245,1531270608053510173),(1246,563009333559427132),(1247,1787965338231693316),(1248,23689936956),(1249,53332622688316),(1250,986407080080064710),(1251,15053020599039849799746),(1253,4612235516961259929620),(1254,169333179719700),(1255,153933574111237),(1256,279256165802983444),(1257,1130506872711053460),(1258,18791604246),(1259,1585377032077582388),(1260,141302211068070),(1261,17181630677),(1262,972890232943943813),(1263,138000387637410),(1264,116011765661830),(1265,563017030878797872),(1266,1008921229187940551),(1267,1333122667058085896),(1268,18858098736),(1269,1396180759831822355),(1270,170432221659155),(1271,208915598884909),(1272,1711436586065240109),(1273,10773389459995748507652),(1275,1153060607257723039),(1276,3547417),(1277,1531279404348096585),(1278,98966516178965),(1279,3121493),(1280,69219341839917903522734100),(1281,186925231808532),(1282,562996686692458516),(1283,68725181423636),(1284,8389304373),(1285,14647012050793696116740),(1286,46733405184020),(1287,1153044664272191688),(1288,153936527171604),(1289,12101519016052702871593),(1290,67102393593621030745907350),(1291,1026930674592751688),(1292,122060220833942),(1293,153934379532305),(1294,8412616116498780954676),(1295,20804059167),(1296,15054128489496455102530),(1297,1711436586065436741),(1298,28790497353),(1299,14610298719827390726178),(1300,15973761223),(1301,1396180761241436182),(1302,8633913990596103823522),(1303,436889300727308308),(1304,1477234008990990377),(1305,169330495365156),(1306,75566055071195379098968221),(1307,3547445),(1308,940942028867007175288410374204),(1309,153937332379656),(1310,208923115102330),(1311,1703885830509216145507382959587332),(1312,454916894383218758),(1313,125909249327173),(1314,563015381611618324),(1315,1153060607593251003),(1316,1855551773201834004),(1317,563009332753883156),(1318,871612554321473695149762191442),(1319,14610298737421724516418),(1320,486445940870873136),(1321,1949922),(1322,1765458338164301830),(1323,990912328638914717),(1324,18791604244),(1325,1031448573240516772),(1327,66498484090639526938181777),(1328,62870636590033324993511560),(1329,2531609),(1330,20736802824),(1331,900805693085909013),(1332,2924841),(1333,972895731106570441),(1334,169330495365155),(1335,2695449),(1336,18858385488),(1337,109960827248721),(1338,194069507112980),(1339,92368641007625),(1340,4353868502242194767894),(1341,1139536614974136484),(1342,1265558230038773780),(1343,23018520584),(1344,2810165),(1345,1441290430498963516),(1346,186926976639058),(1347,2433305),(1348,1135032458745290793),(1349,10367286364749420593160),(1350,47834460635156),(1352,46734747287572),(1353,46734747344918),(1354,14295834808),(1355,8117540287063797440645),(1356,122406174359337265258348548),(1357,68916741666351189388239046),(1358,999917328065151126),(1359,62870636594536924620849285),(1360,99135754586077220890550313),(1361,11437512777946494058503),(1362,1657454962383061072),(1363,4746623650774252489188737853563013),(1364,53199119357155448965939336),(1365,435807185773826451725500874887),(1366,23623114829),(1367,1603406818918072355),(1368,13577290084190966644815),(1369,999917878962176201),(1370,122060220833993),(1371,1396180759832051743),(1372,13134644787616005505092),(1374,208924121587772),(1375,1878069771070382116),(1376,1878139598380269603),(1377,972895731106103431),(1378,67707815819711113755492488),(1379,1157543316030038182),(1380,25502392427),(1381,208915598377019),(1383,107598382910851807147368453),(1384,1603340298196131876),(1385,208928685137965),(1386,15385147564608570695757),(1387,25502392379),(1388,114861087508179586827198532),(1389,114861087508177387602452557),(1390,153937332477957),(1391,6896281739058409687821725311483908),(1392,1153058957990281375),(1393,1396180762315178006),(1394,1135029716073283614),(1395,77380587498732848476881044),(1396,130857052070089),(1397,940942028866989159237143601188),(1398,1703885830509216145508482672541700),(1399,108312969494662),(1400,1544795152576217168),(1401,8634103167071704154212),(1402,10920940921525859852293),(1403,3837138962656104972296),(1404,623989487689483388551901184148),(1405,972888033719287889),(1406,23689609224),(1407,14905446625006944854050),(1408,34087410778120),(1409,186923084324932),(1410,18858098748),(1411,21542109192),(1412,238049972002821),(1413,29058318344),(1415,10367538587771379154952),(1416,53331682836488),(1417,68916741670855888258367620),(1418,68916741670855888258637971),(1419,15385147564608570695748),(1420,59380608016401),(1421,70730204155725630730969234),(1422,905332389907071057),(1423,16846274726),(1425,1837515932202229766),(1426,2550390792),(1427,1004420928631373854),(1428,64382642513860942950875268),(1429,208915598770267),(1430,8389001261),(1431,16980476092),(1432,19931512840),(1433,3837138962656239206408),(1434,16980361406),(1435,2028429149014349121198275170451460),(1436,15973761121),(1437,15839568036),(1438,15839568068),(1439,15369535597),(1440,977399327914262568),(1442,15973785697),(1443,118211460276420),(1444,11843341167911821164566),(1445,1531279404348022804),(1446,531478088451285014),(1447,563003284903239740),(1448,1540295949585891398),(1449,137454323122354),(1450,20736819220),(1451,68726255165481),(1452,990910679573217413),(1453,46733807820822),(1455,17247993923),(1457,4353868498393568108566),(1458,531478088182808607),(1459,8117540287063193264261),(1460,15168299209),(1462,11363577188362316300317),(1463,71637304411861567680061588),(1464,8449581680390569533588),(1465,972895730502500488),(1466,140754468331679),(1467,29058629680),(1468,139103321841823),(1469,139103321948317),(1470,2924853),(1471,122060220833927),(1472,972895731106570390),(1475,972894631594926228),(1478,118761685926095),(1479,531458844917121046),(1480,972895730770976904),(1481,75566313316602463133253778),(1482,1843416),(1483,125907571646599),(1485,1843415),(1486,16040845528),(1487,7969961829224420794503),(1489,71637304344289428509073540),(1490,77379554490089514531545245),(1492,986407079945396372),(1493,15385134061506068627509),(1494,990910679572709523),(1495,138554371571853),(1496,15369535652),(1497,138554371571901),(1498,16980386008),(1499,1843384)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1561417,get4 s1561417 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1561417 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16002803516bd 0xec201ac54100b5 0xdec1db409786b6 0x54e27d8524814f) (w 0x1272309c1d303f1 0x6f42ab476f88ae 0x8bc0e147e98a82 0x11d623a8556845f)) (q (w 0x225a40ac2e5064d 0x2284158481d81e2 0x3c00c86f29043 0x50a412c845002a) (w 0xe1c2d341438636 0x23aa2d3c4a1093a 0x178a422c387013a 0xec0e14885895a))) (q (q (w 0x23ae218894691ab 0x17c418e863115c1 0x115407d864c928f 0x10bc21a80149343) (w 0x177c45082ae885f 0x272644188870232 0x185411982c50429 0xa5414249f58c32)) (q (w 0x115c4e24a5d81a2 0x15662cd8558938b 0x1a1c08f8aa30361 0x2a3e4918a270c8e) (w 0xbb414682210c11 0x1f5255dc88f1212 0x1ee42ef80c9172a 0x15c42a44acd856a)))) (q (q (q (w 0x21d431887e30b12 0x32408c82b10d6a 0x64c0c886350faa 0x1ee42a18195031e) (w 0x150c56685e3056a 0x10dc59784e8959b 0x5d405c80bb0456 0x24c0ab8161028a)) (q (w 0x18ac18e82f512fe 0x1e0c3b3879f0306 0x18403684f309f6 0x4d443780df01d6) (w 0x19d44d785eb0262 0xac435a86bb0d3a 0x1f4422385df0232 0x12ac2f087d50f9a))) (q (q (w 0x1ee456684b1095e 0x6340c98191056a 0x12ca3b3c1950fba 0x2b3622f84830c6a) (w 0x20b2570ca250d75 0x21ba586c18f0326 0xed2590c6bb135e 0x177c53c4b4386ba)) (q (w 0x26443e84b5d888e 0x2d8606786d896bf 0x792582cb050261 0x176c14f4b6b84d2) (w 0x5400c86d89707 0x15d43e446d9801e 0x18dc2f282b50f72 0x23025c2c6371182))))) (q (q (q (q (w 0x28ec3e64b898c6e 0x17c449388850f06 0x6440f386990cea 0xad43dc8b85031e) (w 0x1f2251dc6370bca 0x1ee451d80731182 0x28ee31b85e5056a 0x29ea5c2c1190561)) (q (w 0x16ac4bf8b8b837e 0x1cc592879f0a32 0x12ac2a08b450f92 0x6340c887d10192) (w 0x1f5448e87b90fba 0x25fa592c5e31476 0xbfc2d58b2f0b32 0x13cc27d87830f3e))) (q (q (w 0x1f345a2886f01d6 0x1f243b384af0fb2 0x26bc09a813100e6 0x46415886bb0cea) (w 0x17942f18b250bbe 0x1f740c681930322 0x24743dc8a3b0faa 0x211603b8844831b)) (q (w 0x28ee2ee855d0945 0xab2574c54115d1 0x632156c32b11e2 0x28f42aa418d8c62) (w 0x1c5c2a081bb111e 0x1f3432a895f0fb2 0xad44c882510f92 0x16f40c687e3031e)))) (q (q (q (w 0x18d43ea85df0fa2 0x28f64bd85b891e3 0x1f242ba84270616 0x3245a280350b4a) (w 0x177c3e887dd0322 0x1ee413486350faa 0x28f40f248f191e2 0x1f242ba842704d2)) (q (w 0x3245a280350b4a 0x1f443ee82b50f72 0x28f647885e50bbe 0x23c451e88cf0fa9) (w 0x16e2478c5df0fa2 0x15d415682a70e8a 0x1f240398269084e 0x9645a280350b4a))) (q (q (w 0xad43dc8b9b0faa 0x120c478818d0fba 0x109c01a87c884b3 0x79434d87450b72) (w 0xa9e0ec87dd04d2 0x2b04134869303c9 0x21da0f2c18d054e 0x16243e48549084e)) (q (w 0x6540c787d916be 0x964241818d0fc6 0x16cc2c38b3a854f 0x109c4af871b0dd6) (w 0x6ec2f384ab0f92 0x7943dc8259054e 0xa9e1f6836883cb 0x254c2aa85570062)))))) (q (q (q (q (q (w 0x1f643dc81bb0a82 0x12ac3e4856f0aea 0x6343ee85e704a2 0x1f620f2c1e504b2) (w 0x1f343e48655168a 0x63c2f382510956 0x169412c818d0fc6 0x9643b987d503ca)) (q (w 0x144428b86d883cb 0x2b343e642598fba 0x179437f85e7095a 0x1a72156c1e50fa2) (w 0x14460ca8193088e 0x1f24039826903c5 0x63c31a85e30962 0x1ae434b82b50f72))) (q (q (w 0x7943e881190562 0x64c0c888f1055a 0x64c0c88b84855b 0x7943e888f10cab) (w 0x16242a4872d0d7a 0x6343f1818f032a 0x1dce4af87c88db3 0x37c030893512a5)) (q (w 0x1aec33a8131026a 0x23c40c687dd0caa 0x1f4408c81bb056a 0x1b6443bc7d903ca) (w 0x1a4444386548db3 0x1b643dc88f116d6 0x266a36cc1e50fa2 0x15044aa89750532)))) (q (q (q (w 0x1d9c3ec835b167a 0x6343ee8a95095e 0x1d9e35a8654831b 0x23c40c687cd0a22) (w 0x1ee2288c1e50fa2 0x1b642ba856f10ee 0xd040308b1c8db3 0xdbc23081350a52)) (q (w 0x1924469867511b6 0x46432a86b50d76 0x1f342e281930322 0x1b643e4818d0a22) (w 0x1f540f287d111e2 0x1624557418d855a 0x102c1c441e58fb2 0x2c32288c567055b))) (q (q (w 0x1b660c687bd1212 0xf9c1dc47678ece 0x28cc46886548fbb 0x21de0c687bd031e) (w 0x1682468c6351181 0xec2478c3f3046a 0x266e1a0836f082a 0xa3251ec6371109)) (q (w 0x13942f8861905ae 0x19d409880e90f06 0x46435a86bb1212 0x1ef40c781930caa) (w 0x1f8c43b87cd031a 0x1d9c3f186310ece 0x1956201853a8327 0x1ef20c9c5df0325))))) (q (q (q (q (w 0xada3b3c18d14da 0x1f4412881d9031a 0x7c41da47838326 0x2d8243bc37d0ac2) (w 0xed424f802d009e 0x21da016c1930fa2 0x1f4412884a706b6 0x1f243c187b90326)) (q (w 0x1144016847c8f07 0xb60c987d1094e 0x1b042a685b10655 0x287c35a888710ea) (w 0xd5412c879f062a 0xdf455a802d0682 0x6443e487830fb2 0x64c3e88195031e))) (q (q (w 0x1f5436c8960805b 0x276c31886350fc6 0xb60c987d1005a 0x1cac0f2895f0f05) (w 0x1b6458687170d5a 0x18c431a87e30faa 0x1f440c687bd13b6 0x1f8a016c02d0326)) (q (w 0x178c0788631140e 0xb43e6818d0f7a 0x12ac3b987d4831b 0x64c3e8818d0952) (w 0x1f320c6c6af11b6 0xb60c6802d0ece 0x2eba0c6c3370a7d 0x12ac5c8418f87e6)))) (q (q (q (w 0x64e09188448323 0x13da0cac5df0e91 0x177c5a841e58be2 0xcde2b98aa084b3) (w 0x2baa169c57705a5 0x99459644f78432 0x10a62b784288a7f 0x11022d8c5df1041)) (q (w 0x2c52220c4430786 0x18c40f2444388aa 0x1aa606786a883cb 0x1b6601680e71531) (w 0x187457385d316dd 0x40417f84e50c32 0x1d9e00c8b1a8e93 0x11fc3b9c3ed0b41))) (q (q (w 0x2b9c30e85d30462 0x139408082ff1206 0x1e0e47881608ba7 0x6b4148479f8c3a) (w 0x19c633884608f73 0x25ba3dec02d166d 0x135448147c98c66 0x220c2d847cd8be6)) (q (w 0x226c12c45b1910e 0xa445be854a8fa3 0x1f662c489bc8fab 0x46409947e3884e) (w 0x211642e8af29043 0x140242ec10d0919 0x151a280c6530e22 0x1c462e483450b16))))))) (q (q (q (q (q (q (w 0x118243bc1031651 0x9f4158489b8f7a 0x288c23048f18236 0x15aa481c88f11a6) (w 0x187c2ee4a078b56 0x29b62d5862e9447 0x203254cc1bb10a5 0x10ac3b24aa1931a)) (q (w 0x195e2c086568ecb 0x195429a4aaf8ada 0x2b0626f861a8cab 0x8ee11d82430b71) (w 0x16cc2dc821d05a5 0x90e4b98324843b 0x4d24b9c6db06e9 0xb431c4acd8226))) (q (q (w 0x1e01680068c73 0x208a31ec02d0c79 0xb43254823805a 0x282e0168a0a8c97) (w 0x248a323c02d0c8d 0xb43524923805a 0x289e0168a268d4b 0x812322c02d0c89)) (q (w 0xb43b84205805a 0x2b7e0168ade8ee3 0x2bfa47ec02d11f9 0xb40844aeb805a) (w 0x28fe0168a3e8213 0x26fa576c02d15d9 0xb454749bf805a 0x191c34781ce805b)))) (q (q (q (w 0x2bce3238922951f 0x197a57fc0f113a1 0x1a22586c0750c72 0x16e20d8c1b10c8e) (w 0x4643554b15884e 0x2c6e07586ab8bbe 0x6400780150e45 0x192c1e0485790ae)) (q (w 0xcb41878aea963b 0x5b40b04b25864e 0x69c148416d82be 0x2cb607487909653) (w 0x2cde11a823302c1 0x15ac516c1991459 0x1c0e38185469677 0xa3414780270361))) (q (q (w 0x74c1c385688363 0x13e427a8a4e96a3 0x2d861718b6c96bf 0xaba1a1c3431639) (w 0x2dae13b85df0232 0xdd25b6c0530711 0x23f25b7ca4f0d42 0x250c2a44b7d8b1e)) (q (w 0x2e1608c85b09287 0x15524b9c64b12e5 0x23542a94b91833e 0x1644d348d58aaa) (w 0x28ae51582589733 0x23f25d0c31311f9 0x1cc0f54ba785d2 0x2e7e02e8b9e975f))))) (q (q (q (q (w 0xcb239cc6a50e71 0x24bc5b54bb98512 0x2eee11f88fc925f 0x294a5dec58b14a1) (w 0x16ca2c0c5830b02 0xf64566438d871a 0x2c1c19643d98656 0x2c1e4ff89fa8b07)) (q (w 0x69c1464bbf8c02 0xcb44a881ea9783 0x2f0e1a3846492a3 0x151a5e2c2d7051d) (w 0x2bb24f9c54b13e6 0xd1c5814aed8052 0x9c0628af2978f 0x68c13081ea818b))) (q (q (w 0x107e20f85289793 0x282a5e5c0730741 0xc925e6ca270396 0x45c3254bcf84d2) (w 0xb7c3014bd1821a 0x9941924bd38bde 0x1044c94bd585d2 0x192a4c9c1190086)) (q (w 0x19143454bd78092 0x2f6e186832697b3 0x240a5eccbd9039d 0x22840ca4903888e) (w 0x26ea5eec4fb023a 0x28dc4698b610b9a 0x18c08b813297bf 0x10c02481e897c3)))) (q (q (q (w 0xfe42dc4be386ea 0x10c5864be587fa 0x17be2f7860297cf 0x17ba5f4c3710781) (w 0x15ec3a345ef85ba 0x27402f47478afa 0x98c12d8a2697d7 0x2fbe2e3860097db)) (q (w 0xe72019c033045d 0x1f22033c37300ce 0x46c4f5422f8b56 0x27ae2cc81c28237) (w 0x261a10ac5810429 0x16044a949878b02 0xc062c0830092a7 0x25d217ac58105e9))) (q (q (w 0x160417e49758b02 0x25fe2c0897e85fb 0x52007c581001d 0x160400c40158b02) (w 0x1d362c0874c8033 0x2b2553c581154d 0x16044fa40ad8b02 0x16e2c0805a93eb)) (q (w 0x10ba01ac5810069 0x16043b3442f8b02 0x2cee2c08b3a8ecf 0x6ca2c0c5811459) (w 0x96c2dd42218442 0x1cd212dc5b30b2a 0x9a42dd4a2d801e 0x2fce189892297e3)))))) (q (q (q (q (q (w 0xc6647e83190a01 0x1c4a5fac1cb03d1 0x87c0d74bf78032 0x223c2c48abf0c12) (w 0x2fe4144860897f3 0x2afe4478589157e 0x2fe600c80151459 0x2fee00780190dd9)) (q (w 0x1e925fec31d0429 0xb943044bff81e2 0x300e2e3828c9803 0x123a602c6a50319) (w 0x474328811b17ae 0x2f5e28083c1062a 0x2fde007801517ed 0x201a603c2eb0f0d))) (q (q (w 0x300c3024c0981e2 0x30361b9848e9817 0x13f627f84fd17ad 0x2f5e0cd8197053d) (w 0x29b2607c0f11011 0x47c6064a6d863a 0x304626a8856981b 0x2ec2609c5890a9d)) (q (w 0xc044614c158376 0x44c09848c38c66 0x1bec207851c982f 0x5400d4c19936e) (w 0xc0260dc00f0032 0x254060816104de 0x8b430e4c1d886e 0x308617e8618983f)))) (q (q (q (w 0x215a611c3e70765 0xa32612c5130a36 0x2aba613c2e10356 0x8542c08a6d0ba2) (w 0x2fee00a8bfa955f 0x46c614c23f039d 0xd241a14c2b91e2 0x394077864a8687)) (q (w 0x30be11481f4985b 0x1e52288c5110ad1 0x3ac3c04c3181d6 0xd1c03784289867) (w 0x30be1168c2e8853 0x29ea5b6cb6d03f5 0x277c0a14c35836e 0x16ac58f4143842a))) (q (q (w 0x225a58fc1d114da 0x30de223846511f2 0xfe41fe8af104b1 0x13f21fcc50107f6) (w 0x221c44189c915aa 0x2c1436086c301de 0xc5408c844710ca 0x964397852889fb)) (q (w 0x109c489472f8232 0x234c454491393f6 0x1dc5554af18d6a 0x30e62cc82149557) (w 0x1812194c26d0651 0x16ac5294b07960e 0xbd461ec9351877 0x9bc0fd4c3f8546))))) (q (q (q (q (w 0x1cac3af8ad89883 0x27ec2c486fd1232 0x168a56cc347088e 0x310e2ab855507da) (w 0x2d7a153c2a70aa9 0xdb41dc4c459416 0x311e33f83c30802 0x2cba624c6cb0e89)) (q (w 0x2d922d0c1e50b42 0x9bc0fa4c4b8bbe 0x2edc1274c4d83a2 0xf02127c48308be) (w 0x172c3a54c4f985a 0x1244b9474b8e02 0x220c155825918a3 0x1cb43928c538d7a))) (q (q (w 0x1ad41574c558232 0x31542a485cb103e 0x177c22380e501de 0x3ac61b481f8232) (w 0x37c495881e986f 0x1bfc127492b8b12 0x184e03d86128dff 0x85262ac6311239)) (q (w 0xa74151827f036a 0x96262cc2f518af 0x15241b787251106 0x16ac0cf853d1676) (w 0x81c1078c3f1876 0x111c06f8c3118b2 0x2aaa392c5890fae 0x4645484aab84e2)))) (q (q (q (w 0x1c9462ec44718b7 0x24aa392c85910a6 0x17442ec862f061a 0x24ae1c58c3b0b56) (w 0x30b462fc9930269 0x271c35e89f91106 0x18244de87610eaa 0x318608c85df169a)) (q (w 0x162463082d718ad 0x37c5eb80051256 0x111c53c84f909e6 0x1bfc39281190bbe) (w 0x2c7c62c492b849e 0x13cc49587970f66 0x177c2238b6314f2 0x3ac37f87250232))) (q (q (w 0x2dda392c0df17ae 0x7ec16b870d04ae 0xdbc1d5829d04b2 0x74461d8a070bb2) (w 0x1c943ce8c590bce 0x111c06f80eb17ae 0x4642238a91049e 0x24ae1b782588e4b)) (q (w 0x254a392cc550e49 0x150460a8b77875e 0x2df62c68b7c98c3 0x1c941278c610bcd) (w 0x242c288472598aa 0x133c26e801898c3 0x220c38b872e98c7 0x1c0437b88d313f2)))))))) (q (q (q (q (q (q (q (w 0x1d3e3a784608e5f 0x1d3c48c85c30f35 0x31962c4879b88c2 0x203a633cc490655) (w 0x3196392844718ca 0x1ad4337870518bd 0x2d7c3438a0b157e 0x3940778c65069a)) (q (w 0x7642238a791522 0x1bfc40385df000a 0x2afe392880f0232 0x964556899316dd) (w 0x27e44418717026a 0x1c0437b88d30d7a 0x317e08c85df088e 0xf54632c54112e9))) (q (q (w 0x317c23083410da2 0x20240778c5f89f2 0x2afc5488b4d14f2 0xe2c08c86ff100e) (w 0x177c0028447049e 0x2a92127c91b0e4a 0x1bfe5a28b3d0b4a 0x207a127c2b5049d)) (q (w 0x13fc3448725835e 0x1e3607785890f1a 0x2cac3b08c530ea9 0xefe08c83f9077e) (w 0x1d5435e889f0d65 0x46443789c90e1a 0x13f4174878c87f3 0x162422380e5077e)))) (q (q (q (w 0x27ec45e8c0c877f 0x1d2c2a544fd888e 0xd343cd474b88c2 0x19453f478d8b22) (w 0x27a409a479b981a 0x227e037826d103f 0x14fc491879b0c8d 0x1e6c1a148bd8232)) (q (w 0x29e427c872f08c2 0xcaa1a1c119088e 0x16bc317472f84be 0x1c3e38782588f37) (w 0x1d2c0e781ff035d 0x1cac344868f0556 0x1c0437e86470d7a 0x111c1a389fb09fa))) (q (q (w 0x177c1df44fd8bbe 0x3bc27e84470f1a 0x764002811901ca 0x111c54885df07f2) (w 0xefe12788090232 0x20021fccb0f0269 0x3bc27e874b9182 0x18dc08c81d901ca)) (q (w 0x111c1df880f1522 0x20244038119000a 0x2b643a543bf849e 0x18d42868b35101e) (w 0xefc18683150f4a 0xefe12788071012 0x25d227ec8d11001 0x94c4fa474b86d2))))) (q (q (q (q (w 0x23062f88b350c1a 0x15824f4c5f10dc9 0xaac12c81c706de 0x1c0437b86bd1106) (w 0x10e46324a7f8232 0x2afe44f876c954b 0x2afa552c119154a 0x14da55fc119030e)) (q (w 0x1db229bc635154a 0x5a412b80610136 0x1a0c1958acd113a 0x1e9438686c10cda) (w 0x1434295886f1392 0x4642ef844709e6 0x14dc26e89748137 0x29fc2fe84610682))) (q (q (w 0x2e542238abf0136 0x137c12988c28a57 0x14ac40789b70f92 0x27f455f809b0a82) (w 0x118c5ca86350f7e 0x93c403844714fe 0x93c40384fd077e 0x1422388bc8137)) (q (w 0x2004189830f0bbe 0x17c44078b950962 0x39418686350dca 0x26c18a87a501de) (w 0x25fa27ec24f100e 0x28040db852b9876 0x17ac2f8880f09fa 0x18d4372850d0ba2)))) (q (q (q (w 0x26c18683150f4a 0x93c3df8807077e 0x2a4407283428137 0x177c2238a7909ea) (w 0xd0e04d80050232 0x1a1c2c4853f0e49 0x29e427c878d16be 0x46454880ef0bbe)) (q (w 0x13d462f43bf888e 0x3bc2fe85df14f2 0x202422381191522 0xd0c00283bf09fb) (w 0xefe04d824f03b2 0x60c05c817502ad 0x8d458c876d0106 0xc0459785870456))) (q (q (w 0xc743df80df13fa 0x2cd418e897f1522 0x13cc1df880f0c62 0x111c5b18a790f4a) (w 0x4642ef809b0f7e 0x2e612783431002 0x13f429f878d11f9 0x111c53c84f509f2)) (q (w 0x2cd440785df0232 0xc3c1898a7909e6 0x26c1a180b9061a 0x1412785df0232) (w 0x16a43e4409b888e 0x5d613f82148173 0x4ca127c3470e9d 0x252c0fb434380c2)))))) (q (q (q (q (q (w 0xdcc58e43bf836e 0x14de48c88a889fb 0x21bc15883fb18a1 0x23d2392c447091e) (w 0x10ac327478d8dbe 0x24345b047c986de 0x3c462d489d9376 0x71c15848bd888e)) (q (w 0x23d61a08b3e9187 0x10ac294494b8b66 0x285618d8a149377 0x160e037826d0b05) (w 0x2a4253fc06115f5 0x14345d24aa5888e 0x223618a888c957f 0x7d256cc8bd0135))) (q (q (w 0x65257dc1970332 0xcaa587c4fb1642 0x4745874b2184da 0x196632c8324961f) (w 0x9c6138826f0429 0x2cfe491825f0b75 0x2d8e187831315e5 0x2fca5d2c4e71839)) (q (w 0x16644734bf3861e 0x8e611c86a4983b 0x186240eca631039 0x16a43064c518602) (w 0x103c4db4c538a36 0x25c2314c5f10c52 0x1cac10842ad855a 0x84638086fd146e)))) (q (q (q (w 0x2fe2159c6bd0565 0xfac59e4c5b897e 0x3196629831e98bf 0xc7417e8c1d12fd) (w 0x262c4e94c1d936e 0x274e53181329317 0x27ae2a989eb0aad 0x31a61af81c10aad)) (q (w 0x159a02cc0590ad1 0xd7c3f44c6b8b56 0x1fa638b852086bf 0x6400780150de1) (w 0x2eae5d5880a98db 0x31aa637c8d313f5 0x2652635c2150b02 0xadc2f2499586ae))) (q (q (w 0x31ce26a861898e3 0x70a48dc2b71235 0x89c2aa4c758012 0xc6c5fe4c7791aa) (w 0x8462b882108637 0x30e25fec23502ad 0x91c2db4c398bea 0x165c273861498f3)) (q (w 0x79462d86188c2b 0xc3416b8b350c52 0x316e2f8832b065a 0xab263dc0630269) (w 0x2dd41804c7d8012 0x1b2c195479f8f3e 0x320622389fa98ff 0xc0430c8c390c39))))) (q (q (q (q (w 0xb1616283029873 0x29ea181c36913d5 0x4ea60fc599183e 0x2724336413b8976) (w 0x320e26f8c388977 0xcb2642ca150429 0x68414648df91be 0x322634d830a990f)) (q (w 0x36e06d84c908b9 0x23c2264c56f0e21 0x177c08d47118bbe 0x208e19a88228237) (w 0x25ca3dec3310f79 0xbd40a148f18666 0x25ce2ef8c0c8287 0x315a5ebcbd718b1))) (q (q (w 0xcc43684c0d8536 0x1b461998b6e8663 0x22325b7c57716f9 0x177c4c9488d8222) (w 0x2df60018c2a9327 0xb25d2c0831749 0x208c44d402d8bbe 0x1c9600287249137)) (q (w 0x11fc2a882310ee5 0xa742ea861b0bb6 0xbfc08082a309ca 0x15463a485d288ff) (w 0x2df22e9c1831555 0x177c587461b8bbe 0x1c962ef87248e93 0x8be4db822f13e9)))) (q (q (q (w 0x20823b9c33b12e1 0x30743d1482180e6 0x23c2555cc4b09e6 0x12cc4634b0f87ee) (w 0x22604483e096fb 0xf8628d85a911d5 0x1652475c9830cd9 0x18442aa47398e72)) (q (w 0x7a4152832a9857 0x220c34b86c90e4a 0x19b43398675110e 0xf02152c119026a) (w 0xa925dec9c7177a 0x29e2152cc2d00c6 0x13d45de4c57888e 0x15c41528c5709f2))) (q (q (w 0x4642ef80e501de 0x4645ae42a584d2 0x96446b8aac96bb 0x111c61688f10782) (w 0x207a46bc0e501de 0x1cc42ca481f80da 0x315e0758784977b 0x2da400780150ee5)) (q (w 0x17641408a0f18b3 0x168410482310542 0xbfc3e688e703ca 0x18c406f845f0906) (w 0x1e641528796941f 0xfe2152c00501d6 0x1cc2b78347084e 0x46407582a50f2e))))))) (q (q (q (q (q (q (w 0x77c2da42a5941e 0x88c37582ab026a 0x1b0436286c7110e 0x25bc18685a50656) (w 0x9a453c84f3166a 0x111c08c85df0c62 0x18c417f88e70b0e 0x13ec60e8c32941f)) (q (w 0x2d7462b863109e6 0x246c62e82a5141e 0x17641408c58854b 0x8c448982a10fda) (w 0x1eec22387f50b42 0xbfc0f287cd11ce 0x2aac53c48e78c62 0x4642ef878711ce))) (q (q (w 0x317406f844701d6 0xa943dd86311236 0x10ac0f08b20854b 0x146c18e879a83c3) (w 0x2284476832a8f37 0x1d2427d8315023a 0x82c6328628823b 0x7942d08857040e)) (q (w 0x18c461882ff0f9a 0x239e48d82a518ba 0x23b62a085a914a5 0x30c43e6861510ae) (w 0x246c47386310be2 0x1d3a152c2a518ba 0x31bc2c386b515c6 0x1e1a30bc3470c2e)))) (q (q (q (w 0x13cc30648e781d6 0xc3417e86169227 0x17c431b86e516f2 0xb5c36483228dcb) (w 0xc5456686170cea 0x15cc13486e51866 0x3ac08c80730f2e 0x249c62b8637088e)) (q (w 0x2e2453385df0be2 0xc8e2f8892711ce 0x13342ee801908b9 0x85447781e504fe) (w 0x294c5c585ab05fa 0x315c2f8854111da 0x17c4493845f0906 0xa9462e891b0646))) (q (q (w 0x5844c58ac0854b 0xc8e17f84df0f06 0x1b0230bc6eb0d71 0x4d2372c32b1392) (w 0x220c11187839326 0x1b0436288e7910e 0xcac40588d711df 0x13e427a80f10232)) (q (w 0x31740028c090dca 0x1cd40a0815691af 0x135455382350ba6 0x1e7c5d28b2f0b42) (w 0x1db45ba81830602 0x95c13680f10f7e 0x29e211ac9fd01be 0x13cc5ae45d38232))))) (q (q (q (q (w 0x8d446b830d166a 0x18c41528c5d1812 0x8d40788800846b 0x15bc04d423598ba) (w 0x3c43cfc2a51016 0x8d662e8c0f046a 0x1cd461c84d50031 0xd7c5cb88ed16ea)) (q (w 0x235e2f886150f7e 0x27f2462c8c50a51 0x317407882a511ae 0x120c11a8b7d0c62) (w 0x2a4291423588be 0x19e432f813d00ea 0x59c0208a0b0c72 0x1a0c566865102d2))) (q (q (w 0x1c3433687150d7a 0x1d2424689c904f6 0x76422385df062a 0x302427d89fd0292) (w 0x2ffc08980e501de 0x3c415287fd046a 0x120c5be838b18ba 0x2a65c4807588be)) (q (w 0x2a4400879f181d 0x28b2054cc5d01e2 0x142c283874d0032 0x22dc5bc87690b2e) (w 0x320c10786370bfa 0x18dc07887bf0152 0x31744fe807509be 0x85203ac2a518aa)))) (q (q (q (w 0xcfa054c2fd148e 0x4f600a8019001e 0x43411acb550521 0x1244098410d84f2) (w 0xa965c4883e84f3 0x2fea087c36f021d 0xa92248c4d109c2 0xdc24042a58826)) (q (w 0x229a291c36705a2 0x582328c5f10ea6 0x23c2048c09101fe 0x15044aa465f87f6) (w 0x13442708c1a8e93 0x15040de82d08e9b 0x135c26f87908ea7 0xb6c173892289af))) (q (q (w 0x11342648a4e85cf 0x8ba26fc48d0ee2 0x8be2f886330a1a 0x56a319c0f90e69) (w 0x18dc4f4415b81f2 0x6541868a3d0f5a 0x4c4336888716d6 0x1e7e13b80750232)) (q (w 0x144c42b8bc503c9 0x229e3188b350c52 0x13d427c841f11f9 0xa2c10c832c91af) (w 0x235c3b8492785c2 0x289c34681cf0002 0x235e08c80050bbe 0x1ec2490c4f31241)))))) (q (q (q (q (q (w 0x170459a48a7914e 0x654186879f114e 0x2424443872116d6 0x225c337866d13f2) (w 0xc5449745c184ee 0x9ec10d88d68f3f 0x177c15782ab160a 0x8f44fc87211106)) (q (w 0x464098866d110e 0xc3449089b6847b 0x231c62d88bb047a 0x27e436487210c62) (w 0x28f440381310cea 0x7642e088031016 0x229a11ec0750232 0x221c5b58195061a))) (q (q (w 0x9dc337866d1212 0x8f611e891a8b83 0x186a152c2a51065 0x229e51386470d1a) (w 0xce246bc4e518a1 0xd841e980150032 0xd1427e492186ce 0x191a27ec3a1073e)) (q (w 0xdcc43c498b80ca 0x10c47849b780ca 0x45e08b8c7a93d3 0x6860d381a10059) (w 0x1b24507cbb903d5 0x4d433986750d2e 0x15c441a4a2d84d2 0xf4c19d4a478aea)))) (q (q (q (w 0xd741aa845508a6 0xee423d837b0702 0xcf21e9c4af076e 0x11542b4890b0332) (w 0x120401883a70bae 0xf4e25783d308f6 0x2f2a533cc731049 0x9dc0d04aa78aea)) (q (w 0x2dd446b41a1800a 0x15d45164aab8be2 0x13e44f44a2d80e6 0x283a4f4c48d091e) (w 0x149a507c6cb0d36 0x1b9c3908a31090e 0x109c1348a2d141e 0x2aaa507c57500e6))) (q (q (w 0x16c2516c7950fae 0x149c1898715151e 0xb5c279892f136e 0x17c4328861912fe) (w 0x109c3a68a0f0232 0x3b407487850f1e 0x16c65ba800501c6 0x4c0cc819d0a21)) (q (w 0x120c2d88aab0e9b 0x28f43188a2d0826 0x23722d8cc5301d2 0x109c29387210d7a) (w 0x177c3c084fb0f1e 0x1ec23c2c79504ee 0xf1c28e48dd8f3e 0x4c288451d8786))))) (q (q (q (q (w 0x16ac15b88d70b02 0x104c2a08b450bca 0x139430c82f90ca2 0x14743ac85f10c62) (w 0xb5c17c876911ba 0x16c43c284e50c32 0x28f42f886310826 0xbe611e80e90906)) (q (w 0x314c18081e514cd 0x18c42f887cf16ea 0x2dec16b879e8b63 0x1d40ca87ac8f0b) (w 0xe44587419584ee 0x4d443e85270086 0x1aec33a89af11b6 0x1e1441f84fb032a))) (q (q (w 0x1e442d887ad0226 0x3b4074807505f2 0x2fe20cac23d01c6 0x15bc2d942f989c2) (w 0x1c6c2cb86eb1012 0x144c2d2852717f2 0x161c4bf86fb09e6 0x17f445b865113ea)) (q (w 0xe4621385f10f7e 0x2dd41c884d105f1 0x18c4209880118a6 0x186416b886485f3) (w 0xe4636586310be2 0x293c1c7858b0ccd 0x52c09c856f09fa 0x23b450581671012)))) (q (q (q (w 0x2fe407080e7061a 0x134427087891832 0x1a0c4b5839109ca 0xdc439087170e32) (w 0x109c327852706e6 0x20043fe880b0906 0x13ec08986310826 0x28f440382f90f4a)) (q (w 0x65411e80751006 0x44e38a815281cf 0x237a09cc44f10b9 0x1da20a5c42704d2) (w 0x9b43b5423d8a3a 0x27405d42f984d2 0xf8c20280148177 0x47e08f8aa28723))) (q (q (w 0x11e2209c2771781 0x46450d44fd88a6 0x221c4418bdc8b63 0x1e1622985dc8ccf) (w 0x2176103820b063d 0xe7a46bc66f0269 0x9dc109439f8ea2 0x1d4646185688427)) (q (w 0x230e26884e110ad 0x2daa46ec27b15e5 0x1704098440d881a 0x20822e0c11901d2) (w 0x244c4e448939126 0x46409a866d0b52 0x201a46fc7f300e6 0xc3446f85c1123a))))))))) (q (q (q (q (q (q (q (q (w 0x230c27287950c52 0xc5425d8c168b83 0x2e628580b88977 0x221c441836f1455) (w 0x4d40e3866d0ad6 0x230e08c85df1602 0x1222089c6670225 0x1efa199c333066a)) (q (w 0x9945f9429b8536 0x273a19ac32d064e 0x7fc169448980d2 0x194c398825b0b2a) (w 0x7fe213821d0af2 0xb9c10ec3130e5d 0x137a12dc65b066a 0x10450542d386e2))) (q (q (w 0x15dc2bc85b289bf 0x1cc617383348af3 0x1d461b784870ea1 0x96a053c431014d) (w 0x1b5c34748df955a 0x8c012854e9227 0xf9c1f185528047 0x1b64173454f8876)) (q (w 0x26de2298a5685cf 0x1cc609886d90e61 0x1a3c31e86d91209 0xb4c24549cf8d16) (w 0x1b64482864685a7 0x7dc14b81fa920b 0x28b612681f69437 0x28ba52bc2570c81)))) (q (q (q (w 0x15144b14a0f941e 0x1b8c34b842704d2 0x13d40ff45458dd6 0x28c42a2852707f6) (w 0x1bac390841f084e 0x4d433989f90dc6 0x1cc2ba85fd0232 0x199c3d141ff800a)) (q (w 0x12444af8c530e2a 0x8f45ba80a8945f 0x19443ac861905ee 0x1eec2f88a2f047b) (w 0x7fe073848303fe 0x1b9211ec5f10479 0x18a44b7830d09e6 0x13442708c6d0b52))) (q (q (w 0x1f2c3f68269047a 0x7fe073848303fe 0xa943eb85c10479 0x1d424180e703fe) (w 0xcb44708bc083ff 0x18c40ff423d85c6 0xb6414641ff947a 0x2a3c34581ad0c8a)) (q (w 0x2c5a0e7cc27039e 0x15e2152c56f068e 0x173448842f7884e 0x69c2b983470faa) (w 0x17062548bb48af3 0x2f32328c87515a1 0x9a411e46e58392 0xf7e1ef808a847b))))) (q (q (q (q (w 0x16d21ecc31507b1 0xac23eac5890ae2 0x38c07686e5137e 0x6ac4a748e184ee) (w 0x1592488c2ed13e2 0x23924d4c5671352 0x16da079c2ef01e6 0x6742ee4a2f9892)) (q (w 0x1d44024a318336 0x1fac5944a3d9006 0x213c03a88248fd7 0x2a8e2eb849a94cf) (w 0x3bc09b802508cd 0x1c5c469872113f2 0x26de26989b69583 0x2b3609a80210261))) (q (q (w 0x98613082e912a1 0x88c4f68acd0c95 0x192e36086c5110e 0x1c5409a80ab0a4d) (w 0x254608c89c90cda 0xaac56684df0269 0x1c8435e89f913da 0x254427c83c1084a)) (q (w 0xb7412e8a270d4a 0x2d34193832b05d2 0x2c7212ec1190bbe 0x2b3409a84250082) (w 0x236c4f682ab09f2 0x1b2444389c90446 0x2d3412e86c10d8a 0x289a12ec1190bbe)))) (q (q (q (w 0x90a212cad315ae 0xbb4643424397e6 0xfc012882289bf 0x4c409b846708c6) (w 0xcec19e849a807f 0x15fe018857e92a3 0x1fc2206c2770819 0x17245e14ad18192)) (q (w 0x6742b445798af2 0x1f4c1be8ae38332 0x14542878bf8960b 0x2c5e62187da961f) (w 0x155258ec2690dd9 0xa6a590c19d032e 0x24c214dc2d705ca 0x2c525bcc19d032e))) (q (q (w 0x2de42d14b1598ce 0x2ac447e4b798aaa 0xe2c241874c9563 0x231c2498a3096f7) (w 0x2dec38f8ae30be2 0x124e009800d002e 0x5c15a8b1d0655 0xc9a58ec013001a)) (q (w 0x20543df8b1d0536 0x124c3f287210d96 0x288c4ed429b92be 0x11440ce819b1672) (w 0xdbc5208b168927 0x1e8428c8b3515c6 0x82424987cf062a 0xa6c186819d032e)))))) (q (q (q (q (q (w 0x2de214dc38b0e9a 0x124e0ce81970412 0x1e8621382a50fd1 0x15e23f4ca750a41) (w 0x18b457b457981e2 0x1a40d482691036 0x124c37781970336 0x4c00680170bfa)) (q (w 0x2bec04182728c5b 0x1eec15a81f983f2 0x65c104862d04e7 0xa6c3e5820d0332) (w 0x1f862e187e08c5b 0x92414587ff0c05 0x1cd407682e5035a 0x17f424986ef0c5a))) (q (q (w 0x18b6009800d002e 0x25543e780751609 0x6740cb87db0fff 0x25563f2829b0f96) (w 0x1cb451b82770f71 0x1ee2011c0ed0046 0x6b4484887503ae 0x19bc011813683af)) (q (w 0x3b4316895503ae 0x6740cb87fe8047 0x18b43f2829b0f96 0x12ac45c87ba8fff) (w 0x3400b871f0192 0x12bc46349558026 0x5c00680750de6 0x290614d87cb0026)))) (q (q (q (w 0x8c3df87ff12aa 0xa6c3e5862d0fca 0x2cbc36488128047 0x9a408c8acd0cea) (w 0x8c2c38b2112aa 0x824139829b0f96 0x1f2c1068199032e 0x16243f242738536)) (q (w 0x5c59086ef04e6 0x8c2c38013001a 0x124c2c486ee84e7 0x4c00680170fca) (w 0x65c10481f88c5b 0x2c120fcc20d0332 0x1abc33a81310232 0x1bbc07682770f72))) (q (q (w 0x161c13987351642 0x4c00680170046 0x2c12011c29b0f96 0x27540fb420981ce) (w 0x289c12b89f9137e 0x278c189830f0ec2 0x65c4d986031222 0x9dc3ef87c50332)) (q (w 0x7dc0418740841b 0x3400b825704da 0x9ce0cc81970026 0xac409a8041039d) (w 0x1b1444389090446 0xcb407186c10d86 0x24bc18982730c82 0x28c422887d30232))))) (q (q (q (q (w 0x1bcc10685eb0b7a 0xad439a82771412 0x1f1440d87bb03f2 0x18b43f280230fbe) (w 0xa6c3e584930dde 0x8e00b8013001a 0x25b408c8aa50f9d 0x1efc150895501be)) (q (w 0x8c16b82e505d6 0x65c0cd87e50926 0x8e009829b0f96 0x1f2c13482730f75) (w 0x290458241978536 0x8c0e7c29b0f96 0x11144d5848e8047 0x4642ef836f05ca))) (q (q (w 0x2c142b487e51446 0x12bc59c82090bc6 0x65c0ce81990336 0x1f2c0fc82b50e6a) (w 0x5c00680130536 0x1f3c45e8b04832f 0x7e415a8735032e 0x1f2c009800d002e)) (q (w 0x73c24941978536 0x65c37685710fb6 0x8c009800d002e 0x5e5408258801b) (w 0x69c2bc890d1465 0x11f426c81048047 0x1f5a0ccc479032f 0x1f5a0cdc00d1736)))) (q (q (q (w 0x1d320e7c00d172a 0x343eb81cf0962 0x104099400d8336 0xcec254849a8337) (w 0x73e284800d067a 0xcd40fcc2e917e5 0x83625588c68413 0x1ea2139c63113b5)) (q (w 0x3c41668a0d13ee 0x24742ee8735050a 0x1bb413986f30c62 0xcf419f832b04d2) (w 0x1bc214dc5f1001a 0x215c46384ab12be 0xf441e283cb039e 0xa6c36488db001a))) (q (q (w 0x9dc1728b8e8537 0x127c28c81248927 0x25d442245798936 0x1bcc4af8717054a) (w 0xcfc25584a70de2 0xce41e883c50796 0xcec2bc8713001a 0xa6c0e78857067a)) (q (w 0x341e283d10796 0x15e650486f28537 0x4c409a80e51315 0x1c8429f89f917e6) (w 0x1bc4379895f1582 0xcbc37484ab094e 0xf141e581cf10ae 0x128c4a8810707a2))))))) (q (q (q (q (q (q (w 0x3419e833b0a32 0x73e14d83150f52 0x14640e78b350e25 0xa6c18683150f52) (w 0xa6e1868b34839f 0x27b4157806511b9 0x88c35b8135159a 0x3940778646865f)) (q (w 0x18b6253847c8947 0x25d23a0c09302ad 0x1bba3d4c339067e 0x162410847c596ae) (w 0x1c4c4ba86ef08c6 0x1bcc533844701e2 0x213c19c833f095e 0xf441e283cb039e))) (q (q (w 0x1f8437e4211801a 0x1f123e5c4631396 0xcfc533871312ea 0xf141e581cf0672) (w 0x1faa3e2c00d07a2 0x9243598bef0b86 0x1bbc2c48571034e 0xf1419f85fd12ea)) (q (w 0xce419e847d01be 0x92610887c5001a 0x9dc11e89eb1089 0x92438984e50036) (w 0xcfc10887c508f2 0x764143833d0672 0x341e883c50796 0xf141e583d118da)))) (q (q (q (w 0x12bc23c4211801a 0xbb40d58c02847b 0x12bc636424993e2 0x341e283cb07a2) (w 0xcf419c84790f8b 0x20c21f47df801a 0x1f140cb83b1076a 0xcf419d83390fbe)) (q (w 0xf141e583d118da 0x8443768287001a 0x299c2bc8712832f 0xf141e881cf032e) (w 0x1cd20cbc00d0796 0x306a108c1971172 0x2a4406f80eb17ae 0x111c2b4811903a2))) (q (q (w 0xad410884af0de6 0x73c427833b067e 0xf141e583d118da 0x1dcc0cb8735001a) (w 0x25c20cbc00d067e 0x30543764211867e 0xf442b78575108a 0x341e283cb0672)) (q (w 0x2b841584579832e 0x215c13a81190ee7 0x71c5db8a230bbe 0xcfc28885650bca) (w 0x65c1c5833d0676 0xf2c0e7884f056a 0x1f1600683d1078a 0x343e2833b0421))))) (q (q (q (q (w 0x109c152878c8f8b 0x2d5c56c86ec8f1b 0x213c03a87130dd2 0xf441e283cb039e) (w 0x1ba60cb856f001a 0x73c42780750f51 0x341e883c50796 0x1bb437486ee8ddb)) (q (w 0x1d8a374c7c50e6a 0x21d444786eb071a 0xac432486b50d72 0x177c13b85a50232) (w 0xcec28881c70aca 0xf441e581cf109e 0x15bc3e287350716 0x25d43778589032e))) (q (q (w 0x3419c83c50bfa 0x39c389438d867e 0xf2c0e7884f071a 0x1f1400683d1078a) (w 0x6662568198871b 0x109c15886170b65 0x16940cc88570232 0x162428881c70aca)) (q (w 0x1c4c4ba86ef0ade 0xcf419d8339067e 0xf141e581cf109e 0x65c1c5800d07a2) (w 0x173437486f30f8a 0x1f14073838d0b7e 0xf141e581cf109e 0x123a0cbc00d07a2)))) (q (q (q (w 0x4da0ccc5bd0b8a 0x1e121c6c13515da 0x27e439843d18bee 0x46409a46178d96) (w 0x17142e1824e8dd3 0x2bac5f9832a849f 0x1bbe12786008ddb 0x28fa389c0e30c79)) (q (w 0x1d8e002811b16d6 0x65a3c2c635157d 0x10bc00c87a9801e 0x195429d8507086a) (w 0x10be25886350a6a 0x21fa05dc0790175 0x24fa00bc447002e 0xbac21ac609117e))) (q (q (w 0x14ee1bd8a9a8a6b 0x1956484888f1815 0x43607181a70219 0x7aa03bc0771249) (w 0xdc443c41eb9662 0x1cc43547df89f2 0x13d427c825a8fc3 0x1b243908525155a)) (q (w 0x224a3f5c67513f2 0x209c2f347ff84ee 0x262453181349027 0xb9433b48278232) (w 0x9a42ba8b1490d7 0x13e420b864e9127 0x22fe228862c882f 0x18b246ec0e3151d)))))) (q (q (q (q (q (w 0x18b6228803b006e 0x2482486c3f11679 0x169c24f84bf0812 0x103c24d440988a2) (w 0x11c09a440f8aca 0x1644b8491180ca 0x1cc59888a280b3 0x138c269800e9147)) (q (w 0xdfe22a837e924b 0xeca4aac2df0dc9 0x1b421d9c38100f2 0x163c304496d87f6) (w 0x2d7c21642f185e2 0x16542da85b90b1a 0x1b5c35087370dea 0x123c0ee83fb17c6))) (q (q (w 0x4e42278711047e 0x18c08c8a3f0ec6 0x2f945f141dd80d2 0x582216c48d091e) (w 0x11ea164c1590592 0x170c2ff45b989a6 0x115407d847a8b87 0x1c845ef87168bff)) (q (w 0x1cc1ee87bc8d43 0x53c23380cb00c6 0x24640988489026e 0x32e07586750d02) (w 0x86e10d82190515 0xa2e2a08a290255 0xf7613b80e913a1 0xcaa244c7c30869)))) (q (q (q (w 0xf3427746f598f2 0x20c3b644ef8786 0x2b41bc800e8e6f 0xde639b83b8815b) (w 0x202439bc54105a1 0x2ad4400498b8ade 0x2b24d5c62d1316 0xf944d583b5097e)) (q (w 0x20041ae80810772 0x1efc5ac862d1316 0x2fe2056c4a708a2 0x18b625f840307ca) (w 0x220c5c289010915 0x10cc5fc49018232 0x954052498b8872 0x95604d8802814b))) (q (q (w 0x15aa127c24f177d 0x9cc40749ab8b52 0x9cc073880484e7 0x317c5fc4273901e) (w 0x272e59a86290a1e 0x30d24edc1d918e1 0x276c3f389eb8a82 0x2cbc0a48631058a)) (q (w 0x28f431889cb101e 0xb1640788b704e6 0x2fe428a85af0c19 0x1e2430a830109aa) (w 0x1efc45b8b2f058a 0x9cc51e86310be2 0x23b45fc42c5901e 0x1efc61c84d50b5f))))) (q (q (q (q (w 0x13045a946158c62 0x18544fa84eb116f 0x18341298215059a 0x165c2cc8b0f166a) (w 0x147c31885f10f7e 0xb144078273147a 0xb145cd8806858b 0xb164078273147a)) (q (w 0x203c1398b9b1479 0xc0415f896089d7 0x1da424a8b3a8c2b 0x81c107894704a6) (w 0x18c42f18273147a 0x25dc3c44769901e 0x1efc213856f0c2a 0x200c50e88011012))) (q (q (w 0x203c51e820d058a 0x836275880704e6 0x246c40742738ed2 0x16ac106427384e6) (w 0x203c31882730df6 0x9ce1cb86fe841b 0x169c091812112a1 0x4160048104858b)) (q (w 0x7a2275c4270db9 0x2bda2a3c54714d2 0x20120d4c1a901de 0x1b845f84615919e) (w 0x12b412a88048dc3 0x15fa12ac80b0952 0x6f42aa855707da 0x15fe4878b3887db)))) (q (q (q (w 0x1b9237fc6b31135 0x29c4385476984f6 0x4540e588ea919f 0x23ae2df85cd07fe) (w 0x16ea467c427119d 0x22a2487c57504c6 0x131c2ee48f991f2 0x131e06780d1093a)) (q (w 0x130c20480d70bb9 0x1144263847b08fa 0x2c3c24e44098a82 0x29620880a4898f) (w 0x104603580651415 0x9c61388aa9155d 0x14ba440c8991101 0x2712296c8070a5a))) (q (q (w 0x114424d452f86fa 0xe345e54899894e 0x5f21c6c073022e 0x55c04980b10636) (w 0x13e4135860905ae 0xa406f811914f2 0x234c447846108c6 0x1e940c185290e2e)) (q (w 0x134c40184471896 0x12d42ef862d0f7e 0x10ec1c5843f098a 0xf9420a820d17f2) (w 0x20220abc52d0a3e 0x1f0c2608b710fb2 0x17f40ab84ed095e 0x10541068bf90876)))))))) (q (q (q (q (q (q (q (w 0x9ae296851f07ca 0x9ac06f87eb112d 0x202c3fe81570f12 0x2ef42db41578a5a) (w 0x1c6c5b786450dd6 0x9744dd8b4d0626 0x1c7417482dd0232 0x1ff4218876d04da)) (q (w 0xfd42ef84151016 0x9ae106852d02ae 0x1f9c0c1830504e1 0x44c38580610f4a) (w 0x27e43df8119026a 0x200422085290e42 0x1014316841504d6 0x55c27784070802))) (q (q (w 0x8342fe852d0a3e 0x9ae44c84e882af 0xf9421d89e5079a 0xf34200826a84e3) (w 0x9c4402426b87ca 0x8342fe862d02ae 0x2aca138c52d0a3e 0x2fe426082710956)) (q (w 0x147c0ab880504d6 0xf9410685fd0a5a 0x48439a41578c5a 0xa601483308243) (w 0x1192135c46108c6 0x9e0d98349004e 0x2d4203ec07d153d 0x208c23041b38a82)))) (q (q (q (w 0x13d4135427181de 0x111c5b2426b888e 0xcc607f8632860b 0x2dfc50c80cf0675) (w 0x48c09040cf9132 0xfd62698a348243 0x2e9a082c0110209 0xc44195832d062e)) (q (w 0x100612f8ab0862f 0x2d142a080d71445 0x15bc05688090e6a 0x37c45f83410732) (w 0x1f9c4fc896b0262 0x109c46787210e32 0x129c22885e312be 0xdbc5cd8807020e))) (q (q (w 0x200444c8b7f1432 0xe6624a862e815b 0x101e43a888f1471 0xd1c2c489a51785) (w 0x562218c87511a6 0x1164354849f01aa 0x15a41d38bb081ab 0x10ee2a081f103e6)) (q (w 0x2ea220c0ed0e25 0x3a43c940bb886e 0x941a8449f900a 0x14b622d892c8983) (w 0x1e42316c45b12ad 0x8cc150463385d6 0xce2354c1bf0aaa 0x65a168c55705a2))))) (q (q (q (q (w 0x26e2168c2d10382 0x55449f445788ae 0x155e0df855882ab 0xf462d483d10029) (w 0x156607b80fd032d 0x1c4e3f780750fe1 0x21623ecc6b113cd 0x13ae3fd883b09d6)) (q (w 0x4122a9c9210aa5 0x114c23e847909a6 0x154c5d18bb0820b 0x2cf23f5c5411242) (w 0x2cf21f9c3f307de 0x242c1c083571846 0xce41da48bf8a82 0x244c614491b8676))) (q (q (w 0x17e4635491386ea 0x66c15545f98ba2 0x19a44df8a0b01ea 0xabc61482b08337) (w 0x128c2258bc28cd3 0x1ac34286890c72 0x1124232494780ca 0x1b5436d8653185a)) (q (w 0x9c6138846692af 0x111c08c87570555 0x25862868c248eaf 0xcc2112c22507bd) (w 0x177c09c43318202 0x25e257809687bf 0x47a1fac45307e9 0xe0c207411f8bbe)))) (q (q (q (w 0x220628a8880881f 0x14ea489c0491225 0xdc420b453b8786 0x1dc61998770882f) (w 0x2a92133c267103d 0x1a40d4481f81d6 0x121624287508353 0x10922a2c5730a89)) (q (w 0xccc16944259592 0x2e5c1af891a85a7 0x15f42bd8baa8667 0x15ee078880e86bf) (w 0xb260c78b370591 0x11842318ac90051 0x30540dd82a68053 0x81c18442a78a82))) (q (q (w 0x1d462f686048613 0x15324d2c4470ba5 0xbbc45849b98b12 0xaf415d82ae9163) (w 0xaf60e087368577 0x150424083f112e9 0x2ee04a80ba8e6f 0x10ce219843918d9)) (q (w 0xc6221cc0f91759 0xac424683fb047e 0x221c441825916d6 0xc6608c85df04ee) (w 0x2b7a47cc0f111f1 0x158435788351232 0x76c1b783fb1466 0xac412c848d038e)))))) (q (q (q (q (q (w 0x177c22388871106 0x4cc0348be104ee 0x3c408c883711f2 0x23e437b846291f3) (w 0x123247cc44701e2 0x4642ef825912da 0x272e2d5814292db 0x3bc072853f0dc9)) (q (w 0x204441b830f1522 0xac403a883b088e 0x20462ef8119055e 0x96424684f91225) (w 0x20024edc1190bbe 0x234c23180f11172 0x1fb422389db0e0a 0x20cc22f84830966))) (q (q (w 0x46415782b11022 0x1fe400b49e58bbe 0x24742e8880105ca 0x1f1c28686350c56) (w 0x71c18680751076 0xac440887ed13ca 0x1fe608c85df055e 0x2004408c2b5176d)) (q (w 0x293a3fcc7f904ee 0xcaa084c5010212 0x128c5758b2503f2 0x27e43658117112e) (w 0x1a4077813283f3 0x279e2088a2693cb 0x2f0a442c885108d 0xb8460249f5888e)))) (q (q (q (w 0x21fc18783130b9e 0x1aec3578b6b12b2 0x12c441d85370ade 0x22343db85e30a1a) (w 0x2184223857b15b2 0x46415a880f04ee 0x2edc5cd88510bbe 0x18d444286350ff6)) (q (w 0x111c4fd885e8a6f 0x15840e383c88af7 0x111c12c836f0af6 0x220c33788d300e6) (w 0x221433986970cda 0x4640398635026a 0x1b8419b43c98a6e 0x15ee2d589de8a6f))) (q (q (w 0x2a6a2e7c4ad1729 0xdda370c3b107d6 0x1674155480f92ae 0x2e6c428459d8616) (w 0xf26468883b0792 0x5740bc84bf09d1 0x13a6223825882bb 0x4c408b8aad189d)) (q (w 0x1c5408c84f509f2 0x2216386888313f2 0x21844b8836f09d2 0xf2442c85411056) (w 0xc3431d44e98ff6 0x4645ad88690f3a 0x15a41a081c700aa 0xe044ba8bf700b2))))) (q (q (q (q (w 0x1fec13484e9117e 0x1e72274c54111da 0x2d7442c463b9636 0x13a641d84e90792) (w 0x1f9415b81430c75 0x166c31085e509e6 0x144c5fb8357167a 0x2d142d5883b09d2)) (q (w 0x13a647683c910b2 0xf2442c82690239 0x15d4274c4e90f6e 0x18ee3fd8a890ff6) (w 0x22365e88b090e01 0x27a245fc38912e1 0x4c409a870b01ca 0x4642ef844713ca))) (q (q (w 0x27a434b8bf492af 0x255c072867311e2 0x233c54884f904b2 0x4645ae81a9110a) (w 0x217c13485df088e 0xf2442c882b10c2 0x13a20d4c63b0ff6 0x13a60d487fb0716)) (q (w 0x1cc2758b0b0e89 0x169408c84e91076 0xf2442c81a9168a 0x18aa0d4c63b0ff6) (w 0x1aaa274c5f70a26 0x13ae5788a8d090a 0x217c2a083ed054d 0x1e7231dc83b0ade)))) (q (q (q (w 0x2a9406f80eb17ae 0xad40fd81d10232 0x1aae0d488bd041a 0x1dfc59d84f30f91) (w 0x83c13785ab163e 0x4743db8119040e 0xf2442c81a904ae 0x15640da86128f93)) (q (w 0x1e72415cbd70286 0x1edc3e4882b1526 0x111c3f28119023a 0x117c430809b0c76) (w 0x6a445e820d056a 0x1aac12b83c910b2 0x22ac4698a84823b 0x12644ea82d70cde))) (q (q (w 0x1dfc140826d0232 0x20403d80830af2 0x18ec223811d00c2 0xad422f88610136) (w 0x4760d488bd041a 0x2caa1e4c3c910b1 0x1b5448c86530ebe 0x11c41183771786)) (q (w 0x2bd450984210832 0x1cec2dd82cb0266 0x9a433786930dbe 0xd1c2b984310b12) (w 0xd1c4cf457980e6 0x2464233463b80e6 0x2bac37282ca8ca7 0x21345f98bce8d57))))))) (q (q (q (q (q (w 0x1cc34d8bc90d96 0x1f2640c84a30ae6 0x128c3e482dd0d55 0x1a6c5e4884d1032) (w 0x3bc072857300e6 0x1cc09b89f907fe 0x27e450846ab93f2 0x6140b981348f93)) (q (w 0x37c07587930646 0x27e435588510f92 0x324424807303b2 0x8e2a18023100a) (w 0xc8c0c389290eed 0x8c06486e71092 0x3c407588050f26 0x15cc2a181d901be))) (q (q (w 0x214431d8073068e 0x8c38084668647 0x30b459146ab868e 0x76429e89708f93) (w 0xfdc3e4803d06de 0x1b9c5098819066e 0x2ae41a386ab0046 0x15cc19180230e5a)) (q (w 0x12c08b4023868e 0x3bc6168bd100c6 0x118c4468a908097 0xcac11f82450096) (w 0xf0432d88fd15d6 0x12e27a84f9088e 0x24643af8ad703f1 0x9163fe880b0e02)))) (q (q (q (w 0x128c4918aeb0de9 0x1b2c4fc86eb022e 0x1c8438d82e905ba 0xf6c1eb8529137a) (w 0x202c122846308c2 0x28f408e84470ffa 0xd4a122c803100a 0x9c0f143238faa)) (q (w 0x1bac191807313f6 0x1494123823f0e36 0x248c5758b5f0656 0x128c50586d30d12) (w 0x1a6c5698117185a 0x1ff440586cb13f2 0x3bc0728461048a 0x47456b844708c6))) (q (q (w 0x78e4028a3d1006 0x23f412387d504d5 0x1b24569832b119e 0x2f4457581170cea) (w 0x2d7c1e0865b1416 0x1d1429284f909ea 0x202c56b81e30e42 0x3bc07282450ffa)) (q (w 0x111c51e811d08c6 0x14920f1c803100a 0x27e446d8117188a 0x3bc0f187610ebe) (w 0x1ff4405846301ca 0x9144018805088e 0xf04616813083c7 0x12c27c84f5090e))))) (q (q (q (w 0x2b4c08b852515ae 0x1b2c4fc87170ebe 0x78c38088d31232 0x200c51e811d048a) (w 0x12e40287fd1016 0x78e29284f51441 0x2a52122c5cf1005 0xcc2135c803056e)) (q (w 0xc8e47b83550766 0x151a1a9c3810949 0x14f40e380610682 0x2da42b583b70762) (w 0x134c5fc85a906f6 0xc8c1a9833107a6 0x10ac40088bb0eda 0x16242b88415084e))) (q (w 0x9aa191c803041a 0x1d0c46d89d703b2 0x201c24483230b76 0x8342c48571048a) (w 0x24584d2 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,67),(3,1805979735667294212),(6,163),(7,119860593524869),(10,119860593524871),(11,391859901523525685),(12,119860593524883),(13,702641815212294172),(17,7895661374394757357609),(19,6896742252450792412416171626037285),(20,63145226128563981818507196204159959112),(21,128450877253388956818538501),(22,3456759802112935745219127364654724322785640452),(25,98967322140813),(26,125908511432872),(28,636377653200402804079133630633),(31,102769025321353052179496980),(37,7896161325631247122473),(44,124258102870167),(45,124259243991208),(51,99135754523020228232028167),(56,486428896494166033),(58,16979255381),(59,828759099802001543),(62,62870636635070971340005509),(67,1630375),(68,70620673229266664238827656219510046724),(71,45199187730642313031055823870435065860),(72,66498779238544706290983045),(75,1031441426616492230),(77,6235476935654773530676),(81,131401304367238),(82,131402243891334),(83,972891332455571592),(84,77380587498728999716487330),(86,8191322759758337179700),(92,16980385999),(93,61964864567030738534408327),(98,2150098843603384418180325745795078),(100,1026920227353051177),(101,15827756821938803384349),(102,124824616366432827151122451),(103,8191322759755786788996),(106,544758907212818263323842863244),(108,12081062043),(109,117661972979867),(110,968373436358566035),(115,16980017239),(121,37783433354946639397535773),(130,8080646798915438805127),(132,46525130025603245480503827864079581225),(134,454911394677334035),(135,12101960436988187844616),(137,6510272543),(139,153937466695687),(141,170430141284371),(142,138546787311701),(143,1396163716596441095),(144,7932910687049342812212),(147,14362591383),(149,15973785798),(156,1540295950055694355),(157,10404391531424638009371),(158,124809201172684),(161,6678505075586893078685),(163,66497856896835771314626700),(165,436900845800882217),(169,193520556761119),(170,32988100476936),(171,121510062096436),(173,66498779238544706425299091),(174,2810198823244299642069996929578658533418844300),(180,157236471259150),(182,67405731857672160349945996),(183,62870636590030026458628232),(185,117658348077079),(186,815249950523097250),(198,27381235811),(199,16913375373),(200,118211258949768),(201,968366839288701063),(202,139100301221941),(203,9798992004),(204,1540298698364862486),(205,65969227531075394087957179666228461572),(208,51509734987502575367690101888523583492),(212,1134999473396310101),(215,10773132750418941878276),(216,51177306242105847302383458256748167174),(217,125908511170695),(225,810742502202318980),(226,1026915284316102788),(231,118207298977924),(235,126034501659974902866935813),(238,1240298252897607265697524996423235334768716568019562135865935601467401),(240,6510067729),(241,15054128489496455077954),(242,16980222140),(245,3837138962656104988680),(252,1072093856864103878752031162409),(255,9335079439123485098071),(258,1806001728584532012),(260,1819630179707600959),(262,12080611380),(264,891805094995083396),(265,3557007382),(266,102266259734690),(269,1387137825576951828),(270,2621487),(272,10773389486384832880644),(273,3449113),(274,1207024624592855044),(279,1139534415548137631),(282,238718270457430036),(284,1842068461975978028),(285,1657381842846081063),(286,990909030104375492),(289,1000291218965245880774225657878),(290,810703463901462569),(292,14020912673430744506413),(295,37782916828106975261376585),(296,14430150840),(298,8302012213255826374708),(300,188022327492678),(301,96717976684280812919078941),(302,37782843009597785174949905),(304,4612154417530397818888),(307,34087612104721),(312,102762605759835960655773702),(313,911193087148773389889371152393),(316,423386198426435604),(322,102266662445202),(325,1949925),(333,16980361279),(338,1878069770868924489),(339,8449563658843288051844),(341,170428463366166),(342,8818561598410118725766),(345,238057085517846),(349,1396180759765016598),(350,125908377051269),(351,126039851594060299825225796),(353,1270082716897075218),(354,8191327264454925869188),(356,76171071383303461140668564),(357,10920940906132697063462),(360,69219342060625074274320518),(361,59157582688699094747739625779695370244),(371,32038969464750270773895174),(376,208915598254109),(377,153936527015943),(378,851279847053607069),(379,1657383493724545097),(380,11275468849),(382,1139514621721690274),(384,1139514621251829917),(385,5132016674573996467982646822371460),(386,531478088182833183),(387,138551150149788),(388,138551150108828),(389,1333105625097642022),(392,175930249535519),(395,6490680590218210865775342847918111),(396,68623545455525960599561125613449682988),(397,105014904504479),(404,563005482919755793),(407,8539186629025852339920767063261206),(409,69218973071693807485075592),(410,222122824515644),(411,12101519022650443767849),(412,887298196832829572),(413,896305396087570564),(414,950348591616016516),(415,124804368744580),(417,153940821983252),(424,11953868503918762827780),(425,972891882211385479),(428,7969930301278451204229),(431,1878100008579719250),(436,954875284611965060),(437,1026932878649892996),(438,1026937276964839556),(442,1468216364308684806),(443,1468220762757849094),(444,534852968530378161599099076624),(447,972894630655205523),(452,963883583378350214),(454,446496990489709761856502518214002655698972),(456,1076480171736342663),(460,9224444012877531635902),(463,3837283095438648590344),(468,186922815889437),(479,8449626694393858932872),(480,15053020595190753755202),(482,923326993851793540),(484,16912449632),(485,932334193106534532),(487,12618104419006816870422),(488,8818561597860631429255),(489,990909029970157716),(492,47831977287688),(494,34088887427101),(495,188022797295635),(496,932355637073141905),(502,9298190461721445212293),(505,15369609357),(506,9224371956382870790301),(508,3837283095438514372616),(511,18790817799),(512,4103484136126525053443514676682186144065396780),(515,126035128867289459990233148),(516,567042734651289897722386210948),(518,391847256468660244),(519,1017932277471658191),(520,1787969188669833225),(521,1387164214594281513),(523,436896997912944662),(527,193520556679241),(530,1783634381123854382),(532,563005484463366161),(534,4103802676979627215523877326668420084100571158),(535,123709823721632),(536,126035128849273411139608596),(537,8302016732800453058632),(538,68726724984873),(540,990910679572783251),(541,1031434828002959497),(544,1769950940997263366),(545,8412688192242479177875),(555,1139534965237276850),(558,981902380739747986),(570,8449626718586067517589),(575,1139527816062607517),(578,11437999191448349106226),(581,1540282755446259734),(584,9335047913926496157736),(585,563014828768534550),(588,32988570238984),(591,963869286773473301),(593,1824004582758588422),(603,1531276106215890964),(605,51682885230612),(606,972895731106521238),(608,11953868503918762827785),(611,65289927305009754555990068),(612,1603336998251765833),(619,1139534415614607388),(623,11363757328498919055401),(628,140752186753183),(629,1017861350246203412),(630,1135030266232471708),(631,1135030266232430748),(632,7859218307238809895077),(635,114861087508177387602190381),(638,990912329042010308),(640,262472306053458110236139733022),(641,262472003637517751443241058334),(642,77379554476576516559077533),(648,1017931176953036934),(654,1008928926440464542),(657,8449626720235536687237),(661,9445750901312410894495),(662,1017935026518900883),(663,120411020517577),(666,68726724829213),(667,32644834507272616281710633),(669,8412688191693260447945),(671,1024045),(674,15680187379546696523784),(679,8449626722434090123464),(680,1153060607123431581),(681,8707894651365021622478),(683,8449626711987857039533),(684,99516339626118),(688,15369552038),(700,2535563674273337471707854659723284),(701,138004749713570),(703,140753461821537),(704,102266125492391),(705,40136201109521),(706,66497856833787026402869393),(714,201218077605934),(718,2693503884329522348054),(719,138554371768524),(720,139103523274924),(721,138554371571884),(723,8191327264454925795460),(727,1031444175126954036),(728,153937466695697),(732,8080646798916378140820),(736,16980386007),(737,107599010185720359486521405),(743,1843413),(745,531478088652611666),(759,208915598770235),(764,138000253395106),(767,990910679572979859),(771,14020088513049668460604),(774,16980492510),(777,905324691513966727),(778,1153045211745271860),(779,130870130980290100707115014),(781,1396277518532935699),(788,140754468593854),(790,1017933924859789459),(793,954848891298807869),(796,1751936540138848260),(797,454910296507883540),(798,1769950938648330244),(799,20871036948),(800,32988570238996),(801,34088081866772),(802,1769972931565568044),(803,1823994134176776196),(804,3210102802481169088534),(805,123624508396752198720208902),(806,7748447747163028619411),(807,3579091736498750930966),(808,1878059875465732132),(809,235850948968468),(810,1878069768117198884),(811,131404123177122),(812,3984965138267136032816),(813,14942340130748496445506),(814,2335001),(815,3505205672211856277508),(817,3318029),(818,3481873),(819,227055661408287),(820,93702598237101348761026566),(824,31435207625812043975131144),(826,3514649),(827,279256165802983460),(830,3318043),(831,68916741666347340694356100),(832,3514653),(833,3547423),(835,3252517),(838,3252519),(842,1914090322020401200),(843,3481897),(845,3547433),(846,15385134061506068627506),(847,1396180761241239574),(848,194069506990109),(849,1711436586065690677),(850,1842030525603495980),(852,8449626698792509481108),(856,109960826789897),(857,208915598884965),(859,3449143),(862,3547447),(863,68726255067165),(869,3547457),(870,1135017067729715261),(872,32039854985043498058178566),(875,3318087),(876,1823994134915096582),(878,1657385142991847465),(880,68916926151808524284928198),(881,3481929),(882,262463237744544753136515039236),(884,18791194632),(885,3481969),(886,14906410421716085211177),(887,114852565035854140124340297),(888,900800198816596040),(889,954843394345042004),(892,53331683147824),(893,140754468847806),(895,34714455183454150850822418918480450176910304002052),(897,267426484283635815526437519368),(899,3449175),(901,153936527171606),(903,31435281412784490321313800),(904,170430141087763),(905,1139528367697362984),(910,6510051345),(911,963850593599782998),(913,1008886589873487968),(914,6937351633570501068157775008382980),(915,15385071003414905397316),(916,563005482785480745),(917,3481957),(919,21475344431),(920,792366253861023406470214107142),(922,810728206269186100),(923,76171071423855652553392276),(924,4095654608808867905580),(927,495453140125614128),(928,56825896815999337094086801),(931,1860051524471373874),(932,125908377215140),(933,76170776262437474691252356),(934,14362935459),(935,32644834507279763442909252),(936,208915598630972),(937,125908376952965),(939,4353823461296977723430),(940,9445872513899271258316),(945,767549121592844631576680644612),(946,711647912471961630),(947,981897982156251301),(948,262463237486290336104581316612),(951,999919528296767638),(952,983027758704023976658423955460),(953,4353868490694839287830),(961,12618969216239284699143),(962,1013430876934234269),(966,4612140935321771122758),(973,137452846440607),(975,47832782774303),(976,4612140935322375200841),(979,2056430),(980,981897982155833478),(988,11363649242107861958661),(990,30225949719762040749342724),(992,153936527015953),(993,98966516506685),(994,99515601305732),(995,109961766567999),(996,25995041419526865906999302),(997,309517654655852341341196681236),(998,1153060607526084765),(1000,154487222845510),(1002,13577366648683569217577),(1004,10921373290733345513510),(1006,8744729581171271827592),(1007,3579060206902842671112),(1008,3579091732649990234134),(1009,563005485268672572),(1012,3579091735399239286804),(1013,567042432309113992829350510724),(1020,93700052955779770383769672),(1023,3210062260738069921812),(1030,1711436586065633340),(1031,56494339969228290984263344730759774214),(1032,15100977321),(1033,14496890933),(1034,175930249560117),(1035,68726724886557),(1037,68726255222825),(1038,169880385658933),(1039,47834460299286),(1040,1261055729318830100),(1041,32039670540121858879045636),(1042,981901280825409620),(1043,391846156487131144),(1044,175930249445421),(1045,497707513058930217389110059165),(1046,1387177408264028196),(1052,28991823945),(1058,1026940575633997924),(1063,981902380337037398),(1067,1008926177124515936),(1070,12819210398),(1073,972891882211819653),(1074,21475328031),(1075,153935184723973),(1076,34088081997846),(1077,562984041838952484),(1078,6936804533563372576901),(1079,12618104422856248696854),(1080,6383316631413488566420),(1081,1878069770868924493),(1082,3416421),(1083,7859209291242790887558),(1084,423386198426435592),(1085,436896997308620808),(1086,1540284404713701407),(1087,169330495422517),(1088,9445804941212290506950),(1089,3383639),(1091,3383607),(1092,2547993),(1093,531458844447129620),(1095,3416445),(1096,563009333559369788),(1097,495449290224156713),(1098,15973376166),(1099,18791194644),(1100,122060220833990),(1101,462801633311871894194208710472142482882564),(1102,382851051860410397),(1103,40136335343633),(1104,1540282755446104086),(1105,3726571094801937383446),(1106,1396180759832076310),(1107,551308944146907815804070660812997939740676),(1108,186922815889428),(1110,7969952822025367224453),(1111,7969952822025367494789),(1112,1387177408264028189),(1113,169330361147421),(1114,16980476124),(1115,1126025815756857522),(1116,14496997545),(1117,977380080823631924),(1118,5839167541),(1119,8338892204900095426694),(1120,1153060607727730850),(1121,130847722684424),(1122,20871651408),(1123,2072792),(1124,123159798841440),(1125,3121461),(1126,881445952805698026144964837385),(1127,53331213230102),(1128,1843401),(1129,3416405),(1130,8707894651362471149736),(1131,27917467656),(1132,124259243991206),(1133,3514721),(1134,163424105150060710331508899844),(1135,871606505633623526136498110493),(1136,65969227129989470451483837211693359125),(1137,3449173),(1138,37783433354932895502188564),(1139,1896242498112765959),(1140,905324691983769735),(1141,5570371591),(1142,1876175),(1143,176477454909447),(1144,2878016373705731522564),(1145,1445720355733127206),(1146,15368822853),(1148,7379089489385478332457),(1149,20871364656),(1150,262470492037476332793191841836),(1151,846777897163399315),(1152,227064318509143),(1153,15385147574503235821645),(1154,122414069741461539915972614),(1155,972890232944377992),(1156,3416373),(1157,15167725703),(1158,125908914118852),(1159,13577290070995350429737),(1160,153936527155207),(1161,2878016373708751700007),(1162,1022420481855627428),(1163,436895898468384788),(1164,3514709),(1165,65289410579971019784634500),(1166,17181352105),(1167,9335052421375286984858),(1168,1031444175731146949),(1169,1819512527466643500),(1170,995412629462950021),(1171,1441321209106374676),(1173,188029843726418),(1174,1017935026519163058),(1175,47832917049397),(1176,125909249663140),(1177,563017027187785757),(1178,1022418282630906004),(1179,137454927200319),(1180,972891882211311751),(1181,828761849185280148),(1182,270245118056062996),(1183,21475328041),(1184,209462670016580),(1185,267426484283635801780595769380),(1186,1531279404348022813),(1187,102769504914180970155360265),(1188,270243467983314966),(1189,13577835023045017337925),(1190,21475328017),(1191,1715904446934171684),(1192,67103352950414751847989380),(1193,9298190461721243885704),(1194,20771337532983820851159295846537904132),(1195,12618834007645150158889),(1196,1396256636872384534),(1197,169328817643540),(1198,209460992057364),(1199,23623114825),(1200,122609238007904),(1201,12101532540045925842952),(1202,14496989352),(1203,14496989225),(1204,175930249445405),(1205,3449161),(1206,846783026726225687224508809222),(1207,140754468847838),(1208,124258102870150),(1209,1540278906820042759),(1210,1135033015347019972),(1211,436895898468384797),(1212,3449129),(1213,3023145),(1214,229256563998780),(1215,9445732860525622345887),(1216,9298185943824139460677),(1217,1860051520645808150),(1218,4353868494543129985046),(1219,9298190461723391656069),(1220,169328817643556),(1221,8302016732799110881332),(1222,13134635782615975370788),(1223,27918082128),(1224,14430052536),(1225,1540401502701559815),(1226,1139536614974398665),(1227,1139536614974398628),(1228,1396180759832076326),(1229,972888025867018309),(1230,46733807763476),(1231,46733807747080),(1232,959366236768223379),(1233,1878069769795043388),(1234,531478088652611669),(1235,95668787273862),(1236,130857051734184),(1237,13893157030),(1238,186930197864530),(1239,3514711),(1240,27917467668),(1241,563017030878871612),(1242,1540282755446382662),(1243,120410818732189),(1244,13134644785966536491044),(1245,23623114769),(1246,563009333559427132),(1247,218257487486980),(1248,23689936956),(1249,53332622688316),(1250,120411020517574),(1251,15053020599039849799746),(1252,227055460081726),(1253,8818358913334592659613),(1254,169333179719700),(1255,89168609702059237611552774),(1256,279256165802983444),(1257,169876023050248),(1260,141302211068070),(1261,846780306532428566370040741927),(1262,972890232943943813),(1263,138000387637410),(1264,116011765661830),(1265,563017030878797872),(1266,1261054627659563013),(1267,262465353659940037060821401609),(1268,56826890384325049247278468474989518852),(1269,139103590260905),(1270,170432221659155),(1271,208915598884909),(1272,1711436586065240109),(1273,7221260807318735326679160785797124),(1274,12544240881519320178708),(1276,3547417),(1277,1531279404348096585),(1278,98966516178965),(1279,3121493),(1280,69219341839917903522734100),(1281,186925231808532),(1282,562996686692458516),(1283,13288988838),(1284,8389304373),(1285,1787965337157812228),(1286,46733405184020),(1287,3579060203604106715177),(1289,12101519016052702871593),(1290,8191196629828961018006),(1291,1026930674592751688),(1292,122060220833942),(1293,6973684508163130572936),(1294,8412616116498780954676),(1295,20804059167),(1296,15054128489496455102530),(1297,1157556511042060466),(1298,28790497353),(1299,1783483730447679532),(1301,103374595089849083843035158),(1302,8818331890087829471368),(1303,1445715960773869616),(1305,169330495365156),(1307,3547445),(1308,940942028867007175288410374204),(1309,75566682269498885455364246),(1311,207993875794555023565875363844),(1313,125909249327173),(1314,563015381611618324),(1315,125357748199465),(1316,1855551773201834004),(1317,563009332753883156),(1318,871612554321473695149762191442),(1319,14610298737421724516418),(1320,486445940870873136),(1321,1949922),(1322,1765458338164301830),(1323,97310805770260),(1324,18791604244),(1325,1031448573240516772),(1326,102266997989525),(1327,66498484090639526938181777),(1328,62870636590033324993511560),(1329,2531609),(1330,20736802824),(1331,9335034403677772824780),(1332,2924841),(1333,972895731106570441),(1334,137453853073567),(1335,2695449),(1336,18858385488),(1337,109960827248721),(1339,92368641007625),(1340,4353868502242194767894),(1341,1139536614974136484),(1342,1265558230038773780),(1343,972888033718837257),(1345,1441290430498963516),(1347,2433305),(1349,10367286364749420593160),(1351,19948973304261589440970756),(1352,46734747287572),(1354,14295834808),(1355,8117540287063797440645),(1356,8264956589474239512672),(1357,68916741666351189388239046),(1358,999917328065151126),(1360,940942028867007175288410308644),(1361,1022439175701061830),(1363,1477224663142137897),(1364,53199119357155448965939336),(1365,9445872493553876459677),(1366,23623114829),(1370,122060220833993),(1371,1396180759832051743),(1373,1878069767647412269),(1374,208924121587772),(1376,23690125317),(1377,972895731106103431),(1378,67707815819711113755492488),(1379,1157543316030038182),(1380,25502392427),(1381,208915598377019),(1382,18790662149),(1383,107598382910851807147368453),(1384,8412679167448890220630),(1386,15385147564608570695757),(1387,25502392379),(1389,114861087508177387602452557),(1390,153937332477957),(1393,1622179),(1394,1135029716073283614),(1395,77380587498732848476881044),(1396,130857253396681),(1399,108312969494662),(1400,170979897286676),(1401,262463237744553761983627837444),(1402,10920940921525859852293),(1404,623989487689483388551901184148),(1406,23689609224),(1407,382840057213919282),(1408,34087410778120),(1409,186923084324932),(1411,37783433323421443952287804),(1413,29058318344),(1414,178283314408939000453610389508),(1415,1004420928095289396),(1416,53331682836488),(1417,68916741670855888258367620),(1420,59380608016401),(1423,122057536118943),(1427,1004420928631373854),(1428,11363649242107862130708),(1429,208915598770267),(1430,954848888547090453),(1431,16980476092),(1432,19931512840),(1433,3837138962656239206408),(1434,16980361406),(1436,15973761121),(1437,1071965575448985769),(1438,15839568068),(1439,1000366776902965966664303591468),(1440,977399327914262568),(1441,7969952817077363474565),(1442,15973785697),(1443,118211460276420),(1444,11843341167911821164566),(1445,1531279404348022804),(1446,531478088451285014),(1447,563003284903239740),(1448,124259243729031),(1449,137454323122354),(1450,20736819220),(1451,68726255165481),(1452,990910679573217413),(1456,1387155418031472669),(1457,32038969473756369778688004),(1459,8117540287063193264261),(1460,15168299209),(1461,170430141284405),(1462,529900603873446858035872211110),(1463,37782953658532082238308398),(1465,972895730502500488),(1466,140754468331679),(1467,623990999141910309019407786153),(1471,122060220833927),(1472,972895731106570390),(1473,950360688592978068),(1475,972894631594926228),(1477,1139536614974202029),(1478,118761685926095),(1479,531458844917121046),(1480,129757741858853),(1481,75566313316602463133253778),(1482,1843416),(1484,95668787273879),(1485,1843415),(1486,16040845528),(1487,972895731106242695),(1488,262470492037476332793527484460),(1492,986407079945396372),(1495,10920940906132697063460),(1496,15369535652),(1497,138554371571901),(1499,1843384),(1501,2150158270771006118244577152696359),(1503,37783433354955437638303817),(1505,12544240880419607224340),(1507,1531279404750774345),(1508,10920940921525658525704),(1512,1842020080779714564),(1513,1711436585125765173),(1514,175930249560109),(1515,6789217066326523355284),(1516,32038674249289998237229062),(1517,21476401212),(1520,1261055727171174407),(1522,1657381843852976176),(1523,178284826525543290864759021572),(1524,1010191111911895880212456988738),(1525,59847953106111429574983815),(1526,1783483730447704105),(1528,1657384043480219689),(1529,222108462866476),(1531,1135026966690889852),(1532,981897982156111924),(1533,981897982156013608),(1534,71635791567149200395419796),(1536,208915598770229),(1539,756690507694317608),(1542,6936804533563708219540),(1544,76472823227379098217324640),(1545,13134644787616005259300),(1546,125907236200617),(1549,981897982155915292),(1551,9445872502354264948909),(1552,77380587633858429484122274),(1557,9482765990501684060324),(1558,1842018981268070406),(1559,851281496253997222),(1563,47834460618781),(1565,1851567),(1566,828761848983879828),(1567,6789217060828495454356),(1568,6789190041979778637960),(1569,1135033015346757796),(1571,68916741666350639430566020),(1574,828758550046343313),(1578,16980025513),(1583,129757741818061),(1584,1017931176953036937),(1585,1013431426018943123),(1588,1031448572972146821),(1589,1017915781911224482),(1590,981897982156275784),(1594,810742502202318983),(1595,8707894651362471190696),(1598,8818561598410118725765),(1599,29058646064),(1600,1531279404482338889),(1602,549697972062271710891632468118),(1604,1950098774047399974)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1561417 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15c42dd82a50e75 0x1c9a135c20d0b12 0xa9610685890ae2 0x15b4411853d0e9d) (w 0x71c1b780490b4a 0x2bd41658a130faa 0x15c434986df0e76 0xa94191c2690b12)) (q (w 0x287413584210832 0x8342a1880b1002 0x117c025426b84d2 0x6141ec87a48663) (w 0x2eea1d9c061100a 0x2ccc13382dd05d2 0x10741e08bd102aa 0x318c21743d784d2))) (q (q (w 0xf5c3b6807f0e6a 0xee41c080610766 0x201c258853b0762 0xd3c5a388050662) (w 0x1ff440582a50682 0x9ac22f82690a86 0x2b6c2c48b2b082a 0x15c443a820d111e)) (q (w 0x914468826a80ff 0xdf42798aa2854b 0x12c2928b390956 0x1f542d282a5100e) (w 0x1e2403f87170e76 0x9a410685890a6a 0x12e122826b08be 0x76431a82b70bd1)))) (q (q (q (w 0x1d0c46d8529100e 0x16242b882690b76 0x14a440384b1041a 0x12c2dd874311b6) (w 0x15c4134824504d6 0x201a025c20d0b12 0x12ac25888bb0662 0x109c39f407f9002)) (q (w 0xa2c31a85a5100e 0x15d413488090bca 0x12e0ec82b70096 0x12e025807f12cd) (w 0x4645808be70ead 0x220c3c1407f8bbe 0x1c8438a86bd13f2 0x2fcc35284a303c6))) (q (q (w 0x2a4418783130a7e 0x202c1068119088e 0x10457e42458ffa 0x289c3528a0b03c6) (w 0xb7413d8b8e84d7 0xcac4788b4884f7 0x1fc135825f039a 0x14fc27c80e501de)) (q (w 0x97422389a51522 0x1fe08c85df04f6 0x9ae46d864b03c5 0xcac43486c9039a) (w 0x7362ef811904be 0x177c08c826b0d91 0x2b3403f819a84d7 0x1af44fc832f0236))))) (q (q (q (q (w 0xbac0f187210e32 0x2f541938a270d4a 0x4642ef827b0096 0x202c3fe820d039a) (w 0x1b14473826a80ff 0x1ff4405807f0d82 0x464477407f8232 0x10c3ab80f48337)) (q (w 0x46409a81310082 0x3d600080030bbe 0xaac1578049079d 0x3d433688871106) (w 0x97c17582050cd6 0x66c5ea832b064e 0x3d608c85df04f6 0xcac102c25f17b1))) (q (q (w 0x1b241558bd5054b 0x202c3368675110e 0xcbe10685df04f6 0x26c48183930dfd) (w 0xabc3b183fb0b8e 0x2724469888f0236 0xcac36086c3110e 0x9ec3f387fd040a)) (q (w 0x2b3409881350bbe 0x12c40580f5065e 0x83417482eb0232 0x221c4418a2a8137) (w 0x1b0415242058bbe 0x177c13d809b040a 0x464025880b01ea 0x262a04dc20d05d2)))) (q (q (q (w 0x136423d853308a6 0x4e440184f3095a 0x26bc0c38a0b0946 0x1aec3b68a271246) (w 0x21a4155826d04be 0x1ff43e182e90136 0x37c56685df04f6 0x202c07a832f0262)) (q (w 0x834025807f100e 0x1d441e0409b8232 0x814447858d07f6 0x1b0c32589b31392) (w 0x2e3c19385c70d82 0x1ff440580f50136 0x26e2ef8119041a 0x2ec209cc3630901))) (q (q (w 0x71c0cf8561021e 0x25ac4bc81e9175e 0x6dc52d410f80e6 0x23b44bf84e917f2) (w 0x1e9461d850d0c6a 0x15bc40483150a82 0x23444008b9504aa 0x26e04d830d0f7e)) (q (w 0x185404d804b0fcd 0x27142d7409b8c6a 0x10541bc425586fa 0x7cc1f3855a854b) (w 0xcbe1ab89070762 0x9564c8825506fa 0x7843b680830321 0x78618a809b100e)))))) (q (q (q (q (q (w 0x1282198c08106b1 0x486090837d0a32 0x7860f087a50662 0x73c06a88170f11) (w 0xdf4483807b0312 0x20242c4809b0242 0xfa40ab820d04aa 0x78421b876d04da)) (q (w 0x354040819081ab 0x486587849a81ab 0x271400741898bae 0xdf40c48b390b52) (w 0x78606a809b100e 0x2d440e784590241 0x3540f0837d0312 0x6f4521846081ab))) (q (q (w 0x1e3438b880911a6 0x11142eb836f12be 0x26c403849d0942 0x1cba090c20d1002) (w 0x104432384250412 0x4c409a80e500ca 0x1c5c36589f9111e 0x41c0c4c95f0e42)) (q (w 0x146405688030242 0x201c10687fd1016 0x7406a88010136 0x202c08881888243) (w 0x26c403820d0ffa 0x219427187c283c3 0x11445ac8125098e 0x1c8436581e11006)))) (q (q (q (w 0x4843d284270a52 0x2004106809b100e 0x74004800b01aa 0x11440678b12803b) (w 0x62408385a6819f 0x202c3df895f1582 0x201c400801d0ffa 0x35405688030136)) (q (w 0x31c579401d841a 0x4c456689110482 0xc440b4816717aa 0x1e9418a8111143e) (w 0x1af44fc86830a32 0x13cc29287210d96 0x8343fe880b003a 0x26c40380d51002))) (q (q (w 0x55c1dc401d92ca 0x4d406f80610902 0x7440281190262 0x1a941328828815b) (w 0x1b2439081e3018f 0xc4c056867513f2 0x1ff4405807f061e 0x201c00e8805041a)) (q (w 0xa92056c3410136 0x1f9c1a085291376 0x35604d88070096 0xed2090c0610dd1) (w 0x200c22383411256 0x220c00e8805015a 0x1c8438a89f90242 0x2b600e880501aa))))) (q (q (q (q (w 0x294206ac3490311 0x4d430483970642 0x1c8438b89f9111e 0x2dbc090c42712be) (w 0x2d3403f830f0626 0x1ff408c85df082e 0x201404d8807041a 0x2b60568801003a)) (q (w 0x198c32d82e90111 0x185c44782090c12 0x1c8438b871b0d96 0xc3c5b7842712be) (w 0x19456687c10626 0x1ff44058223026a 0x177c08c8b4d082e 0x22604d8807041a))) (q (q (w 0x2240abc71912bd 0x201404d880700fe 0x27a2056c0ad003a 0x1adc3838a8f0d3e) (w 0x276c38841678bbe 0x2b344c98167089e 0x1fc08c8313026a 0x26c40387fd0096)) (q (w 0x1c1c056801d100a 0x31a025c6b70446 0x78c03f830f0626 0x202c02586c50e32) (w 0x74402820d0ffa 0x1f8a00ec09b100e 0xbac37c404b85d6 0x36c06c85dc815b)))) (q (q (q (w 0x2dbc0908088818f 0x2d34187831302ae 0x4642ef807f082e 0x26c403820d0ffa) (w 0x1b74087873c8113 0x9a42138b450b4a 0x22440041218aea 0x8745134089900a)) (q (w 0x14fc5608189137e 0x223c56b87210d96 0x200c0abc95f0e2e 0x1ff44058089094e) (w 0x201c400801d041a 0x91403f40898136 0xe2c45d809b100e 0x7404484ab100a))) (q (q (w 0x1b6c1fb8376803b 0x4b4616839d0742 0x2260a0815880ff 0x289a04dc947035d) (w 0x27b4208812d0576 0x133426d884e825b 0x141c285884e82b3 0x5a62fb862a82cf)) (q (w 0xa8a0c4c9bf0e15 0x1eca0d7c91508ea 0x257a0a9c0c902a6 0x19740a741e19382) (w 0x198c4df808b0262 0xc3c1898bf3144e 0x83613e87688117 0x876428811d108d))))))) (q (q (q (q (q (q (w 0x1dba07fc0ff1159 0x150402c42418a1e 0x744fe8b2c848b 0xa965e988fc84ab) (w 0x2ec42aa83610b45 0x2ff215dc1c30a82 0x8ce43885550466 0x1ef2065c0cb0d91)) (q (w 0x45c56e8aad01ca 0x88c46d88a908c2 0x1b0c36286c911a6 0x1cdc59e4311888e) (w 0x179c3a4835b0532 0xe1c02c8ac28663 0xd661428456869f 0xda42aa81c111a9))) (q (q (w 0xe241e189750b46 0x159c2b2820703aa 0xa9a1b1c5411352 0xdde2a08c1516ee) (w 0x258a1bcca2f0659 0x169421385751296 0x621cbc5411672 0xd9c486439d8c5a)) (q (w 0xe862a08523130e 0xece2fb845b16a5 0x20ea1e1c5a311a9 0x2dca1e7c7fb0242) (w 0x1bac1cb43d78956 0xd9400743db8dc6 0xfa603a884886cb 0x281a212c5fb116d)))) (q (q (q (w 0x56c0cb442f83a2 0x27fc37740918122 0x16242b7824e82b7 0x11d617287e2849f) (w 0x3b40eb86df12c5 0x75e2b7806b0696 0x126a244c447049d 0x93c1b784f3088a)) (q (w 0xe32252c78d0f42 0x2fc4339873d12d6 0x324213804b0a8a 0xa1c03985890ae2) (w 0x2d9c21c8196871b 0x16a41c18880898f 0x141e2b8853689b3 0x2464395875f1471))) (q (q (w 0x1714472450b8dfa 0x2f0a291c2e50b9a 0x16242b783470a16 0x16240ad89448a17) (w 0x14ce29a878e82b7 0x1d43c94537942e 0x30b45f4453b8f22 0x149c24381548a8f)) (q (w 0x109c0398a0f11b6 0x24fc41a884b0d92 0x149a2adcb5705ca 0x15140f584870e36) (w 0x69c2138073141e 0x9a442f88511076 0x12c3c344878ab6 0x15b65328b288ab7))))) (q (q (q (q (w 0x7aa2d7c0c90039 0x2b22eec07304d2 0x20d43cb8269084e 0x1e3c3c5838c8bd3) (w 0x17a42fdc5890a6a 0x21d44478aa08bd3 0x175c25e46158b12 0x20cc25588c88c2f)) (q (w 0x135427388248c5b 0x20ec073883089cf 0x197643d87b681cf 0x16ba335c92516b1) (w 0x37c52c45af9412 0x1d4244811c8d07 0x121413e88f08913 0x2f844f2825907f6))) (q (q (w 0x1bdc4fc88831202 0x111c57884650e02 0x9a43ea427d8232 0xd66005835888cb) (w 0x162417285230a15 0x42c4f3448581e2 0xcac09881370626 0xb6417086cb13f2)) (q (w 0x142db83790e8a 0xd1c48b42d9884e 0x2fcc2ce450b884e 0xe401889528a47) (w 0x150448e82a7182a 0xd541f283b08073 0x104022808e854f 0x90c54785910cc6)))) (q (q (q (w 0xac44588c01035a 0x223c32a8abb0cca 0x1b0c36388871212 0x24bc19683130d82) (w 0x4642ef8277000a 0x3ec150408f85ca 0x40c15b41ad8502 0x129c23c42438902)) (q (w 0x1cc0aa45b788a2 0x2f5a34fc2eb0cab 0x6ba355c101187a 0x15545d883611766) (w 0x9bc5b646b78a82 0x17e40e8842f0f36 0x1aac08081b517ae 0x1e9c31746d3801a))) (q (q (w 0x1b4e15a86d28dd3 0x4e2377c66b1625 0x78a09cc00f124a 0xcb410c86f58d4a) (w 0x236c360828d157a 0x1aec4438909111e 0x181237bc2e50d6a 0x19b444788830332)) (q (w 0x10402481350cde 0xc3c37b82b1151e 0x14172892f0626 0x38c13b81190bbe) (w 0x132441d46f781da 0xb40fb808304b2 0x196c43a88871106 0x95c27c84f50efe)))))) (q (q (q (q (q (w 0x19bc336819f0432 0x126443c894d066a 0x1240cd8135104e 0x140e38a8f0082) (w 0x3b407182770232 0xc4c0ec86f710c2 0x2882016c92f061e 0x1a940218649089a)) (q (w 0xcb419a82190c8e 0x236c360828d026a 0x1aec44389090cea 0x1401682b10d6a) (w 0x38c13b81190bbe 0x76437b886101da 0xc3c1898287032a 0x114057402d925e))) (q (q (w 0x191c44386650562 0x1f045f9866d0ce6 0x109c002806f113e 0x60c01e8090808b) (w 0xc545f987b70c8e 0x2daa037c861000a 0x12bc263409191f6 0x1bc3bf80451076)) (q (w 0x21845f98647007a 0x146c3744045800a 0x138c022406f8b52 0x1edc4db806f17ee) (w 0x177c048830d062a 0x65410e82770232 0x297a022c483050e 0x9b4271877f0306)))) (q (q (q (w 0x2464db806f17ee 0x2640b0816b02bd 0x28455440af89c6 0x2fdc136877f0306) (w 0x26dc048831b015e 0x1eda048c257001a 0x4d403080910226 0xc845b586bb0cea)) (q (w 0xb416b82e1008a 0x3b407180df0232 0x1bdc3ce8483043a 0xa1c0ca80e903b2) (w 0xf544db8bf6805b 0x13d4459865b0f3a 0x12413c825909f2 0x1914037868b0cd2))) (q (q (w 0x218410e87b717e6 0x65424181d9000a 0x220c3378909050e 0x9dc2ef82b10cce) (w 0x2dac1878313061a 0x464098866d110e 0x24243648927139a 0xb4098866f0cea)) (q (w 0x1437a402d8232 0xc3c18989f90e42 0x11633a86c9064e 0x24642d81bb0d6d) (w 0x22e4022857d101a 0x116337888f056a 0xc3c02288430de9 0x1b2400283270626))))) (q (q (q (q (w 0x22a44fc87210cea 0x464098866f11a6 0x78c11c882a8143 0x12cc42187ad0c66) (w 0x7320b0c4830a3e 0x140f186a50626 0xa742ec8c3a82d7 0x78e15a810117ae)) (q (w 0x5840f1879902d5 0x28416b82eb05ba 0xad445c800d000a 0x1c84336866718aa) (w 0x19bc46988a913f2 0x1902050c1190262 0x46405082e904ca 0x58658f882a8143))) (q (q (w 0x9ac46d830f02d5 0x86600286c90336 0x2c3211cc30f04f5 0x974193811b025a) (w 0x2b3410c8005039a 0x1af44fc81351326 0x5ac38a88830e42 0x46e2ef81190472)) (q (w 0x46c18988a717e5 0x220c09a8acd1326 0x1c8438a86bd13f2 0x46411c800502d6) (w 0x13cc327411b8bbe 0x17e4317836f084e 0x6d42d5842f106e 0x210c3558bd7095e)))) (q (q (q (w 0x3407080e50f32 0x37c15a88b90232 0x2b3416b8044825b 0x143cc8a3f03c6) (w 0x117c29f8c550232 0x7445c838b0966 0x2242022c51f0906 0x46c2bb804505d6)) (q (w 0x2f5a022c1d90a7e 0x174c3cc84f3163e 0x12bc4218447103e 0xad445c81190bbe) (w 0xe7c2b78090839b 0x109c022806506e6 0x4b40e684b3106e 0x147c18683150f6a))) (q (q (w 0x37c45c81190906 0x315415a853f0236 0x782022c1d9003a 0x1b4c3da409185d6) (w 0x1df404881130f32 0x147c1c5889f0966 0x7445c81190906 0x210c18287b4825b)) (q (w 0x4b441b84af039a 0x177c0ec811b008a 0x14fc06f801d1172 0xc242ec829c808b) (w 0x4b615a8c551876 0x11600e80450141 0x13cc27d8a6d0f6d 0x10bc2fc836f0c9e)))))))) (q (q (q (q (q (q (q (w 0x1aac0808bd7036a 0x20ec2138119001a 0x22e4241821d095e 0xcd2050cc55056a) (w 0x4b436c8c0d05ae 0x4c409a80df00ca 0xad400286cb13f2 0x20ec050879d1072)) (q (w 0x114430821d095e 0xb400e8c551172 0xdda022c1190906 0xb12050c54107da) (w 0x31c0c041cd8a32 0x7864f882a48303 0x1c92135c8cb1801 0x1d843aa86bd1106))) (q (q (w 0x9ee31e8a5484f3 0x186424a842f0601 0x18c42f888c71182 0x115c1668b34854b) (w 0x317c45a42c58a1e 0xa0c5a942dd8b2e 0x28b42b342e18bea 0x20fa182c581042a)) (q (w 0x101c361430987d2 0x16941454377927e 0x268c47a860887d3 0xc4c39c43ed911e) (w 0x93e411824e889b 0x14157820d0555 0x7fc03a883e88af 0x16241a38406898f)))) (q (q (q (w 0x97c02380c489f7 0x2664157828d051e 0x1af451b832517aa 0xb9413b80050d96) (w 0x141768954808f 0x1faa12fc28d018b 0x2262192c3d1078e 0xcc21c1c3830a2e)) (q (w 0x67c4a14331895e 0x176429e81c70542 0xdec5b485a90ad6 0x16e622985b88a2f) (w 0x145e28b82d71035 0x1bba1f0c37b07c1 0x17642ed8a530b52 0x17d61158c768ba7))) (q (q (w 0x5d62d581751445 0x294a319c90b1271 0x69c435463d855a 0x2634351464184ee) (w 0x124e18a84928c9f 0x126a332c5890fe9 0x16a369c5d713b2 0xee230bc4ab0c2e)) (q (w 0xc740be46d9886e 0xbd43a0409f813e 0x50404f817d8286 0x29b40be409f81ee) (w 0xf120a0c5f7028a 0x1f1205dc9dd0176 0x50405d8015001e 0x27e00683e1013e))))) (q (q (q (q (w 0x1bc2b5831d134d 0x65c007837b0b52 0x16a4028856a80df 0xe0400a88ed188e) (w 0x23b462340bb8012 0x1bc0058019010a 0x266c294406f8176 0x220c390846104b2)) (q (w 0x19bc33689f911a6 0x1c545264085888e 0x27a4382888311a6 0x394042813500c2) (w 0xe2c2238a9101de 0x10d2042c1190bbe 0x8e40b582e90b1e 0x1c4205dc1190bbe))) (q (q (w 0x4c451f81dd03be 0x1a6c44186eb12d2 0x1c6c36586bd13f2 0x1b405d87210e2a) (w 0x177c002806900c6 0x5aa05dc2690232 0x27e417481418e42 0x8e405d813502aa)) (q (w 0x5f63f7884302d7 0x22e42ef8119010a 0xb52042c01d0716 0xd5c10a8bb1052e) (w 0x36c069884f0d52 0x16ac30f86230766 0xa042a087d31446 0x31a438f89710816)))) (q (q (q (w 0x128c5f940d38a82 0x1c84365832b122e 0xd0429482690a7e 0x242c31983b5082a) (w 0x2d14069803d0702 0x1fc442680c90a82 0x22e40028085107a 0x231c10e85e70bc6)) (q (w 0x2e544244085803a 0x156404a808881a7 0x1e5454d86e10306 0xf6461b85410f62) (w 0x1c8c030834112e2 0x218c1db83b106a6 0x22e43f98269107e 0x574122867e8113))) (q (q (w 0x15640498079013a 0x27c17a814301fa 0x25840c1814514da 0x18d400688c71172) (w 0x10b2049c5f70bc6 0x220c4bc86eb0db6 0x1b0436286c70c96 0x21a419580f503be)) (q (w 0x4642ef800507b2 0x24c42b409584d2 0xf8404484370127 0x18d41f080928113) (w 0xf3403740938bc6 0x18d445c8093087e 0x1acc429406f8bc6 0xf8c2808b3d0972)))))) (q (q (q (q (q (w 0x1403783d507ce 0x58c2f1863510aa 0x111c4d683b080df 0x1fcc11c81f90e02) (w 0x46400288551172 0x252049c83f0bbe 0x18d40444095862a 0x279422b40898bc6)) (q (w 0x1b0433686bd17aa 0xdbc12c82050e1a 0x177c13387790112 0x111c45c87f310aa) (w 0x46441f881f0f2a 0x1c32044c5e30c6a 0x1fcc42a800503f2 0x224187883f1172))) (q (q (w 0x1ba04ec5e30c6a 0xdbc0fc80930ec2 0x274437825907f6 0x2543d88089061e) (w 0x1fcc223881f0f2a 0x46431a883f10aa 0x87404280d30bbe 0x178c1c588b9000a)) (q (w 0x21a2037c01d118e 0x18842b58269038e 0x1fcc28c87b1062a 0x175c24d8617020e) (w 0x2fea042c37d00b6 0x18453589c50322 0x149439089f9026a 0x41c01a84830192)))) (q (q (q (w 0x175c24d84f30c2e 0x16e1be88b900b6 0x1bc02d8b9b0109 0x16e00e85e31172) (w 0x2142037c11902e5 0x214a042c3c90cba 0x182433287d502a6 0x1b2444786eb11b6)) (q (w 0xbe419686c30d8e 0xa840bf82d7010a 0x169431186210146 0xee45298061005e) (w 0x13844ee83e50316 0xdbc1bd8139001e 0xcf44b8812905a2 0x175c2ed85e31172))) (q (q (w 0x11bc22a845108a6 0xed2017c00d08da 0xbc042c3811216 0x21da017c5d708da) (w 0xcea044c47d001a 0x9a43b54093801a 0x14a412b80ab017e 0x230c36087150656)) (q (w 0xc340b88177040a 0x22e456881070c5e 0x1afc3ca409d824e 0xf243f98853013f) (w 0x13142ae89a1013a 0x134426984bf0986 0x24c14080190a5a 0xd541ad83a3074e))))) (q (q (q (q (w 0xdec1be83810112 0xbc45788b906de 0x27604f83c88113 0x232204fc4d109a6) (w 0x27c00c84ef0bfa 0x22e43f9835b10a6 0x145a055c37f06aa 0x3ec13485890ae2)) (q (w 0x214c1e488b90fe6 0x2ac272837f06b6 0xd6c429809f0032 0xdfc1aa88b90fe6) (w 0x46430b88488157 0x29ac00c40bf820e 0x3243f88ab5097e 0xdfc1ad83551172))) (q (q (w 0x29b45cc856a81a7 0x1fea06dc5a90a36 0x86419540f5980e 0x4e6175879904d2) (w 0x190c0f580210dc9 0x9a42b882db10d2 0x4e4430885f0f3a 0x67c278821701ea)) (q (w 0x30c00282d7035a 0x23c2010c11906b6 0x13e41028223159a 0x270c36086c50336) (w 0x30c1c58021064e 0x1fdc19a40218232 0x18145414139927e 0x4e436b83750332)))) (q (q (q (w 0x1b24390852509f2 0x19d44fc888f1106 0x4566866f0cda 0x22a000c1190c62) (w 0x1c7408d89bd0846 0x1fec3c385890a7e 0x22e00287f70fea 0x236c09a8a7f0a51)) (q (w 0x51636286c90446 0x18c4000893f0115 0x218429a87988003 0x2a2c08b408b8aee) (w 0x14372864700c6 0x27e43908a20822f 0x2fcc3528117159a 0x67c27882170116))) (q (q (w 0xb5c19080f5035a 0xc4c18781450002 0x6425a84d30042 0xe2c002863101b6) (w 0xd6c1aa80c30bc6 0x444b885d106fe 0x120c09381191172 0x6b410384f08003)) (q (w 0x2be42b58151134e 0x2ea400c86310b52 0x2ac06980010c9a 0x441bf80fb06aa) (w 0x22401785e31172 0x18bc15987208003 0xedc20a84030a52 0x17442b581c700a2))))))) (q (q (q (q (q (q (w 0x2312010cb690b52 0xc341db82ab082a 0x15ac31781c700a2 0x9d420a89848157) (w 0x71c2af8a230c66 0x1ecc23287b681a7 0x1845628beb0f46 0x1c6c4fc86eb026a)) (q (w 0x5e43b240db8e42 0xd4c1db818b009a 0x44c06d8529082a 0x131405585a501a6) (w 0x5426984bf0986 0x8431885df170e 0x10fa069c5e30232 0xec41da83e500f2))) (q (q (w 0x22e04580ba80f3 0x1fdc3c382f10235 0x15c436e408b8116 0x4d404587fb10be) (w 0x27e444786eb0262 0x14a439087170e36 0x2ac1db85a5082a 0x134c25f84c3009e)) (q (w 0xd5423b801501a6 0x65c198802100f2 0xe2c45c81190c62 0xbc457845f0bc6) (w 0x16c5ca80010112 0x2e7c5634021803a 0x65c19880c90fe2 0x22bc2f188b90c62)))) (q (q (q (w 0x4017802100f3 0x8600e805b172a 0x464045c93710d1 0x15ac42485d1038e) (w 0x101455a82690aca 0x1fcc1f280150806 0x1444d580148157 0x2ac1d883b706aa)) (q (w 0x27c19888528157 0x1fcc39180ab09a2 0x22bc04480010042 0x16c00e88b9005e) (w 0x16241bb4001972a 0x23243f982eb0ae2 0xd6c08088530f2a 0x114c27e847b0682))) (q (q (w 0x16a400a40219172 0x15ac2eb847906aa 0x22a017c0210ad2 0x100c2b282690ba2) (w 0x241c1da80150722 0xbc0e38051076e 0x8445c80bf0fe6 0x1c8c2eb88ae8043)) (q (w 0x17fc45c802112e2 0xbe1ae82428043 0x17fc39183810041 0x8645c85e7005e) (w 0x46406f8a710261 0x114c1c885648113 0x22e23d84810bae 0x225a044c0890191))))) (q (q (q (q (w 0x114403c409f94e2 0x1d24044809f0fe2 0x105404580df0532 0x1e62ff85e71172) (w 0x1dac3f8842b013d 0x1e0417587b68113 0x199c134817f0932 0x19b431886210c46)) (q (w 0x2240648119025e 0x185c2b5818b1172 0x13402880df0202 0xedc1e98061009e) (w 0x22e403c809706a6 0x17fc10880210bc6 0x8645c85e7005e 0xbc01083810125))) (q (q (w 0x16c5ca80010bfe 0x600e88b90bce 0x214c03985730e1d 0x863f988331092) (w 0xd041b3840b1672 0x175c22884810712 0x65c54b8103088a 0xbe2ff88b906de)) (q (w 0xbc45c89e1152d 0x17fc45c802f0422 0x1fb42ad87f4805f 0x1cc1fc404d8bd2) (w 0x5b43154051884e 0x46c3fd405b815e 0x151203cc7f70fe2 0x217c41d867300e6)))) (q (q (q (w 0x32408c804d0262 0x1e1c02587fa809b 0x20ea044c7ed0fea 0x12041a085e900a2) (w 0x324026811901be 0x2b42026c45f0112 0x2cca026c04d03fe 0x2c4c2eb8569038e)) (q (w 0x9a434f87950202 0x214c2b980730012 0x131c08c83c91066 0xbc45c87f31092) (w 0x22e4523804c80a3 0x22e456881ff0112 0x2d345d0825c809b 0x1fec3b58239082e))) (q (q (w 0x177c00287f70fda 0x1a5c3ec40978232 0x1ac409a8673148e 0x89c10b80bd012e) (w 0x15417a82a1038a 0x242c1ea81c703aa 0x175c1b583ef0ad2 0x2c4c240808b0bb6)) (q (w 0x7fc08c804d0202 0x4c45c805115a2 0x2762028c02f0012 0x1442288899173e) (w 0x288a028c5e3005e 0x179c2f1847b052a 0xa645d8408b8a82 0xd841e8409f8902)))))) (q (q (q (q (q (w 0x4ac04585db013e 0xbc2f380510a82 0x179c490809e80a3 0x4d43588096813f) (w 0x7141138217017a 0xbd204bc1190542 0x159c02680970b56 0x17402980570026)) (q (w 0xfbc1f183d50bae 0x242ed8471002a 0x96438689f903fe 0x27c1a0802115a2) (w 0xbc1c3838508a6 0x22e4222805106de 0x21243e888208027 0x40402687f31066))) (q (q (w 0x27c009848101be 0xdbc45c844508a6 0xbc0288387070a 0x20845378a128027) (w 0x1fcc419884910a6 0xe1c1b788b9009a 0x11e41a0802f00a2 0x4c23d810101be)) (q (w 0x150404585668043 0x14402e80130042 0xe1c2b54013805e 0xbe08c82668043) (w 0x740008b950025 0x13617587928027 0xbe425802f0ef5 0x212200ac0150f51)))) (q (q (q (w 0x2243f9405195a2 0x1fb42fd883a80a7 0x233a02bc833106a 0x226064805d8232) (w 0x15c044809d10a5 0x11445c6405380a6 0x13442708051002a 0x117c221805303fe)) (q (w 0x294a029c8b9172a 0xd3c39182811446 0x30aa02bc8b908a2 0x1a7c0f583c9033e) (w 0x9a402b88490232 0x1e5415e80730aea 0x178c2a08b951066 0xa4c5a9405780a6))) (q (q (w 0x184459e855508da 0x154a044c5410c16 0x5d41e8845307e2 0x22e2a081bf0526) (w 0x25e0908533079d 0xab404585550b0e 0x2d140448541001a 0x65c1408b528117)) (q (w 0x187c0458b7f08a2 0x22e402b8b450c42 0x2241d08b9509de 0x1fc202bc0530bc6) (w 0x9940e68079112e 0x1c8405687a313f2 0x2444af8427062a 0x1fcc3f687fb0f0e))))) (q (q (q (q (w 0x178c04483a100ae 0x22e45ca800d00a6 0x7400080130bce 0x25d4476892080a7) (w 0xe343d940578a82 0x44c3db87a30f56 0xf62045c0050113 0x20cc3d8807304d2)) (q (w 0x1e6c04580918fe6 0xec02882a105ea 0x175c589847d171a 0x174c2d48a530ba2) (w 0x34080845f1172 0x138c02b8443002a 0x2e5402984e509a6 0x4e000801d0026))) (q (q (w 0x1fbc3fa84a50ff5 0xee24180c90fda 0x1fd2029c0eb0c75 0x1c0a02bc8530192) (w 0xd1c3e482710b16 0x1ec2045c9fb0b92 0x41c088849d0a32 0x23ac045841907f2)) (q (w 0x120c00289fb088a 0xd1c039899f10aa 0xffc03f81348117 0x1c0437e89f90dc6) (w 0x120c002899f0116 0x1f2203fc073068e 0xcdc50981cb0832 0x1a6c37181330596)))) (q (q (q (w 0x1438086fd13f2 0x22e1348073068e 0xba404ec1f90281 0x1d40d4881b0472) (w 0x17441a8837105e 0x27e08c85df000a 0xf045d782211655 0x2464210869b0ebe)) (q (w 0x1a2423086710e02 0x1cc0778c2d0946 0x2ac53e88208157 0x14387837106e6) (w 0x27ba055c44700e6 0x1b9431a850d12b2 0x1435d86990596 0x1b9a056c2690232))) (q (q (w 0x19e03381cb1912 0x140205dc1191615 0x2a9c1ef8adb1656 0x1b9c386872d0ec2) (w 0x113c38783710176 0x1a7c28f8005147e 0x1cc1ec85890232 0x2bd2033c26900ce)) (q (w 0x9a40338acf14d2 0x106422640678b12 0x2bd4553846508ae 0x1b8c37585ef05d2) (w 0x223c20388870d2e 0x2084337866d0ce6 0x9a408c85df00ce 0x2f9422640678b12))))))))) (q (q (q (q (q (q (q (q (w 0xb4c5e4846513da 0x1a5c37585ef015a 0x21d444788871106 0x19bc33686730cea) (w 0x9a403981190bbe 0x19c1a581350b12 0x1cc08c83d90f5a 0x19e13488411086)) (q (w 0xb5c17384d715cd 0x12640cf81cb0392 0x1406f81eb1666 0x115a056c8430232) (w 0x177c16984f30536 0x1a5c5e48af50232 0x2bd205dc8871106 0x42205fc9e5150e))) (q (q (w 0x1d14595886f17ca 0x223c56a88830cea 0x1a4c34886990d36 0x9a408c85df000a) (w 0x1b9413c85ee81a7 0x25b206dc005041a 0x223c56a88831656 0x394099866f0cda)) (q (w 0x2f240f481cb01b6 0x2fe08c80bf088e 0x61c28284330a71 0x1b2c3e3832a81b7) (w 0x2fc426e87450f0a 0x4261348415087a 0x14c426e84cf18d9 0x136428480db0212)))) (q (q (q (w 0x36e29b8a170c6a 0x20c406d85c10791 0x133c00a40db8a3e 0x52084c4dd18c6) (w 0x31f43a540158032 0x1fca08bc54106c6 0x1c4c0d48b9502ae 0x1fdc3f687ef0fe2)) (q (w 0x155c4e5412b800a 0x1e542a08363022e 0xd0406a88530122 0x3400e80050156) (w 0x122408c869f04d2 0x216a06ac21d0aea 0x122406a88550242 0x22e400080130256))) (q (q (w 0x17441f40d5803a 0x4009812b01aa 0x212202ec01d1172 0x4ac02e80510242) (w 0x7445c80010026 0xf5427c8ba080a3 0x8e453c853f0656 0x150c08b8b4d0622)) (q (w 0x9a42ef8119088e 0x20dc418882f013e 0x1410e80511066 0x22e400080130256) (w 0x1465ca88c7003a 0x291c06480db1065 0x128202ec8b90fda 0x298404b405980b2))))) (q (q (q (q (w 0x161c0c7822b0062 0x15545d886f1024a 0x5d451181bf0502 0x294c3f6800d092e) (w 0x2ec204bc3870a82 0x9042d381c106ca 0x29cc588409f91da 0x27c08380970d62)) (q (w 0x20cc2a7862100b2 0x150431a88ed14a6 0x22e400687ed00ba 0xe6a02ec4830bc6) (w 0x4d433986e3084e 0x1fcc0388778812f 0xc40b78a77012e 0x161c0c7822b0682))) (q (q (w 0x15545d88951024a 0x5d451181bf0502 0xdbc1c38107092e 0x153c3108059013e) (w 0x3431a88ed14a6 0x150402e85e31172 0x170c4f7852280b3 0x21d444784fb0396)) (q (w 0xf0432d8323185a 0x141c5e384210832 0x1624045857904d2 0x21543f983470ae2) (w 0x1c60028853107e 0x25e523856f0fe9 0x214c41f807f0fe5 0x16401d80970c6a)))) (q (q (q (w 0x22e4009800100ba 0x231c028801d0bc6 0x4e08881348003 0x2d4a01dc5411261) (w 0xec0df82930af6 0x1d3408b83c708ba 0x150415a82ad0022 0x136c14b861c80a3)) (q (w 0x299a02cc9970b2e 0x2a430c85ad0be6 0x13343078b9280bb 0x2cf4149829700ba) (w 0x2e2c02c83691762 0xab4008800900a2 0xa2c15a874d0a82 0x7400084b30bc2))) (q (q (w 0x14600084b3176e 0x191c3bc8bf304cd 0x3bc072803d017a 0x9f44b882170456) (w 0xeb41d783a50b46 0x2ec401d818f0682 0xe2c2a080050aaa 0x12c43f9811910aa)) (q (w 0x1542b040598002 0x2ec402c83a512e2 0x2543d88143037e 0xe2c2a0801d0fe6) (w 0x1e5422388550fae 0x16ac2588119103e 0x28202cc001023a 0x176000801d056a)))))) (q (q (q (q (q (w 0x20fc02e80590515 0x212418480010962 0x14600080510962 0x19d400989cb0f61) (w 0x67c0df8baf0d32 0x16d43ca85870aaa 0x43c362873d12d2 0x150400e857504d2)) (q (w 0x1fcc41980730fae 0xe414585a50792 0x425484ab003a 0xda41f588b480b3) (w 0x7459e85550382 0xfa42da405d8a82 0x43c39e805d0b0e 0x1fcc02c857504d2))) (q (q (w 0x12a425580391066 0xe6000801d00a2 0x15bc1a382bf0dbd 0x1fcc029879505fe) (w 0x214c41f84ab1066 0x7400084a90072 0x45457a827a80a3 0x1c04045869b0216)) (q (w 0x166134856f000a 0x72c0f482bf0d25 0xfdc2108059101e 0xbfc0288a13066e) (w 0x1cc02982690f2a 0x120c00e80050fe6 0x15bc41f834710aa 0x12a442984ab1066)))) (q (q (q (w 0x7462a80390002 0x2f5c0dc8c4c80a3 0x3740c98559032e 0xdbc030870280a7) (w 0x10bc13781fb0a7a 0x26c202cc1d11876 0x1645eb80df0862 0xad402987b10222)) (q (w 0x16242b78347003a 0x12ac41984290ef2 0x93a029c0010952 0x45407784210832) (w 0x1fcc03885790a0e 0x16240ad879500a6 0x214c02883c90ade 0x12ac419883f10aa))) (q (q (w 0x400284830952 0x1d1421640518072 0x1b6c11c81f90e1a 0x4642ef8005185a) (w 0x14e0318269088e 0x292452581db1305 0x34c05f80530f96 0x177c2c4857104d2)) (q (w 0x1fcc029c4470232 0x474429838b10aa 0x250435940599092 0x3bc25b405d869a) (w 0xaac02486d111e2 0x1af410288e313da 0x177c3b087550eb6 0x111c02e86b30232))))) (q (q (q (q (w 0x13fc0b087b080bb 0x1f5c00e84f300ba 0x207c3ca838b10aa 0x20ac3d8405d8232) (w 0x37c1c084bb085e 0x23fc436829d032e 0x203415782d704ea 0x272438687550d7a)) (q (w 0x1f5c00e805d10de 0x46440f87950bbe 0x10c009850080bb 0x21bc12c896d07f6) (w 0x1aec4398675135e 0x171c2f682af0d6a 0xe2c42a800500ba 0x10e22381190bbe))) (q (q (w 0x1b2c16b894d0ef1 0x7ec386829d04de 0xeac27989b50ab2 0x16ac44a836f0702) (w 0x20ac0e8842f163e 0xad402183150f62 0x47440f879500b2 0x212418488530232)) (q (w 0x400e87d70966 0x1fb2021c0510072 0x20dc00e80531022 0x7e2029c0010962) (w 0x144fd87010472 0x16622381190bbe 0x27d412c89730a8d 0x234c4398883178e)))) (q (q (q (w 0x111c002866f0cda 0xa7415a809680bb 0x172c58389f305ae 0x16433482750b8e) (w 0x3bc25186890d1e 0x4642ef801d01be 0x1af41b98347088e 0x320437e872b0e02)) (q (w 0x1742588897000a 0x26a02cc00100a6 0x304c27d870f043e 0x284c43a80050ade) (w 0x3bc1a387090dc6 0x123c38288d313ea 0x16422385df0232 0x15f45df405980a6))) (q (q (w 0x111c02980590aee 0x8c40887f080a7 0x12c400e80531062 0x24743f840538002) (w 0x18dc03a88310046 0x12c400e80530792 0x204400e40238002 0x1a74616818c80a7)) (q (w 0x115c0e5820d15e2 0x4642ef80050b3a 0x9c0f54059888e 0xc4c1878a270d0e) (w 0x46442d89ef00b2 0x234c4478073088e 0x9e1348075023a 0x37c0848585005d))))))) (q (q (q (q (q (q (w 0x16a4186831b05ea 0x189c3158a6d15e2 0x143401385eb12b2 0xd243d981850c6a) (w 0x25c13480ab07b2 0x46442d87db003a 0x1e5c02987f500e6 0x12c441a88d30752)) (q (w 0x212c03a811d0002 0x14c3fa807311ae 0x8c41a884b0232 0xe400080430962) (w 0x46446b402380a2 0x12c44178073107a 0x19ca013c001107e 0x2b4410866d0176))) (q (q (w 0x9a403383c90c6e 0x15cc039802710ea 0x210441e8843003a 0x441f84b1105e) (w 0x9c40887ee804f 0xe40288023107e 0x14544b74023803a 0x66c32540278b52)) (q (w 0x18a42748856805f 0xcac0cf830d132e 0x150408786c503d6 0x244039857504d2) (w 0xad42f087f303fe 0x4642578833003a 0x8c25684a71092 0xb5c0d740398002)))) (q (q (q (w 0x9a40f58499033e 0x1fcc0ff80730aea 0x212408c84af1066 0x12b400e8039094e) (w 0x7462a80010046 0x1b0c2e3897c8073 0x177c1758327171e 0x185446b40438232)) (q (w 0x214c0cf80610ade 0x1462b081f503f6 0x171c14f880d1531 0x223c44382b104ea) (w 0x1852029c66f0cda 0x17642980598ade 0x1cc40cf81bb0d86 0x4d4030806503fa))) (q (q (w 0x1402881c700a6 0x12bc4198855003a 0x129c42481190bbe 0x401184ad05d6) (w 0x1e52028c0390792 0x14e16b82eb03c6 0x1cac0cc875d1019 0x162430a85490e0a)) (q (w 0x214c29e836f0ade 0x67c0dd8c3b085e 0x12bc41986ab17ae 0x14c25388490232) (w 0x425680390792 0x1cc2033c01d0046 0x14361866f05e6 0x67c0dd805c80e3))))) (q (q (q (q (w 0x8a4043805080bb 0x2e0c5298175185e 0xc4c038805d126a 0x1e540968043181a) (w 0x20cc42a87d700ce 0x129c4248119095e 0xe41e4891d00a6 0x740118001095a)) (q (w 0x1de452b80768087 0x40c07d8583032e 0x74029804301be 0x212408c84af1066) (w 0x401184ad094e 0x1fca021c0390792 0x12bc41980430caa 0x12b425388490232))) (q (q (w 0x7aa028c0010046 0x14416b82a3033e 0x9a434f87950202 0x10c3f980730aea) (w 0x4642578833003a 0x8c25684a71092 0x10e01c83c90002 0x15d4039811903d5)) (q (w 0x26402d405184d2 0x16ac42b814309c6 0x15a42b3840b136e 0x1764598830b038e) (w 0x1440cf82a10baa 0x2442f087d705ae 0x1e54080826900e6 0x10c15a87f30d3e)))) (q (q (q (w 0x212408c84af1066 0x12b401c83c9094e 0x55400e80230002 0x10c15a87f300e6) (w 0x129c41988490232 0x7401184ad095e 0x68c5d740238002 0x46c098403984c6)) (q (w 0x1c840a189f9042e 0x1fec08985290f46 0x46400e80730fee 0x27e441c4043884e) (w 0x464021813500a3 0x15fc2d5801d0aa2 0x424184b30e9a 0x10e1c580230a3e))) (q (q (w 0x1e417482650df1 0x109c02881310e16 0x11fc029c1190906 0x1784011851f0966) (w 0x120c1c580010086 0x15d42ee405b803a 0x30fc0cf805b0ff6 0x11fc3a681010232)) (q (w 0x12cc00e80430bc2 0x8c28f80010906 0x25ec48740438716 0x154201cc5750072) (w 0x8a02dc47f0bc2 0x55a021c043008a 0x7945fd405d800a 0x18c401382ff0f9a)))))) (q (q (q (q (q (w 0x129c3f7805d0ff6 0x400e87f10fee 0x48406440678046 0x8c00e806700e3) (w 0x74c01040778086 0x12ca010cb39067e 0x1fe080855916a2 0x1fc045c5ab17ad)) (q (w 0x1edc3da805c80ff 0x95c32183150f5a 0x41c091804f03f6 0x12cc31886211476) (w 0x22c06f81010ab2 0x17442ec85d70abe 0xe2c28f800100fe 0x1dc00e891d056a))) (q (q (w 0x84259404f8046 0x7408080fd01ee 0x22e011851f0002 0x15bc29386150e2d) (w 0x214442584f3084e 0xb5c17f83990c5e 0xa74107819f1676 0x22c5eb89351276)) (q (w 0x13c59c85d10bb2 0x10c1c580230002 0x10e03b801d056a 0x42a0807f1689) (w 0xad41c580230a3e 0x10e0218077003a 0x4c3db80590f65 0x1b0c362831d0446)))) (q (q (q (w 0xbfc50d832700c2 0x67c0e8824b05ae 0x176449a8bd7053a 0x188c5a28b390116) (w 0x8c00e82b5123a 0x4e021830d0716 0x12cc24180c900cd 0x8c28f8001003a)) (q (w 0x1fea027c0130716 0x2b44461807300a6 0x2d1402784a700b6 0xc340118001003a) (w 0x52029c0130086 0x3418d89b7015e 0x2b442d4808900b3 0x117c253810100b6))) (q (q (w 0x8c0008005009e 0x94c17a80130716 0x13e006801d0086 0xf4423483f302bd) (w 0xc7c13f82cf16a6 0x129c080863d00b2 0xbd4009838b0002 0x1504006801d04a6)) (q (w 0x10c31285a9009e 0x224c033404f80a6 0x10c2d28013061a 0x13c259848300a6) (w 0xe2c011851f0002 0x13d412d879c8027 0xbdc20f81ff0bd2 0x109c2ba83970fc2))))) (q (q (q (q (w 0x12cc22f801d000a 0x1f7c1c5851f0002 0x19cc37586e300e6 0x27e439086750d92) (w 0x8c08c80130e16 0x1fdc00288de8087 0x27e439086750d92 0x221c30d8411026a)) (q (w 0x1e1c08c8023000a 0x1042027c68d0026 0x19b444b813501c2 0x4640028a4f009e) (w 0x13e00987870fee 0x23b431884911181 0x27cc09c87f501ea 0x964279838f0726))) (q (q (w 0x19a42e585cd1142 0x18e448289cf0d0a 0x4d456680e100ca 0x27e443a8883112e) (w 0x1c5c38a86cb0d7a 0x2d34027841f0e42 0x10c3dd8787082e 0x4c00285df0232)) (q (w 0x8c28f80010966 0x4843f840438716 0x740218ad1009f 0x120c03840438046) (w 0x14e011801d0086 0x119c02b834104e5 0x234c37581371696 0x1c8438b871b13f2)))) (q (q (q (w 0x147c00e842712be 0x1e1c07580230906 0x129c02987ef0026 0x282021c0010086) (w 0xad400081bb0d6e 0x12c4254053803a 0x25da02bc8510f26 0xe2c02588471302)) (q (w 0x174420404b884e 0x129c025885b10be 0x3154022805300ae 0x8c009801d0086) (w 0x1e6402e404b8002 0x129c02587910f3a 0x3154022805300ae 0x8c009801d0086))) (q (q (w 0x3245a040138002 0x8c000801d15a2 0x12ac41d40438026 0x220c4ab404b843a) (w 0x15e3b0875513f2 0x1e402b8ac90139 0x111c11c8a910a7e 0x120c01185fd000a)) (q (w 0x4c0be81190bbe 0x15e08c85df0046 0x12bc41b816b0fd9 0x4c000805708be) (w 0x11408c85df0046 0x129c41840578046 0x221c55b4059895e 0x292c52287c70f56)))))))) (q (q (q (w 0x2a7406f81231492 0xe1c2d58621181a 0x23fc0cb802103a6 0x12cc48e82b510da) (w 0x17f40298a170a3e 0x15c02c882f003a 0x16e01180010026 0x1d841cc86cb17b5)) (q (w 0x18242d5842f0bf2 0x16c16b82f505f6 0x3428f84b3142e 0x4c02b80590046) (w 0x742fe80530002 0xeac620877680b7 0x26f40e8842f0856 0x17600682d705ea))) (q (q (w 0x1ebc06f83151419 0x6d41268143181a 0x184c47483810ad6 0x21b447f819703a6) (w 0x20f4425858900ba 0x34011805b0956 0x4c02b8059056a 0x742fe80530002)) (w 0xb7 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1769524),(2,67),(3,1805979735667294212),(6,163),(7,119860593524869),(9,598068),(10,14631420108),(11,391859901523525685),(12,119860593524883),(13,702641815212294172),(14,1474612),(16,8781618545924162748513),(17,786484),(19,140754468659407),(20,63145226128563981818507196204159959112),(21,128450877253388956818538501),(22,92915242819637),(23,123624508396763743861063702),(25,98967322140813),(26,125908511432872),(28,3984951627468991995945),(29,15369609380),(31,102769025321353052179496980),(33,125355600560180),(34,11342192727),(35,130870832190785069857062965),(37,1135026417337073736),(38,963856090553565245),(39,8449572648444718923849),(40,18858385481),(41,138553834414132),(43,8389320756),(44,119311306506312),(45,92919269662772),(55,14362591255),(58,16979255381),(62,62870636635070971340005509),(66,1017932276532019335),(67,1630375),(71,2535563674273374221067068362604561),(73,109411205955716),(81,131401304367238),(82,131402243891334),(83,972891332455571592),(84,77380587498728999716487330),(92,16980385999),(98,309517048606306346713332465668),(99,9224389968032534266011),(101,11843260102017540235293),(102,124824616366432827151122451),(103,564567761267083848147019251844),(108,12081062043),(115,963880283500675144),(121,37783433354946639397535773),(127,7969952822025367298181),(130,8080646798915438805127),(134,454911394677334035),(137,6510272543),(143,1396163716596441095),(144,125900591538217),(147,14362591383),(157,10404391531424638009371),(158,124809201172684),(163,66497856896835771314626700),(165,436900845800882217),(172,9335065932723589333078),(179,1013432526067826774),(180,140752388317374),(192,41542959242559109102093277577377661070),(196,14647975842557651656708),(199,16913375373),(200,118211258949768),(202,139100301221941),(203,9798992004),(204,1540298698364862486),(208,51509734987502575367690101888523583492),(216,51177306242105847302383458256748167174),(217,125908511170695),(225,810742502202318980),(230,972895727884951684),(231,118207298977924),(235,3984951636814840897541),(240,517249969381982002508687944186045084901422),(242,16980222140),(255,9335079439123485098071),(260,1819630179707600959),(265,3557007382),(266,102266259734690),(268,1445713761012473900),(269,1387137825576951828),(270,138552828133500),(273,3449113),(274,1207024624592855044),(279,1139534415548137631),(281,69219341880469543971930260),(282,238718270457430036),(284,68727396065302),(285,1657381842846081063),(286,990909030104375492),(292,14020912673430744506413),(296,14430150840),(298,116560313417749),(301,96717976684280812919078941),(303,51177813401379026006069153740953370628),(304,4612154417530397818888),(309,169882935984181),(322,102266662445202),(338,9335043411423897338013),(339,8154433775210881163462),(342,8818561598410118725766),(349,76170776203873085201645700),(353,1270082716897075218),(354,1139534965237276859),(356,76171071383303461140668564),(364,272379453551059888391535853588),(366,16980418765),(368,1139536613900509331),(377,153936527015943),(379,1657383493724545097),(382,1139514621721690274),(384,1139514621251829917),(385,5132016674573996467982646822371460),(386,68311171771734023971553416),(387,138551150149788),(395,6490680590218210865775342847918111),(396,68623545455525960599561125613449682988),(397,105014904504479),(402,39715331605486878593283987273449267332),(404,563005482919755793),(407,69218973089725800596840617),(409,69218973071693807485075592),(410,222122824515644),(412,887298196832829572),(417,153940821983252),(423,8338901217047823581319),(424,11953868503918762827780),(428,76472897005353140395344005),(431,1878100008579719250),(434,1031444175261311109),(438,1026937276964839556),(442,1468216364308684806),(444,495455338007855152),(449,118211795869855),(462,8338856175002692501651),(463,3837283095438648590344),(464,1135033014676004997),(473,125908779679891),(479,8449626694393858932872),(481,76170776262433075033899176),(484,16912449632),(485,932334193106534532),(487,9298190447426719940705),(488,8818561597860631429255),(491,118210990473352),(493,15680763840298999947272),(494,34088887427101),(496,113812943659153),(502,1878126947084181564),(505,15369609357),(506,9224371956382870790301),(511,18790817799),(512,4103484136126525053443514676682186144065396780),(515,126035128867289459990233148),(516,567042734651289897722386210948),(518,391847256468660244),(519,1017932277471658191),(520,1787969188669833225),(521,1387164214594281513),(530,1031445825401086130),(540,990910679572783251),(541,1031434828002959497),(544,1769950940997263366),(570,563005485268672565),(578,563005484463366197),(579,623990696467656933066393690153),(581,1540282755446259734),(585,563014828164374550),(591,963869286773473301),(593,1824004582758588422),(606,972895731106521238),(608,11953868503918762827785),(612,1603336998251765833),(623,11363757328498919055401),(627,9335047913376740253780),(629,1017861350246203412),(630,1135030266232471708),(635,114861087508177387602190381),(641,262472003637517751443241058334),(645,454916894383218708),(648,1017931176953036934),(654,1008928926440464542),(661,9445750901312410894495),(662,1017935026518900883),(663,120411020517577),(669,1139528367697264668),(671,1024045),(679,8449626722434090123464),(681,8707894651365021622478),(683,8449626711987857039533),(688,15369552038),(694,3726481021160122384392),(704,102266125492391),(714,201218077605934),(719,138554371768524),(720,139103523274924),(721,138554371571884),(727,8412278300897062854697),(728,153937466695697),(731,120960709206212),(732,986407079945412756),(743,1843413),(762,8449626698242686558376),(771,14020088513049668460604),(774,16980492510),(790,1008924522353262664),(796,1751936540138848260),(799,20871036948),(800,563005482919698473),(802,1769972931565568044),(803,1823994134176776196),(804,3210102802481169088534),(807,940942028867007175288410251300),(808,1878059875465732132),(809,235850948968468),(811,131404123177122),(812,3984965138267136032816),(813,14942340130748496445506),(815,3505205672211856277508),(817,3318029),(820,93702598237101348761026566),(821,7969952822025702842501),(826,3514649),(827,279256165802983460),(830,3318043),(832,3514653),(833,18791702665),(838,3252519),(842,1914090322020401200),(843,3481897),(848,194069506990109),(849,1711436586065690677),(862,3547447),(869,3547457),(870,1135017067729715261),(873,9482648889763808460966),(876,7969916788280210366600),(882,262463237744544753136515039236),(885,3481969),(886,14906410421716085211177),(889,954843394345042004),(893,140754468847806),(916,563005482785480745),(917,3481957),(924,4095654608808867905580),(931,1860051524471373874),(933,76170776262437474691252356),(937,125908376952965),(940,9445872513899271258316),(947,981897982156251301),(952,983027758704023976658423955460),(953,4353868490694839287830),(975,47832782774303),(988,11363649242107861958661),(990,30225949719762040749342724),(993,98966516506685),(995,109961766567999),(1006,8744729581171271827592),(1012,3579091735399239286804),(1020,93700052955779770383769672),(1023,3210062260738069921812),(1030,1711436586065633340),(1033,14496890933),(1034,175930249560117),(1038,169880385658933),(1041,32039670540121858879045636),(1042,981901280825409620),(1046,1387177408264028196),(1058,1026940575633997924),(1063,981902380337037398),(1067,1008926177124515936),(1070,12819210398),(1075,153935184723973),(1077,562984041838952484),(1082,3416421),(1086,1540284404713701407),(1087,169330495422517),(1089,3383639),(1091,3383607),(1092,2547993),(1093,531458844447129620),(1095,3416445),(1096,563009333559369788),(1099,18791194644),(1101,462801633311871894194208710472142482882564),(1102,382851051860410397),(1105,3726571094801937383446),(1106,1396180759832076310),(1112,1387177408264028189),(1114,16980476124),(1115,1126025815756857522),(1118,5839167541),(1119,8338892204900095426694),(1120,1153060607727730850),(1123,2072792),(1125,3121461),(1126,881445952805698026144964837385),(1129,3416405),(1130,8707894651362471149736),(1132,124259243991206),(1133,3514721),(1134,163424105150060710331508899844),(1136,65969227129989470451483837211693359125),(1137,3449173),(1141,5570371591),(1142,1876175),(1145,1445720355733127206),(1146,15368822853),(1148,7379089489385478332457),(1150,262470492037476332793191841836),(1154,122414069741461539915972614),(1156,3416373),(1157,15167725703),(1160,153936527155207),(1161,2878016373708751700007),(1163,436895898468384788),(1164,3514709),(1165,65289410579971019784634500),(1166,17181352105),(1167,9335052421375286984858),(1168,1031444175731146949),(1169,1819512527466643500),(1174,1017935026519163058),(1177,563017027187785757),(1182,270245118056062996),(1183,21475328041),(1188,270243467983314966),(1190,21475328017),(1191,1715904446934171684),(1197,169328817643540),(1198,209460992057364),(1202,14496989352),(1204,175930249445405),(1208,124258102870150),(1209,1540278906820042759),(1210,1135033015347019972),(1215,9445732860525622345887),(1216,9298185943824139460677),(1217,1860051520645808150),(1220,169328817643556),(1223,27918082128),(1224,14430052536),(1226,1139536614974398665),(1228,1396180759832076326),(1230,46733807763476),(1235,95668787273862),(1237,13893157030),(1239,3514711),(1241,563017030878871612),(1243,120410818732189),(1244,13134644785966536491044),(1245,23623114769),(1246,563009333559427132),(1247,218257487486980),(1250,120411020517574),(1251,15053020599039849799746),(1256,279256165802983444),(1257,169876023050248),(1260,141302211068070),(1263,138000387637410),(1265,563017030878797872),(1268,56826890384325049247278468474989518852),(1269,139103590260905),(1276,3547417),(1280,69219341839917903522734100),(1281,186925231808532),(1282,562996686692458516),(1284,8389304373),(1290,8191196629828961018006),(1291,1026930674592751688),(1292,122060220833942),(1297,1157556511042060466),(1298,28790497353),(1299,1783483730447679532),(1305,169330495365156),(1307,3547445),(1320,486445940870873136),(1321,1949922),(1326,102266997989525),(1329,2531609),(1333,972895731106570441),(1341,1139536614974136484),(1351,19948973304261589440970756),(1354,14295834808),(1357,68916741666351189388239046),(1365,9445872493553876459677),(1366,23623114829),(1374,208924121587772),(1378,67707815819711113755492488),(1381,208915598377019),(1390,153937332477957),(1393,1622179),(1394,1135029716073283614),(1396,130857253396681),(1399,108312969494662),(1407,382840057213919282),(1409,186923084324932),(1417,68916741670855888258367620),(1420,59380608016401),(1427,1004420928631373854),(1428,11363649242107862130708),(1429,208915598770267),(1431,16980476092),(1434,16980361406),(1436,15973761121),(1438,15839568068),(1439,1000366776902965966664303591468),(1441,7969952817077363474565),(1442,15973785697),(1443,118211460276420),(1445,1531279404348022804),(1447,563003284903239740),(1449,137454323122354),(1450,20736819220),(1451,68726255165481),(1452,990910679573217413),(1456,1387155418031472669),(1457,32038969473756369778688004),(1460,15168299209),(1461,170430141284405),(1466,140754468331679),(1471,122060220833927),(1472,972895731106570390),(1475,972894631594926228),(1477,1139536614974202029),(1479,531458844917121046),(1480,129757741858853),(1482,1843416),(1485,1843415),(1486,16040845528),(1496,15369535652),(1513,1711436585125765173),(1516,32038674249289998237229062),(1525,59847953106111429574983815),(1526,1783483730447704105),(1529,222108462866476),(1544,76472823227379098217324640),(1549,981897982155915292),(1551,9445872502354264948909),(1552,77380587633858429484122274),(1565,1851567),(1569,1135033015346757796),(1578,16980025513),(1584,1017931176953036937),(1589,1017915781911224482),(1590,981897982156275784),(1594,810742502202318983),(1599,29058646064),(1602,549697972062271710891632468118)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1561417 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x106c4fc88e3007d 0x26f43b0875b0846 0x3ac2c4803f8c12 0x21344258793009a) (w 0x3ac01f404d907a 0x1e3c50b882f0d9a 0x16c02684ab106e 0x16401185fd00a6)) (q (w 0xfe000801300ae 0x1b34026c0cb12d1 0x1fb43c7882f04d2 0xfc02185430bfa) (w 0x4009805700b2 0x9a4175804c80a7 0x12ac41e87930fe2 0x4009805900a6))) (q (q (w 0x15c01f80430a86 0x21342558836809b 0xffc56e882280a7 0x1b1444782230052) (w 0x196c5f9832b0d86 0x1a5438d4029800a 0x16e55684230b1a 0xa45f98c7f0e01)) (q (w 0x9a429f805b0cb6 0x16942a180050fda 0x8c01f8043168a 0x4009805700a6) (w 0x2ab418b850280bb 0x1b2c38b82690a4a 0x8c002870111a6 0x12ac3f8801300a6)))) (q (q (q (w 0x15c01f800100ba 0x14fc02d802880c3 0x12ac3f8806104d2 0x2d142d2854300ba) (w 0x14c011803f0086 0xa6000801300ae 0x16e3f684ab0fe1 0x4c02b803f07fe)) (q (w 0x226a02ec0010cde 0x18623180e501de 0x1bb4323810b0261 0xae432b4067800a) (w 0x19c034802a80e3 0x26ec3768663011a 0x1bb4251819f077a 0x15541a081bf00e2))) (q (q (w 0x2cac2c3858f167a 0x18437e89190ebe 0x1b0c337871700ba 0x150c006801d000a) (w 0x8c0218b450a82 0x16c029804d0292 0x40098057007e 0xae0148449077a)) (q (w 0x223c58188f51655 0x10c014802b11a6 0x23ca014c057007e 0x1b9449186ed0626) (w 0x23ac2518071000a 0x17342df844b01de 0xd040df846108ce 0x161c2c78b3d0aaa))))) (q (q (q (q (w 0x1504006801d000a 0x4c02d8053168a 0x15c01f804311a6 0x65a015c0010046) (w 0x7040c783f1028e 0x25d42ab8215007a 0x16ac3de8bb1167a 0x37c07280ef0682)) (q (w 0x18042e2846308c2 0x223c1f682d70056 0x34009801d11a6 0x2d142a085430bfa) (w 0x8c02b803f0086 0x263c01483bb009a 0xa601180290836 0x16441784ab1079))) (q (q (w 0x402b80290057 0xb1463640298026 0x16ac17e821503ca 0x15045a28b8b11da) (w 0x34011801d0086 0xa422f804b00ea 0x315400084ab0026 0xa422f804b003a)) (q (w 0x12a01fc0010026 0x4c014845f0c62 0x9fc212404d8002 0x16ac0548215002a) (w 0x2d145c5899511da 0x13448e80430a82 0x12c03a803f1062 0x8c000801d08be)))) (q (q (q (w 0xfe014800d0026 0x1664412851312fd 0x96a021cb7511da 0x14ec4e3830d005e) (w 0x139c25a851302d2 0x108c20d83e1104a 0x15c458c8a510eea 0x2cbc2c380431082)) (q (w 0x2dd417e8c2103ca 0x1fbc42187ad04d2 0x3400e8005095e 0x44c08c85df0906) (w 0xfc0158023008a 0xbe2f880010026 0x30840f284d118d9 0x7fc5ba88ed05fa))) (q (q (w 0x17c401784b30f56 0x120c006851f003a 0xac01180450226 0x760008013007e) (w 0x211c011c4af1075 0xbc318801c805f 0x40098029007e 0x4e011804a8003)) (q (w 0x79429d84d50029 0xc3457f82d705c6 0x413b8b351182 0x5200ec631001a) (w 0x18c40f28619097e 0x1a8429240238be2 0x13cc01183010a76 0x42d585a9003a)))))) (q (q (q (q (q (w 0x146c42e401d801a 0x2bfc16b80230b42 0x2d1437d860d061a 0x18c40008277003a) (w 0x1f1c16b8afe803b 0x413b85190046 0x31b2014c631004e 0xb8c0f2878f09aa)) (q (w 0x23041868aff05ae 0x12ac0138029166a 0xac02c8277003a 0x340008287032a) (w 0x12c4424401d8c62 0xa1c0ca85fd01ce 0x12a431640298002 0x762fe801d0052))) (q (q (w 0xf72014c3590605 0x3c45a5402f85c6 0x7442484ad107a 0x414381951096) (w 0x241419a403f91a6 0x1abc48486750d86 0xb8c0858115051e 0x1424f87930426)) (q (w 0x654426801d04ee 0x1d62021c001050e 0x2aac27288c10a3a 0x6543e984ad0086) (w 0x17c43188001050e 0x8bc03781308087 0x2e401f81590cde 0x20f425980f10a3e)))) (q (q (q (w 0x1f4c00e838b0086 0xfe0008287032a 0x22d4460859702cd 0xa1c0ca86370fa6) (w 0x741c584b30002 0x2e40ac4043807e 0xa1c0ca84b30086 0x10e00e838b0002)) (q (w 0x15840f68c75134d 0x102c2d685e50097 0x2ec442785990c22 0x11cc26884e1167a) (w 0x10c2568849168a 0xfc0008287032a 0x102c2d6804a809b 0x22fa025c001050e))) (q (q (w 0x14e2a080090ea6 0x8c2cb82c707a1 0x307c10a88b51182 0x17cc5a940578a82) (w 0x165c427405988a6 0x83c14280590aa6 0x7b4288801100ae 0x307c02580530386)) (q (w 0xa1c0ca87d30bca 0xe2c31885410002 0x12b44248b45003a 0xa1c0ca8043007e) (w 0xfa025c04d0002 0x654027405391da 0x8a027c001050e 0x31841824023858e))))) (q (q (q (q (w 0x247c02780230b02 0x14c427805901b2 0xec5d88a7b08d6 0x12b4424804d0096) (w 0x1f4c01f85410086 0xe2c0008287032a 0x27ac6354023803a 0x5201fc00d0a82)) (q (w 0xa1c01f82dd0052 0x129c00e838b0002 0x52014c5410046 0xa1c46a8597058a) (w 0xfe10585410002 0x8c01485410589 0xce422c82e08087 0x165c01d8b3d037a))) (q (q (w 0xfc0d98043002a 0x23b400680230052 0x219c53187b88053 0x30443ca403f80d6) (w 0xb5c17181e50c32 0x1aba021c5f10c62 0xd1c021887f0ca6 0xa4254801d10a6)) (q (w 0x3c40118631004e 0x3c428540438002 0x12e00e80430002 0x1ecc43f811116a9) (w 0x230430c851905ae 0x1aba026c0f10be2 0xb5c43f804f944a 0x2cd4186802e80a7)))) (q (q (q (w 0x211426a850f0f2e 0x12c026805303ca 0xa400e80010086 0x8c3188027001a) (w 0xbe039856c8053 0x1e44171804f051d 0x9dc14384e704aa 0x20fc3188027003a)) (q (w 0x8c25380290952 0xa943f740278002 0x44410987910296 0x18642798b2705ae) (w 0xa441f80271182 0x129c00686310be2 0x400e80230952 0x8e076803e803b))) (q (q (w 0x228a00ec01d118d 0x2ca2013c1150396 0x271400a402993a6 0xcbc21d83b7080a) (w 0x179c1be803515d2 0xfe078899c806b 0xfc41f802d1079 0x21c562818300de)) (q (w 0x31ac27683bf0466 0x31c06882830996 0xd041ad83b308b6 0xd400e8975002a) (w 0x294c310861f16d2 0xadc21d83330a82 0x179c00082870bc6 0x1f7459e4015801a))))))) (q (q (q (q (q (q (w 0xadc21d801506ae 0x562f38001050e 0x1e7a01ac2830739 0xf2442487b10f86) (w 0xfe00e8001050e 0x21443d787c31291 0x5e4037803f005a 0xc1c11b80b50162)) (q (w 0x36406880d70b72 0x288c4e283b7158a 0x7b40f881ef0b02 0x15a44b88621038e) (w 0x413b82870aca 0x442f185e7003a 0x232c304404388b6 0x12e3e185891162))) (q (q (w 0xa1c428884b0f26 0x214c0258794809b 0x16e402680450792 0xadc5298a2301a2) (w 0x740008277050e 0x16e2025c45b0bce 0xdf4025404f81f2 0x741b6859f0086)) (q (w 0xd400585e3002a 0x297429640438032 0x116c2f3823d08fa 0x20fc45e88488097) (w 0x15e504883c80a7 0x74000821d005a 0x23640f883d680b3 0x17602c805280b7)))) (q (q (q (w 0x414382b700b6 0xd4021804b00b7 0x2d6201ac5e70032 0x2021c453125a) (w 0x3c297804b80ba 0xadc00a805b06da 0x16e2f38001050e 0x11405b817b007d)) (q (w 0x158c21f804d03ee 0x294c00e800104ee 0xb3407f84bf006e 0x8f423e80d9050a) (w 0xd7402183b908a6 0x4a40498081001e 0xd400a837d0702 0x179c0008287056e))) (q (q (w 0x2d0c48d400f80b6 0x2b8c2b481d303e2 0xd415b805b001e 0x2da42f38001050e) (w 0x8fc0208bd8801f 0x28dc45281331652 0xb7c38686bd13f2 0x5c247864905da)) (q (w 0x177c08c80f1088e 0x212442a8853107e 0x15c000401784ee 0xada01ac01d043a) (w 0x41438053008a 0x215a01bc0350bce 0x27144124041938a 0x27e41a183b48087))))) (q (q (q (q (w 0x14843f487210682 0x100c020804301e2 0x2a6c08384f3082a 0xdc1be84bd0936) (w 0x3c2eb80150002 0x10e2b881e68083 0xdf453589c50279 0x74c2b5405b8bae)) (q (w 0x41438621056e 0x1761c085e70bc6 0x134c01f802d0099 0xfe00e800104ee) (w 0x214a030c9b91095 0x1cac03080451372 0x11ec06f82910d5a 0x2fac0fb819f007e))) (q (q (w 0xedc02f8ac50166 0x9dc15b81d300f6 0x16c2f3853d0bae 0x4141a08381002a) (w 0x4143813d0082 0x9ac458405f801e 0x11442987950b12 0xfd415b804d809a)) (q (w 0xa1c02e805f024e 0x174400e800104ee 0x54020805b0bce 0x13202ec00f027a) (w 0x13600e800104ee 0x13c026405f936e 0xfc23c8b590672 0x414382b700be)))) (q (q (q (w 0x67409e805d0bce 0x3c020805b0bae 0xb94194403f802a 0x4016884b0eee) (w 0x1de4136808e809f 0x13c424885510a6 0x29c201862f061a 0x16a42b581f1076e)) (q (w 0xf2c06182b703b2 0x6742e88001050e 0xdec00a805b0bce 0x175c02080ff007e) (w 0x74c4d54041801e 0x41438041056e 0xfe01f837b0bce 0x16c2f3804d056d))) (q (q (w 0xa1c007803f002a 0xb415b403f8002 0x16c01f83c910a2 0x4143800f0bce) (w 0xb4428400f803a 0x8f4153837d007f 0xd5400e83c90002 0x114401f4041801e)) (q (w 0x741e480010082 0x7c436988d8807f 0xfc10e837d0322 0x7400785e30bce) (w 0x264454a821c807f 0x4143803f056e 0xf945a3403f803a 0x642020c3550b6e)))))) (q (q (q (q (q (w 0x288a027c8d903e2 0x24c22a8b8701a2 0x178c0f880810ad2 0x12c1aa80851672) (w 0x16e00785e7009e 0xb94136858906f1 0x105421b802d0eee 0x12c1aa805b0772)) (q (w 0x459c85a5009e 0x12e2f3803f001e 0x13611e84e30099 0x3c00a83550082) (w 0x7c44ec4041807e 0x16e1be81910936 0x3c2eb8041006e 0x212a020c5e30bce))) (q (q (w 0x104027804b005a 0x3c00a80010bce 0x12e04186d88083 0x2424447824911f9) (w 0xde436185ed083a 0x1624136894d13c6 0x41728855000a 0x1742d28a5280bb)) (q (w 0x1de45c782390626 0x14c1aa82e50096 0x3c1ea800104ee 0x177c00a8853007e) (w 0x10602088490232 0x3c020804f0bcd 0x175c02d800e8083 0x12e02085e70bc6)))) (q (q (q (w 0x12c01b83550099 0x3c00a80410bae 0x204c000400f807e 0x28ca007cb95001e) (w 0x16bc4244015903a 0x4c25584b1002a 0x150c1c5801d001e 0x130200ac001034e)) (q (w 0x77c2a585490b22 0x1cac31c82b10d9e 0x1ab40318069110e 0x1459480290d4e) (w 0x2fca01bc1a704ee 0x181c1a8854d0b26 0x191c31c80c50d9e 0x1d845b5811f0562))) (q (q (w 0x1ab451b88870e56 0x69c13b80050d4e 0x3b42e284af1086 0x4642e4844f006e) (w 0x4c00a802b0bbe 0x41c5800f003a 0x740098277105a 0xe2c0078001034e)) (q (w 0x3b44f48042806f 0x1a5c4d7829101c6 0x1ad435c86bb1212 0x40d382770562) (w 0x177c25884af107e 0x3c00a802b0232 0x123201fc0370716 0x1a9c441848f0cbe))))) (q (q (q (q (w 0x72c2ef80c50826 0x3b403480288083 0xa408680408053 0x210c08c8037007e) (w 0x12bc13b80150056 0xe2c00e800f0026 0xb9420640158002 0x244c1ba86d50882)) (q (w 0x14247848d07f6 0xe2c00e800f0026 0xa608c85df0002 0x256c0d582df17b1) (w 0x8fc34584410522 0x1af451b8b6b0cd2 0x9dc00280290e1a 0xe2c00e800f0026))) (q (q (w 0x4642ef80150002 0xfe02287ee806f 0x12bc25880171412 0x7400780130956) (w 0x542a180010716 0xdc1af8704802f 0x177c00b80490052 0x5e00a8001050e)) (q (w 0x4c25584af00ad 0x41c5801d001e 0x234c07884628053 0xfe01f883e806f) (w 0x5c15886b5006e 0x9dc01485df0232 0x3c25784b10002 0x111c01f4017802a)))) (q (q (q (w 0x12c400a80170052 0x1fba00ac00f095e 0x12bc258883f00b2 0x4c504800f0956) (w 0x41c5801d001e 0x119c47a8600802f 0x1abc51b89190ec2 0x9dc500819f0522)) (q (w 0x54425854101e2 0x12ac00084af107a 0xe2c00e800f0026 0xfe5048000806f) (w 0xe2c00e800f0026 0x71c31f82b08083 0x413b83a50ac2 0x210401481190bbe))) (q (q (w 0x5400784af0082 0x2ec40cf82348087 0x46400082770086 0x12bc02088410052) (w 0x3212021c015001e 0x1eb427981830b56 0xa408c887d0916 0x20fc5a287910f9e)) (q (w 0x12bc02088410962 0xac2025c015001e 0x9dc35e8a3704be 0xc6c4ef8180809b) (w 0x1eb427980a30b56 0xdbc43e848b0096 0x2c004812912e2 0x76425582870386)))))))) (q (q (q (q (q (q (q (w 0x12c441f8b450f9e 0x1c3400a88410a82 0x38c076819f009a 0x12bc02088430086) (w 0x5c01485df0232 0xe2c00e800f0026 0x22dc0af404b8002 0x17dc00880c7050a)) (q (w 0xd5c1d2876712e2 0x8c41168b3d11da 0xa1c019804b0416 0x1e4400b81d90956) (w 0x12bc02088410a82 0x10c06f8015001e 0x17d405e40338002 0x16c43ba83c3031e))) (q (q (w 0x15415886bb0cea 0xebc2b08971038e 0xec2aa83ad074a 0x21042a080331762) (w 0xa42ef81190082 0x9dc143801703b2 0x7400784af0002 0x3a444b4015802a)) (q (w 0x5445886af0cea 0x74007801304ee 0xda00bc0010716 0x246400b883d1406) (w 0x5407488b10d5e 0x3c25784ab0026 0x7400082770716 0x19ec1618932801f)))) (q (q (q (w 0x42c08a801f000e 0x4c40a7814d0222 0x1abc33a8681026e 0x9dc00288b105de) (w 0x14a2003c00101d2 0x236c09b8467072a 0x3c41d86751232 0x1abc5b04013803a)) (q (w 0x9dc00388470026 0x4e00080e9003a 0x1abc33a80e9026d 0x7400983c91162) (w 0x266200ac00104ee 0x804160806d151e 0x198433c813f044a 0x4544df814d029e))) (q (q (w 0xbbc07480050222 0x1abc34086a7110e 0x3cc09882771162 0x1714224844b004a) (w 0x3a444e84670b7e 0x22c435789190cea 0x20f200bc00104ee 0x5400b883f1736)) (q (w 0x4e00e80130792 0x5600e800710a1 0x2dfc50c80d7039d 0x2d142f18a230c42) (w 0x129c00e85410742 0x2b9450c401788a2 0x410981070222 0x4c00a801d000e))))) (q (q (q (q (w 0x2c4c07c8020800f 0x4e22884a7001e 0x19ac5c083830249 0x1144253800b0012) (w 0x1fec5ce80128017 0x2c4c06780df005e 0x1f94000827710be 0x129c00e800f1076)) (q (w 0x4e00b800b08a2 0x150400ac2831445 0x16a41b24017968a 0x168c1df8563138a) (w 0x2ec401d85550062 0x109c48b401f837a 0x3c41d898101e2 0x744238001003a))) (q (q (w 0x5c10a40218026 0x2bbc0db845912fe 0x30ec0d98b3d0aaa 0x166c3a540178a82) (w 0x60c50a807d042a 0xb6412b826d0efe 0x1edc57280170b0e 0x3c43f281070222)) (q (w 0x23b42a783cf1876 0x211c5a285a50002 0x3c2a0883b10c2 0x147c0108013003a) (w 0x5c0288130802f 0x1e74009884701e2 0x3c00e80011076 0x6200bc03f0027)))) (q (q (q (w 0x65c204843909c6 0x154c1f885b68033 0x6c20489211836 0x1d4c207800d0032) (w 0x6cc2a084a708a2 0x288c1418c6a8037 0x862a0874b0b36 0x15540db80150429)) (q (w 0x3c37984590042 0x15042d587cf0366 0x178c00f8015803a 0x20ba00fc541003a) (w 0x6f42aa85871122 0x3c2a0800105ca 0x2f40c180a48043 0x9b40f987750182))) (q (q (w 0xde401d83e704ae 0x161c3a5818f084e 0x2d142d28541003a 0x960d9800f105e) (w 0xc5424a852b0f59 0x6dc0f686770ac2 0x17940128555033e 0x1e4400f8021002a)) (q (w 0x5c13b801b0f9e 0x1504009800105ca 0x4843f74015968a 0xadc2f382510056) (w 0x5c0008287002a 0x9845b14015800e 0x69c320802701c6 0x140398573005e)))))) (q (q (q (q (q (w 0x193a00fc2770046 0x1ab451b872b0ec2 0x19a2010c2e5051a 0x1d1435e89f905e6) (w 0x16f431785a50b66 0x38c20840258bd6 0x1d844fc8131026a 0x1a344df8025101a)) (q (w 0x162401081ab144e 0xc5459384270ade 0x14186830f0626 0x7c13b802305ca) (w 0x40078843105e 0x2f4c5958400803f 0x16245a786590a4e 0x1b0c44782e5084e))) (q (q (w 0x1b2446d86c70dd6 0x20bc4218005102a 0x9dc43581ab001e 0x3c417856f0002) (w 0x73200fc841003e 0x11d400040258016 0x1ecc0128796804f 0x1f1a014c00d094e)) (q (w 0xa4013878f004a 0x4c0078315001a 0x16243cb4025894e 0x223c589800b0c12) (w 0x20544e886c301be 0x7c2538451004a 0x9dc00b82e5002a 0x40038013001e)))) (q (q (q (w 0x3c24288328027 0x741e4800110a6 0x37c49e87b0802b 0x11440058b13039a) (w 0xb9400a883f094e 0x9dc5cd87d70f2a 0x400e83c9001e 0x6c1a78018802b)) (q (w 0x150425384510016 0x20fc0788a048017 0x1f5c00a88ed0016 0xf2400082e50f2a) (w 0x1c0098b9b003a 0x4e2e780350017 0x26cc43585871721 0x253c351401585ca))) (q (q (w 0x154c01d8587033e 0xc543d789b7109e 0x1c3c98277002a 0x282441e82e50a82) (w 0x74005885111da 0x1a0c16440158002 0x1ddc33a81830182 0xa3412b826d0d5e)) (q (w 0x138c2c3819f06f2 0x213c2a9803b07e6 0x1e4c13b8287136e 0x282441e82e5000e) (w 0x109c2a088ed0a9e 0x744288b450b4a 0x212400788310002 0x1eba003c00b0026))))) (q (q (q (q (w 0x16f4003806f0926 0x744288001002a 0x257430140078016 0x19b40248982802b) (w 0x4540328135073e 0x413b8772802f 0x3c41880131092 0x2f4c59f40198016)) (q (w 0x242444786eb0492 0x6e2c486b50d72 0x1c8400fc6cb0411 0x91c2ca83fd0a4e) (w 0x144df8733084e 0x1d12012c58903ae 0x266401285b3003e 0x6408586470036))) (q (q (w 0x16240eb884d000a 0x15bc00b801d10a2 0x212421380071096 0x3c00588310026) (w 0x11a00cc00104ee 0x1d1400c884d047e 0x162439d888f17a6 0x214400080071096)) (q (w 0x2f6200fc01d0016 0x2f4c00f8a270312 0x27e451b888f0492 0x213400287450e76) (w 0x74428858903ae 0x1c425856f002e 0x20c40098849084e 0x413b800f0016)))) (q (q (q (w 0x23845f6401f8032 0x9dc002802f0072 0x2a3c071821a804b 0x5c002802517b2) (w 0x256a014c2770ade 0xa416f841311ba 0x15bc00b8589000a 0x945ec402984ee)) (q (w 0x1cac3b08bd309ee 0x162401486ad146e 0x9613b856f002e 0x13dc29383fd0e71) (w 0x21d444788db17a6 0x8ec01286b50d76 0x6400f85b30b76 0x75c2b78427109a))) (q (q (w 0x212c00e88510b12 0x4c4248001000e 0x4e007800b1062 0x27e451384110269) (w 0xc4c18782a901c6 0x26cc00a81ab0ec2 0x16f417280210d46 0x212c2b785890026)) (q (w 0x20c4428884d000e 0x413b80050016 0x19ba003c00f003a 0xbb416f86e50ca2) (w 0x1ca4451810d026a 0x4640028073034e 0x2e13b80230ade 0x2a3a009c2e50001))))))) (q (q (q (q (q (w 0x1af44fc82b11222 0x2af400a876101c6 0x142be82030026 0x4642ef801d04ee) (w 0x101a00cc0070002 0x19a435a801b072a 0x19422086470d16 0x162400281350262)) (q (w 0x7e13b80230ade 0xd142e285ed0631 0x223c2038249101a 0x14337866d1212) (w 0x7a010c56f0b12 0x177c010813101c6 0x2f6200fc00b0232 0x19b444382b1047e))) (q (q (w 0xc071888b0262 0x10640f0400384ee 0x25cc00b81990992 0x8fc5958a8f06e6) (w 0x221c4418b6b0562 0x19bc3368875111e 0x162408c85df000a 0x2c13b80230ade)) (q (w 0x6c43a88cc802f 0x191c34586690d6a 0x4c403282890882 0xb7c0018017026a) (w 0x2c00c801f05da 0x142b78023004e 0x1c08c85df04ee 0x1fe2001c5890002)))) (q (q (q (w 0x20bc07888971112 0x1c00780010b9e 0x5e02280068017 0xc005800f1066) (w 0x6c5ab87ec8037 0xe00780010006 0x414384ad12c9 0xb9410c893e8037)) (q (w 0x15842058324803f 0x2415d820b050a 0x440008287003a 0x1c241800f055a) (w 0x85c00f40118a82 0x2d1415680090576 0x23e4417801b1066 0x74000828703b2))) (q (q (w 0x150441b80070906 0x26001800f106a 0x1fb400580451065 0x26003800f0012) (w 0x2d1400881c70ee5 0x282400b87f50fde 0x4642ef800104ee 0x2e00380090006)) (q (w 0x6c3f780f109d5 0x9dc3fa87f30a82 0x191200bc0070002 0x24244ad807105da) (w 0x1a2c22081310cde 0xf44858669077e 0x71c11f85110ace 0x9dc0028b6b0562))))) (q (q (q (q (w 0x177c241800f0002 0x7e2a080070232 0x262410b819f1885 0x19407180130362) (w 0x242433a81350262 0x1400f86b50d76 0x3408c801d04ee 0x2c00b80070012)) (q (w 0x362a080010006 0x6400980ed0029 0x4e00085770afa 0x560988a6312b5) (w 0x5407885cf1081 0xb9400381190002 0x2c009800d10a6 0xe00480030002))) (q (q (w 0x113c06681650275 0x1ffc0d281a10ee2 0x289c49188e10cfa 0x7245b58883000a) (w 0x4642ef88870562 0x6c421400584ee 0xbdc3a38855088e 0x1c2ef800104ee)) (q (w 0x1416f8aca8017 0x1bac45884df0016 0x19b43398909111e 0x1cc2ba81350cde) (w 0x9dc004800303b2 0xe00080070232 0x71c15883db0d71 0x9dc0ec80730022)))) (q (q (w 0x20ec08c85df0002 0x1c241821d001e 0x7400183c9168a 0x1401687fa800b) (w 0xc1e480070002 0x1141e44005803a 0x26003801d0006 0x15bc00484870ff5)) (w 0xf2441d800510be 0x3c00e80010006 0x70906 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2187 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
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
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  intro h12 h16 h27 h28 h32 h44 h46 h56 h58 h64 h115 h116 h122 h124 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u51 := (R u115 Z2594 115)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u127 (R u124 (R u121 Z3026 121) 124) 127)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1561417 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4038,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1050 21),(R u101 Z1985 101),(R (R (R Z3179 u46 46) u58 58) u64 64)⟩,⟨Z183,(R u121 Z1271 121),(R Z2169 u122 122),Z3456⟩,⟨Z504,Z1546,(R Z2406 u63 63),Z3715⟩,⟨Z776,(R u115 Z1801 115),(R u101 (R u85 Z2742 85) 101),Z3940⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4087,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1083 21),(R u56 Z2023 56),(R u127 Z3245 127)⟩,⟨Z335,(R Z1339 u122 122),(R Z2221 u123 123),Z3522⟩,⟨Z551,(R u32 Z1608 32),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3764⟩,⟨Z894,(R Z1844 u44 44),(R Z2802 u120 120),Z3962⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4116,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1141 21),(R Z2062 u120 120),Z3321⟩,⟨Z405,(R u21 Z1461 21),(R u101 Z2307 101),Z3614⟩,⟨Z645,Z1712,(R u121 (R u115 Z2516 115) 121),Z3830⟩,⟨Z929,(R u37 (R Z1888 u5 5) 37),(R u57 Z2922 57),Z3989⟩⟩,⟨⟨⟨Z141,Z4158,Z141,Z141⟩,(R u32 Z1193 32),(R (R (R Z2138 u44 44) u46 46) u58 58),Z3375⟩,⟨(R u12 Z460 12),(R u32 Z1511 32),Z2372,Z3654⟩,⟨Z723,Z1755,(R u115 Z2636 115),Z3879⟩,⟨Z1001,(R Z1931 u46 46),(R u124 Z3097 124),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4042,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1061 85),(R u101 Z1995 101),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨(R Z268 u5 5),Z1305,(R Z2191 u44 44),Z3495⟩,⟨(R u12 Z513 12),(R Z1550 u96 96),(R u127 Z2414 127),Z3721⟩,⟨(R (R Z828 u76 76) u96 96),Z1813,(R u56 Z2764 56),Z3944⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4093,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1104 85),(R u56 Z2030 56),(R u127 (R Z3259 u123 123) 127)⟩,⟨Z360,(R u27 Z1360 27),(R u124 Z2255 124),Z3564⟩,⟨(R (R Z562 u76 76) u91 91),(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),Z3778⟩,⟨Z899,Z1849,(R u127 (R u115 Z2849 115) 127),Z3968⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4124,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1156 85),(R u57 Z2070 57),Z3326⟩,⟨(R u1 Z417 1),(R u85 Z1481 85),(R u101 Z2320 101),Z3618⟩,⟨Z671,Z1727,(R Z2563 u58 58),Z3835⟩,⟨(R u27 Z941 27),(R u101 Z1892 101),(R u57 Z2926 57),Z3993⟩⟩,⟨⟨(R u12 Z155 12),(R u56 (R u32 Z1200 32) 56),Z2144,Z3415⟩,⟨(R u12 Z471 12),(R u32 Z1515 32),Z2376,Z3663⟩,⟨(R Z749 u16 16),Z1760,(R (R (R u115 Z2644 115) u116 116) u123 123),Z3899⟩,⟨(R Z1014 u28 28),(R u101 Z1935 101),(R u124 (R (R Z3103 u116 116) u123 123) 124),Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4079,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1068 85),(R u101 Z2000 101),Z3198⟩,⟨Z284,(R (R Z1312 u28 28) u58 58),(R Z2195 u44 44),Z3508⟩,⟨(R u27 (R u12 Z518 12) 27),(R u32 Z1556 32),Z2421,Z3752⟩,⟨(R u21 (R u1 Z842 1) 21),Z1825,Z2770,Z3950⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4104,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1109 85),Z2044,(R u127 (R u124 Z3291 124) 127)⟩,⟨Z383,(R (R u27 Z1365 27) u28 28),(R u124 Z2266 124),Z3570⟩,⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R u37 (R u1 Z1666 1) 37),Z2482,Z3820⟩,⟨Z906,(R Z1865 u116 116),(R u56 Z2872 56),Z3972⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4131,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1167 85),(R u121 Z2093 121),Z3333⟩,⟨(R u65 Z440 65),(R u85 Z1488 85),Z2361,Z3635⟩,⟨Z707,Z1734,Z2586,Z3866⟩,⟨(R u115 Z969 115),(R u101 Z1898 101),(R u121 Z2939 121),Z3997⟩⟩,⟨⟨Z160,Z1220,Z2152,Z3434⟩,⟨(R u12 Z475 12),Z1520,Z2381,Z3672⟩,⟨Z756,Z1770,(R u56 Z2660 56),Z3905⟩,⟨Z1023,(R u101 Z1939 101),(R u127 (R u121 Z3132 121) 127),Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4083,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1077 21),(R u56 Z2017 56),(R Z3207 u122 122)⟩,⟨Z293,Z1328,Z2214,Z3514⟩,⟨(R u27 (R u12 Z522 12) 27),(R u27 Z1565 27),(R u127 Z2427 127),Z3760⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1839 u44 44),Z2797,Z3955⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4109,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1129,Z2052,Z3317⟩,⟨Z400,Z1447,(R u37 Z2290 37),Z3577⟩,⟨Z622,(R u101 (R u65 Z1692 65) 101),Z2486,Z3825⟩,⟨Z923,(R Z1870 u116 116),(R (R u56 Z2884 56) u64 64),Z3981⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4139,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u32 Z1187 32),(R u121 Z2106 121),Z3339⟩,⟨(R u65 Z449 65),(R u32 Z1501 32),Z2368,Z3649⟩,⟨Z719,Z1751,(R Z2592 u122 122),Z3875⟩,⟨Z989,(R u37 Z1908 37),(R u121 Z2943 121),Z4001⟩⟩,⟨⟨Z174,(R u57 Z1245 57),(R Z2164 u122 122),Z3445⟩,⟨Z492,Z1536,Z2387,Z3708⟩,⟨Z772,Z1796,(R u37 (R u21 Z2716 21) 37),Z3909⟩,⟨(R Z1039 u116 116),(R u37 Z1960 37),(R u127 (R u121 Z3144 121) 127),Z4029⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4039,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1052 21),(R u101 Z1986 101),(R (R Z3180 u58 58) u64 64)⟩,⟨Z186,(R u121 Z1280 121),Z2170,Z3467⟩,⟨Z505,(R Z1547 u96 96),(R Z2408 u63 63),Z3716⟩,⟨Z805,(R u115 Z1808 115),(R u101 (R u85 Z2745 85) 101),Z3941⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4088,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1085 21),(R u56 Z2025 56),(R u127 Z3246 127)⟩,⟨(R Z349 u69 69),(R Z1340 u122 122),(R Z2222 u123 123),Z3524⟩,⟨Z556,(R u32 (R (R Z1627 u16 16) u28 28) 32),(R (R (R Z2457 u16 16) u44 44) u46 46),Z3774⟩,⟨Z896,Z1845,(R Z2803 u120 120),Z3963⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4118,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1142 21),(R Z2063 u120 120),Z3322⟩,⟨Z406,(R u21 Z1467 21),(R u101 Z2310 101),Z3615⟩,⟨Z647,Z1723,Z2541,Z3831⟩,⟨Z930,(R u101 Z1889 101),(R u57 Z2923 57),Z3990⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4159,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u56 Z1195 56),(R (R (R Z2140 u44 44) u46 46) u58 58),Z3378⟩,⟨(R u12 Z462 12),(R u32 Z1512 32),Z2373,Z3656⟩,⟨Z724,Z1756,(R u115 Z2639 115),Z3881⟩,⟨(R Z1010 u28 28),(R u101 Z1932 101),(R u124 (R (R (R Z3099 u116 116) u122 122) u123 123) 124),Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4044,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1062 85),(R u101 Z1996 101),Z3187⟩,⟨(R Z270 u5 5),(R Z1309 u28 28),(R Z2192 u44 44),Z3500⟩,⟨(R u27 (R u12 Z515 12) 27),(R Z1552 u96 96),(R u127 Z2416 127),Z3722⟩,⟨(R (R Z829 u76 76) u96 96),Z1818,(R u56 Z2765 56),Z3947⟩⟩,⟨⟨⟨Z61,Z4099,Z61,Z61⟩,(R u85 Z1106 85),(R u56 Z2031 56),(R u127 (R Z3260 u123 123) 127)⟩,⟨Z372,(R (R u27 Z1362 27) u28 28),(R u124 Z2257 124),Z3566⟩,⟨(R (R Z563 u76 76) u91 91),(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),Z2466,Z3780⟩,⟨Z901,Z1853,(R u127 (R u115 Z2850 115) 127),Z3969⟩⟩,⟨⟨⟨Z113,Z4125,Z113,Z113⟩,(R u85 Z1157 85),(R u57 Z2074 57),Z3327⟩,⟨(R u1 Z421 1),(R u85 Z1482 85),Z2325,Z3619⟩,⟨Z676,Z1728,(R Z2565 u58 58),Z3840⟩,⟨(R u27 Z944 27),(R u101 Z1894 101),(R u57 Z2927 57),Z3994⟩⟩,⟨⟨(R u12 Z156 12),(R u56 Z1201 56),Z2145,Z3417⟩,⟨(R u12 Z472 12),(R u32 Z1516 32),Z2377,Z3665⟩,⟨Z753,Z1761,(R (R (R u115 Z2645 115) u116 116) u123 123),Z3900⟩,⟨(R Z1015 u28 28),(R u101 Z1936 101),Z3105,Z4021⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4080,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1073 85),Z2009,Z3199⟩,⟨Z287,Z1316,Z2198,Z3509⟩,⟨(R u12 Z519 12),(R u32 (R u27 Z1558 27) 32),(R u127 Z2424 127),Z3756⟩,⟨(R u21 (R u1 Z847 1) 21),Z1828,Z2771,Z3951⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4105,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1111 85),Z2046,(R u127 Z3293 127)⟩,⟨Z389,(R (R u27 Z1366 27) u28 28),(R Z2271 u76 76),Z3572⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),(R u37 (R u1 Z1672 1) 37),Z2483,Z3821⟩,⟨Z908,(R Z1867 u116 116),(R (R u56 Z2880 56) u64 64),Z3973⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4133,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1170 85),(R u121 Z2096 121),Z3334⟩,⟨(R u65 Z441 65),(R u85 Z1490 85),Z2362,Z3641⟩,⟨Z712,Z1735,(R (R Z2588 u116 116) u122 122),Z3868⟩,⟨(R u115 Z972 115),(R u101 (R Z1904 u69 69) 101),(R u121 Z2940 121),Z3998⟩⟩,⟨⟨(R u12 Z161 12),(R (R Z1232 u96 96) u120 120),Z2154,Z3436⟩,⟨Z478,Z1525,Z2382,Z3675⟩,⟨Z761,Z1774,Z2663,Z3906⟩,⟨Z1029,(R u101 Z1941 101),(R u121 Z3137 121),Z4025⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4084,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1078 21),(R u56 Z2019 56),(R Z3209 u122 122)⟩,⟨Z300,(R Z1336 u122 122),(R Z2217 u123 123),Z3515⟩,⟨(R u27 Z528 27),(R u127 Z1595 127),(R u127 Z2428 127),Z3761⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z1840 u44 44),Z2798,Z3956⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4112,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1130 21),(R Z2058 u120 120),Z3318⟩,⟨Z401,(R u21 Z1449 21),(R u37 Z2291 37),Z3578⟩,⟨(R Z642 u5 5),(R u101 (R u65 Z1698 65) 101),Z2487,Z3827⟩,⟨Z924,(R u37 Z1873 37),(R (R u56 Z2885 56) u64 64),Z3982⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4142,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u56 Z1189 56),(R u121 Z2109 121),Z3340⟩,⟨(R u65 Z450 65),(R u32 Z1503 32),Z2369,Z3651⟩,⟨Z720,Z1752,(R (R Z2593 u116 116) u122 122),Z3876⟩,⟨Z992,(R u37 Z1911 37),(R u121 Z2944 121),Z4002⟩⟩,⟨⟨Z177,(R u57 (R u27 Z1248 27) 57),(R Z2166 u122 122),Z3446⟩,⟨Z495,Z1543,Z2389,Z3710⟩,⟨Z773,(R u115 Z1797 115),(R u37 (R u21 Z2719 21) 37),Z3910⟩,⟨(R Z1040 u116 116),(R u37 Z1969 37),(R u121 Z3150 121),Z4032⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4040,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1987 101),(R (R (R Z3181 u46 46) u58 58) u64 64)⟩,⟨(R Z188 u76 76),(R Z1282 u91 91),Z2187,Z3488⟩,⟨(R Z506 u76 76),(R Z1548 u96 96),Z2409,Z3718⟩,⟨Z807,(R u115 Z1810 115),(R u101 (R u85 Z2746 85) 101),Z3942⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4091,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1086 21),Z2026,(R u127 Z3252 127)⟩,⟨(R Z352 u69 69),(R u27 Z1352 27),Z2251,Z3525⟩,⟨(R (R Z559 u76 76) u91 91),(R (R u32 (R Z1628 u28 28) 32) u64 64),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),Z3775⟩,⟨Z897,Z1846,Z2806,Z3964⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4119,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u21 Z1143 21),Z2064,Z3323⟩,⟨(R u1 Z408 1),(R u85 Z1475 85),(R u101 Z2311 101),Z3616⟩,⟨Z648,Z1724,Z2560,Z3832⟩,⟨Z932,(R u101 Z1890 101),(R u57 Z2924 57),Z3991⟩⟩,⟨⟨(R u12 Z150 12),(R u56 (R u32 Z1197 32) 56),(R (R Z2141 u44 44) u58 58),Z3395⟩,⟨(R u12 Z463 12),(R u32 Z1513 32),Z2374,Z3658⟩,⟨Z740,Z1757,(R (R (R u115 Z2641 115) u116 116) u123 123),Z3897⟩,⟨(R Z1011 u28 28),(R u101 Z1933 101),(R u124 (R (R (R Z3100 u116 116) u122 122) u123 123) 124),Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4045,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1065 85),(R u101 Z1997 101),Z3188⟩,⟨(R Z271 u5 5),(R (R Z1310 u28 28) u58 58),(R Z2193 u44 44),Z3501⟩,⟨(R u12 Z516 12),Z1553,(R u127 Z2418 127),Z3724⟩,⟨Z830,Z1819,(R u56 Z2767 56),Z3948⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4100,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1107 85),Z2033,(R u127 (R Z3262 u123 123) 127)⟩,⟨(R Z374 u16 16),(R (R u27 Z1363 27) u28 28),(R u124 Z2261 124),Z3568⟩,⟨(R u12 Z567 12),(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),Z2472,Z3783⟩,⟨Z903,Z1855,(R u115 Z2851 115),Z3970⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4127,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1159 85),(R u57 Z2076 57),Z3328⟩,⟨Z429,(R u85 Z1484 85),Z2358,Z3620⟩,⟨(R (R Z694 u16 16) u46 46),Z1729,(R Z2566 u58 58),Z3854⟩,⟨(R u27 Z953 27),(R u101 Z1895 101),(R u57 Z2928 57),Z3995⟩⟩,⟨⟨(R u12 Z158 12),(R u56 (R u32 Z1202 32) 56),Z2148,Z3432⟩,⟨(R u12 Z473 12),Z1518,Z2378,Z3668⟩,⟨Z754,Z1763,(R (R u115 Z2646 115) u123 123),Z3901⟩,⟨Z1017,(R u101 Z1937 101),(R u57 Z3111 57),Z4022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4081,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 (R Z1075 u69 69) 85),Z2011,(R Z3205 u122 122)⟩,⟨Z288,Z1317,Z2201,Z3510⟩,⟨(R u27 (R u12 Z520 12) 27),(R u32 (R u27 Z1559 27) 32),(R u127 Z2425 127),Z3758⟩,⟨(R u21 (R u1 Z849 1) 21),Z1831,Z2778,Z3952⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4106,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1112 85),Z2048,(R u127 (R u124 Z3296 124) 127)⟩,⟨Z394,(R u124 Z1435 124),Z2276,Z3574⟩,⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R u37 (R u1 Z1677 1) 37),Z2484,Z3823⟩,⟨Z920,(R Z1868 u116 116),(R (R u56 Z2881 56) u64 64),Z3975⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4135,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1171 85),(R u121 Z2100 121),Z3335⟩,⟨(R u65 Z443 65),Z1496,Z2365,Z3644⟩,⟨Z713,Z1749,(R (R Z2589 u116 116) u122 122),Z3873⟩,⟨(R u115 Z981 115),Z1905,(R u121 Z2941 121),Z3999⟩⟩,⟨⟨Z164,Z1235,Z2158,Z3437⟩,⟨Z484,Z1532,Z2383,Z3691⟩,⟨Z764,(R Z1788 u51 51),(R u56 Z2666 56),Z3907⟩,⟨(R Z1037 u116 116),Z1958,(R u121 Z3138 121),Z4026⟩⟩⟩,⟨⟨⟨⟨Z35,Z4085,Z35,Z35⟩,(R u21 Z1080 21),(R u56 Z2021 56),(R Z3210 u122 122)⟩,⟨Z331,(R Z1337 u122 122),(R Z2219 u123 123),Z3519⟩,⟨(R u27 Z531 27),(R u127 Z1599 127),Z2430,Z3762⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z1842 u44 44),Z2799,Z3959⟩⟩,⟨⟨⟨Z88,Z4114,Z88,Z88⟩,(R u21 Z1131 21),(R Z2060 u120 120),Z3319⟩,⟨Z402,(R u21 Z1452 21),(R u37 Z2296 37),Z3579⟩,⟨(R Z643 u5 5),(R u101 (R u65 Z1703 65) 101),Z2488,Z3828⟩,⟨Z925,(R u37 Z1875 37),(R u57 Z2919 57),Z3983⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4143,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u32 Z1190 32),Z2112,Z3341⟩,⟨Z455,(R u32 Z1504 32),Z2370,Z3652⟩,⟨Z721,Z1753,(R u115 Z2632 115),Z3877⟩,⟨Z995,(R u37 Z1912 37),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4006⟩⟩,⟨⟨Z179,(R u57 (R u27 Z1251 27) 57),(R Z2167 u122 122),Z3447⟩,⟨Z502,Z1544,Z2395,Z3712⟩,⟨Z774,(R u115 Z1799 115),(R u37 (R u21 Z2720 21) 37),Z3912⟩,⟨(R Z1041 u116 116),(R u37 Z1972 37),Z3158,Z4036⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4041,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1060 85),(R u101 Z1988 101),(R (R Z3183 u46 46) u58 58)⟩,⟨(R Z191 u76 76),Z1288,Z2188,Z3491⟩,⟨Z512,(R Z1549 u96 96),(R u127 Z2411 127),Z3719⟩,⟨Z818,(R u115 Z1811 115),Z2753,Z3943⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4092,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1103 85),(R u56 Z2028 56),(R u127 (R Z3258 u123 123) 127)⟩,⟨Z353,(R u27 Z1358 27),(R u124 Z2252 124),Z3563⟩,⟨(R (R Z561 u76 76) u91 91),(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3776⟩,⟨Z898,Z1848,(R (R Z2832 u51 51) u63 63),Z3967⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4122,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1144 21),(R u57 Z2067 57),Z3325⟩,⟨(R u1 Z411 1),(R u85 Z1478 85),(R u101 Z2316 101),Z3617⟩,⟨Z650,Z1726,(R Z2562 u58 58),Z3833⟩,⟨Z936,(R u101 Z1891 101),(R u57 Z2925 57),Z3992⟩⟩,⟨⟨Z151,(R u32 Z1199 32),(R (R (R Z2143 u44 44) u46 46) u58 58),Z3401⟩,⟨(R u12 Z470 12),(R u32 Z1514 32),Z2375,Z3660⟩,⟨(R Z747 u16 16),Z1758,(R (R (R u115 Z2642 115) u116 116) u123 123),Z3898⟩,⟨(R Z1013 u28 28),(R u101 Z1934 101),(R u124 (R (R (R Z3102 u116 116) u122 122) u123 123) 124),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4048,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1066 85),(R u101 Z1998 101),Z3192⟩,⟨(R Z272 u5 5),(R (R Z1311 u28 28) u58 58),(R Z2194 u44 44),Z3505⟩,⟨(R u12 Z517 12),(R u32 (R u27 Z1554 27) 32),(R u127 Z2420 127),Z3750⟩,⟨(R u21 (R u1 Z836 1) 21),Z1822,(R u56 Z2768 56),Z3949⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4103,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1108 85),Z2042,(R u127 (R Z3263 u123 123) 127)⟩,⟨(R Z378 u16 16),(R (R u27 Z1364 27) u28 28),(R u124 Z2263 124),Z3569⟩,⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z1659,Z2475,Z3816⟩,⟨Z904,Z1859,(R u127 Z2852 127),Z3971⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4128,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1166 85),(R u57 Z2080 57),Z3331⟩,⟨(R u65 Z434 65),(R u85 Z1487 85),Z2359,Z3632⟩,⟨(R (R Z697 u16 16) u46 46),Z1732,(R Z2567 u58 58),Z3861⟩,⟨(R Z959 u51 51),(R u101 Z1896 101),(R (R u57 Z2929 57) u58 58),Z3996⟩⟩,⟨⟨(R u12 Z159 12),Z1214,Z2150,Z3433⟩,⟨(R u12 Z474 12),Z1519,Z2379,Z3670⟩,⟨Z755,Z1765,(R u56 Z2659 56),Z3904⟩,⟨Z1020,(R u101 Z1938 101),(R u57 Z3112 57),Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4082,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1076,Z2016,(R Z3206 u122 122)⟩,⟨Z292,Z1325,Z2211,Z3512⟩,⟨(R u12 Z521 12),(R u32 Z1561 32),Z2426,Z3759⟩,⟨(R u85 (R u65 Z862 65) 85),Z1834,Z2796,Z3953⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4108,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1128,Z2050,(R u124 Z3302 124)⟩,⟨Z399,(R (R (R Z1441 u76 76) u91 91) u96 96),(R u37 Z2287 37),Z3575⟩,⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R u37 (R u1 Z1678 1) 37),Z2485,Z3824⟩,⟨Z922,(R Z1869 u116 116),(R (R u56 Z2883 56) u64 64),Z3979⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4136,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1182,(R u121 Z2102 121),Z3337⟩,⟨(R u65 Z446 65),Z1500,Z2367,Z3645⟩,⟨Z718,Z1750,(R (R Z2591 u116 116) u122 122),Z3874⟩,⟨(R Z983 u91 91),(R u37 Z1906 37),(R u121 Z2942 121),Z4000⟩⟩,⟨⟨Z173,(R u57 (R u27 Z1239 27) 57),Z2161,Z3439⟩,⟨Z491,Z1533,Z2386,Z3707⟩,⟨Z767,(R Z1791 u51 51),(R u37 (R u21 Z2710 21) 37),Z3908⟩,⟨(R Z1038 u116 116),(R u37 Z1959 37),(R u127 (R u121 Z3143 121) 127),Z4028⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4086,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u21 Z1081 21),Z2022,(R u127 Z3239 127)⟩,⟨Z334,(R Z1338 u122 122),(R Z2220 u123 123),Z3521⟩,⟨(R u27 Z532 27),(R (R Z1600 u91 91) u96 96),Z2435,Z3763⟩,⟨Z883,(R Z1843 u44 44),(R Z2800 u120 120),Z3961⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4115,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1140 21),(R Z2061 u120 120),Z3320⟩,⟨Z404,(R u21 Z1456 21),(R u101 Z2304 101),Z3602⟩,⟨(R Z644 u5 5),(R u101 (R u65 Z1704 65) 101),(R Z2511 u51 51),Z3829⟩,⟨Z927,(R u37 Z1879 37),(R u57 Z2921 57),Z3984⟩⟩,⟨⟨⟨Z139,Z4146,Z139,Z139⟩,(R u56 (R u32 Z1191 32) 56),Z2117,Z3351⟩,⟨Z459,Z1507,Z2371,Z3653⟩,⟨Z722,Z1754,(R u115 Z2633 115),Z3878⟩,⟨Z999,(R u37 Z1915 37),(R u57 (R u27 Z3015 27) 57),Z4007⟩⟩,⟨⟨Z180,(R u121 Z1268 121),(R Z2168 u122 122),Z3452⟩,⟨Z503,Z1545,Z2400,Z3713⟩,⟨Z775,Z1800,(R u101 (R u85 Z2736 85) 101),Z3916⟩,⟨(R u21 Z1044 21),(R u37 Z1973 37),Z3167,Z4037⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
