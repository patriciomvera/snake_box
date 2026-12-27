import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2569962 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139653010145376) (lf 57349) (lf 57349)) (lf 15906218149) (lf 12544200348022960848916) (lf 141303419248833)) (node (lf 13892722831) (lf 1396149973036711958) (lf 123710025195735) (lf 3309873)) (node (lf 10330320810210796666888) (lf 11806208975238779502624) (lf 7047274597) (lf 3539297)) (node (lf 12953329809) (lf 5436448837) (lf 9445818464107210014928) (lf 16912678936))) (node (node (node (lf 4630585349) (lf 2064632) (lf 4630585349) (lf 4630585349)) (lf 12819243183) (lf 122060287959190) (lf 3514795)) (node (lf 10134659219) (lf 1548349) (lf 53332690051153) (lf 3277119)) (node (lf 1270064576834273307) (lf 1630403) (lf 1007723) (lf 3309933)) (node (lf 1351717) (lf 6376005711) (lf 2039989) (lf 2064547))) (node (node (lf 79187223900077411688054791) (lf 106114751783081) (lf 6376104027) (lf 3408153)) (node (lf 86321931657349) (lf 35738356244535) (lf 9445746397715736690848) (lf 3539273)) (node (lf 8117414157133615939724) (lf 56630687948871) (lf 1957999) (lf 3449251)) (node (lf 127005338443943) (lf 16040714383) (lf 69826438225983) (lf 139650191573046))) (node (node (lf 92918464454791) (lf 3691421747) (lf 123709890977949) (lf 3227941)) (node (lf 100615582834835) (lf 17114341567) (lf 61029808136231) (lf 3424599)) (node (lf 35736342732817) (lf 1477237857751449668) (lf 140203907735727) (lf 123154966773776)) (node (lf 1532079) (lf 132505178595473) (lf 141304359002305) (lf 123159530176596)))) (node (node (node (node (lf 1335429) (lf 139653278580836) (lf 1335429) (lf 1335429)) (lf 8707709976289488437388) (lf 1531274456545656852) (lf 3162371)) (node (lf 26940249612297) (lf 104465886920854) (lf 15101321431) (lf 3424565)) (node (lf 1261025489527668744) (lf 141300197728433) (lf 136904835916005) (lf 3457381)) (node (lf 106113677893785) (lf 6241755205) (lf 9445818464106941382832) (lf 116558702215196))) (node (node (lf 10000343173) (lf 16040452263) (lf 136903762043093) (lf 3178761)) (node (lf 29138736029715) (lf 35738221977629) (lf 1585320401457348688) (lf 3440961)) (node (lf 14698127515) (lf 6778691653) (lf 62129722662989) (lf 3309935)) (node (lf 95119098552453) (lf 5302181903) (lf 17249018089) (lf 123157382692916))) (node (node (lf 11208417415) (lf 132504104607919) (lf 8255135771) (lf 3522841)) (node (lf 1237015) (lf 69823350956079) (lf 1876069) (lf 3260747)) (node (lf 14966841505) (lf 118211393151111) (lf 69826572574799) (lf 3342715)) (node (lf 8486322024707295297670) (lf 7583965263) (lf 1720444884026638398) (lf 125357211287616))) (node (node (lf 92919001391241) (lf 1482805) (lf 139103322218653) (lf 3227943)) (node (lf 14429659287) (lf 12819292335) (lf 13208364209916567142438) (lf 3277149)) (node (lf 53328528744465) (lf 1477237857751433224) (lf 9372026984762366017710) (lf 85772107743256)) (node (lf 4094042157) (lf 132506252353681) (lf 141304358904033) (lf 16644735060)))) (node (node (node (node (lf 1597575) (lf 139653412798566) (lf 1597575) (lf 1597575)) (lf 7449485359) (lf 1540282755446358038) (lf 3252619)) (node (lf 7674638256168252850316) (lf 104465886920854) (lf 140202699612375) (lf 3359031)) (node (lf 119307280490633) (lf 9445602264933595480224) (lf 136904835915945) (lf 3424615)) (node (lf 123708011454621) (lf 14832771277) (lf 1007667) (lf 16912711708))) (node (node (lf 13221601413) (lf 8781505959783715618958) (lf 136903762043033) (lf 3244301)) (node (lf 46731190542357) (lf 139101174472891) (lf 1585320401457250336) (lf 3162439)) (node (lf 51131384602653) (lf 954875284410613892) (lf 139104396091621) (lf 3441009)) (node (lf 1368103) (lf 14027448519) (lf 140754200363224) (lf 105565330604086))) (node (node (lf 1122313) (lf 132503030833321) (lf 51133398294557) (lf 3375389)) (node (lf 47830433718279) (lf 106115691405495) (lf 57731139018789) (lf 3375445)) (node (lf 855771900466610318) (lf 7047012421) (lf 69826438094895) (lf 3408255)) (node (lf 1044928033423917192) (lf 7583965261) (lf 140754603065566) (lf 139650862661696))) (node (node (lf 95117487743109) (lf 11363464594523139899412) (lf 69825498701915) (lf 3244331)) (node (lf 14429642899) (lf 9371810785588751548590) (lf 131407143297191) (lf 3318163)) (node (lf 10625756950164750401552) (lf 12175328519692063703106) (lf 1974385) (lf 116558433779736)) (node (lf 3020201997) (lf 1080987069898653840) (lf 141304224751841) (lf 16913186902)))) (node (node (node (node (lf 1089541) (lf 2064619) (lf 1089541) (lf 1089541)) (lf 4228243471) (lf 122610110881943) (lf 3350935)) (node (lf 1543675923) (lf 8254873627) (lf 14967038159) (lf 3506487)) (node (lf 972861642219094152) (lf 581699) (lf 1117024664621465828) (lf 3309929)) (node (lf 319523) (lf 15906480269) (lf 1666398938913718322) (lf 1925283))) (node (node (lf 4764803079) (lf 62126769446957) (lf 1117015867454570708) (lf 3227927)) (node (lf 29139004465157) (lf 139101174472861) (lf 9445746397716005191888) (lf 3408201)) (node (lf 86322065875085) (lf 6912860231) (lf 132507057627309) (lf 3539313)) (node (lf 10846928735012479320070) (lf 14966972615) (lf 141304224522429) (lf 125356540198966))) (node (node (lf 1677795333) (lf 106114751733905) (lf 51132995575837) (lf 3178785)) (node (lf 10256632912558071889926) (lf 12953575607) (lf 13134550210374361710628) (lf 3490133)) (node (lf 1318945) (lf 7047094341) (lf 140203907735783) (lf 3539327)) (node (lf 483373) (lf 7583965201) (lf 140203706269886) (lf 2031811))) (node (node (lf 918828891648401540) (lf 11363464594523139899412) (lf 69825364451415) (lf 3457327)) (node (lf 14429905047) (lf 35738221944865) (lf 127558852591782) (lf 3440993)) (node (lf 15100813469) (lf 1794255) (lf 13577312605488242360368) (lf 126454038577176)) (node (lf 11879686309) (lf 5839151123) (lf 141304224555201) (lf 15033262176))))) (node (node (node (node (node (lf 155653) (lf 126459138850916) (lf 155653) (lf 155653)) (lf 12684992653) (lf 1531274456545771540) (lf 9482770506747171700960)) (node (lf 11745222791) (lf 1396146124410372118) (lf 15101321435) (lf 3326257)) (node (lf 1261025489527685140) (lf 1441187619047604256) (lf 7584161895) (lf 3342691)) (node (lf 15100813457) (lf 6241787981) (lf 9445818464107210014896) (lf 139648178307096))) (node (node (node (lf 2483200005) (lf 17047683198) (lf 2483200005) (lf 2483200005)) (lf 16040468655) (lf 118761685827734) (lf 3547567)) (node (lf 84672462880915) (lf 35738222026805) (lf 53332690051105) (lf 3350935)) (node (lf 1270064576834265106) (lf 1613893) (lf 1941739) (lf 3342701)) (node (lf 55528894341157) (lf 7449747535) (lf 2072805) (lf 2031784))) (node (node (lf 11208302727) (lf 97318524493969) (lf 8255152219) (lf 3424537)) (node (lf 117108525703317) (lf 69823350956091) (lf 9445746396616225063072) (lf 3162443)) (node (lf 8117414157133615890572) (lf 56630687883271) (lf 69826572574823) (lf 3187075)) (node (lf 100616656707719) (lf 8781650092566125265038) (lf 1720444884832075870) (lf 116561118134336))) (node (node (lf 92919001325703) (lf 3959857203) (lf 139103053766813) (lf 3309861)) (node (lf 118207768879251) (lf 12819325111) (lf 13208364209916567371846) (lf 3473751)) (node (lf 53328528777233) (lf 1477224662940811272) (lf 140203773452495) (lf 126453501706256)) (node (lf 1053944579064430754) (lf 132506252353741) (lf 141304358969585) (lf 126458065109076)))) (node (node (node (node (lf 1597573) (lf 131956831289446) (lf 1597573) (lf 1597573)) (lf 1433647) (lf 1761367) (lf 3187075)) (node (lf 82209907429036952849072136) (lf 12752183462) (lf 140202833862863) (lf 3473717)) (node (lf 84122774184073) (lf 869299194305052832) (lf 128108608659625) (lf 3539301)) (node (lf 123705863938201) (lf 5167947789) (lf 9445818463007429755056) (lf 123155772080156))) (node (node (lf 11074084997) (lf 12819226767) (lf 119311441764505) (lf 3211529)) (node (lf 46730922074131) (lf 33538661785629) (lf 12986944728738600452128) (lf 3506497)) (node (lf 120409073885339) (lf 5704818693) (lf 62129722662957) (lf 3342703)) (node (lf 125905692598437) (lf 7449862223) (lf 17249018073) (lf 16644472884))) (node (node (lf 13355901063) (lf 132503030849681) (lf 122060556427418) (lf 3244315)) (node (lf 30238247673875) (lf 69823216705591) (lf 59930162520133) (lf 3293515)) (node (lf 10403111055) (lf 127008023044231) (lf 69826572574767) (lf 3416479)) (node (lf 792726454291169416) (lf 62128917192783) (lf 14093884496544365527102) (lf 126456722931776))) (node (node (lf 42333143965709) (lf 33538661834789) (lf 139103053652125) (lf 3309863)) (node (lf 100615582834823) (lf 140200551833775) (lf 131407277777095) (lf 3293533)) (node (lf 53330676293657) (lf 647245) (lf 8855513644349823500462) (lf 98966247473176)) (node (lf 3288702989) (lf 1080987069898670284) (lf 141304358904001) (lf 16913170516)))) (node (node (node (node (lf 1335443) (lf 2031723) (lf 1335443) (lf 1335443)) (lf 4228243495) (lf 1540278906820018198) (lf 3260675)) (node (lf 7674638256168252850312) (lf 4228358203) (lf 14967070935) (lf 3408183)) (node (lf 720660063086346376) (lf 1153027620231053472) (lf 132506789388457) (lf 3457383)) (node (lf 123705863905425) (lf 15906513101) (lf 811091) (lf 12215148598))) (node (node (lf 11074183301) (lf 1450033) (lf 136904298930389) (lf 3457297)) (node (lf 29138736029701) (lf 139100906021021) (lf 1585320401323032608) (lf 3211591)) (node (lf 85837127537679366701088780) (lf 1026937276495052932) (lf 132507057823917) (lf 3457393)) (node (lf 30239724199943) (lf 14966989007) (lf 8523833435) (lf 13087719478))) (node (node (lf 1677795335) (lf 106114751766673) (lf 53332555767885) (lf 3440925)) (node (lf 47832447000599) (lf 12953575611) (lf 59930162274341) (lf 3391829)) (node (lf 999887088542466190) (lf 4765294601) (lf 110620845065368920025317422) (lf 3441023)) (node (lf 1044931881915957384) (lf 62128917192781) (lf 140754603065534) (lf 14227767363))) (node (node (lf 95118293082253) (lf 1387141674136125476) (lf 53332690001999) (lf 3260715)) (node (lf 118209782145171) (lf 1581121) (lf 130857454854342) (lf 3342687)) (node (lf 10805813401) (lf 1695949) (lf 62129856946257) (lf 117657945423896)) (node (lf 7315234853) (lf 5839167571) (lf 141304224751809) (lf 139652339056726)))) (node (node (node (node (lf 872488965) (lf 16644964464) (lf 872488965) (lf 872488965)) (lf 7449600047) (lf 119311441649815) (lf 3416479)) (node (lf 1812127763) (lf 12819341499) (lf 17114587351) (lf 3522871)) (node (lf 972865490711134344) (lf 680003) (lf 893035) (lf 3342697)) (node (lf 811043) (lf 8707854109071898083468) (lf 2072825) (lf 2031651))) (node (node (lf 2617434119) (lf 62126769446929) (lf 1008925627905638552) (lf 3277079)) (node (lf 46732801187861) (lf 139100905906333) (lf 8302034753247350751392) (lf 3424585)) (node (lf 103914386186381) (lf 6912925767) (lf 139104127393965) (lf 3359091)) (node (lf 10847144907794593103878) (lf 16040714439) (lf 1153060608667254972) (lf 126456051843126))) (node (node (lf 1677860873) (lf 132504104607913) (lf 12839366271999406604316) (lf 3244321)) (node (lf 10256777027746147745798) (lf 140200686117047) (lf 13134568226422339960868) (lf 3539285)) (node (lf 18143888220177) (lf 5436383241) (lf 132507192058063) (lf 83572547584016)) (node (lf 10994736881380318609442) (lf 62128917192721) (lf 141304359002361) (lf 2064451))) (node (node (lf 1171471) (lf 1387141674136010772) (lf 69825364418639) (lf 3522863)) (node (lf 118209782145159) (lf 11806208975238779502624) (lf 130857387475110) (lf 3473761)) (node (lf 10805780625) (lf 1794243) (lf 13577312604388730732592) (lf 10201423896)) (node (lf 12685025453) (lf 1744981) (lf 141303956250849) (lf 131956428636256))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 16644866148) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15906349229) (lf 1531270608053633044) (lf 9482770506746634698944)) (node (lf 13892706439) (lf 1396149973036613654) (lf 123710025162959) (lf 3375413)) (node (lf 1261021641035644936) (lf 1441187618913386528) (lf 7584161893) (lf 3375461)) (node (lf 15101075617) (lf 7315529805) (lf 8892402629997261095088) (lf 98966515908636))) (node (node (node (lf 4630814725) (lf 17047715966) (lf 4630814725) (lf 4630814725)) (lf 12819226791) (lf 122060220711062) (lf 3383707)) (node (lf 1220629) (lf 33539064504349) (lf 53332689952801) (lf 3375425)) (node (lf 10537361555) (lf 5704884293) (lf 1958123) (lf 3244399)) (node (lf 55528894275589) (lf 6375989319) (lf 2072789) (lf 2064552))) (node (node (lf 13355786375) (lf 132503030849705) (lf 6241869851) (lf 3473689)) (node (lf 7822230218758660702340) (lf 35738356211759) (lf 6913040483) (lf 3195211)) (node (lf 10805797015) (lf 98531217821735768159698950) (lf 62129856897103) (lf 3219847)) (node (lf 127005875314855) (lf 1712209) (lf 1720444884832075838) (lf 117660629778496))) (node (node (lf 92918464454789) (lf 3557187603) (lf 139103322218701) (lf 3326245)) (node (lf 10268893319) (lf 140200551866551) (lf 13208364209916567371814) (lf 3490135)) (node (lf 53330676293661) (lf 1477237857080344584) (lf 140203773452463) (lf 16644177936)) (node (lf 1417261) (lf 123709085556881) (lf 141304358969569) (lf 14227955796)))) (node (node (node (node (lf 1204359) (lf 16644882534) (lf 1204359) (lf 1204359)) (lf 3288719399) (lf 52232641372183) (lf 3195139)) (node (lf 6493974569610265067656) (lf 12752183446) (lf 15101321423) (lf 3506485)) (node (lf 119307280507029) (lf 1153027620231151792) (lf 136905372803303) (lf 3359079)) (node (lf 106113677893777) (lf 7315628109) (lf 1007715) (lf 126454307012636))) (node (node (lf 10000375941) (lf 16040583343) (lf 136904298930391) (lf 3227913)) (node (lf 46732801122323) (lf 11658630518499585654812) (lf 1585320401457348640) (lf 3522881)) (node (lf 981886983818403986) (lf 55531042086981) (lf 13429734148749316948012) (lf 3375473)) (node (lf 125905424130181) (lf 7449731087) (lf 16712016089) (lf 16912908340))) (node (node (lf 13356032135) (lf 106114751766697) (lf 1810525) (lf 3277083)) (node (lf 47830433718291) (lf 69823216672815) (lf 59930162520101) (lf 3342667)) (node (lf 14966546583) (lf 963883583311200390) (lf 69826438291535) (lf 3359103)) (node (lf 1044931881915957412) (lf 53331750412305) (lf 141304358887647) (lf 16644571200))) (node (node (lf 9887797121270329483268) (lf 29140480991253) (lf 1826911) (lf 3162411)) (node (lf 118207768879239) (lf 17114325175) (lf 131407277777063) (lf 3342685)) (node (lf 53330676293649) (lf 745549) (lf 9372026984762365821102) (lf 100065759117336)) (node (lf 7315267629) (lf 1008921229322190992) (lf 141304358772929) (lf 139652204838996)))) (node (node (node (node (lf 1597587) (lf 2031851) (lf 1597587) (lf 1597587)) (lf 3154436111) (lf 1540282755446259734) (lf 3293443)) (node (lf 7674638256168252833928) (lf 8254890043) (lf 17114587355) (lf 3424567)) (node (lf 7969714099905612644488) (lf 1153027620096835744) (lf 136904835899561) (lf 3506535)) (node (lf 123708011454617) (lf 14027432077) (lf 811059) (lf 1597603))) (node (node (lf 1543577607) (lf 35737416622097) (lf 136903762026649) (lf 3391763)) (node (lf 46730922074117) (lf 106115557073053) (lf 141302345490649) (lf 3227975)) (node (lf 85837127663781805736280084) (lf 1630279) (lf 139104396091597) (lf 3482023)) (node (lf 56628540203047) (lf 16040730831) (lf 8523833403) (lf 116560447045686))) (node (node (lf 13745036271621) (lf 132504104607917) (lf 53332555767837) (lf 3490077)) (node (lf 47832446984211) (lf 140200686117051) (lf 13134568226422340206660) (lf 3424597)) (node (lf 999903581619568790) (lf 7047094343) (lf 110621361578709332567638062) (lf 3473791)) (node (lf 1044931881915941000) (lf 7584096337) (lf 140754602934462) (lf 15435874371))) (node (node (lf 112710479126669) (lf 1387141674136125460) (lf 69825498701911) (lf 3309867)) (node (lf 12282159239) (lf 35738356260913) (lf 130857454854310) (lf 3375457)) (node (lf 10805813393) (lf 1679555) (lf 13577312605488510992464) (lf 123155503644696)) (node (lf 7315365933) (lf 6107603027) (lf 141304224686305) (lf 125359358771296)))) (node (node (node (node (lf 1409359877) (lf 16913399920) (lf 1409359877) (lf 1409359877)) (lf 91277957943850287122137102) (lf 122060287959238) (lf 3449251)) (node (lf 5570224147) (lf 12819325083) (lf 17114587343) (lf 3178813)) (node (lf 972865490711117960) (lf 811075) (lf 909419) (lf 3178861)) (node (lf 1351843) (lf 1695823) (lf 2040037) (lf 2031779))) (node (node (lf 4764917767) (lf 11215908654132681342992) (lf 1117012018962530456) (lf 3326231)) (node (lf 46732801122309) (lf 9298010295745849426076) (lf 9445746397716005191840) (lf 3457353)) (node (lf 8117288054694580748428) (lf 5839052807) (lf 8855504637150434525356) (lf 3391859)) (node (lf 10847144912192639614982) (lf 13893165199) (lf 2089087) (lf 16644489270))) (node (node (lf 9739988966106397196292) (lf 132503030800529) (lf 12839352759550854397980) (lf 3326241)) (node (lf 10256777044238822162438) (lf 12953575599) (lf 1062977070777794724) (lf 3359063)) (node (lf 35736342732825) (lf 7046995977) (lf 132507192058031) (lf 85771570872336)) (node (lf 1433773) (lf 132506252353743) (lf 141304359002353) (lf 2064579))) (node (node (lf 9731956871) (lf 1499191) (lf 12913288357932669026382) (lf 3178801)) (node (lf 1253401) (lf 1441187619047702576) (lf 1908841) (lf 3490145)) (node (lf 12953329817) (lf 1053962173398220994) (lf 132507192107217) (lf 131951596797976)) (node (lf 15906250925) (lf 51132995510293) (lf 141303956250817) (lf 16644833376))))) (node (node (node (node (node (lf 1106053) (lf 16913301604) (lf 1106053) (lf 1106053)) (lf 15906218125) (lf 12544200348022960848916) (lf 9482770504547611443392)) (node (lf 44531361882121) (lf 11437260579116744491030) (lf 140202833862871) (lf 3391797)) (node (lf 1261025489527685128) (lf 106115691421873) (lf 1621357445551800420) (lf 3391845)) (node (lf 88521223381137) (lf 5436448781) (lf 9445818464107209818288) (lf 105563585773596))) (node (node (lf 9463472261) (lf 11745419407) (lf 123709622509781) (lf 3457287)) (node (lf 15944596496403) (lf 35738221977645) (lf 53332555735073) (lf 3408193)) (node (lf 12550643867) (lf 6778626117) (lf 1941613) (lf 3285391)) (node (lf 10773348923200854310916) (lf 7449731143) (lf 2072757) (lf 17047027838))) (node (node (lf 13355835527) (lf 106114751783057) (lf 6376087579) (lf 3490073)) (node (lf 7822230220957683957892) (lf 69823350956087) (lf 106993846205060452603936802) (lf 3244363)) (node (lf 14966595735) (lf 127008023109831) (lf 62129856897071) (lf 3309947)) (node (lf 127004935774343) (lf 6510223439) (lf 1720444884831944766) (lf 123158187999296))) (node (node (lf 92919001325701) (lf 3691405331) (lf 123709890863261) (lf 3211559)) (node (lf 12282175639) (lf 17114325179) (lf 13208337187768711561254) (lf 3539287)) (node (lf 35736342700049) (lf 1477237857751449608) (lf 131407143362735) (lf 16912613392)) (node (lf 3288703013) (lf 132505178579089) (lf 141304358969537) (lf 131955623329876)))) (node (node (node (node (lf 1335431) (lf 16913317990) (lf 1335431) (lf 1335431)) (lf 4228259887) (lf 1540282755446358086) (lf 3227907)) (node (lf 7674566190327676371080) (lf 12282282134) (lf 17114603743) (lf 3522869)) (node (lf 119307280507017) (lf 1153027620231151776) (lf 132506789404841) (lf 3408231)) (node (lf 123705863938193) (lf 7315496973) (lf 1007699) (lf 16644276252))) (node (node (lf 11074117765) (lf 16040452239) (lf 123709622509721) (lf 3178765)) (node (lf 29139004497941) (lf 106115557187741) (lf 12986944728738600452128) (lf 3547567)) (node (lf 1286173) (lf 55531042021381) (lf 13429720636300764741676) (lf 3408241)) (node (lf 8412526040113556504708) (lf 100949364644900102929432590) (lf 141303956185305) (lf 139650057355316))) (node (node (lf 7305658333200028598407) (lf 97318390276241) (lf 53332555817045) (lf 3326235)) (node (lf 30238247673863) (lf 11732696719620923932718) (lf 55531981545509) (lf 3359055)) (node (lf 12819062927) (lf 1035941177349128326) (lf 69826438291503) (lf 3383707)) (node (lf 8560081976655523119240) (lf 6510223437) (lf 141304358887615) (lf 16913006656))) (node (node (lf 86321394720901) (lf 33538661720085) (lf 53332690034775) (lf 3195179)) (node (lf 118209782161559) (lf 17114325167) (lf 128108608413863) (lf 3211615)) (node (lf 10625612834976674545680) (lf 745551) (lf 9372022478413690945710) (lf 105563317338136)) (node (lf 4094009381) (lf 1080987069898670224) (lf 141304224751857) (lf 16644751446)))) (node (node (node (node (lf 873787397950718084) (lf 2064491) (lf 873787397950718084) (lf 873787397950718084)) (lf 7449468967) (lf 122610110881991) (lf 3326211)) (node (lf 1204243) (lf 4228341787) (lf 140202699579599) (lf 3473719)) (node (lf 972865490711134356) (lf 565315) (lf 136905372803241) (lf 3539303)) (node (lf 303139) (lf 13758931085) (lf 679987) (lf 15436374118))) (node (node (lf 2617319431) (lf 62126769446959) (lf 136904298930329) (lf 3211543)) (node (lf 46732801155093) (lf 139101174472877) (lf 141302345474265) (lf 3375433)) (node (lf 85837127663781805736230924) (lf 5839118407) (lf 139104396091565) (lf 3506545)) (node (lf 56628540137479) (lf 14027448463) (lf 13946306040904549089338) (lf 123157516910646))) (node (node (lf 1140924421) (lf 132503030833297) (lf 53332555702301) (lf 3522845)) (node (lf 47832446984199) (lf 106115691372719) (lf 13134568226422340206628) (lf 3473749)) (node (lf 999903581619536014) (lf 5436399625) (lf 110621361574202983892762670) (lf 3506559)) (node (lf 385069) (lf 6510223377) (lf 1153061708313116862) (lf 2031683))) (node (node (lf 112711552966797) (lf 1387137825643986964) (lf 69825498701903) (lf 3326251)) (node (lf 14429642887) (lf 35738356260897) (lf 1071984270166769830) (lf 3408225)) (node (lf 12953329821) (lf 1695939) (lf 13577312605488510992432) (lf 125354526933016)) (node (lf 7315234829) (lf 5704933395) (lf 141304224686273) (lf 126458870415456)))) (node (node (node (node (lf 2483101701) (lf 139654083887216) (lf 2483101701) (lf 2483101701)) (lf 11879702695) (lf 999917878962077846) (lf 3482023)) (node (lf 82814444134824463330082835) (lf 104466222637210) (lf 1843297) (lf 3277117)) (node (lf 1269787) (lf 1614019) (lf 876643) (lf 3244397)) (node (lf 1368227) (lf 5436465223) (lf 2040021) (lf 2064419))) (node (node (lf 4765048839) (lf 11216124826914795126800) (lf 1117015867454554264) (lf 3375385)) (node (lf 86321931657363) (lf 1564735) (lf 9445746397716005126304) (lf 3490121)) (node (lf 8117414157133615939732) (lf 6912794631) (lf 9298226494919463764140) (lf 3252619)) (node (lf 100617059377319) (lf 16040845519) (lf 69827243663455) (lf 16912924726))) (node (node (lf 84122371432583) (lf 8855301943827497320592) (lf 139103322218715) (lf 3178789)) (node (lf 10268893331) (lf 140200686117039) (lf 1892455) (lf 3408215)) (node (lf 53328528777241) (lf 7047094281) (lf 140203907735759) (lf 105562780467216)) (node (lf 1433763) (lf 123709085573265) (lf 141304359002337) (lf 117661971955796))) (node (node (lf 11745239183) (lf 1396149973036711974) (lf 12913288357382577635406) (lf 3211569)) (node (lf 18143619768329) (lf 1441187619047702560) (lf 62129454243941) (lf 3514795)) (node (lf 15100813465) (lf 1679437) (lf 141303419363505) (lf 16644243480)) (node (lf 12684992677) (lf 1531274456545771588) (lf 141303956119745) (lf 16913268832))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x103a2dbc5210b6d 0x11cc20748278676 0x35c00248298682 0x1d0437c482b81aa) (w 0xfcc208482d8c86 0xb5416f81e2905f 0x20c62c785c685ab 0x1cbc419c74b0e0d)) (q (w 0x20de05b8274906b 0x1d3c36e483984c2 0x1a4241ec6b71077 0x210631f883f8e9e) (w 0x210e13081030502 0x8a41484845816e 0xaec0f182eb0ba6 0x69a423c5bb0566))) (q (q (w 0x14304860b0cbe 0x212e06981029093 0x18fa426c5430b89 0x1644140484f9076) (w 0x1a64429c5c710a3 0x1b9430e86210ea6 0x165c20848558dc2 0x2166130828090af)) (q (w 0x1d3242dc0e90841 0x39400b485d8e9e 0x169c410485f81be 0x17c43e348618b42) (w 0x17fc3e748638be6 0x1f3a431c8630ffe 0x78a432c7ff030a 0x46a433c2d305ba)))) (q (q (q (w 0x1314271486982fa 0x21b63a786d090d7 0x6143e6486f8dba 0x1d0432948718ffa) (w 0x9c409b88738d12 0x189439d859884e3 0x21d63a586a68e77 0x21de2f385db0f9d)) (q (w 0x21dc41285f30fa1 0x21e63a286c48fa3 0x1d3443dc74f0de9 0x101243fc4b110fb) (w 0x1d04344488190de 0x220e37a84b08d13 0x1aac31086fd0961 0x126c17085d4910b))) (q (q (w 0x208c2f087cc910f 0x1b8a444c7d11042 0xa32445c7130e6a 0x1d2c369488d85da) (w 0x1004448c6f7111f 0x1b72200c3f30956 0x224e255887b90f6 0x225630d86f70965)) (q (w 0x12ca44bc69104fd 0x225436948998dea 0x1bf637f86fc912b 0x21d4343489b8d56) (w 0x48a44ec2fb10eb 0x1b5214cc4490532 0x101c32984498e82 0x1a3413b4407826e))))) (q (q (q (q (w 0x108236ac6d90c42 0x163c2e1489f8912 0x1a72451c40f1143 0x189444b48a58e86) (w 0x229e16385c6912f 0x1a92454c1c7009d 0x1a9418148ab8e9e 0x362456c74d0c4a)) (q (w 0x111425740d98c6e 0x20fc3524445888e 0x18de12681e2895f 0x85610c821504fd) (w 0x9da10cc17302a5 0x1d3c39648af84c2 0x16842cd87ac8e5b 0x188631086549163))) (q (q (w 0x166c32ac5a50fd1 0x19d437886ca9167 0x1eaa45ac1db06e2 0xa3a45bc5a70b36) (w 0xeb445148b98386 0xafc14643ad8752 0x76c30c86769147 0x22ee24d885a8cef)) (q (w 0x172231cc73f0c71 0x186431e48bd8a86 0x22fe3a586868c7b 0x1f663ce87d9002d) (w 0x11ac460c5350b75 0x231637f868c9187 0x1b5420248c78db2 0x1b5a464c2610dab)))) (q (q (q (w 0x1014465c7090e6a 0x49405148cd89b2 0x233e0df82888147 0x1d32172c2e503c5) (w 0x22b42e448ab9156 0x234643a8304915b 0x1b6244ac8950811 0xb6414646d98dfe)) (q (w 0x235629385ba91a7 0x171a386c74f0e19 0x5f408948d78b66 0x236e23284b891b3) (w 0x76a46ec5970809 0x1cb43a646758cea 0x237e12d83128e5b 0x1e4a470c8310821))) (q (q (w 0xc52471c19f051e 0xbfa472c1890572 0x1a4414148e7895e 0x21d413a48e98c4a) (w 0x564028811c91d7 0x23be163827e91db 0x23c606080bf002d 0x239c13f48f3822e)) (q (w 0x29408c48e7858e 0x23de060811c91eb 0x239e154816511cd 0x1b8247cc59704e9) (w 0x103c3a986e18e82 0x23f63a086ba91f7 0x12c41b388ff8df2 0x1d4c3a086949203)))))) (q (q (q (q (q (w 0x240e2e3827f0d2b 0x19c4482c73f0c1d 0x24143634907800a 0x103a482c371000a) (w 0x1d2c35c490988ea 0x24361b0890b8da6 0x243e09484630895 0x9fa488c2c70605)) (q (w 0x98413f49138b2a 0xacc15d81e2922b 0x54c14e82f08567 0x20fc35b42f182ae) (w 0x185e30c8616922f 0x186605281591129 0x1c1c1ff859309a9 0x1e02383c61b0da6))) (q (q (w 0x1bfc37249198b36 0x103c48ec6991237 0x24861638914923f 0x248e22a80bb0805) (w 0x1f22492c3d50961 0x224425649278652 0x24ae190834c9253 0x24b6026849b0772)) (q (w 0x103a497c2a10621 0x21d417f493187e6 0xf54259493384ea 0x174249bc16b126b) (w 0x1742496c4f1125a 0xd3220bc5b1082e 0x10ea49cc5d10772 0xa0a49dc5b10b3e)))) (q (q (q (w 0x1bfc35f493d923a 0x19263118648927f 0xad443349418212 0x250e0bb83150626) (w 0x78c43382af061d 0xca42044945849a 0x25160bb8944928f 0x1e124a4c32907fd)) (q (w 0x183c00247858162 0xca444a46118c22 0x253632081089297 0xfcc201886f1211) (w 0x16061e28580929f 0x160c2c483930a7d 0x254609381548a7f 0x1a6a4a9c0a50811))) (q (q (w 0x7040f1469b8c46 0x255e093814092ab 0x1a3a457c0b7115d 0x11dc48146238c46) (w 0x1b0c0ed8371059a 0x241c0ed468f8cda 0x25661ea8360920f 0xdc2338c67103b5)) (q (w 0x1cd4399495b8d8e 0xd824aec6fb0e67 0x14144afc4b311fe 0xd824b0c3d50652) (w 0x20224b1c3290a0a 0x2072404c8070bb6 0x207a4b2c5db0bc6 0x207e4b288250bde))))) (q (q (q (q (w 0x1f440b5880912c2 0x1ebe2d087ae92cf 0x105c4b4c59b1049 0x259e19a896712d7) (w 0x25aa44bc8970d6d 0x4224b5c4f109de 0x53c052808d00a2 0x5d403981410286)) (q (w 0x8cc11d82a10ece 0xb9c18182ff03c6 0x1aa40cf82bf044a 0x187c32286bb0c3a) (w 0x11b42ec88190d7a 0x1aec30e86f90962 0x1e441ea816b12c6 0x1f4440f84f1104a))) (q (q (w 0x25ac404859b066a 0x13bc4b3844d08aa 0x225230ec59d09e2 0x1d2c320461f87aa) (w 0x20cc35c47d18d0e 0x259e46e82769013 0x186c4b5c6870da6 0x25be05b827692db)) (q (w 0x191435ec7350d79 0x1e1605b878492e3 0x50a4b9c90b0809 0x49c14f497580de) (w 0x42441684b292ef 0x2454420810892f3 0x16442e3497b816e 0x25fe447864092fb)))) (q (q (q (w 0x22c24c0c45307fd 0xb1c0d88691122a 0x182400249838f7e 0x16843d646098c16) (w 0x1674403460b84c2 0x1e924c3c329130b 0x25bc02881a103aa 0x6c42d087ad12f6)) (q (w 0x182c3df82c702d6 0x1a1435283030466 0x5ac27789830c4a 0x182e30e87bf058e) (w 0x182c312c1c50f49 0xc540c083ec8c17 0x162429f82050a72 0x16743d2825b0b06))) (q (q (w 0x13bc2fe8819093e 0x182c3e7834709e2 0x18943df43ed903a 0xab4452868e8a73) (w 0x163c1fa845508a6 0x20e420284090346 0xb2c34386d312d6 0x1ae444b861b058e)) (q (w 0x2dc130832912c6 0x1efc2ce88b1100e 0x1e7c40b81b1066a 0xfb41ea861d0fb6) (w 0x14fe16c830a87db 0x24642cd862507d9 0x186c369840287db 0x212c42784128c17))))))) (q (q (q (q (q (q (w 0x12b230dc3f301a6 0x24f4209461d88aa 0x1a1e06982610c4b 0x1fc41f988b10a72) (w 0xfb448c81b1066a 0x14e637b893487db 0x1a3e201897f0205 0x190a369c1c50f4d)) (q (w 0x1e9e35486438e82 0xd6c259484f8206 0x242244bc1090812 0x16442e148a587e6) (w 0xfb62cd83ec927b 0x1faa4b5c0b30211 0x2421f6c59b07da 0x1a9c17f497b80e6))) (q (q (w 0x191c46282749307 0x21ec25848c58206 0x262e12b80909313 0x12ca1f6c59f07d9) (w 0x11544a7489b9136 0x166c3d2494f8176 0x20624c7c1c5131b 0xe541f549918b36)) (q (w 0x24a4c9c093011a 0x984473499580d2 0xafc4a2831291cf 0x1cfc307882b050e) (w 0x2f43e783710d8e 0x24843c8844f08a6 0x1a6449183ff080a 0x1b943a786ff0da2)))) (q (q (q (w 0x174441288a50dba 0xd34194839d0772 0x67c0d887a50382 0x13c40268321066a) (w 0x206440b87db0f3e 0x22c4130859d100e 0x1fc41f9898f0f7e 0xa1e2cd859f0fd6)) (q (w 0x24843c881890f9d 0x1bfc36886991246 0x229436e86e50e9e 0x24e4412460f87e6) (w 0x6c43f882870c1e 0x13c40268321066a 0x263c3df88b107da 0xa1e2cd859f0fd6))) (q (q (w 0xa1c363c4310b61 0x216a143c3ed09de 0x61c04a46e588da 0x8040d7802f0f22) (w 0x1a43e781d511ce 0x1d9c2fe825d0b0a 0xf141ea83d7103a 0x1616134819f0362)) (q (w 0x1bd41b188ed0961 0x1e443a788f10d6e 0x6c449088e70d22 0x1341908335033e) (w 0x324479879086c7 0x12a4141815908aa 0x1bfc37c86990962 0x258c35d86bf0e82))))) (q (q (q (q (w 0xd8c3e785fd103a 0x67c0d887a50b0a 0x9840268321066a 0x167c3f583290b56) (w 0x166c3df859d100e 0x20921b1c5ab0dca 0x13c427783631176 0x22c44c7859b07da)) (q (w 0x9fa1b1c2870b56 0x1afc15f86ff0d32 0xf541dc83610bb2 0xcd41a683290a0a) (w 0x1340d889650642 0x217a1a6c7bf04c2 0x45c08e87a500ce 0x1b44491879111e2))) (q (q (w 0x229430786dd0e9e 0x1fc41f9834d104a 0x1fac14385ab06c6 0x16742cf87bf100e) (w 0x6c4458898f0b36 0x1341908335033e 0x45a143c3ed09e2 0x21e4377434d82e6)) (q (w 0x1f0a1b1c47f06e2 0x9744ca43ed8b3e 0x161621b85b088ff 0x105c49c45ab9002) (w 0x105e02685ab0642 0xa122d5c3f30d0d 0x1fb2142c303095e 0x10b421987f30b56)))) (q (q (q (w 0x1f043d783350b62 0x24b40d887831002 0x13bc2788287082e 0x209220bc92d0da6) (w 0x105c14388010be2 0x13be42783048867 0x1ffa2d5c74f0e09 0x105c21985db0bca)) (q (w 0xe4c2c14417850e 0x16342e544338b12 0x150c2e1458989c6 0x183e39685788be3) (w 0xda2343c7410ea5 0x121420e46919216 0x20bc43784028da7 0xabc15a81e28dcb))) (q (q (w 0x1ebe24785d48e5b 0xa3a080c9710201 0x15b23e0c04b009a 0x153c45a47ed8776) (w 0x20f41b247f38a9a 0x20ae3a087309033 0x1cb2427c8350aed 0x216e189831505ae)) (q (w 0x15e242fc58d09c5 0x232c26a487986ae 0x1a1e34387109197 0x219a3a6c86d0e99) (w 0x21b6187831504aa 0x1302389c7350e25 0xffa473c3dd090a 0x32414748ed90de)))))) (q (q (q (q (q (w 0x1cd438448f18362 0x46c01481168e13 0x24b628685b091e7 0x219a35dc82b0d75) (w 0x20ae187831504a6 0x24e60d8833509f1 0x10824a2c2db0515 0x49c09f498f884e)) (q (w 0x13642d586dc932b 0x131419d83290826 0x1b7602284f88b57 0x1afe37f86bf06cd) (w 0x174a4cbc3d906d1 0xe4c26149998446 0x185e30b80049337 0x267615082bf061d))) (q (q (w 0xb924cfc07f02ad 0x131427242e585d6 0x268e4b983649343 0x26960d882bf0511) (w 0x55a356c6af0d59 0x89e1748289044e 0x139a4d3c2e50519 0xc4a4d4c33b098a)) (q (w 0x1c424d5c18510ce 0xac40f147118e82 0x78415e4741856e 0x26643a042bd83ba) (w 0x1b961f986e49333 0xa044d6c2bf0ba9 0x26c63568302935f 0x26ce0f182e70ba9)))) (q (q (q (w 0x15ba4dac329100d 0x14942b5456f8a4a 0x15a629285688ad7 0xcc21a7c321069d) (w 0xc7c1994331863e 0x7260cf81c8863f 0x14f2199c5250ad9 0x6740d745238a46)) (q (w 0x149629287ec835f 0x14b2297c51b0a5d 0x6640de452d8a36 0x6e60cc81b8837b) (w 0xd120ccc1990375 0x14742aa41bb8632 0x14f628e8556868b 0x131a2a9c51d0aa5))) (q (q (w 0x65c0d344c78a3e 0x155628089a8834f 0xeb22abc1811055 0xc244cc43ad88f6) (w 0x15b628e87f28613 0x120cbc1971091 0x183400246158c2a 0x1630980048c1b)) (q (w 0x27a020c6270081 0x19b40ed409f8c6a 0x189e33781da8c27 0x8720edc67303b5) (w 0x19ec10e46358cf2 0x19b63618370843b 0xdc2337c6c506e1 0x1b2c1b846738d92))))) (q (q (q (q (w 0xdc636683708cf3 0x131a1d7c6cf075d 0x1cf42cc44c78e06 0x19ee3a485b68b33) (w 0xeba2dbc7470b6d 0x1d2c04f43af8e9e 0x16663a58598813f 0x102319c7350c65)) (q (w 0x1cd431a40418e6a 0x191e37f86468c6b 0x87232bc6af0cad 0x1d0c358421d8d5e) (w 0x184e3a186128d5f 0x1832336c7430cd9 0x1d14313460d8e8a 0x19be3a2866e8c4f))) (q (q (w 0x1982316c73f0c59 0x1cfc33446618e7e 0x1ac639f86b48cd3 0x76a002c7270009) (w 0x1c9c33941db8e4e 0x1ad637886ea8ce7 0x19e230ac6f10c29 0x1a8c33246798de2)) (q (w 0x193e351864e8ccb 0x1a0a32ec6a30cb9 0xddc00b46838d46 0xc86190801686ef) (w 0x5a1bac375002d 0x1f7400b437b86f6 0x5e3d980168d47 0xdf200ac01506f9)))) (q (q (q (w 0x2c1be46c38f2a 0x46008837c8017 0x131a1bec7990d85 0x1e84351419b8336) (w 0x5e3c98016898f 0x16aa184c3070611 0xaa43c845ab8a02 0x99413189068d47)) (q (w 0x4400a87d88d87 0x1f62362c8150016 0x13e2364c0eb01c2 0x1a6c14046cb838a) (w 0xfe419e86108d9b 0x12e21fcc411082a 0x215441744b987ba 0x15640e284f48d9f))) (q (q (w 0x1bc616f83128dd7 0x9ca184c7410612 0xb5c18946ff91a2 0xc26184830e8e07) (w 0x1c9e110822b0119 0x1cd61fb83f51209 0xda239ec0b10811 0x2c444a473f87aa)) (q (w 0x25fc204474388aa 0x2c43a3c1090e8b 0x11b4212474988aa 0x223c46e82748e97) (w 0x3e4146474f917e 0x1e662a085768f2b 0x91e129824703c5 0xc2a129c0cb0c21)))))))) (q (q (q (q (q (q (q (w 0x11c446b47b3857e 0xf2c1e983708fbb 0x1fce29485748fdb 0x20ae2a0846d0ba1) (w 0x17062bc85c10961 0x1ce2424c493121d 0x1ce42e048d18c92 0x1431d45c18e02)) (q (w 0x1c8429748d781ba 0x21f425648dd8cf2 0x241e22784710fba 0x32c133c2670501) (w 0x234e07c88d2921f 0x132c2cc49998f7a 0x26a622783fe8997 0x26de22784710959))) (q (q (w 0x16624dcc49b0ba9 0x124436244cf899e 0x26f62f088869377 0x26fe24c84930d89) (w 0x2706262854309c5 0x17524e1c59104fd 0xf4c25949c58bc2 0x94e0678252938f)) (q (w 0x1bd434d885d10a5 0x76c35048538e02 0x1f62167c293059e 0x1712350c0f101ee) (w 0xffa4e4c20f0422 0x17224e5c31b062e 0x14b24e6c20f0422 0x1c7628d866d0e3a)))) (q (q (q (w 0x83c10689c31391 0x273e2ee85d09387 0xdc24e8c2ed0ba9 0x17742ea49d38c7a) (w 0x139e01e84e693ab 0x275e108820d1341 0x100c204832d0e69 0xec27349cb9396)) (q (w 0x26e617689b889cf 0x13524ecc49b1049 0xe3426d49db898a 0x29c22e49dd8712) (w 0x19cc30886e90156 0x14742e140a792b6 0x16d42e3445d8a42 0xe3426a45218586))) (q (q (w 0x12c41d185c293bf 0xf5c1b449e188ee 0x2ac04e840293c7 0x2796236841e813b) (w 0xe061c083850e0d 0x154a1c2c33513c9 0x147c26a47258e4a 0x16d42e2451f8a36)) (q (w 0x12c447f836893cb 0x148629088b491ff 0x279e32186a905fd 0x1b123d3c7a70211) (w 0xda24f4c46b08c6 0x174a4f5c6450d7a 0x9562f5825505aa 0x17424f6c335083d))))) (q (q (q (q (w 0xbbc2ea49ef8ab2 0x11dc238867893e3 0x11dc238895a93e7 0x26a61fa89a893eb) (w 0x22324fbc7590b91 0xf5c47f49f981f2 0x42441684b091ff 0x1a9441f828093f7)) (q (w 0x27fe448840893fb 0x12b4500c8910805 0x1744116856a9407 0x21f42e14a058baa) (w 0x1d40a1487d895a 0x28262b085d2940f 0x92c048c07f0121 0x282e17785d28497))) (q (q (w 0x1f40464a0d8ac2 0x278e02d89e2941f 0xf1c1b083a50961 0x275e4eb83029423) (w 0x284e18c831706c1 0x285616281b504fd 0x185412981b70505 0x138a50bc6750ce2)) (q (w 0x4221d1c3a3073e 0x143c3754a1986b6 0xcbc05a84088dd7 0x13cc20b84f49437) (w 0xeec1a74a1d8b7a 0xf5c25844eb89d6 0x18760b2861c943f 0x1722184c2db0611)))) (q (q (q (w 0x156412a4a218eae 0x288e022834e84ab 0x289621780e9113d 0x108236ec0430db9) (w 0x17841844a2781de 0x28a62f085d28613 0x108a515c83b105d 0x151433c4a2d81de)) (q (w 0x10841dc834e945f 0xce42714a318846 0x25742594a338a8a 0x20ac2714a358af2) (w 0x248a415c33b104e 0x23b44134a37911e 0xad418548ed8652 0x13cc14384f49473))) (q (q (w 0x150c48d8a20850f 0x21bc4a44a21904e 0x1cf6194873c9477 0xb6c2ea84190519) (w 0xabc12389428833 0x28fe2a485c2947b 0xeba520c1f30e39 0x20ec2a48337075a)) (q (w 0x222c27143ad90ba 0x28f651e8556875f 0xc3c2eb82230e59 0x290e4a1817705c2) (w 0x2332522c2e50ba9 0x291e26285010652 0x175208fc11f0269 0x16c4cb4a498bce)))))) (q (q (q (q (q (w 0x28ae515863e932f 0x135a525c8cb0809 0x4f2526c4c509fe 0x104a0a3c147029a) (w 0x57c3a4414d81a6 0x293e3a281028e93 0x2946058815f08aa 0x23da529c59b0fb5)) (q (w 0xb8452448f780ce 0x29560b581029493 0x295e05884550811 0x296623a82c710a9) (w 0x9d230ec4750c39 0x8bc0ab4a5b918e 0xfa425f45d78bae 0x1f5a52fc5f514bb))) (q (q (w 0x10ac45d4a5394a6 0x298602883649177 0x45a531c0bb04e9 0x1b343734a6582fa) (w 0x299e31182748d9b 0xc3a534c6230e15 0xee42114a6b82fa 0x65408b43b98842)) (q (w 0x10a42104a6d886e 0x9d4439813494df 0x227e216889e94e3 0x29ce0bd80690225) (w 0x284a53ac6bd06c9 0x284e2718715127e 0x29de21b85ff0b61 0x12e20e804b0841)))) (q (q (q (w 0x109253cc34b09f1 0x1242114a7b81ee 0x135441a85748093 0x29f60bc84bc906b) (w 0x29fe15f807b02ad 0xc2a540c3490849 0x266c2dd4a8390ce 0x2a1607281129337)) (q (w 0x112a2c3c2210b0d 0x296c2024a878902 0x984163828094b7 0x8ec1ec85789513) (w 0xc642818a129517 0x16c2509c543063a 0x1a6c4fb4a8d8a2e 0x21fe43f85c893ef))) (q (q (w 0x252547c43b0b61 0x752548c3e700ea 0x17745064a938342 0x2a560b282fe941b) (w 0x108254bc34f0839 0xf1425f44938926 0x2a6e0e2828e9533 0x28b2136c26d0b31)) (q (w 0x56408d4045808a 0x2a7605b884a945b 0x22a242bc8570505 0x88c19948a980fa) (w 0x18de12086368447 0xacc2ae82450b05 0xb3445a42458b76 0x140c5194a9f8596))))) (q (q (q (q (w 0xae42fb85ba9467 0x2b405e86169543 0x2a1e22f8a869547 0x174a096c29d0259) (w 0xa6c0f142e585ca 0x2a9e0738288954b 0x54a361c6c304e9 0x10e408b412d825a)) (q (w 0x2aae28586ca9553 0x8be11783c10ad5 0xa2a2d5c3f30b55 0x279c0814aad838a) (w 0x2abe19484d893cf 0xa2207dc0fb1171 0x228420848b985d2 0x2ac62ac85d29143))) (q (q (w 0x17c23a5c3350e95 0x5f45414ab388da 0x237e16d88de9507 0x2ad627a83bb1255) (w 0x1eba55bc5591439 0x81c2914ab9857e 0x114c4e342078732 0x1e7c2cd879a8733)) (q (w 0x1e6e19a89088a47 0x130a3cfc5610e81 0x16cc2cc49098766 0x2ade2868ab6938f) (w 0xd3255dc8c70805 0x19c08e434d81d2 0x162c1da856e957b 0x14447a456f8b06)))) (q (q (q (w 0x2afe29b85ba91eb 0x17c24cdc4651335 0xc740cd4ac18d0e 0xc762ee8ab08337) (w 0x28c24e0c4ff1381 0x146c46e4ab1801a 0x1d0e0af874291bb 0x9121d6c47b0759)) (q (w 0xdcc1f742458a1e 0xe0c1c0437387e2 0xeb61e483ac8703 0xfbe227845306e1) (w 0x20aa136c26d0809 0x50a1f8c70f0dbe 0x9da103c5bb040e 0x1a441ff482b834a))) (q (q (w 0x2b162ef85d09587 0x162a52ec5e914b9 0x215a12bc53704ae 0xfba42bc83f1076) (w 0x148c4a484051546 0x9dc53484d8958f 0x2b2621e84bc94d3 0x1392515ca2b0205)) (q (w 0x84410789139226 0x2b3619d84e29597 0x1c0634acf898a 0xd0448240c7801a) (w 0x148c417840f019a 0x19bc377847c920b 0x2b4619d84128ddf 0x164c193852909a9))))))) (q (q (q (q (q (q (w 0x2b4e10b853c864f 0x2b5624e84950d89 0x14b256bc5650bb1 0x164c26c84d503e6) (w 0x242648484bc83e7 0x2b661f18467097d 0x2b6e10682170af1 0x251251fc58f147d)) (q (w 0x7b446e4add838a 0xbf246ec5750af2 0x27f6163826113fa 0x4fc11582031549) (w 0x80e0aa8219027a 0xa0413f803b01b5 0x183e30785c88457 0x2a962d984790b85))) (q (q (w 0x20da56fc18302a5 0xf7c005483784c6 0x177c4e84ae187ca 0x15b6291856c95c7) (w 0x12304c5230c11 0x148c30640058a46 0x1cd629187348c1b 0x184230bc5230c2d)) (q (w 0x148c30a46118a46 0x19d629186748c2b 0x19c233bc5230ced 0x148c30946718a46) (w 0x189e29186268c27 0xfe20edc52303b5 0x148c4e543f98a46 0x235e29188d69397)))) (q (q (q (w 0x22d2290c5230a41 0x148c05348b58a46 0xb3e29182ce814f 0x285a129c52304a5) (w 0x148c54f4a178a46 0x1b0e29186c2953f 0x162a291c5231545 0x10ac3f74aa3878a)) (q (w 0x10d43b94ae58efe 0x1f6221acae50852 0x10c43b84773817e 0x3043ec47df8fbe) (w 0x19ac0cc4ae5817e 0x185433a466b8c2a 0x1f7e21a87de95cf 0x13d2574c0b71265))) (q (q (w 0x1d9a575c1c50a16 0x148c1b84aed87ae 0x1a408d4aef880a 0x19a40dc4af1830e) (w 0x2bc43b241b98ce2 0x1722578c78f0efe 0xf543074af388f6 0x2bd61ea85788c1f)) (q (w 0x2bde237844f1405 0x1b243ec80630235 0x34c51546c991ee 0x2bee30b837095f3) (w 0x2bf61e3833706c1 0x28a257fc5310b15 0xac0e6479f8f3e 0x2bc3c4402b83a6))))) (q (q (q (q (w 0x67c4aa4789816e 0x8c0cb495589ee 0x66a011c27304ea 0x2c0619d833d0a46) (w 0x29e206cc60d01b1 0x11bc4ad4a79838e 0x8442a94b0388e6 0x298e1548a62960b)) (q (w 0xa02583c32515f5 0xd82584c26101a6 0xd2c53d4a999532 0x2c2e10b819894f7) (w 0x108a586c0ef051d 0x264440a4b0f869e 0x26464f684e8902b 0x9d24f6c5951599))) (q (q (w 0x110445a493d927a 0x2c4e19d83609623 0x44a42bc0d310ad 0x3bc08d4b158182) (w 0x2c6616288b4962f 0xa2258dc0e90225 0x1d3c3874b1d81de 0xa8c15386768e1f)) (q (w 0x504016813e963f 0x21d643a82fc805b 0xc0a54bc04b152d 0x37c5394b2182d6) (w 0xbb43d74b23817e 0x2c96074841e8f5f 0xd3a024c04d0091 0x151c45a4b27809a)))) (q (q (q (w 0xf5423a84a89653 0x2cb605b874e9657 0x202626a880906c1 0x2cbe29585291169) (w 0x17c23d3c7a70609 0x1c4456648fb91f6 0x17c447d87530b26 0xd3a47dc33b0a86)) (q (w 0xca42024047808e 0xc4a598c0b7159b 0x94c3384b3385b2 0x2cde0658102966b) (w 0xda426c80511525 0x2dc194874e9527 0x14c306867e9673 0x279259dc23f00b2))) (q (q (w 0xe042bd4b3d8586 0x28fc20743818a52 0x34430b4b3f873e 0x7b42ba4b41819a) (w 0x18b43384b438af2 0x2d1622988b48c5b 0x199a5a3c3ab06c5 0xe0c2bd4b498c4e)) (q (w 0xe841d283609697 0x263e07c898e969b 0x19d25a4cb490331 0x21325a7c2c90586) (w 0x2d4e2a18b5190be 0x13924dbc9b70e39 0x150c2f88b558b1a 0x2c560338b1496af)))))) (q (q (q (q (q (w 0x46a5acc2c10ce1 0xe6445a4b5b8872 0x13921ccc2c505ee 0x18ea5aec2130436) (w 0x15ea115c22b000a 0x2f430841f583ea 0xeac1d085788c77 0x2b8e2478ae296bf)) (q (w 0x2bca5b0c5df0ba9 0x277c1ff4b63969e 0x1ba422d49df865a 0xdbc22d46e98ce6) (w 0x2d9e1f98acc96cb 0x2d041f74b69911e 0x2db60d884f896d7 0x4125b7c2c70b89))) (q (q (w 0x5421a9c41306a6 0xd4c2024b71824e 0x76c34f435387e6 0x260234fc2ad03b7) (w 0x68c13d4b73865a 0xfcc5984b75854e 0xcac19b8afa96ef 0x2d5c4d288bc96f3)) (q (w 0x2dee30b83ee934b 0xb4416b819f03c5 0xb5e40a828d051e 0xe9c5bec5b306e1) (w 0x13a5bfc5c90b8e 0xa4c2e34b8180fa 0xe7c2584b838b6a 0x2e161c6852e873f)))) (q (q (q (w 0x19ea5b2c36b16c9 0x2de214ac443052a 0x1762221c325067a 0x2d2a1e0c1570782) (w 0x2d7c22086e9071a 0x9ae135873a8cf7 0x277439dc44108b5 0x2d2e16d85d493bb)) (q (w 0x99a5afc5651589 0x205416a426781aa 0x78e40a81e285ab 0x219a423c815108d) (w 0x20544a14867902a 0xace40a82b29287 0x216a396c8150e59 0x2054436485b902a))) (q (q (w 0x155e40a855690db 0x1d024d5c8151355 0x20544d94741902a 0x269e40a89a69367) (w 0x91a005c8150015 0x20540084247902a 0x5640a80148023 0xc2212ac81504a9)) (q (w 0x20545224309902a 0x28f640a8a3c948b 0xb92521c8151485 0x205431b42e5902a) (w 0x91640a82448c6f 0x80a570c81515c1 0x20545414203902a 0x255640a89549507))))) (q (q (q (q (w 0x3623cfc8150f3d 0x131a04cca530132 0x205608b80d981be 0x5a5c3c2c50ce9) (w 0x542634017928a 0x2cce12d8b32928b 0xc3a5c4c1b11341 0x21bc5684b8b85aa)) (q (w 0xc5412682d490df 0x67c00b4b8d861e 0x260098009001e 0xc4a007c6370615) (w 0x2e3e16a80178c6e 0x17845c682b70562 0xc3c16886368bc3 0x18dc38142d1862a))) (q (q (w 0x1c0e16882b10e82 0x81a5c8c2ef03c5 0x16ec2d18ac50afa 0x4b40ab4b93897e) (w 0x15aa096c0e5010a 0xed42be810d1536 0x15f625f84bd0b76 0x269c0f18145053d)) (q (w 0x2e5601c8412934f 0x251600580111289 0x9cc01181e705f9 0xa8c15386748047) (w 0x1dd405b87a8972f 0x2e660e2856a8f53 0x104a5cdc53109b9 0x13625cec0d7067a)))) (q (q (q (w 0xbbc2eb44d9898a 0x1da405d876a8baf 0xbbc56b476b8f0a 0x1e1611d805c85df) (w 0x2b5e0b9817f0f15 0x1d760b9817b0eb9 0x29420583fb1551 0x2e3a5cfc49f01ce)) (q (w 0x17b45c682af056a 0xacc121808c855f 0x1bc09e81430296 0xad603f808c827b) (w 0x2e3e2ef82b31725 0x2e3a5c9c88f07e1 0xbac56282b30afa 0x69a175c5df0baa))) (q (q (w 0xbe433d457d8472 0xc2600483089743 0x4fc039812703c5 0x2aa25d1c2b30286) (w 0x148c2024ba581ce 0x11f41c486f3174f 0x1782220c4410dde 0x5e4157447d82fa)) (q (w 0x17b62f68b4a855f 0x1e4c3d885e10f7d 0x17b62f687ce8bc3 0x1bbe17482e303c5) (w 0x2d6a007c127001d 0x243420246f380c6 0x15ae56e856a8f27 0x269a3d8c24d1471))))))))) (q (q (q (q (q (q (q (q (w 0xb6c1868241049a 0x1014221840e861b 0x26605e8098921b 0x80a4d3c3bb0ba1) (w 0x68c1394a39824a 0x175c5c74273854e 0x2d7c5c74add88d2 0x122c2b585d29697)) (q (w 0xb6c46f85ed057a 0x17840048309171a 0x177c2478adc8013 0x2b4c1628914857b) (w 0xf944a243098a7a 0x15ae2348b4a8a7b 0x66433a82c11229 0x5c654581708bc3))) (q (q (w 0x17b601282a7032d 0x78a46fc32f15f5 0x6624a2c2b3132a 0x223c56641998426) (w 0x17e40c28702932b 0x2a160318a8495a7 0x219a51cc0df1471 0x29ac18a8add849a)) (q (w 0xac431b89aa94d7 0x17e453589ab856e 0x2c1e1958b069697 0x2d6e05580b50c2d) (w 0x2c1a5d4cb070809 0x152c2e24bab862e 0x4e0098a38975b 0x271a553c6ef154d)))) (q (q (q (w 0x13144ef4baf8336 0x2baa5d8c833111e 0x2d2a5d9caab0a4a 0x2b5c0894b4b82fe) (w 0xbf256bc0a50176 0x12fa5dac5c5160a 0x2ee62fa8bb787ba 0x2eee377895103c5)) (q (w 0x1f3a007c72d001d 0xbf2300c6010bea 0x152c2bb4bbd9392 0xcec40c840e977f) (w 0x21943008b329783 0x732300c49f103a 0x69a432c02b035e 0x2c2c2e44b3383de))) (q (q (w 0x185c5d74bc3922a 0x2ebe1958329160e 0x2c2e48a8b0b0b95 0xbae234818b05d5) (w 0x216c5e2c2410e59 0x216e0c482d185a2 0x15525e3c6ef0519 0x13e25e4cad11116)) (q (w 0x1dfa55ac511156a 0x1eaa5e5c78f0162 0x2f3e4308bcd9162 0x144455a87c109f1) (w 0x62c21b811697a3 0x25764ae857897a7 0x3ac070859b098d 0x3ae5c9894881c3))))) (q (q (q (q (w 0x1ba25c9c17705a1 0x11545004bd58712 0x101a30ec3f30c3a 0x1ae22c832d00d6) (w 0x1d9229cc88f0a71 0x3943ec4a0180b6 0x157427a4bd781be 0x2f6e23086c497b3)) (q (w 0x130425e8ad907ba 0xf7c1f286c497bb 0x10144bf884a87bf 0x9643b243e587e6) (w 0x25fe11a83009097 0x1ba25efc48d0d89 0x12345dc4be1865a 0x2f2c0ae868e97c7))) (q (q (w 0x25225f2c77f0f1e 0x296441745398a72 0x8ec3b24be788ea 0xfcc437894897d3) (w 0x2fb648d835297d7 0x1a4c34c888f0c8e 0x44c03387d897df 0x150c42f4bf1950a)) (q (w 0x1e3c22a8be490bf 0x2fd6110815697e7 0xc2a5fbc0d5160d 0x17ec2d84bf9831a) (w 0x20525fec51717f7 0x287240ac17f150a 0x131a5ffc5110aca 0x2c0a600c06700c6)))) (q (q (q (w 0x18c55a4c038c22 0x15ce2b98360980b 0x2b441b0846f17ed 0x2e7419d88271052) (w 0x1ab439c482987e6 0x301e4488b2a97ef 0x1d8a604c1b103a1 0x2ae4140476380b6)) (q (w 0x302e4458ace9573 0x2b3c1b085410b01 0x1a4c14045818676 0x303e0f38576981b) (w 0x13962a381b509c9 0x7e455a8007035d 0x2f240d08c088a8f 0x74a5e4c3f30b56))) (q (q (w 0xffa2a3c1d10a8e 0x2fdc18148cb9196 0x302657e83ee97ef 0x30461d686b715f9) (w 0x19aa609c2170b89 0xcf440c4c1595b6 0x27ac0834819973a 0x29f62348a7c93d7)) (q (w 0x16224d9c9f11365 0x1b8c48d87130eae 0xd0423d854d081e 0x13141f980ea8683) (w 0x162621b8bfc81d7 0x232a0c8c19105a1 0xca426285810a4e 0x1b5c35e86d10e1a)))))) (q (q (q (q (q (w 0x2032168c3f31292 0x2b124f8c46d13de 0x119c5ed45638ac6 0x2f6e23689ee88cf) (w 0x20ec5f589f1105d 0x27c61f989490da2 0x201c4da8a611791 0x2b4437186bd0676)) (q (w 0x27b41404a6187e6 0x1b9c371869b0e26 0x223c13649ed95a2 0xfcc56885ab0dbe) (w 0x2a6a136c4c50652 0x6944644bc981ce 0x1b0c1648bbc97d7 0x188c13d8b75034a))) (q (q (w 0x1d3c35387510db6 0x8dc5df4bbd880a 0x305e0298104977f 0x2ce45de864101a2) (w 0x2f4a60cc3f30652 0x1e440c588f701c2 0x38621b80a50176 0x714602cc050a8d)) (q (w 0x102c136880f0a22 0x1c3c5674c1b84d2 0x2a6c40785430652 0x1efc0708c1b0192) (w 0x2af440a470f904a 0xcbc335481582fe 0x101417e803b041a 0x23bc1408267109a)))) (q (q (q (w 0x20fc42e86d90d4e 0x9d4342868d117e 0x9841638815014a 0x20943ed83f30e1e) (w 0x26d4202470f886e 0x9d434686d9157b 0x30761f980e11837 0x834197823915cd)) (q (w 0x99c20282fd0076 0x1b6435388ef0502 0x1a1434688bf107e 0xb1c40a80a504ea) (w 0x16442da8c1d0f7e 0x1f6c5e783f30e1e 0x3002387c437104a 0x10dc08d8bd3017e))) (q (q (w 0x39406c4bd38316 0x62c47b8bd301b3 0x2f3c21b870f0d46 0x20943ed8c188e1f) (w 0x30762f28bcf016e 0xfcc60e85911835 0x1c3c3c08bcf016e 0x20842f285fb103a)) (q (w 0x7142a084f69837 0xcd417b880f0b8a 0xfcc209810314c2 0x1444324883b10ba) (w 0x101440786db0da2 0x2dc1f989b504da 0x233413586d084db 0x2efc338426b880a))))) (q (q (q (q (w 0x9dc41584cd0c22 0x1b5c2ca86230e66 0x9ac06680d10db6 0xfcc4da826d080a) (w 0x1e0405b88250fb6 0x17942fd881d0e1e 0x306c15182a71042 0x152c43c426d979e)) (q (w 0x22d40828413046e 0x192441d83ad0e66 0x1b6c36886d70a52 0xfcc4da84051496) (w 0x1e045e780b70fb6 0x16cc2c6881d0e1e 0x2d041b844cd904a 0x69429483ad10f3))) (q (q (w 0x10145348a4b0da2 0x2dc3ed83f3136a 0x16442c685b3099a 0x306c15382a304da) (w 0x20743878781104a 0x2f3c41085e50bf6 0x20e45d0840284db 0x57445f888f0e66)) (q (w 0x211436786930d2e 0x1efc16380d31612 0x1c3c3c080b704da 0x1f6c24f8bcf07e6) (w 0x179441285fb103a 0x3d455a426d9042 0x13360e28bd081eb 0xb1c0698bef1611)))) (q (q (q (w 0x9b613688068e1f 0x2e863ce8a3917e1 0x8be0ab822f0bb1 0x2fc425b84b51471) (w 0x1dfc0bc879d022e 0xd4a25ac0a5016e 0x1a3441d86470db2 0x28e641c84b78d0a)) (q (w 0x41255ac1c51569 0x9400f874f0c82 0x34c51c4afb95f6 0x16741364a39816e) (w 0x23dc263426d9042 0x5e421b80e501be 0x2fc616481b897a3 0x203260dc70f0f7d))) (q (q (w 0x30760d881c50aaa 0x1b7c01a80990e9d 0xca44138a611782 0x11d407e880707e6) (w 0x15b46058826983f 0x113c60f82a70546 0x201c3ed83f308a6 0x1872605c47504fa)) (q (w 0xfcc4764c1f8176 0x2a6c4078c0b11db 0x209428b847501ce 0x1ffc1798bcf0c0a) (w 0x3086410880704da 0x101420984e70131 0x1adc447883b0e1a 0xf5419d89630d72))))))) (q (q (q (q (q (q (w 0x26626283f30652 0x25940738a9b101e 0x1ffc5e7827d1842 0x208407e880704da) (w 0xcdc0b6890089cf 0xfbc576876700a2 0x2942918a730226 0x2292539c7db179e)) (q (w 0x1d5c41d861716fe 0x232436c86d1034a 0xfcc2298a73080a 0x32416384750fb6) (w 0x5cc5f380d701aa 0xca45e78c1f0f22 0x85c1e785209843 0x17243ee8afd0952))) (q (q (w 0x1af437b88ef04e6 0x223c34d862310ba 0x252436d86d10dae 0x1f6c1f983291842) (w 0xb1c23a8bcf04c2 0x9b43ff88250a43 0x308627387bf100e 0xcf440c80370c49)) (q (w 0x2bf441e882e9033 0x148c30883ef1606 0x20f622980ad017a 0xa0457e82c11631) (w 0x1b5c0d1869b0d7a 0x20f420288c90db6 0xca440c8453089e 0x17241ec3f304c2)))) (q (q (q (w 0x6416082c50c5a 0x188c263828104e6 0x5b407280df0d36 0x252429c8ac30db6) (w 0xca41ea8819107a 0x98407e87db07e6 0x298a072c0c9179e 0x18b61308923118e)) (q (w 0x2c0e3df80e5100d 0x2f3c05e8c0314e5 0x3022539c4530fb6 0x1b5c0d286bd0c2e) (w 0x5cc53984051192 0x1f6c41e80d501ae 0x2f3c3df862d0f22 0x131a539c32907e6))) (q (q (w 0x2c8c19a880f1152 0x2c543b383611052 0x5b4028883b0d7a 0x2b0c36886d702b2) (w 0xf5453989490a72 0x18b43c887db0652 0x14e61f98bcf0f7e 0x139c61089651606)) (q (w 0x2084403826d0ffe 0x19044478abc89cf 0xfcc05b80c90206 0x139c3c0816b179e) (w 0x209a454c26d0ffe 0x2af61f983291102 0x209454d8475101e 0x1e045e780b7100e))))) (q (q (q (q (w 0x22a413687ff09ce 0xf5419d87929587 0x203c3c9c3f30652 0x22a456189651536) (w 0x2f3c05b88071042 0x9b43ff84e70f02 0x22fc5ba88b49153 0xe241d282c1058a)) (q (w 0x2be4422868f0c82 0x34c54e83e50c36 0x201c3ed88a90f7e 0x2f3c1f980b715ee) (w 0x1ffc273878102d6 0x5cc58a426d84da 0x20842ce826c89cf 0x22a610f81c884db))) (q (q (w 0x20a24b2c1d503a2 0x1b4436b883b0d7a 0x2b0e2a488b49053 0x2f1a581c69b1611) (w 0x20823d8c2d90f62 0x1f3a58cc26d10c6 0xe45634c0384da 0x201c608873f06c2)) (q (w 0x1b7c44783f3136a 0x16741ea86e30d7a 0x20bc40e8bcf1813 0x300c2fe8a530192) (w 0x9b444484751042 0x16341d74c119632 0x11d447d833b104e 0x2a6c40783af8a86)))) (q (q (q (w 0x5ba610c5fd103a 0x1bdc39f84b100ae 0x101436b888f0d7a 0x2de432e85230c2e) (w 0x1154229844f07de 0xcdc1ea8a5307e6 0x223c5d783fe80af 0xcdc02b84a90dee)) (q (w 0x20bc2078b9d01aa 0xfcc1ea83af1812 0x15e130847514a6 0x20746088c210f7e) (w 0x9b45e783f31112 0x208460185fd1632 0x1976604882e82df 0x24a23d8c1770f61))) (q (q (w 0x24a6491845502be 0x1e443d08c110f61 0xfcc44484751252 0x9b458c8c0302de) (w 0x34c32e47b1979e 0x207423a87b10f7e 0x17f40b787db1112 0x2c641368bcf1806)) (q (w 0x2fc051416f9042 0x9b617389508147 0x12fc09483dd0d89 0x62c56c879d0406) (w 0x16c11d87a68cbb 0x2eca3d3c76502ce 0x17523d8c1c51172 0x22442544307860e)))))) (q (q (q (q (q (w 0xf8c26148918806 0x120c24686c508ce 0x71407a446797ba 0x22e61948a5a81eb) (w 0x13142c085271495 0x1c3435e84cd101e 0x26d420286d10dae 0xfcc20589850b3a)) (q (w 0x5bc4128c1b0a2e 0x20842c48781016e 0x11343054581979e 0x1d9c5848a5d0d26) (w 0x2dc1f9816705ee 0xc9419b8b108c17 0x186c57c868f058a 0xa8c305884507ca))) (q (q (w 0x1f6c1f98a39054e 0x298a305c0d3016e 0x40c3c88641117e 0x34c305815902f2) (w 0x123c3d787bf04c2 0x16042c48781016e 0x20840b78bcf0f9e 0x182e28885b08b03)) (q (w 0x20923d7c59d0eed 0x223c38683f11382 0xfcc07084050da2 0x203c262833b136a) (w 0x16c428a88070a22 0x2f445e940e1886e 0x20540528a5b0d46 0x26d407087bf04c2)))) (q (q (q (w 0x1e0421b85b10a2a 0x2f3c1f987cf103a 0x3862c0882102de 0x71455a86dd0a8d) (w 0x24e40a643f18a22 0x30622a3c83b0506 0x2dc1f98a5b0b22 0x20562a18ace8dbb)) (q (w 0x292a1f8c59d07e1 0x131419d8acf0ae6 0x1c3435e83f1101e 0x26d420286d10dae) (w 0xfcc205859d100e 0x1b6c17b8b028ae7 0xca451c840507ca 0x1cea4a8c0b707e6))) (q (q (w 0xf9457c86ed0712 0xb1417b86770d1e 0xa9c1518bef1612 0x1efc0698a390552) (w 0x2dc3e7881d0ae6 0xfcc24f858101c2 0x3864108bcf04d2 0x6c4417888b1341)) (q (w 0xa2c064846d0a82 0xbb444685d50ba6 0x207428b8c0a87cb 0xfcc23a83af11da) (w 0x201c3e780e10ffe 0x20841f8880f0b3a 0x16062058bcf04d2 0x9a41f883e5101d))))) (q (q (q (q (w 0x1674403840b179e 0x1604412816f1042 0x32453943e58f02 0x1ffc28b8a6105a2) (w 0x20843c087cf01c2 0x160626483e502de 0x39640e80e50a71 0x1f3c07087ff0b02)) (q (w 0x14e61f287bf0f02 0x1ffc1f285210f7d 0x14863e7878101c2 0x14844128ab701c9) (w 0x1e043e780e10ffe 0x203c1f287bf1042 0x39641089850a72 0x203c28b87931039))) (q (q (w 0x25443df83f11276 0x20840b782690816 0x3f43e780e10ffe 0x3865e780e5016e) (w 0xa9c15182c51689 0x211434783a508de 0x34c30d8af91472 0x2084070898481cb)) (q (w 0x29ac5e2894281c3 0x1cb45c643a582fa 0x29402889a287cb 0x10dc0ca8a6d0236) (w 0x62439683148a43 0xf960c483e48a73 0xf9416f82410625 0x16065518a9287cb)))) (q (q (q (w 0xc3a30dcb6d0505 0x1cee15082bf02b2 0x1c54064891b15a1 0x26d419d88150a42) (w 0x144428a880f100e 0xfcc2c48a77103a 0x253c42d87908a43 0x102c1f8880f0676)) (q (w 0x23622c4c7a104d2 0x298405280510192 0x13241f98abd1782 0x16342c0488b8652) (w 0xafc43385cb040a 0x1c240be8a6b0626 0x1b4436b885d0d7a 0x157429c87911246))) (q (q (w 0x222c40782870a82 0x1e841f9851704b6 0xca429087ff08ea 0x1efc02b881d130a) (w 0x1e0429087ff0b12 0x384179816f179e 0x15cc30040579042 0x1cec41c420585e6)) (q (w 0x8143df8b09153a 0x1b6c34d86490c46 0x1012290c0b704d2 0x5bc1f98521130e) (w 0x15c05b882101c2 0x1e4c4034521979e 0x144428a881d101e 0xfec21d85b10a2e)))))))) (q (q (q (q (q (q (q (w 0x1e4221dc7ff0816 0x1e841f989291726 0x28f43b3457388ea 0x28ac22a81690f22) (w 0x2dc3d080d30dca 0x16042b987be8b03 0x15c29087ff08ea 0x15e070816f179e)) (q (w 0xa8405d826114b5 0x26d45c687910012 0xfcc2ce8195055e 0x263d082f304d2) (w 0x216c3c8845501d5 0x9a420583f1101e 0x3ae00487ff0f42 0x203a157c18907c9))) (q (q (w 0xb4628b8ab705a2 0x1d9c23681630801 0x6840ea8259060e 0x115405d82a104f2) (w 0xc1c0be8b8c860f 0x1cfc40780510a22 0xb4440e83d50f26 0xca407587bf04c2)) (q (w 0x1b6c31184550176 0x1e4449186d70d7a 0x243ff87a1055e 0x7bc167400987e6) (w 0x20e445782830426 0x1efc13080d31612 0x1b6c34d8623040a 0x9a41f989b5080a)))) (q (q (q (w 0x243c080b705e6 0x15c412859d100e 0x2f3c0b7882101c2 0x243c080b70876) (w 0x15c412859d100e 0x20840b78bcf01c2 0x2ec25a878e8013 0x38654d880c80af)) (q (w 0x1014368870d102a 0xca41f980e700ae 0x22f2075c81b1046 0x17d4075416f8d0e) (w 0x245e787fd0bbe 0x2af447a8bc081d7 0x81623a832907e6 0x814157cbc91019))) (q (q (w 0x102c24f843901ce 0x264406420587f6 0x208c2ee881b1792 0x2f3c13e80eb040a) (w 0x2fa204cc77f0012 0x25243c7867b027a 0x22fc447873314c6 0x1b3c14086930d2e)) (q (w 0x3245eb810d021e 0x1e743eb800907e6 0x2f3c0bf82c704c2 0x5c418140eb8ffa) (w 0x8dc2a58659021b 0x99c5ce866b0c12 0x1a6c41d87331242 0x1b4436b82a90d5a))))) (q (q (q (q (w 0x101452d81a50db6 0x98419483f31192 0x3ac47b410f858e 0x15c3c78bd708d2) (w 0x5fc2fa881b0176 0x208c5e785f90f9a 0x15e3fe80090bbe 0x43c368870d1029)) (q (w 0x1f3440d8057080a 0x177c2fc85f51046 0x245e783f30ffa 0x15e194877f0fae) (w 0x144075c16d11fd 0x3240b9811b15e2 0x1dfc60f878f17ce 0x28dc3c7410f88ea))) (q (q (w 0x2f5c41788f70dbe 0x1cfa09ec3f30192 0x2aa402880a512e6 0xfec0be813d10d2) (w 0x206c24f83f30816 0x11d408787cd0bee 0x1dca087c3290efe 0x2f5c08d8aa900c6)) (q (w 0x18b43c7817311ee 0x127c21c810f1112 0xfec04c87bd00ae 0x245e783f30816) (w 0x7c1b240578efe 0x1b5c15386bd032e 0x984464840514b6 0x43e2d188048133)))) (q (q (q (w 0x15e02b81718012 0x1dca01bc03706cd 0x8160c48aa9162a 0x15ec1ff85b70995) (w 0x129425182a30cf2 0x223c18182fd0702 0x1a5c41f87330d4a 0x22d2167c2610502)) (q (w 0xb3c16082c516e6 0x98445f888f04e6 0x17645978798859f 0xa0415f82c1058a) (w 0x11bc16786930e5e 0x1f5c1f9846d08e6 0xb3e5e782611046 0xb460b6823b0605))) (q (q (w 0xc1e29183d106e1 0x1ccc11b854b0219 0x1d643aa866b0d5a 0x196c16388a71206) (w 0x1d445e1410d8c22 0x16fc2ba43818d26 0xa9c2cc8b850706 0x2c04391837107fe)) (q (w 0x104c29184430046 0x1ccc48d86a5173a 0xa0434b8699107e 0x11ec163826107e6) (w 0x2b444788bf08f2 0x1aec2ba4023979e 0xe0c2df83e586c2 0xdc41ff8599071a)))))) (q (q (q (q (q (w 0x10342918b070336 0x9841f9802301ae 0x2b4447847908f6 0xe0c1f24023979e) (w 0x2c1c1b883ff071a 0x150c4f680d70a46 0xfcc05680230676 0x11e423d82c7179e)) (q (w 0xc943744023911e 0x8c0cdc4050806 0x11e423d83f3111e 0xd8418380988047) (w 0x99c5ce840d160e 0x1a4c35c86df0502 0xfcc23d84790046 0x8e1638bcf04c2))) (q (q (w 0x19ac3aa873315b5 0x199c16389211786 0x1e142bd40998c1a 0x1a5c35e873306d2) (w 0xffc1c683830132 0x223c1308baf06e2 0x2f430486290a46 0xcdc48f809884cf)) (q (w 0x35c1f982670792 0x2f416386cf01aa 0x199c2d98381179e 0x98405e860d021a) (w 0x1b3c06a80d7179e 0x2661f982c71442 0x14403480eb0ec9 0x2b1c06b883c81d7)))) (q (q (q (w 0x43619483f31292 0xb3c11b88290bc1 0x183430a840d0cce 0x1af41398b9d12c6) (w 0x1b5c34d86231076 0x11cc08686db0da2 0xf5413087d707e6 0x4365e780bd015a)) (q (w 0x32441e8a3b105d 0x29408680eb022a 0x18b43c781730fae 0x99e19483f3179e) (w 0x103416782f50501 0x2dea167cbcf04c2 0xb3c41784a901aa 0x1bdc5ce8afd12c6))) (q (q (w 0x69434d883b0d7a 0x1b6c36886d7111e 0x99c2028a5b1192 0x9843eb83f30652) (w 0xda133c3d5179e 0xcf437186250d7a 0xa9c0d34037973a 0x100a167c27504ee)) (q (w 0x223c531840517c2 0xcb446f4307917e 0x1cbc18485748703 0x232c38384c50d26) (w 0x1fb41b88529065a 0x2faa184c72b07de 0xe0e2918617065e 0x1a6c37b83990501))))) (q (q (q (q (w 0x1b6c44782a70546 0xe66130840514b6 0x20ba1f2c07f03c5 0x221416843f18d9a) (w 0x2f0a200c3db02da 0x217445285c909c2 0x183449086671076 0x1b6c36881a50d36)) (q (w 0xb1c1f984051192 0x10ee5f380d501ae 0x22242fc84750ff9 0x152c59744438f9a) (w 0x40c17c857b0af2 0x12ec1e28963081a 0x1af4399846902f2 0x1b6c36b878f0c92))) (q (q (w 0x1b7420282a90546 0x102c1fd843d0652 0x2dc07e87d707e6 0x2f3c02b844308da) (w 0x11e423d85f51036 0x129600485df1046 0x16542c8826b1779 0x12d6132838104d7)) (q (w 0xdc43388529177d 0x188c41586170c22 0x296c36d82a70546 0x4121c0c381080a) (w 0x34432086df172a 0x129625287fc8997 0x2b4419a8aab1019 0x223c0cd44138826)))) (q (q (q (w 0x8c3de84130dbe 0x110c05b87d707e6 0x17d440d8bcf00ae 0x177c411847908f6) (w 0x129440280090ffa 0x99422c8afa8047 0xaa45318be504f6 0x2dc07e87d7025e)) (q (w 0x2dc1f984b70046 0x11ec5e780570886 0x1ff42ef882308f2 0x18545a740238012) (w 0x9d42f6896e8337 0x16443c4413816e 0x1af41b0836507a2 0xfcc58384050dae))) (q (q (w 0x1f5c011840d019a 0x206c5e78057016e 0x208c23c847b0bea 0x8e00487fd0bbe) (w 0x199413d857d09dd 0x2f541b882a902ba 0x223c20284030712 0x406884cb096e)) (q (w 0x11ec23c84a50046 0x177c2fa88231036 0x2dc3eb83f30ffa 0x2f3c02b80090886) (w 0x9d415181208003 0xcbc30b8265013e 0x22fc447864f080a 0x1a3c097864107de))))))) (q (q (q (q (q (q (w 0x3f43eb8bf30206 0x2daa011c16b016e 0xfcc2028403065e 0x1c3443580e0813f) (w 0x17642a0809f0da2 0x34c20687bd05da 0x1f5c1f980230192 0x11cc5e7846d016e)) (q (w 0x208c221805708de 0x8e004800108ea 0x34408189950c81 0x2f3c05b83f30046) (w 0x4221805702d6 0x2d8a000c1710012 0x2f5422d85490d6a 0x20bc4ca86de8047))) (q (q (w 0x2f3c05b812187e6 0xc1c3978380894b 0x8e41824381896a 0x24cc45f8b4f0d4e) (w 0x116c154815d14c6 0xcbc5a086150dda 0x2dc1f984050806 0x15e222dc0d1019a)) (q (w 0x9d459f8af305ea 0x188c41d885d0e66 0x116c36d86d10dae 0x3441c0854906d6) (w 0x2f3c05b84a5019a 0x8dc10e445b87e6 0x19d45a783a9037a 0x199c5ba840f120a)))) (q (q (q (w 0x183430a86230dc2 0x170c19787590ea6 0x116c2c8826304d6 0xfcc1c0836b0a92) (w 0x3340698bcf016e 0x171a0dec4a501a2 0x21745ba882b0336 0x2ddc36d86d10c46)) (q (w 0x16cc06880cd016e 0x876194826a8337 0x129406881bd0336 0x66e5e780b707e6) (w 0x8c2a482a71279 0x1d5c202838917aa 0x1b7c48d815d111e 0x20bc3728a2b096e))) (q (q (w 0x2d5a011c0b707e6 0x2aac40688bd17e2 0x1c3442e840f066a 0xa9c15186d11076) (w 0xfcc2098275080a 0x66c4028bcf016e 0x17e43e685f51036 0x243fe85df1046)) (q (w 0x34406687d70002 0x6f602b80d30f7a 0x1a3441d86d91219 0x2dc3eb83f30d0a) (w 0xe0647d880c86d7 0xdac0de85910f62 0x32406980cd0f7a 0x66c4028bcf0046))))) (q (q (q (q (w 0x17e43e685f51036 0x243fe85df1046 0x8e3eb80570002 0x15044068aeb0f79) (w 0x16cc55285f1114e 0x1ef45558380837b 0xd4c20780d3066a 0x1d4c324888f0dc2)) (q (w 0x16cc0de87590ea2 0x206c0cd88050046 0x17e42fa88230f9a 0x241f987fd0bbe) (w 0x2f3c02b80b70fae 0x2dac25640238002 0x223c31186f71056 0x5ac05b809f0db6))) (q (q (w 0x2f3c5bb8056813f 0x1bdc1cf88a4837b 0x6f4368888f1076 0x28ac41187d7013e) (w 0x5ac00080090bba 0x2f3c02b80b70046 0x208c51580d1043a 0x241f9881b0bba)) (q (w 0x4011816b0fae 0x6f65e78057016e 0xa440e28abd1019 0x181c51580c905da) (w 0x2be43de81bd0ae2 0x2f3c05b82f302d6 0x15c011849f0002 0x15d42a4866c837b)))) (q (q (q (w 0x7bc15684d30d3a 0x2dc13a896f1706 0x8743d9897c843b 0x5a4253876504b2) (w 0x1d5c2028a2b02b2 0x246c311888f0e66 0x113c37386df0dc6 0x1f5c372882f08a6)) (q (w 0x24a43c782b9016e 0x2f3c00080570046 0x17dc40d888907e6 0x87600481bd0f9a) (w 0x233c31b800f053d 0x1ef416c81770616 0xae410e80c901a6 0x1e7400481bd0f9a))) (q (q (w 0x15c01189290f1e 0x61f98bcf0002 0x2dc007c16b1455 0x1d9412c853e8047) (w 0x76a02bc15902d2 0x2e0c0f782ad059a 0x1ef451c8855115e 0x1bd43ab892500ae)) (q (w 0x1b9c41d891b0c46 0x17dc15c881b105e 0x1e3c01187cd1112 0x43a011c3f31252) (w 0x2e82000c0090002 0x62c234846d01ce 0x25245b28440837b 0x20344378bcf07e6)))))) (q (q (q (q (q (w 0x241f988230ad6 0x1ff4236879d0fae 0x8ec4fe41db8f1e 0x9bc02e8bb5043b) (w 0x277c4ee83690b1a 0x1af435287591292 0x1a6c44788331762 0xa043498697107e)) (q (w 0x11ec23c82c706e2 0x1bb4395862903b6 0x98401b85230c12 0xf1419481bd0f7a) (w 0x1e3c234818b097e 0x29405680bb017a 0x1f5c0048bcf07e6 0x1ff4236877f0002))) (q (q (w 0x20ec56882ae806f 0xfcc19484050da2 0x23342ca827883b7 0xdc0ed877e853f) (w 0xb1c1838c0c83b7 0x9841f9847b08f2 0x1b6c34d89ae855b 0x9841f98329080a)) (q (w 0x1e3c15488b8860f 0xab4183882286a7 0x2f3c01b81db0f7a 0xde23680010fae) (w 0x76e22f84650d89 0x1e74156cb4b0f99 0x205460a43078efe 0x1cdc411881b1242)))) (q (q (q (w 0xaf432e869b0e1a 0xd8436086b7127e 0x12fc3de83c501ae 0x11a40c581bd0652) (w 0x2b405d80bd0f1e 0x11b43ce87d7014a 0x2a9a0dec40d0192 0xc040b08765049e)) (q (w 0xa7c0d081cb0466 0x12fc234878f0552 0xa241e28051057e 0x1af460e836106ca) (w 0x1b5c35686230e1a 0xca420286db0da2 0x324236879d07e6 0x1ff418381bd081a))) (q (q (w 0x11a454c41618efe 0x1b5c15486bd0f1e 0xca43fe840514b6 0x5fc0b087bd04c2) (w 0xc1c01b840d037a 0x245e783f30ffa 0xde236877f0002 0x20f408689f11035)) (q (w 0x208c4e887bd0fae 0x2f3c236800108ea 0x6dc1a18624821b 0x27c41cc881a82c3) (w 0x1f5c1f98329107a 0x1ef42378473021a 0x423a882313a2 0x1f32086cbcf08da))))) (q (q (q (w 0x6f63bf879d08fa 0x20344358a150689 0xc24411881b13de 0x1b6c368869b0e1a) (w 0xfbc1b8832d07fe 0xe0c13087d70e56 0x43420680d701aa 0x208c4e887bd037a)) (q (w 0xdc23a847308de 0x245e783f308da 0x2b5a01bc0010fae 0x2a243de810d81ce) (w 0x1a6c35e836900a2 0x208c41786e70dc6 0xca425f83c5006e 0x1e3c0c5800908d2))) (q (q (w 0x1ff43bf8bcf0176 0x68c5ac41bd8002 0x20642d583f10c22 0x1ef4105880d04c2) (w 0x6f41758b8f0ad6 0x1e743eb83f30652 0x2f405680a5006e 0x1e3c0c5800908d2)) (q (w 0x1dfc3fe8bcf0176 0x2a6c5e0880c837b 0x434073829f80a2 0x2a243de832907e6) (w 0x208c41786e70d36 0x1dfc0de848f179e 0xdc09087fd006e 0x21b)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,77682634256467102534393941),(2,1805979735667294212),(4,9297920179767735935061),(5,119860593524869),(7,240188780588241027645629972500),(8,119860593524871),(9,67103500276666613709832339),(10,119860593524883),(11,77378373754334914192621728),(17,2865990164976004922440382173463720150985547798),(21,1044931881915957381),(22,8117414157133615939717),(27,5030456037479264321142633945276440),(32,128450951049373550557331463),(34,7969961814377993674887),(35,126457663250575),(36,118761685573767),(37,122060287959175),(43,614076597093145045569487773721),(53,2048733844561317598386226358026257),(72,7674638264415596716172),(76,95043005503199349794541064337861154557484864375029781),(78,12544200348019135275027),(79,9683574666994936188622765056676698160219438653463),(81,86321931665555),(83,17614157431096058850378155918396276740),(99,954862087519248519),(108,138548733993092),(112,1116993324244451430),(114,1182071539537567012644603484763447148583002132),(117,5030456051685360200235290441842753),(122,9187518997881305768087),(125,118209782292615),(128,12138101729434332725256),(134,337588190077174852147650239523490225127446),(135,16980574308),(143,85839452097665674579779604),(144,3726665689088762494996),(150,549711271537550547573542109319),(158,337596000569580558560923590568667779866677),(163,8228238735114278961292),(166,12617964804669589348377),(176,31133049957870936080433159),(183,13245334264205454065726),(184,74959636293042664477745237),(200,77379554359464781218594973),(203,30225580658762184805892100),(204,1324114369768120326),(205,1416251145350923398514824269032576566176522265),(211,1315106069726666756),(215,1026919682631049348),(220,32038674285319895036256262),(221,12027736550504854511622),(228,1035927981531652230),(237,1139547060267884750),(241,102266259734690),(249,901327947130241644526205239364),(250,111225344837124888237309997),(257,4503239674595355761083128193663124),(258,41210611658986027037979723166907547782),(259,5192923328738667914020240177209492),(266,1396146124410445839),(268,8191061518541202309262),(270,314470924531237678898573656081),(273,1144046262788145329),(275,999899734335553686),(277,51509329287318229683920247373133037572),(279,77077876473537963310186646),(290,5192923329041194566386265514852509),(291,869296994543485073),(293,8892267488468502978700),(297,14647012062339038109700),(298,9408924972108614082722),(299,77380587593332631719485585),(307,185595364058453939153253213235993965305797598679408695),(309,11601851327383811903033294147422178917572103274502),(310,9408839379524223475862),(312,1866130252360779871084523250941964),(313,11363649248705133297709),(322,19647332212727234408218646),(323,1121527164670107745),(330,1837537925454864445),(332,155039394127890),(335,41209779968758933367275984966180814916),(342,76473708689088691001565248),(343,1116993324244476006),(345,1139514621251829917),(346,6494042131851214160008),(350,631425892895399069774253310100),(359,762659319474267695125717221380),(360,11806425167262682431505),(362,1148524020670759074),(363,106115154411670),(370,9445881514498435940514),(375,140203236507823),(376,628940642424331266672850813070),(390,633902376256405123156728365217),(398,1148557009375518910),(399,125358554259588),(400,896305396087570564),(403,13134590744420476936269),(408,116561924366468),(409,1144046262788145326),(416,38387232159450403762200638),(422,972895727549358228),(423,126457663250566),(425,5030423849526384564877511260258324),(433,311992929939422362203222278210),(440,15053020595190753755202),(441,131956429430928),(442,923326993851793540),(443,932334193106534532),(445,986377388634980484),(446,119860593524899),(450,972895727079120967),(465,13208337187768711651407),(466,9445602253386978402457),(470,1860056472676393039),(471,38387564205356127261220946),(476,118761685901462),(480,9408839390521353044118),(495,1117016417277452433),(498,837764099563724943),(502,136902083248192),(503,123314344747336099095494722),(504,28412966877252667945926678),(508,119998505593084561080893444),(512,4169401061503622692881),(515,1866192158128120523177374324523020),(521,419244493120719170420776521546877722836998),(523,1121523314164293758),(524,9445881502955711504567),(537,9445818464106941358256),(538,119311306506264),(541,1416234810301726839448864548010531077642166292),(545,9482766000938252165184),(546,12986944727088527310875),(548,3449173),(558,210015244607582),(563,77380403125888046870036637),(575,72845455238512379174199438),(585,120411020517526),(599,2629943),(604,77380144799411771899838671),(611,138548264091780),(614,1121523315171057833),(615,126035018155287723565793317),(620,13134550211474074664996),(626,108203030288100962167349295),(627,761194658957279365),(629,131407277514886),(655,1603340298196131908),(657,15089819494550180372486),(658,1144046262788087982),(662,1639371844329504812),(663,1639370194458083372),(668,77378373691277921869865113),(670,9298172442926567243921),(675,68627683403847410861092449757736149014),(681,13503521126143398363182),(682,1612345298226176038),(683,1153027620096721041),(689,9408979015306290381007),(692,1144046262788341934),(694,314470321470415540720478142508),(695,633902075796053850299794063534),(706,1153058409375604889),(707,77380144857966262831538351),(736,8762315419703491873508791253598240),(747,9445881505701805949078),(760,14093884496544566927454),(772,1751936540138848260),(773,1153058409308422313),(774,1769950938648330244),(775,314470926191642827008533577776),(776,1787965337157812228),(777,1751958533056086060),(778,1823994134176776196),(779,1842008532686258180),(780,48664761806122536823029828),(781,93700311349824331536810006),(782,38386973832974677137661972),(783,34155733486841473364394004),(784,3514653),(785,3547445),(787,1769972931565568044),(790,29319587441478195374104605),(793,3481873),(794,128452426897000134244352014),(795,869296994543542434),(796,3252503),(797,119989023840511190087385094),(798,3350807),(801,3449113),(803,3514649),(804,3547417),(810,16980574292),(811,3547421),(814,42540326499454122751438827206739148948),(816,3252517),(818,3350821),(820,3252519),(821,30830043577577798159613956),(823,14499618272979467206722),(824,1783483730447679532),(825,14794766178158820032578),(826,1819512527466643500),(827,1842030525603495980),(828,14942340130748496445506),(833,3350833),(836,3449141),(839,27808430166941764950343700),(840,1535784652907249672),(842,3137847),(845,3547447),(847,32038895677780574146494492),(848,136353871487108),(849,1134992872366907445),(854,3547457),(855,3187015),(856,3252551),(861,3023177),(862,3481929),(863,1932101420115869704),(865,51177427936563469212387987540404125700),(866,136354073264332),(867,1153058409375522969),(868,614083548232077333611588821138),(869,1044962120432017577),(873,1013428677844263110),(874,25692699239112873404039188),(876,3514709),(882,3468402264857574031380),(885,1148550411634270377),(887,105015642783906),(888,9445881489758954578080),(889,5030592243528567645568295047970951),(894,3514721),(895,19647258416744840498020384),(897,77380587377132908953485472),(900,3481957),(902,3383655),(903,314463067251302464755457007636),(904,3449191),(905,3481959),(910,33853944744784538091667500),(914,14610325770565971460142),(915,7047444454062500708488),(918,869298643609600157),(921,3481969),(922,262468981064678267941168398340),(926,12544240884268098887705),(927,12101573076292473487368),(928,1139516821281816738),(929,3579051200253008257049),(930,1265562078530797588),(931,27808430103891370167140360),(932,3579051193653321211912),(933,118207567093831),(934,3137877),(935,15384967400829514850324),(942,88520953921552),(945,1035907085977722889),(949,810733705034899477),(964,954848886466486293),(970,14429962423),(973,12618469232568678670418),(975,77078356138407532741238946),(979,74958713987342733230153748),(980,8264952076524132671509),(983,136899399024664),(992,13356163207),(1000,2531609),(1004,136349240836228),(1006,1720444883154198590),(1007,1121515609998917656),(1014,123314603042287727034376258),(1017,111225344864159682825683021),(1028,32644834507279763107266628),(1039,141303955308656),(1043,1540287703718486098),(1045,11363649242107861958661),(1046,2892057),(1047,1540282755446382614),(1048,1720444882952806462),(1049,3416421),(1050,279807698323500494243930701892),(1051,11363577188362718978073),(1052,11363577188362450542617),(1053,3383639),(1055,3383607),(1056,2547993),(1057,18740379584583234373206036),(1058,25691961310803128658108438),(1059,5192928284428129117191315299475606),(1060,139102919516317),(1061,1116998822339616784),(1062,14093884496544566927422),(1063,13171484235866900856880),(1064,1396183508611162134),(1065,13023973324872827199510),(1067,15237433991081509568537),(1068,1396149973036736534),(1070,3383679),(1071,108203546882508916916019270),(1072,181),(1073,141303955062848),(1074,70126110063690805182537894),(1075,106115691282594),(1076,972883632652992648),(1078,9445818439364976591008),(1080,136350247157824),(1081,2531613),(1082,1391648023146627120),(1083,141304358969408),(1085,2892119),(1086,38387896273767753061204000),(1087,38387453493361538668937248),(1088,1544781406935744532),(1089,1855536379099480096),(1091,140754602877121),(1092,17248010304),(1094,17114259606),(1095,3416405),(1096,29319919527918515348176916),(1097,12654903335411828523040),(1098,29319845709414273399390228),(1099,7140250064340488503568602849550356),(1100,1855536378965262368),(1101,1445708812874547232),(1102,11400380605617169367072),(1103,136904298913942),(1104,115465033918161135642271766),(1105,12282150975),(1106,12618144956902162473030),(1108,1035927981732978822),(1109,3137857),(1110,38387453479834795660148768),(1111,11363577185613537116185),(1112,2039860),(1113,2072660),(1114,262470492037476332793191841836),(1115,2072628),(1117,140202162692249),(1118,14093884491596093440062),(1119,3416373),(1120,9445872508950931939516),(1121,9445872508949925167261),(1122,18135842874288826065534996),(1123,2793781),(1124,25692699239113973116993556),(1128,3023129),(1129,14429986999),(1130,1153060607593250925),(1131,25994340335139282386731012),(1133,77380587521269540660576461),(1134,61146779990769587196180854342714753090),(1136,115465033918152339079282710),(1137,10939973686),(1138,9445872482559699689625),(1139,77380144799408473029337248),(1140,1860016886029533206),(1141,1445688469291941908),(1142,3800484194429753286741),(1143,11437553318590417354790),(1144,12281241623),(1145,972865490711134341),(1148,1387154318989631508),(1150,3449161),(1152,31435650401713008331194376),(1155,4685909893919564873760),(1156,9445746396616225054880),(1157,2793801),(1159,1396149973036507155),(1160,11806488200064608370720),(1161,886458763938104537795170590758),(1162,1396149973036736550),(1163,2695479),(1164,16711352344),(1166,2810167),(1168,11437553318590417379366),(1169,12544222866021097578525),(1171,1026926273861558336),(1172,29319919496391666742566937),(1173,117661570228358),(1174,1153058409979633880),(1175,9445602264932790042685),(1176,1540282755446382662),(1177,19647332235247982129446932),(1178,1585329197751697440),(1179,12987016787981905698841),(1180,127558851551271),(1183,3514697),(1184,1950076232515354632),(1185,1153027619291414685),(1186,626464157218722869561577939092),(1187,1531279404817883156),(1188,1531279404817883218),(1189,30528956027997586645581844),(1190,1873515038850056200),(1193,1531305793096949828),(1194,71939646596761015184359593),(1195,8117414171977224265868),(1196,12101573076292473503812),(1197,14610298737421724516418),(1198,13023910283276955811888),(1199,31435650392705809076748320),(1200,34155881083315910609518624),(1201,12101573074642400837702),(1202,70126183859670450447646854),(1203,102770058244436240212721684),(1204,17047691390),(1205,10330415389651463372805),(1206,15384967400829044949012),(1207,11363577184513824161817),(1208,2695449),(1210,66497856775238581375606917),(1211,104466222637213),(1212,29319845686869884097691656),(1213,62870636653085369849487502),(1214,1720444882952634419),(1215,96716463925156081618386961),(1216,12544222866021097775172),(1217,1873533183275270176),(1218,16913473636),(1219,138555175903301),(1220,1544788004810915872),(1221,72845455256526777146785932),(1222,2039976),(1223,1013431976379195575),(1224,7261652348774667755357265938145318),(1225,594278926303732231058777817224),(1226,1878056575655624724),(1227,12101573076290526978065),(1228,136353871831094),(1229,77380587521266241387331744),(1230,1153027618216861757),(1231,8191210148874247389329),(1232,13208364209916567396390),(1234,7748766888976957276835357435682910),(1235,1153061707239252167),(1236,1531277205727518788),(1237,77380587521253595929714850),(1238,140754602934335),(1240,1950094376940470304),(1241,1153061707238965410),(1242,138553766617157),(1243,479138676391014217953052519052876662013984),(1244,140754602877111),(1245,9408956492909435797708),(1246,140204712845505),(1247,136354408882380),(1248,13208440776058035019846),(1249,14094708658021262041135),(1250,1148557008100139198),(1251,15385156568508619440178),(1252,1720444884831576111),(1253,6896281739058667973788143892611076),(1254,1720444882952527919),(1255,1148557009375576286),(1256,140754602934455),(1257,10293760624173689438274),(1258,1148557009375445182),(1259,7261894951168312449307894763348000),(1260,138553432137854),(1261,13134568226422474448964),(1264,115465402853049207104331808),(1265,12101532540045589946385),(1266,1720444884026376251),(1267,19647332235236435579551764),(1268,1139547059999326365),(1269,31435023095294520595759112),(1271,1153061708514517214),(1273,122408425186410819356295234),(1274,119688342092277903713206338),(1275,1400689310483333182),(1276,17114521783),(1277,29319919473846178935898120),(1279,1589821251701473300),(1280,136349105725449),(1281,29319919527918515347783700),(1282,9445881515601102094542),(1283,66498484090639526938181777),(1284,1153061708514181295),(1285,140754603065519),(1286,140204713058479),(1287,6493974569610130817159),(1288,106397573658627413702639648),(1289,572019281995890755),(1290,11437445232199360462895),(1291,3456759802610970293228846808983953707041439748),(1292,10330541510782464761876),(1293,12544240884268098854917),(1294,1148554810150944999),(1295,1585320401456857105),(1297,126457663250569),(1298,15101255833),(1299,999917878961954969),(1300,1148557009173881022),(1301,28412966877236173258014740),(1302,972861642218995745),(1303,1002765588071216758497387053122),(1304,1035946675980648582),(1305,1612350795918622799),(1306,279807698175895011507852148768),(1310,1153027618351849617),(1311,14093884491595489370191),(1312,33853944744784538091667493),(1313,9445881505703013925021),(1314,9445881505702342918306),(1315,3800484189481279455252),(1316,140204444467393),(1317,267426484283635822124312592404),(1318,13134590746619634556964),(1319,27808430103891370167156756),(1320,3579051193653321211926),(1321,67),(1322,10330613566177009647636),(1323,12544222866020157857817),(1324,103670074941846170930438166),(1325,25692699239116721896177684),(1327,76473450434700800018350225),(1329,11363577191111095369757),(1330,972883632652992660),(1331,1950091627557437460),(1332,257522057164172478927826354196),(1333,77378373745318368619266201),(1335,1121518367436087446),(1336,227799103071384259407772860436),(1338,1914087020935282696),(1340,1044962121572753543),(1341,127008492937351),(1342,9445872500154973225117),(1343,999887088273317903),(1344,999917328668999815),(1345,7121289985950399873177),(1346,761196308224704647),(1347,1139534415481462938),(1348,11437553318590417379350),(1349,13577312605488242237457),(1350,1153058409979510953),(1351,77380439978843247753199768),(1352,72845344589573134576918664),(1354,11806353092076257116189),(1355,1035949974583173326),(1357,127005875314838),(1358,84628017489329076144701465),(1359,2576128490155799620174094440783916),(1360,9335137998564367016093),(1364,614085967227608350223638904980),(1366,127006345191593),(1367,13134550210374361849892),(1368,1035946675980648595),(1369,14094316844858177626215),(1371,140204444623079),(1372,93701196901641104059154454),(1373,1391662868097286164),(1374,3800484194429417725972),(1375,9445872508950931800237),(1376,13245334269153927553118),(1377,21103786620225480697436294949256937516),(1378,1148557009174143198),(1380,5192910944804581875748044407046296),(1381,886458763716739078921877053478),(1382,1531279404348096532),(1384,1540287703248683030),(1385,9335065917328345866402),(1386,140204377366732),(1388,77380144799411770892746909),(1389,13577312602188096593959),(1390,869299743322611874),(1391,8302034716959037333646),(1392,1013429776952729733),(1393,140204712927415),(1394,1116979029519540358),(1395,262463237744553761983627837444),(1396,210469454010749894714980565017),(1398,138548129570897),(1399,462801633109047799366691630839095225655302),(1402,13577312605488242499632),(1403,29319808824936074953621524),(1404,28412966877248818111520788),(1406,12101532540046865457220),(1407,77380587593332633129058480),(1410,13503521126143398363185),(1412,11437373172956055117849),(1413,520002970203373534781682071319324047876102),(1414,118209782268057),(1415,8486475169637231411334),(1417,12101532543345400348740),(1418,6235720159176139391109),(1419,7969961814378463568008),(1421,968361891083747464),(1422,968378385771577497),(1423,15089914069593136472110),(1424,11806353092076257017881),(1425,761194658957254801),(1426,999917878962077849),(1427,126457663250599),(1428,18777597050402363529304283675741339692),(1429,12987079847173117673559),(1430,15384967400829514850329),(1431,2292182188181463838263381710028846),(1432,12544240880419607060505),(1433,1315106070867517444),(1434,2150098843603716468584700197396484),(1435,10330424396850718212115),(1436,15385039467769401614361),(1437,2271793298505211346584496205070345),(1438,1720444884026400827),(1440,15089828501747556081668),(1441,13577312605488242360365),(1443,311994441502547770308997775426),(1444,32040297616812779986280454),(1446,1477237858758156356),(1447,14905541226988472623148),(1448,7748766872050630666602952947974206),(1449,945894393560867997995703517246),(1450,13208422760010325221414),(1453,15089819494548301324294),(1454,13208337187768711503919),(1455,9408979015306290380975),(1456,1148557008301703358),(1459,1531279404482338836),(1460,1878056575789867028),(1463,14093884496544365289527),(1464,7010605009111415439502),(1466,11363649248705133256724),(1470,123315119627687931564097602),(1471,8276168942867201469388755357417534),(1472,7305658333200229924999),(1475,122105418783589787358388268),(1476,13208620918393929523301),(1477,77380661164111952772087968),(1480,1148522920823586978),(1483,14905446628856040955950),(1484,72544367648387123878633639),(1485,9335137996365947764900),(1487,614073573745443193296905740309),(1489,626464157218677832465591206033),(1490,614085967227608362868492411028),(1491,1012737713966424133435226759174),(1492,56494339979131811446129343966883233798),(1493,32039855016569794759639046),(1494,14093884496544566591535),(1496,126034354081518715711144013),(1499,77380144799411771899764896),(1500,76473450434700800018735264),(1501,549700692219197857197966205078),(1507,100616857993366),(1509,1116978479696093205),(1510,1474612),(1511,52),(1515,136349710737540),(1516,1085495069048692902),(1517,1153061708514517087),(1519,1117016417613070540),(1521,9335137992517053178016),(1522,614065413200738163195948572694),(1526,1062255322732092060519150829588),(1530,8191151602079091572878),(1531,1661864000788758560),(1532,7121298999746992775313),(1533,1121528813937500376),(1534,1121528813467664553),(1535,1148554809680715945),(1536,1135000025098764425),(1538,5050894465311373113922152805220505),(1539,12581251477551507538007),(1543,111225344864161882049978405),(1545,14093884496541143916583),(1547,1261021641035644935),(1551,38386973832974677137858589)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2569962,get4 s2569962 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2569962 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11a415c825b040d 0x29405d878f11ca 0x43415641bd832a 0x1ff43bf879d0012) (w 0xa7e14f8112821b 0x2665e780bb0131 0x24c41b889c70dbd 0x2034262833b0682)) (q (w 0x1b141bf8535048a 0x206c5f1865d0906 0xb1c06b85230132 0x208c14f87bd04c2) (w 0x43ce87d707e6 0x2423480a5006e 0xca405d878f0316 0x1dfc3fe810d0192))) (q (q (w 0x1e7415e4099979e 0x1f3214fc18b0192 0x1e3c14f8099037a 0x245e780a50176) (w 0x1ff4264877f0002 0xcec0704099821a 0x1014368883b081e 0x38606483f30652)) (q (w 0x2854525858d1615 0x16ec33a86670a4e 0x1a6c42e860d0c2a 0x68c0d282a10546) (w 0x232452d86db0da2 0xca41638261080a 0x6f63fe87d708d2 0x217430b8b7f1261)))) (q (q (q (w 0x1a14196832f1076 0x1e3c1548a6314b6 0xb1c06b80d5037a 0x208c07087bd04c2) (w 0x1f5c0048bcf07e6 0x26408680370002 0x35457187fc81ab 0x13b428c40e18012)) (q (w 0x7f40ea81cb158a 0x4440f182010a6e 0xacc53e826d0b76 0x175c3ce8469053e) (w 0xd4c0bf80c9091e 0x35407087bd04c2 0x40048bcf07e6 0x4343fe84c90efe))) (q (q (w 0x243fe82ad0132 0x2e9204cc77f0f3a 0x35624f840b07f6 0x307c070c1730f1d) (w 0x10e4364410d9046 0x1ef408680d5017e 0x1b9c3c7869b1512 0xfec411882f183e)) (q (w 0x35624f8bcf0816 0x2e7c5e780bb01c1 0x11ac10340e18242 0x17542b28ad50566) (w 0x58440685d3063a 0x29405680bd0c2a 0x9843ce87d707e6 0x101414a84ce8243))))) (q (q (q (q (w 0x484372827504ee 0x5cc13986750cee 0xb041628623111e 0x1e3c37386df057e) (w 0x984316882f07e2 0x3542de80e10f7a 0x40048bcf07e6 0xae453540d58992)) (q (w 0x223c491878f0312 0x1e741f9882f0dbe 0x245e780d50f9a 0x26401b877f0002) (w 0x2fc37987d881ab 0x102c1fd8aa9162a 0x208c60f878f093e 0xca421d40e1979e))) (q (q (w 0x1e3c0b980e08243 0x3245e78823183e 0xca4075811481c3 0x3ae24f83fb0872) (w 0x282a0b0c2c1170d 0x32407541bd8aca 0x1e3c0b9840b014a 0x1ef2075cbcf0176)) (q (w 0x230c56a41fd911a 0x203415089ef0403 0xfcc1948abd14b6 0x4004881b04e7) (w 0x2f3c316878f04c2 0x10e4133429587e6 0xa5424f840b07f6 0x3842de80c903fa)))) (q (q (q (w 0x219c00b40e181d6 0x5f453582b70562 0x35407087cd002f 0x1e7400480370132) (w 0x298a01bc77f0002 0x11a43c780bb1576 0xdc0874099889a 0x10f453e40378012)) (q (w 0x35620583fb08da 0x2401b80fd0002 0x10f423340e18ffa 0x66c40d40eb82f2) (w 0x2b8c41180e101d6 0x1f5c004840b07f6 0x1ff401b80fd0002 0x2d3c4bf867681c3))) (q (q (w 0x22fc3558b75106e 0xaa405b86410c8e 0x1545a041fd82ba 0x19e40fe81030212) (w 0x2dc1f9806b06e2 0x11e423d815d0552 0x195c08f8ade80ab 0x1b1406486db0102)) (q (w 0x117c2328be50806 0x1d940c18ac9089a 0x102c1fd846d00aa 0x2dc07e87d707e6) (w 0x1563c7815d0552 0x1b141f1843d0985 0x1ae5648be30906 0x12341ee843d0981)))))) (q (q (q (q (q (w 0x1ac22f84650d8a 0x2532035c40b07f6 0x2dc1948b2d00b6 0x60c3b2815d0552) (w 0x1540cd881b00d6 0x1f5c0048ae31046 0x2f3c3fe80fd0002 0x1ae01b80e10f1e)) (q (w 0x1b5c04f86bd15f9 0xfcc194840504d6 0x5ac23a8a2b01a2 0x1bbc148409f816e) (w 0x2f3c3eb809e81c3 0x27e01b87bd00d6 0x14d414781bf1731 0x11ac00780c9108e))) (q (q (w 0x174c236849d15aa 0x27c41189d105da 0x2dc000879d0012 0x1ef40358bcf006e) (w 0x27442368928801f 0x3c3c78c1f1046 0x1ac5e7800107e6 0x3e0b880370f7a)) (q (w 0x11b423a89d11045 0x1ff407e80d480d7 0x1b9c3118838813f 0x2be441783f105ee) (w 0x3560698261016e 0x57453187d11539 0x27c06a411f84c2 0x20e204fc11f0f1e)))) (q (q (q (w 0xb1445f8677054e 0x1a3c32083ef0582 0x5ac52a8473108a 0x34c06a809f023f) (w 0x1f5c00483f3001e 0x2f3c01b80b70002 0x1e745698008801f 0x2b220b8c00f0f9a)) (q (w 0x11b407e840b07f6 0x24ba0cdc7fd030a 0x2c2441c8259057e 0x56c34d86230eca) (w 0x1a3c201878f0db6 0x6140cd844d08d2 0x34c3fe80b707e6 0x7be0f7869e8337))) (q (q (w 0x84c09881fd8526 0x188c1418839115e 0x1b941f886e70d36 0x34c0cd8af9105e) (w 0x1ff40b887bd04c2 0xdc05b80010012 0x4c600787cd179e 0x223c37b83d70955)) (q (w 0x1d943c7892308aa 0x5641f9818102ee 0x1ae035879d0e06 0x27120b8c30d0e05) (w 0x57c347421385c2 0x84c411426788aa 0xc42109c46d08ea 0x5640b482bf1096))))) (q (q (q (q (w 0xae41098af907e2 0x98406982670f1e 0x1f34098806b0f7a 0x401b80b7001e) (w 0x60048bcf07e6 0x26000859b0011 0x50201bc1a112dd 0x294c5d44131824a)) (q (w 0x1bdc37a888f075a 0xfcc57b83d50962 0x48623a812084cf 0x47a135c87b104d) (w 0x35405b8a5307e6 0x2b7418740d581a6 0x47e0c289ab062a 0x11541f98c070805))) (q (q (w 0x14dc16a41858176 0xa4e4bb81e28523 0x223c45784d10809 0x20bc37386df0c46) (w 0xa5605b83f301a6 0x1e8a14fc08303c5 0x1e8a156c59b0002 0x166c3ce877f002e)) (q (w 0xc7414885828563 0x81212ac2550ab2 0x1e3c09e811b00c6 0x10e40be81850f46) (w 0x17e4221881b0ffa 0x102c1fd82b10bee 0x206a102c59b0efe 0x954148c8050a0a)))) (q (q (q (w 0x81444488230b46 0x20343ce82ad09fa 0x219a102c8b70b36 0x15945144255856e) (w 0x166c4098204855b 0x1ff428183ae840b 0x17dc2fc88891036 0x8142cd83f30562)) (q (w 0xac623a819a840b 0x66a15ec8710e05 0xb54156419b8426 0x43a109c741056e) (w 0x1ac15e4295852a 0x43ce82950f7a 0x1ae102859b1026 0xac43fe8ad30f79))) (q (q (w 0x1e74102806b08ea 0x66c14a406b8b36 0x20e20cdc8130002 0x197c14ac8af1666) (w 0x1eac03587a2855b 0x15c133406b8b36 0x34c06880cd0f7a 0x1e3c15c87a30046)) (q (w 0x206c3fe80b7030a 0x166c40987ab0886 0x1ac2fc85f7040a 0x140c40640238b4e) (w 0x1ae0cd87bc80af 0x1e7c40685031035 0x1ac0b882db0426 0x204c3d587a30002))))))) (q (q (q (q (q (q (w 0x222441185a70f3a 0x8e01182050b36 0x1f32035c0c901c1 0x1b12011c59b0046) (w 0x4fc0a1812900ee 0x346095844a819b 0xb92095c21f0b05 0x5c615982bb0ac2)) (q (w 0x25f2095c2290255 0x5743c541859156 0x8161738b908337 0x1e8a109c6ef02ad) (w 0x213c526421f8b36 0xac62a58ac284cf 0x16ea15bc91d104d 0xaf615981e30a76))) (q (q (w 0x2e5a16ac26114c5 0x151459442db846e 0xbae060897485cb 0x9d20c2c1851265) (w 0x1a9c42e88bf12fa 0x9d2180c2fd0d4a 0x984163830790ea 0x2f5c01381468613)) (q (w 0xbbc08b811d0b72 0xfec21c8173037a 0x9e3ce82b30816 0x289a0a3c4910849) (w 0x141419341bd8856 0xc5618d8734861b 0x4b20b8c5dd02e1 0x146c597400d801a)))) (q (q (q (w 0xb9628e82e4825b 0x2b2a101c1730405 0x13fc1334327836a 0xc6618c8b7e84cf) (w 0x4a006c3790019 0x17e408f4013817e 0xc6622e8318823f 0x221a0c5050011)) (q (w 0x16c08443438a02 0x1e6c411434582ce 0x2f7a1a9c6eb0d96 0x1ac515436b8906) (w 0x1541f4825702ba 0xd1407587650f1e 0x206c32481c50bea 0x140428286db101a))) (q (q (w 0xfcc20583fb159a 0x8c00784fd0f3a 0x2b8c41188130efe 0x177c3fe40558b36) (w 0x1c3c06a809f1046 0x1ae011859b1026 0x20ec1a980550ff9 0x1414368880d1036)) (q (w 0x168c4028acd0a02 0x3c27e806b0f7a 0xfcc3bf8023043e 0x1562cd87ab1026) (w 0x1540878501055d 0x204c011821f001e 0x2f6c139406b8b36 0x1414411881b0bba))))) (q (q (q (q (w 0x87c00787d70242 0x18b43c782611026 0x8c03587bd0ffa 0x27e2cd83f30f56) (w 0x3c04f85011019 0x166c0118813043e 0x3562cd810e813f 0x27e2cd809f021d)) (q (w 0x4a406080790281 0x1b1429b865d14be 0x230c2dd80c906d6 0x17d45f1878f1512) (w 0x206c15082a90d36 0x2b342828a5b0db6 0x204c10f800f0652 0x27c04c805502fe))) (q (q (w 0x1ac3de82610046 0x1561f9859b0f56 0x141440689ef1035 0x208c2ef848f0a02) (w 0x8c10f800f00aa 0x43c04f859b1026 0x1414087400f8b36 0x169c00740559036)) (q (w 0x1bbc4cf8bba801f 0x1e60ae810280d7 0x55204cc8e90c7d 0x61417f409f8252) (w 0x43e2d988b481d7 0x4860b2816b0ed1 0x5b41ed889b05a1 0x95e05d878c830b)))) (q (q (q (w 0x2852139cbf505e1 0xabe163854f13ee 0xb4611c82370ced 0x11d4086813d1551) (w 0x10e43fe80a51046 0x2dc3bf83fb0816 0x27bc0138200821b 0x168c4028501101a)) (q (w 0x1e3c3bf810d0bba 0x3c05280bb016e 0x204c10f80010046 0x169c3d540238b36) (w 0x402a859b0046 0x8e2cd8813043e 0x25140f0855d12a9 0x140440682450a6e))) (q (q (w 0x2f8c54288051256 0x11a427e879d0b46 0x420585f50316 0x8c05d878f1026) (w 0x2dc3bf80a5043e 0x402a859b001e 0x166c3d5821f1026 0x32454440018b4e)) (q (w 0x8e00088b2801f 0x1b0a013c59b0f79 0x4365ba827b034a 0x40a09ec95d0961) (w 0x67c14741e1905a 0xbfc16d8302833f 0x2f1a122cb4f0403 0x2b84047419f833e)))))) (q (q (q (q (q (w 0x55a0a5c1290296 0xecc04942db8102 0x78a1a9c08102ae 0x8dc08642218442) (w 0xde611c8b4e86d7 0x52e03781790295 0xc12086cb970219 0x19d21bcc2ff06f2)) (q (w 0x2e5a1c0c2a50556 0x75e122837903ae 0xa9c13d81e70609 0xa9c11c830883cf) (w 0xc260c18a5e848b 0x1c921bcc18f14bd 0x105445083f9074e 0x104410d88308707))) (q (q (w 0x23821c1c3831142 0xb1c5448a590d2a 0x21741c1438988ea 0x5c446143839076) (w 0xe7e0ba8ba28733 0x20aa1d4c07d011d 0x23c42aa40b98172 0xcec41d870d082a)) (q (w 0xeb624585628677 0x1d021d7c25d03a5 0x115c25943dd8492 0x8e40b043e9879e) (w 0x154a1f8c30505fe 0x43210dc5c30436 0x186a086c615142a 0x1f321fcc335081a)))) (q (q (q (w 0x19f2206c5ef0bee 0x1dfa207c23f0c26 0xb2c2e344118b36 0x2c9c14444398b6a) (w 0x10f62cd88168877 0x174420e804b09d5 0x10b424385e50b62 0x110e1fb84048883)) (q (w 0x108415f846d0b91 0x10f440944578512 0x116e194851e887b 0x40a22ec8f90805) (w 0x17ec40e4467816e 0xe3c036446f8ffe 0x11ce2cd87ea871f 0x156c20d87c11255))) (q (q (w 0x11ee27a84f9051e 0x11f632386d917d9 0x1082246c5df1409 0x43f78a87028a) (w 0x166c22f84bd0caa 0x51601a81088003 0x276a22fc8c71599 0xca44ed448f9066)) (q (w 0x17e40ef8016894b 0x120400041df843e 0x266c3ce87408003 0x6542fc859b085e) (w 0x129c1be8016894f 0x87c2fc800103be 0xec459241df885e 0x6540ef84850982))))) (q (q (q (q (w 0x17220cac5f9085e 0x10220efc4770a92 0x192405a81090042 0x87e37b888f0e02) (w 0x2d821bec5031625 0xd44e544a7890e 0x12d650d81030212 0x100c01a80210629)) (q (w 0x12de08181090812 0x14ba265c3210839 0x1fca267c6770e46 0x166c3d043d387a6) (w 0x121c56244d18f3a 0xe8c19c836089c3 0x2b405e822a8747 0x2b431d422b84c2))) (q (q (w 0x13b61fb840289d7 0x2bd21a7c3b1069d 0x27cc5a744ef97ee 0x189c33f823c8a3b) (w 0x14864ff84a88a3f 0x2cd2297c2cb13c9 0x59c182453b846e 0x235426a453f8476)) (q (w 0x1ae07c806a89ab 0x10922a2c42d0839 0x166c36245538936 0x13441bd837506ee) (w 0x2d430a4377898e 0x1abc0dd40ab8156 0x13cc114833286f7 0x12242a2422989f2)))) (q (q (q (w 0x292227cc4d10642 0x121402545558936 0x13145ae89d68097 0x2541db808c8ac7) (w 0x41a2b5c18d0acb 0x26602981b70132 0x96418981ff10cd 0x10720c0c1810aae)) (q (w 0x1b4a0ffc4f3077e 0x5cc00943bf868e 0xa842c984d48027 0x223c4198b2d080a) (w 0x13ce240842089ab 0x1260e8804912c9 0x20ec42b89390829 0xf9c125441581a6))) (q (q (w 0x15ce07c8a9a8497 0x108407b80f10995 0x132e33089f481e3 0x15ee34d87111225) (w 0x223c41981f31599 0x15141a784c083e7 0x12e21684850096 0x2aba1a7c33f06c9)) (q (w 0x14e21b2c7090342 0x1d4a260c1890de2 0x14e62e287590af6 0x21922a2c5fd1259) (w 0x17f4546457b83ba 0x21b4124872c8afb 0x7860f084b28493 0x160602c80530c21)))))))) (q (q (q (q (q (q (q (w 0x2d4223dc1c508f5 0x16262a1870d10ba 0x164c20e833509c5 0x16464288b6e89c7) (w 0x123201fc03f0371 0x219c14941b9890e 0x12361598aa10a6e 0x157e2af8497139d)) (q (w 0x2abc2528bb11481 0xc944c045959066 0x86e10d85c68b33 0x6ea1d4c05f0751) (w 0x169e1b083690072 0x12a2035c17500d5 0xa3a2d5c477078e 0x123c397428f81e6))) (q (q (w 0x16ce1b9839a891f 0x248a2dac0f71501 0x188c05d85b791f2 0x16e637b888f0e02) (w 0xcca14ec29d0441 0x123c2bb45bf845a 0xcc2247c54309fe 0x21a2018c031072e)) (q (w 0x7ec110433181d2 0x288c21141fb8536 0xb4c5b842218772 0xeba123c175048e) (w 0x1684602429b80d2 0x29a2169c5110862 0x16fc27a43978b26 0x142c28487a2875f)))) (q (q (q (w 0xa040cc82828a13 0x3ec54d8b0e8333 0x7de0fb838e81f7 0xbaa141c489131d) (w 0x11a41bc42eb830e 0xa6e28b829a86f3 0xf0215ec46b0579 0x146c267438f893a)) (q (w 0x6060ce81808783 0x2620cec34703fd 0xc5c2094099819e 0x8ae529822a83ff) (w 0x1eb2209c0b709a9 0xdda24ec781016e 0x11e410d400b8016 0x86e5be872b06e2))) (q (q (w 0x42408380cf16b5 0x94c0538a54820f 0xdc4083805900a6 0x114c227816b12b6) (w 0x185c5ad8b36814f 0x41e083805900a6 0xde223cc3c10ae9 0x8b42b443798912)) (q (w 0x3dc1a481570786 0xd260928ade845b 0x11bc41282a90439 0x87624f85e510c6) (w 0x984140899d04e9 0x17940648ab88787 0x9840648a89104a 0x291c2cb8a68899f))))) (q (q (q (q (w 0x265a26ac0b7098a 0x1d9a080c05b0202 0x2dc0ac81010306 0x130c240853c8a17) (w 0x11343f884bd1212 0x12f6566840907e6 0x256c18a8581069d 0xd3e1fa83f70746)) (q (w 0x1fc402580f901f5 0x1294294834f15a2 0x20ec38686bd0e12 0x205c25e86d10dae) (w 0x13142d485ad0fb6 0x2dc4038511101e 0x26d428b881d0a16 0x167c3f584fd0b3a))) (q (q (w 0x6443c8404b9162 0x4040b3815b0f9e 0x13f43d0804b0ece 0x20742ce89b50b52) (w 0x1fac45880b70a2e 0x25c4082404b8b3e 0x1f3a07dc05b132e 0xf0c081883905ee)) (q (w 0x1a6c324862310b2 0x3ec3b384bd0db6 0x2b42080c50b016e 0x1efa0adc3f31102) (w 0x6942d681010096 0x203c28b881d09aa 0x13f42d489b50a22 0x1674403859f0fd6)))) (q (q (q (w 0x32444f404b9162 0x1fc2025c04b0203 0x205c02581918012 0x12e27e859f0fd6) (w 0x6440258a250f01 0x167c3f5881709fa 0x47406f8c008097 0x1e4421b818b0323)) (q (w 0x218405280bb093a 0x1e942cf87eb1162 0x64621b819085ef 0x3cc41f8a890f7d) (w 0x19408284c70c7e 0x29a21a7c05100c2 0x9f413080490342 0x1efa1d1c4c509be))) (q (q (w 0x1d9c1a783a301f2 0x127c2d8846f01f6 0x10b440385010096 0x56c3f88441104a) (w 0x167c3f5859d136a 0x3ee45881910f02 0x10b407d88630b61 0x12c24f815b0fe2)) (q (w 0x167c3f5859d136a 0x56e0ad87f081f7 0x1fac2ce89b5085a 0x56c3f541918b3e) (w 0x1d9c10e87be82b7 0x62c0c980ef0f22 0x127c237850b0f02 0x16c42cf87eb1162)))))) (q (q (q (q (q (w 0x140407d819102b6 0x1fac2ce8807136a 0xbdc3d2804b0b3e 0x13e4019804881f7) (w 0x26d40ad80ef01da 0x16743c084370216 0x1e94025859f0fd6 0x3ec05084df05ee)) (q (w 0x137c07c89648093 0x1fac2ce89b502b6 0xa4019804b0b3e 0x12407e80c5000e) (w 0x167c43080fb0142 0x502003c2f70f4a 0x1134028806f0296 0xa8435181050ece))) (q (q (w 0x5640b380f10812 0x21144478b390c8e 0xb1c24486930d32 0x167440387a11512) (w 0x22c4216859f0fd6 0x182a014c441104a 0x2ff41d7404990c6 0xa43df81c5155a)) (q (w 0x10b422083bf0092 0x16744da804b093e 0x532014c59f0fd6 0x1a6c41d841507f2) (w 0x2b3413086db0da2 0x1fc407a83f30f7e 0x167440388b10052 0xa6025859f0fd6)))) (q (q (q (w 0x22c42678b690d25 0x167c3f5859d100e 0x12624f84370092 0x1fc402480f50f7d) (w 0x203c0148781144a 0x1e3d282f7000e 0x205c1a14029913e 0x167c3f5859d100e)) (q (w 0x12601487f10f4a 0x201c40b834108dd 0x2862cf87eb0b3a 0x2d9c34c85470da1) (w 0x16143c0849d08fa 0x201c430849f0142 0x1fac1f9804b0b3a 0x1fc445882610b3e))) (q (q (w 0x1244078a9b0f7e 0x1e3d280070052 0x127c2c280a10fe1 0x203a014c04b0202) (w 0x1efc54d80498686 0x1fc4014878101a6 0x1fac00380c90202 0x205c2ce859f100e)) (q (w 0x1d542c840078f4a 0xb1c38b87130d36 0x12e074811a8053 0x2860b3823b1221) (w 0x112a069c70d1711 0x1d9a076c12908c2 0x140440740fb82d2 0x167428088068203))))) (q (q (q (q (w 0x1c410410b901e 0x52e30e87908253 0x5363d288170011 0x53441085051309) (w 0x29405f814a82b7 0x44a0a5c1290ffe 0x37e3c0814b01be 0x3241e283831105)) (q (w 0x201c08980950a02 0x640d68033005e 0x11d440b80090fb6 0x75409487ff103e) (w 0x145c3c0806904ba 0x6641087a5103a 0x1efc40782b71241 0x6426381c3038e))) (q (q (w 0x1a414d81b101be 0x1f3c3c087a507e6 0x207c23a881d0bfa 0x4a43ff882102b6) (w 0xd445d3821a8033 0x16644528827066e 0x1bd4447883b10ba 0xfcc1eb84b10dee)) (q (w 0x205c1c480d708ea 0xbe09487ff0fb6 0x2bb4407826b0961 0x4a43ff83f31536) (w 0xbc3df80e70f4a 0x1f3c23a80190ece 0x205c2fe881f0012 0x1e943c081290ffe)))) (q (q (q (w 0x660ad881d1042 0x1adc36f8afd0b29 0xcec4138501089e 0x26d440784c511da) (w 0x1f6c2ce84cd100e 0x4a43ff83f30816 0x12aa017c8210f4a 0x20ec37b88a506aa)) (q (w 0x37e23a86d1111e 0xd441ac88931149 0x11d41f980df07fe 0x6c406b804081bf) (w 0x101414d807b0a46 0xd64576847f06e2 0x26241e283c706be 0x113c1f987db102e))) (q (q (w 0x1efc0a680df08a6 0x20843d28475005e 0x1ffc3c0815b103a 0x1b7c44786e30252) (w 0xcdc1a88aee805f 0x1b7c447802f067a 0x113c1f987db102e 0x1ffc0a680df08a6)) (q (w 0x28c263402f8252 0x2c542ce82d3038e 0x20bc41380c9101e 0x37c22a8791005e) (w 0x1ffc1f98475029a 0x6428b85b10252 0x56c40e88210f4a 0x12440340198f02))))))) (q (q (q (q (q (q (w 0x2094017c59d156e 0x20843d288170032 0xba00cc15b103a 0x207441087a5102e) (w 0x5cc3c8402f82b6 0x4a43ff80df08aa 0x640178825029a 0xf541be40198f02)) (q (w 0x145440e880f136a 0x4a43ff85170a22 0x2072017c7a51042 0x60444485fd1656) (w 0x1a412c802f03aa 0x223c3b386bd0dee 0x248c0b187cf0dae 0x641f9845502ca))) (q (q (w 0x1ffc41087a50f02 0x56c40e40418252 0x139c06483888093 0x71c0e284c70f7e) (w 0x1d9c3c087a51646 0x6409487ff02da 0x1efa03dc0410f22 0x1a6c06c8bc71242)) (q (w 0x201c37381ad0356 0x1ec4078501104e 0x1e041f987a108ea 0x1ffc40b87a50012) (w 0x201a03dc1b10252 0x28e2ce8ab70202 0x9740ea807b104a 0x5b43b380690536)))) (q (q (q (w 0x1e943c088170012 0x12409487ff1042 0x17f41d240198032 0x1e8402480190f9e) (w 0x1e4441087a50f02 0x13f40a640198082 0x2da435c40198032 0x208428a802f100e)) (q (w 0xfcc072402f8f4a 0x42a020c16b016e 0x11d451580c91536 0x1043df80a3104a) (w 0x1f6c40b800902d6 0x1e9441081290ffe 0x260248019016e 0x243e785fd151d))) (q (q (w 0x3f405b802f0092 0x4a41fd840b0032 0x2641088b11042 0x100c1fa83f71755) (w 0xe3418a40198812 0xbe1948409159a 0x1061e3833912bd 0x822024c0731315)) (q (w 0x5b450f40318062 0x28e1dc843a80f7 0x35e106821109d1 0x722053ca11014d) (w 0x1641b440438086 0x37e0678c1681b3 0x39645a8a9f1759 0x15d42bc81ed0a3d))))) (q (q (q (q (w 0x11e1de804681cf 0xe541f583b30019 0x1f402f8093011a 0x17e2458bb6801b) (w 0x984154889d04e9 0x11543f5407d8176 0x42e2fa88da8203 0x2a7a094c1a10411)) (q (w 0xe6a0a5c831147e 0x26ea0a6c3e70a6a 0x217c2f8415b892e 0x62e12489428303) (w 0x263f880090fd5 0x7220c8c25903a9 0x120c0764193844a 0x6d4193863481db))) (q (q (w 0x6b616682150a9e 0x259a0e4c90b0811 0x1ce43978623111e 0x27e24a809e83db) (w 0x16c2108c0070ffd 0x3d42df841b0b9e 0x1b2c27a8a9b0776 0x1efc0e285110516)) (q (w 0x8564f981d681eb 0x1efa07ac59b01e9 0x166c003421b8b36 0x3d607a898c843b) (w 0x16c2112c59b0421 0x3d4286821b08f6 0xd1c27b4249931a 0x167c239426b8ab6)))) (q (q (q (w 0x1fc42b987a48517 0x3d412485ef0436 0xa6e2cf80088437 0x9242f7821b0816) (w 0x1bf405340f581ea 0x1cc439b864911fa 0x29e0b58a530e72 0xca428288950aea)) (q (w 0x1f3a10dc16b07aa 0x166c14d42498b36 0x8aa169c40b056f 0x248413b822b8076) (w 0xb1c34d86231512 0x166c00442f784c2 0xb3e56682ce8013 0x2a22158c2a70561))) (q (q (w 0x11b406485c90d2a 0xc9e163841d0846 0x9fa19bc2f70eb1 0x8ae13082810456) (w 0x5640c386a30dfd 0x6a4019825f023a 0xac0e882330342 0x105c071837700ce)) (q (w 0x2ffc2e6841d0842 0xbcc4b48ab7143a 0x16c42cd80f504c2 0x4762888a790862) (w 0x149411184f10af5 0xbcc00386048353 0x16f428885b10b36 0x166c1438210800f)))))) (q (q (q (q (q (w 0xcdc2e442238a22 0xc84071842108da 0x13c40e6802b0342 0x88c2a0857f064e) (w 0x29e408e82c7000e 0x2f3448c84310b62 0xa2c28880f50b42 0x1e26882b70816)) (q (w 0x10c42cd85450f9d 0xae00382b71232 0xac43b81a90451 0x16742d885a1050e) (w 0x2464218819d000e 0x166c10882b70a22 0xae0bd83a8800f 0x1e2cd80070f49))) (q (q (w 0x2e00a80110015 0x256c008c54910fd 0x10b43e2401593ea 0x27d4256411d8f8e) (w 0x1c2437b858108b6 0x223c06583cf06be 0x293c3a388950dae 0x6761948a53128e)) (q (w 0x2a0d4c6ad1641 0x8a6231822388d6 0x97e4b587d11055 0x32c06786110b02) (w 0x9845298845002a 0x674227845307aa 0x16412f427f816e 0x68c0f6857484bf)))) (q (q (q (w 0x256c33885490a56 0x14c34c819883db 0x94c23389eb0c8e 0xb3412f81ed0cd2) (w 0x114c227827f0596 0x2dc1308a53033a 0x1a4a0f6c50507aa 0x18440cc83f7132a)) (q (w 0x666529866904a6 0x305a13fc3970da9 0x2ce412981990c82 0xb2c16681ef0ce2) (w 0x68c05b826114a6 0x216448b836883df 0xc5215bc0cf00a6 0x2b340ef830d861a))) (q (q (w 0x1a6c44788330eb2 0x1aec56d43218d26 0x245407f866b06d2 0xadc190890f0502) (w 0xf543a18a5303de 0x2dc282827f03da 0x141413f81a504c2 0xf1c2a8887e83db)) (q (w 0x27d44ad867103df 0x1a643238104856f 0x94c0cc8a8900a6 0x41605b826114a6) (w 0xa0448a80cf0cd5 0x1a3436c8acd07ee 0xb0459c88390d26 0x2dc1308a530546))))) (q (q (q (q (w 0x2ce059825e8333 0x248212fc2a31265 0x1bf444b43219692 0xcde00386470db2) (w 0x1e943b385110321 0x166c003805100b6 0x6444c387488323 0x298c45787cf0342)) (q (w 0x1fac22a83370d1a 0x166c07a826102be 0x8444588007015e 0xada0c8c59f0b36) (w 0x241c22982a3054e 0xb1c082819d15d2 0x5ac05980b714a6 0x1444143410584c2))) (q (q (w 0x110a0cec59b0f4a 0x27ac3208581111e 0x66433882530206 0x29c2958af5046e) (w 0xf54282821b112a 0x6742a08559103a 0x5ac08280b312d2 0x98452984df0f9e)) (q (w 0x1c05b881701ea 0x166c4da88071162 0x5dc2fe818a814f 0x4140f6881c820b) (w 0x29c179855512d2 0x98426f8807136a 0x2dc40b87a101ea 0x22c4003859b0fd6)))) (q (q (q (w 0x166c3c8859d0b3e 0x166c3f882250322 0x269c54b400785a6 0x24ca053c487083a) (w 0x99a07ac261058e 0x62e11c852b0346 0x6463ac871716a5 0x24520ccc6630529)) (q (w 0x694534419d8d36 0x163c43e41ed865e 0x99e0748a648437 0xc3a143c98d0f45) (w 0x135a15bc31307ba 0x12da169c52b181e 0xf8c0854313816e 0x15842c385d28217))) (q (q (w 0xcde24d89b2865f 0xcee2a589c90af1 0xcf60ae80af03cd 0x6ba062c2690189) (w 0x9a406341af84d2 0xd0613487a8818f 0x25ba134c2690ed5 0x8400f84050b2e)) (q (w 0xd3e06586148687 0x2c921a8c6ad0429 0x29fc18143558936 0x5e456c408b8116) (w 0x22fc447845c86b3 0x30405f837486bf 0xadc12a886c86eb 0x279408742558bee))))))))) (q (q (q (q (q (q (q (q (w 0xf241e8885d109a 0x20d438282370472 0x131419484a5091e 0x2d52087c5430a02) (w 0x150c34b85390e26 0x13ba15bc2c71242 0xc321bec23b02da 0x25844a48041067e)) (q (w 0x1c2426c430d8652 0x174c0fd85828707 0xe2618a8b3083f7 0x1e021c6c0f90f79) (w 0x17ac50440fb81f6 0xe5e01c8616872b 0xe6e0b583d510fd 0x8aa1d1c0b70689))) (q (q (w 0x7945e3422b816e 0xea64688a8a874b 0x10921d7c2a901e9 0x6cc48a40f381e6) (w 0xafc4ea43b3859a 0xeee1638a948773 0xef6324888f096d 0x150c2c78ab309c5)) (q (w 0xcbe19782b2877f 0x18ac5a6807b00b9 0x2b4275860d12b6 0x1cfc22983610072) (w 0x187a03dc3d51352 0x23021e1c45502ca 0x90414343c988ca 0x1e7408f82868483)))) (q (q (q (w 0xf4624086c4823f 0x9a63c482690ee1 0x206a1dfc3bf0805 0x5ec00643dd8b36) (w 0xf8e56089c0801b 0xca428083830dad 0x304c48a4383928e 0xfce166883f10ba)) (q (w 0xa1c03280610fb1 0xa1a1fcc233011a 0x144c14341ab8356 0x7160e2828687ff) (w 0xe5a202c5010949 0x761b48361003a 0xd8606580cf0c11 0x12ca080c1010f21))) (q (q (w 0xa1a1b4c3db02c6 0x58417d406980d2 0x86e10d8a02872f 0x23121e9c3d31169) (w 0x143c14343db816e 0x5ee0bd82da882b 0xa1a0eac1d5050d 0x1454143406380c6)) (q (w 0x71e0e3828685b7 0x2c6a1b2c3650dad 0x72c143441782fa 0x7060e082868397) (w 0x10042278453168d 0x273a200c37d030a 0x18dc143415b82b6 0x10762be82868837))))) (q (q (q (q (w 0x10de2ff85e71001 0x10c400380e31561 0x3a4110833081c7 0x88614d8431000e) (w 0x8842f984d1002d 0x7441434017850e 0x4840cd877483a3 0x1d6c0b587608243)) (q (w 0x59c0b687748337 0x70e0e182868443 0x5763c7815d0efd 0xa1a14dc5f50791) (w 0x145c14341cf839e 0x1ab438685628663 0x10ee07485528793 0x17a0cdc2210335))) (q (q (w 0xb7c1ca405f8bd2 0x7b605e81ec8443 0xba0fdc5dd03f5 0x214116402f8a36) (w 0x2d605a8342845b 0xa1a0a5c31b0295 0x93c143424d849a 0x9461288286849f)) (q (w 0xa1a12cc259050d 0x974143425b84b6 0x90e121828684bb 0xa1a033c067050d) (w 0x184143406580ca 0x6fe0df828680c3 0xa1a0e6c1cd050d 0x6fc39641d383a6)))) (q (q (q (w 0xb6447182890616 0x73a143c27d01f2 0xdda144c1c5082a 0xa1a147c067051e) (w 0x19404a42df84b2 0x1852038c071049e 0x111218dc0ab09da 0x14326812306b6)) (q (w 0x295a002c09b006a 0x1aa444786431432 0x48c14b82ff0d4e 0xe841c386730c9a) (w 0x2c425684b3088e 0xd4573434388aa 0x42414b820f03d6 0x1ab432482ff060a))) (q (q (w 0x2c41a18701043e 0x204c3e6809b08aa 0xf3403641eb8fae 0x144fa81d90956) (w 0x295c491838b062a 0x20e4317868d0db2 0xd446b86090c22 0x16e41af86410212)) (q (w 0x20e2002c09b016e 0x1446b813710e6 0xd7c3208109006a 0x101a002c09b016e) (w 0x8400d82710b2e 0x1a242db401b803e 0x1409a86530892 0xd7c32081090036)))))) (q (q (q (q (q (w 0x11dc2e54005816e 0x245414a8217096a 0x20fc42e84490d12 0xb3405b86510ca6) (w 0x112439e81968037 0x15442e541d98556 0x295c1c5831313ea 0x73c20a880c841f)) (q (w 0x245412d81b1036a 0x1d4c10786db0d36 0x42402881a103b2 0xe041668611016e) (w 0x73e15487cd0c2a 0x1a3442e86d9041d 0xe2c00a41d98d0a 0x73c40d87ed0e86))) (q (q (w 0xb340ec82770c2e 0x2dc30886150702 0x223c3ac820e839f 0x1d8a0ecc6930d36) (w 0x1f2c3cb85f30aae 0x73a107c007101e 0x24540da820f120e 0x98415482a103b2)) (q (w 0xa941558671059a 0x172a0dac0b70212 0x1a6c42e8915042e 0x111c18986db0da2) (w 0x4cc091836f06da 0x192c05b801b036a 0xa941558671059a 0x1b404384aa8037)))) (q (q (q (w 0x12ca036c63113ea 0x1bdc099806d070e 0x100c36d888f0cae 0x42400d858f0532) (w 0x6e32582ab016e 0x163c10b89f50b95 0x248c48a8197065a 0x20fc42e827714ae)) (q (w 0x190431f88bf111e 0x19c432f82cd0036 0x33c130825306c2 0xaac15280b70196) (w 0x2e44638a1a8037 0x6c002406d84c2 0x1c044f0400582be 0xaac54f858f10ba))) (q (q (w 0x1a3c196863f0c92 0x293c23383db108a 0x2c4130806d000a 0x11dc1f7401b82be) (w 0x1f2a043c4b30962 0x2c60038779002e 0x2e63ab87150301 0x5cc074849b045d)) (q (w 0x4ce47583f08247 0xe620c0c48507a1 0x22dc41041978bba 0x40c32088bf05aa) (w 0x1e3c07e8bcb02ba 0x2461218090836b 0x108a05fc0bf06ed 0x11405f40a38146))))) (q (q (q (q (w 0x23cc077811b022e 0x2a41328276808b 0x2fe0e28b0c8153 0x2642051c0ef0145) (w 0x269422b846d0362 0x45e2a1870d10ba 0x217445e83850b11 0x11b40b789c0839f)) (q (w 0x5be2118a6f066a 0x7420ecc1c5051d 0xdda107c1d51152 0x55c0928127053e) (w 0x184507415582aa 0x8be12d88e4842f 0x9c620a81c117b1 0x2912147c4850971))) (q (q (w 0x6dc00c4295957e 0xa5e12681e28033 0x19e031806706ed 0xdc214cc49b0841) (w 0x2c7c1b8429f85a2 0x1ee1fe807a85a3 0x7605683fd0039 0x23a056c1e903e9)) (q (w 0xcda047c06f00ca 0x2a0f4c8c30576 0x12fa04fc38f013e 0x6e42708469076a) (w 0x2a0dcc4870bbe 0xb8409141f58102 0xc4e4de878085c3 0x2c24884630529)))) (q (q (q (w 0x17742af819702e2 0x744026820e82e3 0x65e12c8bf8809b 0x1594104839307d5) (w 0x2a107c073012a 0x46a14ac2e7057a 0x93c04a42e780ce 0x2e02196c17500e6)) (q (w 0xd2c0e3806101ee 0xd0e10781e281ef 0x281a1adc2e508f1 0x3e414c4187830e) (w 0xbb617687be8533 0x185405580cb14a9 0x16c59d40ab94a6 0x814127897a86db))) (q (q (w 0x17542e88081076a 0xdda1b7c4d1140a 0x28a1c0c06100ca 0x6344c940a38856) (w 0xe1635885a6831b 0x19c1b3833501e5 0x2ccc05440f380a2 0x27d41c486610b02)) (q (w 0x2a602980b508ee 0x44a117c5f7045d 0x7d4049438781de 0x9740fac1751522) (w 0x5f412a438b80d2 0xf84005439389a2 0x7d612e8a9103ea 0x4fe09f812500cd))))))) (q (q (q (q (q (q (w 0x3cc1c34395882e 0x224192873e8733 0x2d0c2bc80e7153e 0xb5a044c2cb059a) (w 0x95216bc24d01f2 0x6fc3a0425589a2 0xe920dfcb1d0616 0xb640df43a189a2)) (q (w 0x92c00541bf89a2 0x1ac0a884990276 0xacc15d82e900fe 0x1344424817501f2) (w 0x12424c821280d7 0x5d407c83e10102 0xac1ba404989a2 0x2c03a83e7030e))) (q (q (w 0x1344424804900d6 0xae42480490446 0x1ae13a81fd04ed 0x4ee44680ef0821) (w 0xa620a8c26304bd 0x4ec07e859b087e 0x208a09dc3fb093e 0x9e013813b0b36)) (q (w 0x1efc41282ed0f29 0x15241cd4027804e 0xe8445a413b88ee 0xa7c277854b030f) (w 0x84e50987d483fb 0x5ac0a8813b03f9 0x166c3eb80f91146 0x420fec43d016e)))) (q (q (q (w 0x134c1e0401188ee 0x8dc2ba874f04f6 0x188c39982f90472 0x1d643a887550c1e) (w 0x77e1ea81df0a92 0x183c180854b163d 0x113c0ef83ef053e 0x2b920efc4a308a6)) (q (w 0x81c4df86c51502 0xb8c15985a3057a 0x21240b9828d05d2 0x166c3bf8607040f) (w 0xbcc22681fd01f2 0x16f4229844f093e 0x7f6268827d004e 0xce404386fd0171))) (q (q (w 0x8e414f867708ee 0xd4409e422387aa 0xf542a182230b82 0x35a111c2c90586) (w 0x1924388810906ae 0xf1c3ac8753116a 0x15b443f88ad0b92 0x5ac0a880eb054e)) (q (w 0x7f60fe83dc81af 0x81e26880ef040d 0x21fc45683cb053d 0x92e0a880eb0562) (w 0x188c05581e702c1 0x14c02c86ad0c92 0x2dc25889fb0e02 0x2ac100425f82d6))))) (q (q (q (q (w 0x14c02c86ad0c92 0xf5425889fb0e02 0xd0a131c16b016e 0xe041fc803300fe) (w 0x85c092812706ee 0x1d411981430282 0xe741d586c509de 0x21240ba826306c6)) (q (w 0x24cc15084010eca 0x2dc130849f0816 0x9c2cd881302d6 0x1134227845314a6) (w 0x324210414389a2 0x98e13082f5118a 0x4245cb80590155 0x1ab4324830501be))) (q (q (w 0xeac1318af50e72 0xb1412f846d06c6 0x166c409843f0286 0x102c07e80b702d6) (w 0x114c22783fb093e 0x2ae01383d514a6 0x3a421880e305cd 0x2b941cf414382e6)) (q (w 0x8cc1fc821700fe 0x93c14e425f89a2 0xddc07b82170246 0x4c15082eb0282) (w 0xc1c131c4d10936 0x9d624d801304be 0x1bc039820502a9 0x1bf403d415589a2)))) (q (q (q (w 0x1aac44788fd00f7 0x9de05e86a70d52 0x97c131827505fa 0x126c074801302aa) (w 0x102c20087650eba 0x208c130812f089a 0x9c2cd877f1026 0x2b9212fc0ab14a6)) (q (w 0xacc0f180cd14f6 0x48c177826d071e 0xafc24d817301d2 0x166c411877f04be) (w 0x2ae268844d0156 0x1eec14f854309dd 0x13ba12fca53087a 0x98e14f88b50a96))) (q (q (w 0x9143de800704bd 0x294c09d815104c6 0x1c3dd413b82d6 0x4ec16382230f7a) (w 0x4ee52980b702d6 0x19c025c1730095 0x50c3b6425f81c6 0x544122826284eb)) (q (w 0x4433c81d704ee 0x461ea8453089e 0x10e41518a670eb1 0x77e251826103be) (w 0x1a6444786bd00f5 0x8ac05e86930d2e 0x1ef2008c01103be 0x294c008807b84ea)))))) (q (q (q (q (q (w 0x102c22784530276 0x44163807a8023 0x113c055843d0276 0x2852008c1fd08a6) (w 0x2e5c03dc1071082 0x3d423b89f307de 0x113c05b816b01ae 0x2ae163826108a6)) (q (w 0xd6a008c01107b9 0x2d4129413b9686 0x188c447810908ce 0x15e439c872f0c92) (w 0x2dc15382f50ce2 0x2d616082c502d6 0x8400f827f0781 0x18545a185750212))) (q (q (w 0x32c06787330c8e 0xf6c099868b0d1a 0x2dc13080b51072 0x7e16082c502d6) (w 0xabc45683cd081d 0x86163847710fe 0x2d6356862303cd 0x77e028817503e9)) (q (w 0xb1c17f84af0455 0xf1c2c089fa83fb 0x2e5c45a867113e6 0x29d2122c2a702d6) (w 0x1acc2c086450376 0x19bc4ad8bab020e 0x6ee229844f07de 0x9140dd847703dd)))) (q (q (q (w 0x2ba4229844f0156 0x32c05b815104c2 0x5ac1638845019e 0x1d64106819c8157) (w 0x11dc2a885c9115a 0x102c055419d858e 0x2ae2cd87d71026 0x240434d80350641)) (q (w 0x15b41d3870110a6 0x27cc1e3887f010e 0x54458f8b97116a 0x6ee07a82a7058e) (w 0x1a9c45f888f059d 0x7d43b282350606 0x25c00183f700ce 0x1dfc130817301b6))) (q (q (w 0xf453a86968007 0xa01ec3b3006a 0xb1c205803d1092 0x7cc34940038652) (w 0x15c419480030502 0x1c8406a82c704c2 0xfbc33c86650c7a 0x1f5c40981bb033a)) (q (w 0x113c22980110b36 0x1c0404340038156 0x2c7c45a82f7078e 0x273204bc2a3054e) (w 0x1af43ac801d0942 0xf434b869b050a 0xfbc29183b30366 0x7f41378097033a))))) (q (q (q (q (w 0x204c205800307fa 0x113c229859b0fae 0x7d2001c0ab058e 0x5b43b280691092) (w 0x15b4010403d82b2 0x1dfc01e80028043 0xe008859b0156 0x157c42481e90d89)) (q (w 0x1ef400188230bba 0xe26880110b36 0xd1408481df0ec9 0x6841ff8b9a8157) (w 0x1d3c13d88050646 0x36e45f80b71672 0x22d433b83c7010d 0x22fc355870103ce))) (q (q (w 0x2ac32086470c92 0x1f5c40982c31092 0x36c3534087816e 0x8fc0d4416d85fe) (w 0x27ec258805b0e02 0x189c4f983c70cfe 0x5b41538b97116a 0x204c2b8808702a2)) (q (w 0xd9a043c0b70fae 0x22fc44786bd0152 0x107c3208645066a 0x11b425080f90156) (w 0x2dc3eb881308a6 0x8244be80368353 0x94403b88bf10ba 0x2ac07086410c7e)))) (q (q (q (w 0x9ac36280b701f2 0x14d42688415038a 0x10540e2826b0d8a 0x2dc0d480d7101a) (w 0xb240b6820b0566 0xc0b88823010e 0x442cd88130fae 0x2124268844f08a6)) (q (w 0xfec24f80fd087e 0x3bc45140378b36 0x3ac23b818681af 0x3ae0a887d71026) (w 0x21fc2b680bf1019 0x2e5c45a89f3078e 0x1f5c40980eb054e 0x2c32075c15101de))) (q (q (w 0x11b41cc8ae50386 0x1aac47e86fd0962 0xf5c11a83030d52 0x35c01581730eca) (w 0x208c06b80eb030f 0x442cd800302e2 0x3ae268844f08a6 0x23f43b283d70039)) (q (w 0x2c7c17f86a90056 0x21fa00ec7d71026 0xae23b83c70a9a 0xfbc07581870039) (w 0x35c05f880d0056 0x204c00181711046 0x1344008859b0fae 0x2b9409f83868007)))))))) (q (q (q (q (q (q (w 0xba41598b0d0386 0x13440778173051a 0xdc001877e803b 0xf43bf40038b36) (w 0x190c0a2403782d6 0x279c13286a901ba 0xa01ec93305fe 0xe008859b006e)) (q (w 0xacc0fd855d1019 0x1b1429a88c30a02 0x17742af8849100a 0x4626884fd0b46) (w 0x223c42e88311599 0x12c428386f70dea 0x1c6c4f983c70042 0xa9c58f8b97116a))) (q (q (w 0x1f5c40980f502a2 0x25a010c2c704c2 0x204c01081fd04de 0x140406a40218fae) (w 0x1c0458289b0812f 0x1d9206bc4b110fe 0x3761e283d70716 0x223c2c7822b1599)) (q (w 0x1a94353883f07e6 0x7d43b282350606 0x35c236801300ce 0x5cc04b850701ba) (w 0x19e438c87291092 0x102c3bf8021033a 0x1f5c4098453089e 0x208c16380370ae2)))) (q (q (q (w 0x1ef422680030022 0x1c6405985068027 0x25c1f786790c2e 0x21c06580cf033a) (w 0x208c1638013108a 0x113c3de82610022 0x15c43eb881308a6 0x1dfa008c003006e)) (q (w 0x113c0438013803a 0x208c226803708a6 0x86268801102e2 0x4e008844d0025) (w 0x190403b812912d9 0x2ac36282510a6e 0x9ac07c884901c2 0x4c26880b7038a))) (q (q (w 0xca41598011006e 0x82c06a8501101a 0x134400184fd0042 0x4e0fe80f48023) (w 0xe00880550005 0x188c233882b04a5 0x4605b82610c92 0x10f401589d30079)) (q (w 0x190c05481088043 0x1a9c35488bf111e 0x92c31c8215007a 0x10f4229844f002a) (w 0xa00ac0b707aa 0x1de2001c8b30b36 0x52458b403d8a06 0x1e3c22a88b280ab))))) (q (q (q (q (w 0x46a001c003010f 0x5204bc0e90eba 0x166c00140158446 0x4ca054c8210007) (w 0x2dc13083db069e 0x13bc29d884481af 0x35c15182e5003e 0x26d4059827f0346)) (q (w 0xf5440b87db100e 0x98404c80b70a06 0x4cc517801e81af 0x98428183d515d2) (w 0x16044a040e1816e 0x32c1ad86710e72 0x7c2778845046e 0x38415382a305ca))) (q (q (w 0x1f6c05b80d70992 0x7e28183d5102e 0x9a06bc1430f01 0x35c0b5801f002a) (w 0x1f6c080840b0a06 0x2074003880f102e 0x167c3f58453089e 0x209200ac0030152)) (q (w 0xce4404401f93f2 0x1c7c4ad852d078e 0x26d426280b304a6 0x98440b87db100e) (w 0x6ac01884dc804f 0x2112018c2510a66 0x201c2808027135a 0xcc42b882a10062)))) (q (q (q (w 0x1fac003880f02d6 0x18541cb402783ca 0x2854084805906da 0x32c41f86470d4e) (w 0x2314342868d117e 0xcdc0f280271072 0x1efc130809913b2 0x1f6c05b816b003e)) (q (w 0x2094003880f102e 0x167c3f58453089e 0x7e2688571103e 0x207c00f86c70f01) (w 0x1c1200fc3310ae2 0x1404202870b0792 0x22d40cf8031100e 0x54415082a70e3a))) (q (q (w 0x3e445180210056 0xcc42b8840b0f7e 0x1c40788170fb6 0x863f580b702d6) (w 0xa9c1f7807b1169 0xb1c009802b02a2 0x114c05b802104c2 0x5ac2cf87eb089e)) (q (w 0x203c40b87db0816 0x40200fc01f000e 0x5400f859f01ae 0xbba001c0030152) (w 0xc11240158936 0x861d483a2803f 0xb1c41f800f039d 0xddc019820e801f)))))) (q (q (q (q (q (w 0x50410b81250702 0xaec0ee8175073e 0x9e2688073049e 0x7c410801f0ca9) (w 0xd645dc800a8063 0xce2fa848902f2 0x1dfc1d183790ec9 0x78c068803280e7)) (q (w 0x20340c0853704e2 0xa84280829b0b76 0x1cc32080db0826 0x17d42d188050652) (w 0x22a019c4d10efe 0x18cc35580a1071a 0xdda03dc6450c8e 0x22e04786a10692))) (q (q (w 0x23e0c78081045a 0x49c062807103c5 0xacc1cf8141024a 0x23c00580750122) (w 0x13440c7884907be 0x843b2848900e3 0xfec40680570a86 0xcc40d85bd0efe)) (q (w 0xc3fe844d0062 0x1224045408f803e 0xcb40f1408b82f2 0x50409281270702) (w 0x204159800b00ea 0x3dc1ef808b00fe 0x22e268884902f2 0x8ec1d183d900f5)))) (q (q (q (w 0x22c3b28a0102ce 0x1ee40d848902f2 0x1ff42268033011e 0x7c3bf80310006) (w 0x2a018c01f1042 0x5e402f85e906b2 0xeb45af82948067 0x121c0dc84a70bbe)) (q (w 0x17e268817901da 0x121c07680331042 0x1ff40188823089a 0x112018c003003e) (w 0x2894018403381de 0xc6001801f0ffa 0x42c000828f0015 0x122441080018bea))) (q (q (w 0x113400f80030ffa 0xe8c18487648017 0x1fa441080db0c82 0x1dfc154800b084e) (w 0x1ff401884890f1e 0x2e226801f0006 0x57414183af0f79 0x1163c7877f015e)) (q (w 0x22e25d83df0f4d 0x14fc35486430745 0x13cc04581830eca 0x1fa407a87bd01f2) (w 0x2bc0ae82a9008a 0xc4244878f0efe 0x206c22680030ffa 0x117a022c01f0016))))) (q (q (q (w 0x1645a686c3147e 0x19e411c8237006a 0x75c18280790212 0x1a9c32086b90ea2) (w 0xaa428283291672 0x116441080d5015e 0x11421387e908a2 0x1dfc0ae87d71026)) (q (w 0xc3fe80310f1e 0x2e00f800b1036 0xafc06a8b391305 0xaa42d284a70fd2) (w 0x57400588231042 0x1e3c00187fd0efe 0x1f2005c01f0062 0x122400040318466))) (q (q (w 0x28940054001885e 0xe001801f0ffa 0x1f3a005c8bb0fd1 0x7e001859b083a) (w 0x84426881050201 0x7c214859b0f9e 0x2344083401f8006 0x1afc05c404591ba)) (q (w 0x90c15a407d8a06 0x23e00187ce8117 0x24605c893f12b1 0x8cc12c80fb0279) (w 0xf542818177050e 0xb7c07d40a18a86 0xa982b2 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,9335137992517053243545),(1,118203741642805),(2,11601851317854410268041595779109263598808813723652),(3,2040039),(4,16711860436),(5,1148554258850979924),(6,72543814110942078954512519),(7,68625776815223275156389486424987459637),(8,8783266313300879074537162529832985),(9,314462765019847563847076847648),(10,140203236450479),(11,16711688345),(12,6896281739663130883595460829044756),(13,11601851323299759027980819834982659822221411983385),(14,76473708666595983041470617),(15,1121528812795568181),(16,279807698175840953467104600081),(17,2072663),(19,76473413536707950306107537),(20,13245334262553636167702),(21,4685936918815461326880),(22,8117414157133615939717),(23,841832173669268237316366843908),(24,438256465979047411183517958173),(25,7969961814378463600793),(27,626472622171517529873850048545),(30,1035911484763086872),(31,32039153918684608174850087),(32,31435871776159289401966624),(33,1035927981531652233),(34,306060457952185927798056004808612856738355520798457881),(35,15436669071),(36,8892299031259624218769),(37,972895727549358216),(38,8560325187529149284488),(42,67405584405334354543452296),(43,136354877808745),(47,9408979020254092648605),(48,9731907719),(49,10268778631),(50,9731907717),(51,10268852361),(52,10268844169),(53,6247244620558180633499657337798676),(54,250091696365692171649774985221),(56,190088477691868671518857242055887673469283261400358965),(57,381158292817452113858020122076577729617973),(60,10330469431197724491796),(61,23112760259408978457931450641528820846935629275161),(62,38387564200847578690535432),(67,1139547055636357213),(68,151402891167096911976188264391061665420592091206606227104596418593),(69,788217905451991176),(71,1135025316483014709),(72,314470925970277394524391653444),(75,7969961797884177514512),(76,3800277004653611393031),(78,12544200348019135275027),(79,9408758316380198248598),(80,343040352773650877800263537200284776013918),(81,8486470664937018941593),(83,9445881510103208362199),(84,623986766683903402372858912801),(85,5679688780127777386620003239010324),(86,13577312602188096708653),(88,136896043286552),(89,3726481021159518445573),(90,15975173130948329078804),(95,127008022913177),(99,954848892909838389),(102,614084758006532751171349880980),(105,15237762766501980201061),(108,12101532530699741110277),(110,74962293128621577533661265),(111,1261038133911388167),(113,136903627317395),(114,4259615216634763967248433322393708887756169260),(115,61146779990770191806619569453269368848),(120,999917878961782916),(121,812155769087122266801771970640),(123,127008022601863),(125,1134990678645547041),(128,1135023664799686749),(130,1121528811319738525),(134,231997674965759239698600977497331906474287371810553860),(135,21103786612797840941451959652892287038),(139,8377170021391626157596037717229671),(142,9187455935386055524416),(143,139104865755329),(144,1008892088639037473),(145,77077876473534115019464857),(149,9445818463007429484711),(150,279807395833728110513388732462),(152,8117414157133615882380),(157,4103490942438477489915305192694260651688149038),(163,1148538315932745878),(165,63473212944555885574409613688323891244),(166,76473450412173454421926028),(170,77077212075463599038013581),(173,77078356169959121633337548),(174,1116978479695929377),(176,14905446628856175190060),(182,42041866000992461102424126319069757465),(183,41376602901658493032145805962541572158),(189,8191286718313780134033),(194,4169401060404111065105),(197,34156213151735781605679149),(198,4868332964280801698196205312524424),(200,130568674500338612504674366),(201,1035932929870848134),(202,1139534415212847257),(203,869299194304897169),(204,1000348642720429239515308302340),(205,1008889889078911009),(207,12282331286),(211,1315106069726666756),(213,15369347237),(214,8620910540316525224013882622099503),(215,1026915284114505781),(218,74959156583099712357474326),(222,999917329071923353),(223,76472491059872335616278681),(224,15503581351),(227,15503515783),(228,1481734860644581396),(229,96768164659336),(230,127555161342116),(232,127554490237064),(233,127555161342088),(234,127555161325704),(235,1000352270494138392211066626080),(236,8523364136589280223366),(237,1139547060267884750),(240,29319845686869884097708052),(241,102266259734690),(245,337592011425073993232575864170766330421261),(246,31435797993682744155455493),(250,8892312516218238148744),(251,1207024624592855044),(255,51177306289150289321057413483997577222),(256,1000352269977598010409617891360),(257,549711874340239876355876110484),(258,140200551743650),(259,5192923331156962275122112506339481),(264,16913473632),(265,1035897740867534915),(266,435582533445409076593525453312685498605600),(267,792721505079361671),(268,8191061518541202309262),(269,314470019017617731374547206164),(270,2040033),(271,13023815693936053395461),(272,140203907358895),(274,2039904),(275,999899734335553686),(276,139103053660317),(277,93694924242954495960981525),(278,5152326320067807220812740979589255),(279,1139543209829179545),(288,12953460911),(291,58337201673477412225163406),(292,16711680064),(294,12953460909),(295,11879686289),(297,14647012062339038109700),(298,139104395731104),(299,8486204891529061244949),(300,12953460881),(301,16174817457),(302,16174686353),(303,1121515068900745369),(307,972895729965277332),(308,954848893110493205),(310,9408839379524223475862),(313,628940642424331268322118254734),(319,257522056684557133011378012180),(323,7932969247040316113053),(324,8892371075659052908680),(325,2039892),(328,136355549839465),(329,7010609520408630935709),(331,869296994543583394),(342,960734561463297070718536327172),(345,1139514621251829917),(347,314470925970277376929588224038),(350,77380587431177754084917405),(360,2150158270771006118245676865724462),(361,911231467481445198121057140781),(362,11363577191111229612061),(363,118210453495985),(365,16712016101),(367,7932969247039242346641),(368,77077876473534115220791449),(376,628940642424331266672850813070),(390,3969995448134959028906253561722105204618559492),(393,1148536115432718360),(394,32039670540121858879045636),(396,123324527485173324740878398),(397,1002834193910409017964586123268),(398,1148557009375518910),(399,125358554259588),(403,534855084039571235893722669109),(406,936843840786145416),(407,5192928284428313656703392140247197),(408,16712081641),(409,1144046262788145326),(411,1153061706769203362),(413,945897415875457571913156132911),(414,96725429056282854917644313),(416,8264825944947502260245),(422,972895727549358228),(425,62568921720526574835605640),(426,1148536666665304217),(431,15384998935372755279892),(432,14351864157159685283844),(434,12581422609389813776469),(436,12987016787981905403921),(437,419246653542222150748269365000684769017862),(439,633902377990588238709648498833),(440,15053020595190753755202),(441,131956429430928),(445,14352026303792258015238),(446,34156213156237182209867793),(448,9799082121),(449,3800484193329771479060),(450,983023526947182519640178409540),(451,7932924198398115086472),(452,56494340006366492162824743079242678276),(455,1148531717184946326),(457,139104395731097),(458,544758604169661584427055259796),(463,76472675441733133644497041),(476,1148557009375445055),(477,96718751479049958212427805),(478,71952923299134391126134912976240713748),(479,4259929673765351157598919558655926341462564884),(481,34155733455306929922613268),(489,33615797800456339924670013967238978609165938049068),(493,25691887514817985297719318),(497,38387896287281850947977286),(498,837764099563724943),(500,1585320400316006429),(502,136902083248192),(503,123314344747336099095494722),(505,15237582629110666403887),(511,16175145189),(514,1603340847884836949),(518,141304224686144),(522,16175145191),(523,968380033025605768),(524,9445881502955711504567),(525,106115355779234),(526,136905372664001),(537,9445818464106941358256),(538,119311306506264),(539,1157562006384918624),(541,140202162569369),(542,107),(563,10330559516384881221654),(569,16711843924),(582,76473450412166855875903645),(585,120411020517526),(595,1148557008301646014),(603,56497869158019043824780075127055523860),(608,77380661164105355031191705),(613,88558502237201202464522306),(616,163),(620,13134550211474074664996),(626,108203030288100962167349295),(629,14647097636781151133702),(644,15638257893),(654,2576128492272046993798201755557932),(656,29319919527918515213860884),(657,15089819494550180372486),(663,1720444884026351671),(682,140204444410049),(687,1148557009375387855),(690,7637744768020833730696),(693,62569032400989367489888392),(695,633902075796053850299794063534),(704,1787965337627672585),(723,812187197062890234389511913540),(725,1585336894333091919),(729,594282553745472044725884289164),(730,122060220784775),(732,13023838211936069525533),(775,314470926191642827008533577776),(778,1823994134176776196),(780,48664761806122536823029828),(784,3514653),(785,3547445),(803,3514649),(804,3547417),(810,16980574292),(811,3547421),(827,1842030525603495980),(833,3350833),(839,27808430166941764950343700),(840,1535784652907249672),(845,3547447),(847,32038895677780574146494492),(848,136353871487108),(854,3547457),(856,3252551),(862,3481929),(865,51177427936563469212387987540404125700),(866,136354073264332),(876,3514709),(900,3481957),(902,3383655),(915,7047444454062500708488),(918,869298643609600157),(921,3481969),(926,12544240884268098887705),(927,12101573076292473487368),(928,1139516821281816738),(930,1265562078530797588),(931,27808430103891370167140360),(933,118207567093831),(934,3137877),(983,136899399024664),(1004,136349240836228),(1006,1720444883154198590),(1007,1121515609998917656),(1048,1720444882952806462),(1049,3416421),(1050,279807698323500494243930701892),(1052,11363577188362450542617),(1055,3383607),(1057,18740379584583234373206036),(1060,139102919516317),(1068,1396149973036736534),(1070,3383679),(1075,106115691282594),(1087,38387453493361538668937248),(1091,140754602877121),(1092,17248010304),(1094,17114259606),(1095,3416405),(1096,29319919527918515348176916),(1098,29319845709414273399390228),(1100,1855536378965262368),(1111,11363577185613537116185),(1113,2072660),(1117,140202162692249),(1118,14093884491596093440062),(1119,3416373),(1121,9445872508949925167261),(1122,18135842874288826065534996),(1123,2793781),(1129,14429986999),(1131,25994340335139282386731012),(1134,61146779990769587196180854342714753090),(1139,77380144799408473029337248),(1143,11437553318590417354790),(1150,3449161),(1160,11806488200064608370720),(1164,16711352344),(1168,11437553318590417379366),(1171,1026926273861558336),(1178,1585329197751697440),(1179,12987016787981905698841),(1185,1153027619291414685),(1187,1531279404817883156),(1188,1531279404817883218),(1189,30528956027997586645581844),(1193,1531305793096949828),(1195,8117414171977224265868),(1197,14610298737421724516418),(1200,34155881083315910609518624),(1201,12101573074642400837702),(1207,11363577184513824161817),(1211,104466222637213),(1212,29319845686869884097691656),(1225,594278926303732231058777817224),(1228,136353871831094),(1232,13208364209916567396390),(1242,138553766617157),(1243,479138676391014217953052519052876662013984),(1244,140754602877111),(1246,140204712845505),(1247,136354408882380),(1248,13208440776058035019846),(1249,14094708658021262041135),(1253,6896281739058667973788143892611076),(1255,1148557009375576286),(1260,138553432137854),(1261,13134568226422474448964),(1265,12101532540045589946385),(1268,1139547059999326365),(1273,122408425186410819356295234),(1274,119688342092277903713206338),(1276,17114521783),(1277,29319919473846178935898120),(1280,136349105725449),(1286,140204713058479),(1289,572019281995890755),(1291,3456759802610970293228846808983953707041439748),(1298,15101255833),(1302,972861642218995745),(1304,1035946675980648582),(1305,1612350795918622799),(1306,279807698175895011507852148768),(1310,1153027618351849617),(1311,14093884491595489370191),(1313,9445881505703013925021),(1319,27808430103891370167156756),(1320,3579051193653321211926),(1321,67),(1329,11363577191111095369757),(1336,227799103071384259407772860436),(1344,999917328668999815),(1345,7121289985950399873177),(1348,11437553318590417379350),(1354,11806353092076257116189),(1359,2576128490155799620174094440783916),(1367,13134550210374361849892),(1382,1531279404348096532),(1389,13577312602188096593959),(1394,1116979029519540358),(1407,77380587593332633129058480),(1419,7969961814378463568008),(1427,126457663250599),(1436,15385039467769401614361),(1438,1720444884026400827),(1441,13577312605488242360365),(1444,32040297616812779986280454),(1446,1477237858758156356),(1472,7305658333200229924999),(1477,77380661164111952772087968),(1501,549700692219197857197966205078),(1511,52),(1533,1121528813937500376)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2569962 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x1c40780a10201 0x9345dd40a1903a 0x3e40bb8287044e 0x134408080a108da) (w 0xb34311806a8143 0x984258887f0e02 0x75403081928173 0xa840d08197039a)) (q (w 0x18612c8839115e 0x1ccc0d6852f0275 0x1a2c41f870d10ba 0x3ea062c5430d0a) (w 0x140c05c80c500c2 0x1c26482db07aa 0x9845298543025e 0x22f2068c0b7102e))) (q (q (w 0x68c54f802f0e9a 0x9fc41a8339067e 0x150c1ea83290122 0x9840f680b714a6) (w 0x34440384c509fe 0x1fac40b844f08a6 0x1efc003880f0202 0x112017c81d0f02)) (q (w 0x1a7a022c4c90a06 0xf6c16984e50a5e 0x1c2c38b87390eb2 0x13fc0f6801104a6) (w 0x27d40228807098a 0x1fac40b845307de 0x203c2a18101025e 0x12842388261000e)))) (q (q (q (w 0x1efc01784770946 0x20743c080a114a6 0x166c047859f0422 0x290a00fc003003e) (w 0x20942f384d113b2 0x166c3e7859f0202 0x221a017c01f0006 0xbc3e38801086e)) (q (w 0xc4200fc003003e 0x169a017c17705ba 0xca44b18389067e 0x206c40982910166) (w 0x4436086db100a 0x128c23b89f50d62 0x1f5c409840b0942 0x116130880508a6))) (q (q (w 0x1524380801112b5 0x4605b80b90962 0x2a7c341823d0c1d 0x23e229844f07de) (w 0xce40c6805100f9 0x9642a1808f073a 0xe0403a813080fb 0x8c42b3818d0d8a)) (q (w 0x1fc03e880d0382 0x25dc0d181e30416 0xa44194886704fe 0x1f5c409844d004e) (w 0x5dc13088050572 0x11543c7881b07aa 0x1f343b282590ffa 0xf54008816909a2))))) (q (q (q (q (w 0x1f5c4098849008a 0x1e3c05b8453089e 0x1ff440d800308aa 0x89c14b4011900a) (w 0xb6407c828712ee 0x134415c846d02ee 0x2b3451f8388808b 0x164029888f10ba)) (q (w 0x12c44fd86f70dea 0x1fa440980b707aa 0x1d9203ec8051036 0x1f40ac816905be) (w 0x114c00887bd008a 0x1ff43f484550f1e 0x106a008c0030f9a 0x5dc16c828712ee))) (q (q (w 0x42022c4d10572 0x7c2d2877f0b46 0xae4017848c8023 0x44206825b09a2) (w 0x1fa422a878f089a 0x7c3e687fd0b4a 0x26f441140118006 0xc3e68011005f)) (q (w 0x4600f8821003e 0x208200fc177050d 0xc03ec7cd023e 0xd1c212408f8022) (w 0x28619580d88123 0x46008821d011d 0x6ba047c5a31041 0x2c9c02681d303f2)))) (q (q (q (w 0x16ca026c4250b6a 0xa4a03bc02700ee 0x1dc54188670482 0x20d4293804d137e) (w 0x2b940888543063e 0x1141ca88230182 0xae41fd89bd01d2 0xf5422a878f0312)) (q (w 0xca414887fd1036 0x113400187cd1166 0x203426280110a32 0x23c41084d1100a) (w 0x20c19984fa808b 0x71c1a5804f010a 0xe54026cae50222 0xae422689bd01d2))) (q (q (w 0x4400187cd0312 0x13e45984550f1e 0x1de260824d1715 0x1ff4410804f0089) (w 0x99c0318ae4808b 0x222403b404f8096 0x62441082b91046 0x13a03bc4d10f9a)) (q (w 0x22cc22a878f008a 0x1ff400187cd0022 0x8bc04340459042 0x1f340088821008a) (w 0x2082022c7fd0006 0x1f340088045032a 0x11541f640458006 0x4402280170f8e)))))) (q (q (q (q (q (w 0x97c3c340838006 0x5c00184310106 0x11410e8011008a 0x192400281028007) (w 0x1a3a008c701043e 0x1b400d800507ea 0x4200dc0af02be 0x1952008c0af02be)) (q (w 0x24d437b888f0e7a 0x206c00185a3100a 0x1dfc3c787fd02be 0x9445740459042) (w 0xaac45f883f142e 0x2d0c1e9402587ee 0x217439984e50a5e 0x150c342868b0e1a))) (q (q (w 0x1942b5406d898a 0x55c350808380de 0x21e12c81770102 0x188c44789cb0559) (w 0x87c23b80cf06c2 0x2e40f087010dee 0xef205cc0b70966 0x1c0437b8549064a)) (q (w 0x2dc49a80b9112a 0x63409383e48173 0x3c4043802d00ca 0x1344433825902ee) (w 0x21740358830805b 0x1c0437a83f30c46 0x98444884a90b1e 0x1d94013802c80cb)))) (q (q (q (w 0x1f5c21f80b902d2 0xf54032846d0572 0x16943f480b71036 0xbcc022812f0efe) (w 0x9e00188130ffa 0x5a43b282590105 0x9c05c80f113d2 0xf54032846d087e)) (q (w 0xbcc3eb88130006 0x2dc3fe812f1036 0x1dfc02285a50fd2 0x67a013c02f09a2) (w 0xb5c00f402d849a 0x11401387bd003f 0xffc57f40279042 0x6c2598805078a))) (q (q (w 0x204c3eb801102be 0x92008c40b0006 0x190431f82cb059a 0x40c42188c50d1e) (w 0x984057815f14a2 0x169400887e88037 0xbcc206878f04b6 0x1ff44cc8821005e)) (q (w 0x952008c0270efe 0x46008802702ee 0x1d9450083d712f1 0x460088820804b) (w 0x16430a81610401 0x2d408480df0196 0x1ab41ea816b03c2 0x9e49b87010c92))))) (q (q (q (q (w 0x7fa022c5a51041 0x42401a809d0b2e 0x22542338403128e 0x223c02287e9016e) (w 0x1c0437b86490c46 0x5ac00183d5126e 0x443fe87cd1036 0x7ac09b406b8efe)) (q (w 0xb543468621026a 0xc02287e9036a 0x2bc3e682a902d6 0x1472041c77f0f1e) (w 0xcf454a84ad07d2 0x192445f86ab0e02 0xaa40b586410c8e 0x99404d8a70810f))) (q (q (w 0x42401a805911ae 0xaa40b5808700f2 0x11b41dc4035815e 0xd4256816d1046) (w 0x1f5c40980030816 0x208415485b902d6 0x1e3c04180450fd2 0x1ff43bf80110f9a)) (q (w 0xf3c168403580d6 0x244425985ab041a 0x1c0449087dd05fe 0x192441f885d0d56) (w 0xb1c0b5863f0c8e 0x1e442480aa80f3 0x5ac3eb88130006 0xcba03cc821016e)))) (q (q (q (w 0x1b1429a88c307ce 0x208c2ee855f1092 0x2dc012882100f2 0x5ac00180450fd2) (w 0x1e626887fd0f9a 0x1d43a383230299 0x7d44f486c500a2 0x3e424981750092)) (q (w 0x10fc05b80251042 0x5ac00180450fd2 0x1e43de87fd0f9a 0x1dfc008806b006a) (w 0xcac0e480a08023 0xd603e8010804b 0x219a024c4d103c5 0x13444a1406b89a2))) (q (q (w 0x1f626882b280f3 0x1d02041c4d10e59 0x134451e408789a2 0x27626882028137) (w 0xaf2050c4d11505 0x13441cf40ab89a2 0x3062688204816b 0xcda067c4d1048d)) (q (w 0x134408240d189a2 0x1b0c463831a81ab 0x75c1828239046e 0x14c02c835f0d4e) (w 0xc45983290e8e 0x2bc0ae87d71026 0xd43c782a90efe 0xdac17d40d7900a))))))) (q (q (q (q (q (q (w 0x1d1c353862300a6 0x1cf41948b390db6 0x208c25388b3057e 0x1f5c409800301ae) (w 0x1dfc057815d0022 0x201401a878f0552 0x35e40d808f1042 0x1c42a180210ec9)) (q (w 0x122403d880d00ae 0x4406b84690efe 0x206c01a85bd07f6 0x208a010c5a50fd2) (w 0x35c008802100be 0x14044ed40219042 0xa24318880d03ee 0x1ef413281a10b02))) (q (q (w 0x298c13d813704ba 0x280402c805b05aa 0x188c32b870900a2 0xca436d86d70e8e) (w 0x1dfc05787d70e7a 0x22cc41040598552 0x23c402805900b7 0xd4001878f02ba)) (q (w 0x1d1403940598042 0x16943f480b70652 0xd4008877f0006 0x16404788051042) (w 0x132c0d340118042 0x9e409b81f10296 0x11dc072402184c2 0x8415582a50296)))) (q (q (q (w 0x2174201858f07ea 0x1bd43118657111e 0xcac19287010dee 0x2ec1ea88950966) (w 0x75428481928043 0xc2c05081ab0396 0x1fc1a98992806b 0x3401a808705ba)) (q (w 0x1d94034825901d2 0x1ef4010815902c6 0x443eb88130006 0x13243fe881b0f1e) (w 0x5f401681be801b 0xba010c01101de 0x1f344598021001a 0x18a426f837a801b))) (q (q (w 0x6940ea805d0a32 0xb601c80510342 0x1634152833b0259 0xb4557827909b6) (w 0x16ac238876504b2 0x1f5c20584a906d2 0x188c130801101fa 0x1c24368885d0db6)) (q (w 0x258c44786f70e66 0x1b5c35e873f07aa 0xa4405d8003128e 0xbc40d88050652) (w 0x22cc01087bd001a 0x20843fe87cd0f1e 0x12cc2dc87e8801b 0x3f4001840b086a))))) (q (q (q (q (w 0x8615481650022 0xaa400786a50775 0x1ef408b8898805b 0xc0748021005a) (w 0x20341ea81650022 0x2c008402180ae 0xd62dc84b2805f 0xaa40b28003005e)) (q (w 0x208c40d87fd07aa 0x1e3c40d87fd0042 0x4c02d4021801a 0xbe15481650816) (w 0xbc41180350015 0xaa40b280110006 0x206c1ea800d0f1e 0x2fc3de400b8ffa))) (q (q (w 0x84008800b001b 0x8651280108017 0x1f341c9800b8016 0x342017c8210022) (w 0x177429884dd0356 0xd7c35383bb1046 0xffc20483230552 0x1a3436c8947100a)) (q (w 0x1fa405d800305aa 0x2c3c7802f008a 0x5fc47340359042 0x2c2fa800103b6) (w 0x1ff44108011085e 0x26dc4ed4001806a 0x10438486f7079e 0x68c36b888f112a)))) (q (q (q (w 0xe0c4a383290a02 0x1f5c2d18805006b 0x208c3f4880d0ae2 0x2ec0b288210073) (w 0x17744dc40418fd2 0x1ff402280411042 0x2c01780010f7a 0x1b12000c0030f1e)) (q (w 0x2540238391028e 0x4c4594041811a 0x10ca009c40b1046 0x1fa40ad82bf0062) (w 0x17742d28559063a 0x4154800b0026 0xbc3c787fd02ca 0x4420a800d1042))) (q (q (w 0x601080010016 0x49421280470431 0x4e42b2400b81d2 0x2141b98153019e) (w 0x19c20b8ae5045a 0x40c484990016 0x742006c01101d2 0x251c0d086d101a6)) (q (w 0x146405281110706 0x27a42d18395100a 0x150c2818003001a 0x62440688231036) (w 0xae4008842b0fd2 0x1ac187400d8002 0x1e4120824d0106 0x624006802f8c06)))))) (q (q (q (q (q (w 0x402780110002 0x1f62006c7cd0022 0x24c03783b11702 0xbc413981250e4e) (w 0x1264040817b02a6 0x2aa018c0e902e6 0x1d4045807d12ae 0x1a401889e90d8a)) (q (w 0x20840d887651092 0x1ef416382b7030a 0x5cc17988230006 0xe1a018c0110002) (w 0x2a040058ae500ce 0x81c05589e9137e 0x3a414682e905c6 0x2084008800102e6))) (q (q (w 0x203440d85030062 0x3417986070ffa 0x4417087cc801b 0x272018c00d0002) (w 0x1040468ae5029e 0x5541278565042e 0x2c03381850eca 0x3a424d82bf0182)) (q (w 0x4400181730246 0xc4006881b0002 0x8bc410400b8ffa 0x2006c0110002) (w 0x1f32018c011009e 0x8ac00c400d801a 0x6616389210056 0x12641c3850101e5)))) (q (q (q (w 0x168c4f480a5100a 0x643de801d0072 0x1be434d888f11fa 0x37425987010dee) (w 0xc20580371092 0x34411880d1026 0x40b9842b0fd2 0xd3200ec8210022)) (q (w 0xae00080110186 0x1bdc34d888f0031 0x212406e84b30e02 0xcc3de8821006e) (w 0x102c01587e902e6 0x400888130006 0x344068823003a 0x283405586c48033))) (q (q (w 0x20842af85dd1092 0x5cc074849b04da 0x2c00880190002 0xc43e6400b8ffa) (w 0x2e010800a8033 0x2c4df80910d89 0x27d435e8384803b 0x251c29086d708ee)) (q (w 0xdfc2358395014a 0x20141488329003a 0x102c15c88490b46 0x137c40987d70006) (w 0x62440d83d50016 0x10ac3f480010f9a 0xbc41180110032 0x43e681890ffa))))) (q (q (q (q (w 0x6600880e90022 0x4400c85bd00ed 0xb1c0c240198002 0x1a40ec87650f7a) (w 0x2c008800300c6 0x2c0268112803b 0x74008800102e6 0x1ff440d80191046)) (q (w 0x61407b87648057 0x4543de8ae5058e 0xac0b9801d0066 0x400880031046) (w 0x1ff400c881b0016 0x2b941a5843a803b 0x40b980108057 0x2341db8228805f))) (q (q (w 0x55405a832d049e 0x332018c26d0092 0xce04f838f08d6 0x6143b280690061) (w 0x1f40248033057e 0xc00a849b04da 0x1ff400580010022 0x2c000802b1036)) (q (w 0x640178011003a 0x5600880e91042 0x23bc4e1803b1691 0x1a6c42e83031512) (w 0x12cc38086f50d5a 0x212415382a301ba 0xb1c41080370026 0x440980031046)))) (q (q (q (w 0x1ef4006826109be 0x6008800b017e 0x156424d89cf1041 0x2c00a87fd0002) (w 0x1400d40018042 0x27cc0628198800b 0x39a005c47104c2 0x217439981ad0a5e)) (q (w 0x1b4436b869b0e1a 0x2c19284090db6 0x98405c806502d2 0x2dc1ea80250a86) (w 0x1a0456d823c8017 0x1ccc4f989a10af2 0x28fa006c5290e1a 0x4620184b7042a))) (q (q (w 0xf42a18a3311b9 0x164c1fa80110ef2 0x21743998403087a 0x1ab4324888f0e1a) (w 0x1c0437b86f50df6 0x84c44a84b3064a 0x2dc0b5894b07aa 0x2b6c33b401187aa)) (q (w 0x1ccc1b889a1167a 0x11dc238870d10ba 0x251c29086d10dae 0x4e194854307aa) (w 0x1d640c889f50631 0x6dc34d84eb0a46 0x5616382b70456 0x237200cc59b0001)))))))) (q (q (q (q (q (q (w 0x11c419483250e66 0x86c44a86fb08ee 0x140c2a183d5126a 0x6c0af87908037) (w 0x84c3c08007101e 0x4003800307aa 0x10a43f58269103a 0x1c407401d8002)) (q (w 0x11c403680608043 0x19400585af08ee 0x2a43b387bf0136 0x4bc00387cf102e) (w 0x8405b850307aa 0x2dc010801b02d2 0x1fac1ea82130f02 0x7440e80070852))) (q (q (w 0x1e02005c0010006 0x20743f580070022 0x421480030016 0x421687ff0032) (w 0x2e00c88250032 0x1ed200ec6910811 0x15543e18027111a 0x1f943e981e10192)) (q (w 0x1f0a012c7e707aa 0x176c012816b110e 0x69c4b740258fd6 0xc6c05685970cc6) (w 0x223c1af87330806 0x1bec029835d0c46 0xca419587010dee 0x225449a8979062e)))) (q (q (q (w 0xae012802787aa 0x9c0b585550f9d 0x4214800b004a 0x6440e80190006) (w 0x9405b8472804b 0x1eba012c0010852 0x400188950652 0xdba013c77d07aa)) (q (w 0x1dbc090819b0936 0x56400385db0626 0x9c018c781005f 0x1ebc00040278002) (w 0x1bdc4478833061a 0x140c3bd80030966 0xf5400080070ef2 0x2f401880338efa))) (q (q (w 0x102c01287df004e 0x2e0058001085a 0x10b4005859b0ffd 0x167c3f1400b8002) (w 0xc62cf87ea804b 0x4010c59b0041 0x2dc00d8824806f 0x1ccc04488588073)) (q (w 0x11c43df869b0d7a 0x1b6c36b80ff08ee 0x102400e8521003e 0x205c4da87910a86) (w 0x140c05b82f3104a 0xe40af83d50fb6 0xa2c01b881d0fb6 0x42ce859b0006))))) (q (q (q (q (w 0x7e000859b0f02 0x202c40880110049 0x2012c0070f96 0x3436b40378b3a) (w 0x148441a81a30da2 0x5a42628383128e 0x4400d87c9124e 0x140c1ea85431426)) (q (w 0x167c000400d816e 0x209400680308023 0x167440e8007087a 0x400180250032) (w 0x2cf401f400d803e 0x217400789a11382 0x28d437a82370e1a 0x6e2a1818b0966))) (q (q (w 0x1bd4254874b12c5 0x1db407c81170d6e 0x20d42948013002a 0x62c00887710652) (w 0x102c01b8777098a 0xf43bd8a530016 0xf5400f876f0a86 0x343bc877d0f06)) (q (w 0x2e0018001000e 0x3600585550001 0x5ac01580b70fd5 0xc006859f0f9e) (w 0x207400c800b0002 0x2f4019400d8032 0xbc2d28771004e 0x34005849f0002)))) (q (q (q (w 0x2702005c00d0f02 0x5bc19a80c90052 0x362a182c7064e 0x463f08341128d) (w 0x2c00080190421 0x28c02a81bc8017 0x1e3412b83c28027 0x1f8c40183290096)) (q (w 0x10c407e80070162 0x186408c40158b3a 0x1f0c49380e90236 0xb41be8096803f) (w 0x28b2012c543058e 0x943dc801b01d2 0x10c400a843d003e 0x38c033859d002e))) (q (q (w 0xefc401401587aa 0xca4447870d10ba 0x12cc44a86f70dea 0x2c5c08c8159014a) (w 0x1c00a80ef08e6 0x38c033859d0862 0x13f440e882507aa 0x6430285b10b3e)) (q (w 0x2c00b84310006 0x343db40158002 0x38c03384310026 0x1fd43fd80070fee) (w 0x5c3e388010b3a 0x2d3419c83e2801b 0x14a44a483150b1e 0x43c35b86d1036e)))))) (q (q (q (q (q (w 0xb1c00782b703da 0xca4262850304c2 0x4643688952801f 0x3c3db80ef022e) (w 0x140c00687e10652 0x1fec3e387f51002 0xc00a87f90fee 0x294c00b8431000e)) (q (w 0x2c07180670b3a 0x25843f5400d8002 0xd5408d833502b2 0x19c2ce880701d2) (w 0x2074218859b01c6 0x166c108859b1176 0x2c0008003001a 0x1e42005c001043a))) (q (q (w 0x1fac0f680d5000a 0x205c28084c50b3e 0x1f3c3c08825100e 0x166c52982610816) (w 0x2c001859d0042 0x234c3df40058002 0x400282490b36 0x734095856e800b)) (q (w 0x136420281a10a4e 0x140419486d70e12 0x1fd43fb87e10022 0x10742fe859f085a) (w 0x36198800704b6 0x3408e8bfb0f8d 0xc205859d000a 0x16000800b0662)))) (q (q (q (w 0x360e6804303a9 0x7541e280510039 0x1d7c293825d0b16 0x1af438489e3080a) (w 0x251c1c186d70342 0x16743e489270a02 0x1dbc3e587c3016e 0xcc42cf80070aaa)) (q (w 0xd94006400f8bc6 0x106400884c50a02 0x1fd43fb87e10442 0x96c20e859d085a) (w 0x178c198859f000e 0x47405387c6801b 0x142f1800f001a 0x400380030816))) (q (q (w 0x1f6c01a40058016 0x843f580b7100e 0x166c412816b0ae2 0x2464112859d0b3e) (w 0x1400580010006 0x1a6c311810c8017 0x2cc52786db0196 0x201c40b89b5128e)) (q (w 0x5ac1308099016e 0x27e452987bf0fd6 0x1c2ce859b101e 0x4002800b0b3e) (w 0x246400082250006 0x31c08c40038002 0x167c074804b1462 0x1c071843100ce))))) (q (w 0x2082000c0010006 0xe00087ef0046 0x2400140058b3e 0x5e780050002) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h28 h36 h44 h58 h59 h62 h64 h79 h92 h100 h122 h188
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2569962 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4140,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1109 85),(R Z2139 u44 44),Z3310⟩,⟨(R u79 Z335 79),(R (R Z1364 u28 28) u59 59),Z2409,Z3550⟩,⟨(R Z587 u44 44),(R Z1630 u64 64),(R u36 Z2650 36),Z3764⟩,⟨(R u79 Z811 79),(R u37 Z1906 37),Z2906,(R Z3938 u62 62)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4165 u60 60) u62 62),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1157 85),(R (R Z2219 u105 105) u123 123),Z3337⟩,⟨(R u65 Z434 65),Z1500,Z2437,Z3610⟩,⟨(R (R Z642 u5 5) u15 15),(R u101 (R u65 Z1698 65) 101),(R u37 (R u21 Z2720 21) 37),Z3816⟩,⟨Z883,(R u37 Z1960 37),(R u122 (R u121 Z2976 121) 122),(R Z4014 u62 62)⟩⟩,⟨⟨Z113,Z1213,(R u37 Z2278 37),Z3433⟩,⟨Z496,Z1554,Z2486,Z3660⟩,⟨Z721,Z1782,Z2806,Z3861⟩,⟨Z969,(R u101 Z2000 101),Z3231,Z4064⟩⟩,⟨⟨Z173,(R u57 Z1239 57),Z2359,Z3491⟩,⟨Z541,(R u79 Z1589 79),Z2613,Z3719⟩,⟨Z791,(R (R u36 Z1839 36) u44 44),Z2841,Z3909⟩,⟨(R u85 Z1066 85),Z2047,Z3294,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4147,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1128,(R (R Z2143 u44 44) u58 58),Z3317⟩,⟨Z370,(R (R Z1388 u89 89) u92 92),(R u79 Z2415 79),Z3566⟩,⟨(R (R Z591 u28 28) u44 44),Z1647,Z2675,Z3780⟩,⟨Z815,(R u37 Z1910 37),Z2910,Z3950⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1168 85),Z2252,Z3351⟩,⟨Z462,Z1512,(R (R Z2456 u44 44) u64 64),Z3616⟩,⟨(R u79 Z648 79),(R u36 Z1726 36),Z2765,Z3824⟩,⟨Z921,(R u37 Z1971 37),(R u122 Z3089 122),Z4041⟩⟩,⟨⟨(R u65 Z128 65),Z1217,(R u37 Z2296 37),Z3439⟩,⟨Z512,Z1562,Z2541,Z3666⟩,⟨(R u79 Z760 79),Z1809,Z2814,Z3872⟩,⟨Z988,(R u36 Z2017 36),(R (R Z3236 u59 59) u64 64),Z4071⟩⟩,⟨⟨Z184,Z1288,Z2371,Z3501⟩,⟨(R u79 Z545 79),(R u79 Z1596 79),(R Z2619 u59 59),Z3746⟩,⟨Z795,(R (R u36 Z1844 36) u44 44),Z2854,Z3918⟩,⟨(R u21 Z1078 21),Z2057,Z3298,(R Z4121 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4153,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1133 21),(R (R Z2193 u44 44) u59 59),Z3322⟩,⟨Z403,(R (R Z1393 u89 89) u123 123),Z2420,Z3572⟩,⟨Z606,Z1656,Z2682,Z3787⟩,⟨Z819,(R u101 Z1933 101),(R u57 Z2925 57),(R Z3959 u62 62)⟩⟩,⟨⟨(R u65 Z68 65),Z1180,Z2259,Z3375⟩,⟨Z472,Z1530,(R (R Z2460 u44 44) u64 64),Z3642⟩,⟨Z687,(R Z1760 u100 100),Z2790,Z3828⟩,⟨Z936,(R u101 Z1985 101),(R (R Z3103 u92 92) u123 123),Z4050⟩⟩,⟨⟨Z141,Z1221,Z2336,Z3451⟩,⟨Z521,Z1580,Z2557,Z3707⟩,⟨(R u79 Z771 79),(R u36 Z1821 36),Z2826,Z3882⟩,⟨(R Z1039 u92 92),(R u36 Z2023 36),(R (R Z3258 u123 123) u125 125),Z4078⟩⟩,⟨⟨Z285,(R Z1309 u28 28),Z2385,Z3521⟩,⟨(R u79 Z551 79),Z1601,Z2639,Z3756⟩,⟨(R Z799 u15 15),(R u37 (R Z1888 u5 5) 37),Z2859,Z3929⟩,⟨(R u21 Z1082 21),(R Z2063 u100 100),Z3302,(R Z4131 u62 62)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4159 u62 62),Z35,Z35⟩,(R u21 Z1143 21),Z2203,Z3328⟩,⟨(R u1 Z408 1),(R u21 Z1467 21),(R u79 Z2426 79),Z3578⟩,⟨(R Z615 u92 92),(R u37 (R u1 Z1672 1) 37),(R Z2694 u100 100),Z3799⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1941 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4008⟩⟩,⟨⟨(R u1 Z92 1),Z1197,(R Z2270 u100 100),Z3425⟩,⟨Z476,Z1542,Z2482,Z3653⟩,⟨Z702,(R u36 Z1771 36),Z2795,Z3832⟩,⟨(R Z957 u20 20),(R u101 Z1995 101),Z3200,Z4057⟩⟩,⟨⟨(R u36 Z156 36),Z1225,Z2347,Z3469⟩,⟨(R Z533 u15 15),(R u79 Z1585 79),(R Z2565 u58 58),Z3713⟩,⟨Z777,(R u36 Z1830 36),Z2837,Z3886⟩,⟨(R u21 Z1046 21),(R u36 Z2030 36),(R (R Z3263 u123 123) u125 125),(R Z4098 u60 60)⟩⟩,⟨⟨(R Z296 u69 69),(R Z1313 u58 58),Z2394,Z3540⟩,⟨(R u79 Z557 79),Z1620,(R (R Z2644 u113 113) u123 123),Z3760⟩,⟨(R u79 Z807 79),(R u101 Z1895 101),(R Z2884 u64 64),Z3933⟩,⟨(R u85 Z1103 85),(R u57 Z2080 57),Z3306,Z4135⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4141,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1110 85),(R (R Z2140 u44 44) u58 58),Z3311⟩,⟨(R u79 Z343 79),(R (R Z1365 u28 28) u59 59),(R u79 Z2412 79),Z3551⟩,⟨(R (R Z588 u28 28) u44 44),(R (R Z1631 u28 28) u64 64),(R u36 Z2653 36),Z3774⟩,⟨(R u79 Z812 79),(R u37 Z1907 37),Z2907,Z3939⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4166 u60 60),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1159 85),(R (R Z2220 u105 105) u123 123),Z3339⟩,⟨(R (R Z455 u89 89) u105 105),Z1501,Z2439,Z3613⟩,⟨(R (R Z644 u5 5) u15 15),Z1712,(R u101 (R u85 Z2736 85) 101),Z3817⟩,⟨Z901,(R u37 Z1961 37),(R u122 (R u121 Z2977 121) 122),(R (R Z4031 u20 20) u60 60)⟩⟩,⟨⟨(R u65 Z117 65),Z1214,(R u37 Z2284 37),Z3434⟩,⟨Z498,Z1557,Z2487,Z3661⟩,⟨Z723,Z1785,Z2811,Z3866⟩,⟨Z970,Z2009,(R (R Z3232 u59 59) u64 64),Z4068⟩⟩,⟨⟨Z175,(R u57 Z1242 57),Z2365,Z3495⟩,⟨Z542,(R u79 Z1591 79),(R Z2615 u59 59),Z3721⟩,⟨Z792,(R (R u36 Z1840 36) u44 44),Z2849,Z3911⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2051,Z3295,Z4117⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4150,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1129,Z2170,Z3318⟩,⟨Z378,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2416,Z3568⟩,⟨Z593,(R Z1653 u92 92),Z2677,Z3783⟩,⟨Z816,(R u37 Z1912 37),Z2911,Z3952⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1169 85),Z2253,Z3352⟩,⟨Z463,Z1517,(R Z2457 u44 44),Z3618⟩,⟨Z654,(R u36 Z1727 36),Z2766,Z3825⟩,⟨Z922,(R u37 Z1972 37),(R u122 Z3090 122),(R Z4047 u60 60)⟩⟩,⟨⟨(R u65 Z129 65),Z1218,(R (R Z2325 u105 105) u125 125),Z3445⟩,⟨Z515,Z1566,Z2547,Z3668⟩,⟨(R u79 Z761 79),Z1811,Z2815,Z3875⟩,⟨(R Z1036 u92 92),Z2019,(R Z3237 u59 59),Z4072⟩⟩,⟨⟨Z262,Z1293,Z2375,Z3505⟩,⟨Z546,Z1597,Z2626,Z3747⟩,⟨Z796,(R u37 Z1873 37),Z2855,Z3923⟩,⟨(R u21 Z1079 21),(R Z2058 u100 100),Z3299,(R Z4122 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4156 u60 60),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1140 21),(R (R Z2194 u44 44) u59 59),Z3323⟩,⟨Z404,(R u21 Z1449 21),(R u79 Z2421 79),Z3574⟩,⟨(R Z612 u92 92),(R Z1657 u92 92),Z2686,Z3789⟩,⟨Z821,(R u101 Z1934 101),(R u57 Z2926 57),Z3986⟩⟩,⟨⟨(R u65 Z69 65),Z1182,Z2261,Z3395⟩,⟨Z473,Z1536,(R (R Z2461 u44 44) u64 64),Z3644⟩,⟨Z693,(R Z1762 u100 100),Z2792,Z3829⟩,⟨Z953,(R u101 Z1986 101),(R u57 Z3117 57),Z4052⟩⟩,⟨⟨(R u36 Z150 36),Z1222,Z2340,Z3454⟩,⟨Z522,(R u79 Z1582 79),Z2560,Z3708⟩,⟨(R u79 Z772 79),(R u36 Z1822 36),Z2829,Z3883⟩,⟨(R Z1040 u92 92),Z2025,(R (R Z3259 u123 123) u125 125),Z4081⟩⟩,⟨⟨Z287,(R (R Z1310 u28 28) u58 58),Z2387,Z3522⟩,⟨Z554,Z1606,(R (R Z2641 u113 113) u123 123),Z3757⟩,⟨(R u79 Z804 79),(R u101 Z1889 101),Z2862,Z3930⟩,⟨(R u21 Z1083 21),(R u57 Z2067 57),Z3303,Z4132⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4162 u60 60),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u21 Z1144 21),Z2205,Z3331⟩,⟨(R u1 Z417 1),(R u85 Z1475 85),(R u79 Z2427 79),Z3579⟩,⟨(R Z616 u92 92),(R u37 (R u1 Z1677 1) 37),(R u37 (R u21 Z2710 21) 37),Z3800⟩,⟨(R u21 (R u1 Z849 1) 21),Z1957,(R u122 (R u121 Z2973 121) 122),(R Z4011 u60 60)⟩⟩,⟨⟨(R u1 Z102 1),Z1202,(R Z2271 u100 100),Z3427⟩,⟨Z478,Z1546,Z2483,Z3654⟩,⟨Z705,(R u36 Z1773 36),Z2799,Z3833⟩,⟨(R Z959 u20 20),(R u101 Z1996 101),(R Z3208 u125 125),Z4058⟩⟩,⟨⟨(R u36 Z159 36),Z1226,(R Z2353 u62 62),Z3471⟩,⟨(R Z534 u15 15),Z1586,(R Z2567 u58 58),Z3715⟩,⟨Z788,(R u36 Z1831 36),Z2838,Z3895⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2031,Z3291,(R Z4099 u62 62)⟩⟩,⟨⟨Z300,(R (R Z1314 u28 28) u58 58),Z2399,Z3543⟩,⟨Z558,(R Z1627 u28 28),(R (R Z2646 u113 113) u123 123),Z3761⟩,⟨(R u79 Z808 79),(R u101 Z1898 101),(R Z2885 u64 64),Z3934⟩,⟨(R u85 Z1104 85),Z2117,Z3307,Z4137⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4145 u60 60),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1111 85),(R (R Z2141 u44 44) u58 58),Z3314⟩,⟨(R u79 Z344 79),(R (R Z1366 u28 28) u59 59),Z2413,Z3563⟩,⟨(R (R Z589 u28 28) u44 44),(R (R Z1632 u28 28) u64 64),(R u36 Z2659 36),Z3775⟩,⟨(R u79 Z813 79),(R u37 Z1908 37),Z2908,Z3944⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4167 u62 62),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1166 85),(R (R Z2222 u105 105) u123 123),Z3341⟩,⟨Z459,Z1506,Z2444,Z3614⟩,⟨(R u79 Z645 79),(R u36 Z1723 36),(R u101 (R u85 Z2742 85) 101),Z3821⟩,⟨Z903,(R u37 Z1969 37),(R u122 (R u121 Z2978 121) 122),(R (R Z4032 u20 20) u62 62)⟩⟩,⟨⟨(R u65 Z118 65),Z1215,(R u37 Z2285 37),Z3436⟩,⟨Z509,Z1558,(R u57 Z2490 57),Z3663⟩,⟨(R u79 Z751 79),Z1791,Z2812,Z3868⟩,⟨Z971,Z2011,(R (R Z3233 u59 59) u64 64),Z4069⟩⟩,⟨⟨Z179,(R u57 Z1245 57),Z2369,Z3496⟩,⟨(R u79 Z543 79),Z1592,(R Z2616 u59 59),Z3722⟩,⟨Z793,(R (R u36 Z1842 36) u44 44),Z2850,(R Z3915 u60 60)⟩,⟨Z1076,Z2052,Z3296,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4151 u60 60),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1130 21),Z2188,Z3319⟩,⟨Z400,(R (R (R Z1390 u89 89) u92 92) u123 123),(R u79 Z2417 79),Z3569⟩,⟨Z595,(R Z1654 u92 92),Z2678,Z3784⟩,⟨Z817,(R u37 Z1913 37),(R u57 Z2923 57),Z3954⟩⟩,⟨⟨(R u65 Z66 65),(R u85 Z1170 85),Z2255,Z3353⟩,⟨Z469,(R Z1524 u62 62),(R (R Z2458 u44 44) u64 64),Z3619⟩,⟨(R Z669 u69 69),Z1729,(R Z2777 u62 62),Z3826⟩,⟨Z925,(R u37 Z1974 37),(R u122 Z3092 122),(R Z4048 u62 62)⟩⟩,⟨⟨(R u65 Z130 65),Z1219,Z2329,Z3446⟩,⟨Z516,Z1571,Z2548,Z3670⟩,⟨(R u79 Z763 79),(R Z1813 u100 100),Z2823,Z3880⟩,⟨(R Z1037 u92 92),Z2020,Z3245,(R Z4076 u60 60)⟩⟩,⟨⟨(R Z270 u5 5),Z1296,Z2382,Z3517⟩,⟨Z547,(R u79 Z1598 79),Z2627,Z3749⟩,⟨Z797,(R u37 Z1875 37),Z2856,Z3924⟩,⟨(R u21 Z1080 21),(R Z2059 u100 100),Z3300,Z4123⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4157 u60 60),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1141 21),(R (R Z2195 u44 44) u59 59),Z3325⟩,⟨Z405,(R u21 Z1456 21),(R u79 Z2424 79),Z3575⟩,⟨Z613,(R Z1658 u92 92),Z2688,Z3791⟩,⟨Z822,(R u101 Z1935 101),(R u57 Z2927 57),Z3992⟩⟩,⟨⟨(R u1 Z90 1),Z1190,Z2265,Z3403⟩,⟨Z474,Z1540,Z2467,Z3645⟩,⟨Z694,Z1765,Z2793,Z3830⟩,⟨Z954,(R u101 Z1987 101),(R u57 Z3118 57),Z4054⟩⟩,⟨⟨Z152,Z1223,Z2342,Z3456⟩,⟨Z528,Z1583,(R Z2562 u58 58),Z3710⟩,⟨(R u79 Z773 79),(R u36 Z1824 36),Z2830,Z3884⟩,⟨(R Z1041 u92 92),(R u36 Z2028 36),(R (R Z3260 u123 123) u125 125),Z4089⟩⟩,⟨⟨Z288,(R (R Z1311 u28 28) u58 58),Z2388,Z3524⟩,⟨(R u79 Z555 79),Z1608,(R (R Z2642 u113 113) u123 123),Z3758⟩,⟨(R u79 Z805 79),(R u101 Z1890 101),(R Z2880 u64 64),Z3931⟩,⟨(R u21 Z1085 21),(R u57 Z2070 57),Z3304,Z4133⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4163 u62 62),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1154,(R (R Z2217 u105 105) u123 123),Z3333⟩,⟨(R u1 Z421 1),(R u85 Z1487 85),(R u79 Z2428 79),Z3598⟩,⟨(R Z617 u92 92),(R u37 (R u1 Z1678 1) 37),(R u37 (R u21 Z2716 21) 37),Z3810⟩,⟨(R u85 (R u65 Z862 65) 85),Z1958,(R u122 (R u121 Z2974 121) 122),(R Z4012 u60 60)⟩⟩,⟨⟨(R u1 Z103 1),(R Z1203 u20 20),(R Z2273 u100 100),Z3430⟩,⟨Z479,Z1551,Z2484,Z3656⟩,⟨Z719,(R u36 Z1774 36),Z2802,Z3835⟩,⟨(R Z960 u20 20),(R u101 Z1997 101),Z3211,(R Z4062 u60 60)⟩⟩,⟨⟨(R Z162 u20 20),Z1227,(R Z2354 u62 62),Z3475⟩,⟨(R Z538 u15 15),(R u79 Z1587 79),(R Z2590 u113 113),Z3716⟩,⟨Z789,(R u36 Z1834 36),Z2839,Z3896⟩,⟨(R u85 Z1060 85),Z2045,Z3292,(R Z4100 u62 62)⟩⟩,⟨⟨(R u79 Z331 79),Z1341,(R Z2406 u15 15),Z3545⟩,⟨Z565,(R (R Z1628 u28 28) u64 64),Z2647,Z3762⟩,⟨(R u79 Z809 79),(R u101 (R Z1904 u69 69) 101),Z2888,Z3936⟩,⟨(R u85 Z1106 85),Z2135,Z3308,(R Z4138 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4146 u62 62),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1112 85),(R Z2142 u58 58),Z3315⟩,⟨Z366,(R Z1367 u59 59),Z2414,Z3564⟩,⟨(R (R Z590 u28 28) u44 44),Z1634,(R (R Z2669 u20 20) u60 60),Z3776⟩,⟨Z814,(R u37 Z1909 37),Z2909,Z3946⟩⟩,⟨⟨(R u65 Z62 65),(R u85 Z1167 85),Z2250,Z3345⟩,⟨Z460,Z1511,Z2450,Z3615⟩,⟨(R u79 Z647 79),(R u36 Z1724 36),Z2753,Z3823⟩,⟨(R Z906 u20 20),(R u37 Z1970 37),(R u122 (R u121 Z2979 121) 122),(R Z4033 u20 20)⟩⟩,⟨⟨(R u65 Z127 65),Z1216,(R u37 Z2291 37),Z3437⟩,⟨Z510,Z1560,Z2511,Z3665⟩,⟨(R u79 Z757 79),Z1808,Z2813,Z3871⟩,⟨Z972,(R u36 Z2016 36),(R (R Z3234 u59 59) u64 64),Z4070⟩⟩,⟨⟨Z181,(R u57 Z1251 57),Z2370,Z3500⟩,⟨(R u79 Z544 79),(R u79 Z1595 79),(R Z2618 u59 59),Z3724⟩,⟨Z794,(R (R u36 Z1843 36) u44 44),Z2851,(R Z3916 u62 62)⟩,⟨(R u21 Z1077 21),Z2053,Z3297,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4152 u62 62),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1131 21),(R (R Z2191 u44 44) u59 59),Z3321⟩,⟨Z401,(R (R (R Z1391 u89 89) u92 92) u123 123),(R u79 Z2418 79),Z3570⟩,⟨Z600,(R Z1655 u92 92),Z2680,Z3786⟩,⟨Z818,(R u37 Z1915 37),(R u57 Z2924 57),(R Z3958 u60 60)⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1171 85),Z2256,Z3372⟩,⟨Z471,Z1529,(R Z2459 u64 64),Z3620⟩,⟨Z671,Z1732,(R Z2778 u62 62),Z3827⟩,⟨Z934,Z1983,Z3095,Z4049⟩⟩,⟨⟨Z139,Z1220,Z2330,Z3449⟩,⟨Z520,(R Z1577 u15 15),Z2551,Z3680⟩,⟨(R u79 Z764 79),(R Z1814 u100 100),Z2824,Z3881⟩,⟨Z1038,(R u36 Z2022 36),Z3246,(R Z4077 u62 62)⟩⟩,⟨⟨Z284,Z1305,Z2383,Z3519⟩,⟨Z548,(R u79 Z1599 79),Z2630,Z3752⟩,⟨(R Z798 u15 15),(R u37 Z1879 37),Z2858,Z3925⟩,⟨(R u21 Z1081 21),(R Z2062 u100 100),Z3301,(R Z4130 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4158 u62 62),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1142 21),Z2201,Z3327⟩,⟨Z406,(R u21 Z1461 21),Z2425,Z3577⟩,⟨(R Z614 u92 92),(R u37 (R u1 Z1666 1) 37),Z2691,Z3792⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1938 101),(R u57 Z2928 57),Z4004⟩⟩,⟨⟨(R u1 Z91 1),Z1191,Z2268,Z3424⟩,⟨Z475,Z1541,Z2473,Z3652⟩,⟨Z697,(R u36 Z1770 36),Z2794,Z3831⟩,⟨Z956,(R u101 Z1988 101),(R Z3129 u62 62),Z4056⟩⟩,⟨⟨(R u36 Z154 36),Z1224,Z2344,Z3458⟩,⟨Z532,Z1584,(R Z2563 u58 58),Z3712⟩,⟨(R u79 Z775 79),(R u36 Z1825 36),Z2832,Z3885⟩,⟨(R u21 Z1044 21),(R u36 Z2029 36),(R Z3261 u125 125),(R Z4097 u60 60)⟩⟩,⟨⟨Z293,(R (R Z1312 u28 28) u58 58),Z2390,Z3525⟩,⟨(R u79 Z556 79),Z1609,(R Z2643 u113 113),Z3759⟩,⟨(R u79 Z806 79),(R u101 Z1894 101),(R Z2881 u64 64),Z3932⟩,⟨(R u21 Z1086 21),(R u57 Z2074 57),Z3305,Z4134⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4164,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1156 85),(R Z2218 u105 105),Z3335⟩,⟨Z429,(R (R Z1496 u89 89) u125 125),Z2435,Z3602⟩,⟨Z618,(R u101 (R u65 Z1692 65) 101),(R u37 (R u21 Z2719 21) 37),Z3813⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1959 37),(R u122 (R u121 Z2975 121) 122),(R Z4013 u62 62)⟩⟩,⟨⟨(R u1 Z104 1),(R Z1205 u20 20),(R Z2275 u100 100),Z3432⟩,⟨Z486,Z1553,Z2485,Z3658⟩,⟨Z720,(R u36 Z1775 36),Z2804,Z3854⟩,⟨Z967,(R u101 Z1998 101),Z3225,(R Z4063 u62 62)⟩⟩,⟨⟨Z172,Z1232,Z2358,Z3488⟩,⟨(R u79 Z539 79),Z1588,Z2594,Z3718⟩,⟨Z790,(R u36 Z1837 36),Z2840,Z3903⟩,⟨(R u85 Z1065 85),Z2046,Z3293,Z4114⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z1363 u28 28) u59 59),(R Z2408 u15 15),Z3546⟩,⟨Z570,(R (R Z1629 u28 28) u64 64),Z2648,Z3763⟩,⟨(R u79 Z810 79),Z1905,Z2894,(R Z3937 u60 60)⟩,⟨(R u85 Z1107 85),(R (R Z2138 u44 44) u58 58),Z3309,(R Z4139 u62 62)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
