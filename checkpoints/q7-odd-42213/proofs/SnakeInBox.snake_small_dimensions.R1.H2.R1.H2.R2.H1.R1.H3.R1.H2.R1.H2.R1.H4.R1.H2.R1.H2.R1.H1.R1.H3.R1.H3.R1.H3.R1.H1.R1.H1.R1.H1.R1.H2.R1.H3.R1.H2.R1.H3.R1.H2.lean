import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def s2720983 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 8120705049) (lf 53332690001999) (lf 3375461)) (node (lf 1220755) (lf 565315) (lf 66527500738633) (lf 17046683672)) (node (lf 12819112095) (lf 14027432133) (lf 2072789) (lf 125356405981236)) (node (lf 1433773) (lf 1531270608053633044) (lf 3547567) (lf 139654620758136))) (node (node (lf 11074183301) (lf 95507501207548606221221916) (lf 140202699612375) (lf 3506547)) (node (lf 117110136348821) (lf 8412670172896167502018) (lf 110016824868412175078228012) (lf 98966650126366)) (node (lf 53328528777241) (lf 100949364644900102929432590) (lf 1711436586065690716) (lf 138551351017536)) (node (lf 15906349229) (lf 123709622509769) (lf 3522869) (lf 15906349229))) (node (node (lf 40133852274697) (lf 69823350956063) (lf 141302345490653) (lf 3506557)) (node (lf 2214797321) (lf 1646665) (lf 17114718383) (lf 13422362659)) (node (lf 123708011454609) (lf 62128917192777) (lf 140203706269886) (lf 131954818023496)) (node (lf 106114751783081) (lf 68725718605909) (lf 3424585) (lf 106114751783081))) (node (node (lf 112710479126669) (lf 17114325167) (lf 55531981545509) (lf 286744)) (node (lf 51131384569883) (lf 972888033719779464) (lf 1153054011731837104) (lf 14362673238)) (node (lf 1026919682631073957) (lf 132505178546321) (lf 141303956250817) (lf 125359358771296)) (node (lf 3557187603) (lf 121510733455517) (lf 3424599) (lf 3557187603)))) (node (node (node (lf 1204359) (lf 12685107355) (lf 69825498701855) (lf 3506533)) (node (lf 46732801122323) (lf 1614019) (lf 876643) (lf 105563585773596)) (node (lf 14966841503) (lf 13758931085) (lf 1745077) (lf 138550545711156)) (node (lf 3288703013) (lf 1540282755446358086) (lf 3408153) (lf 3288703013))) (node (node (lf 4764803079) (lf 103916399665309) (lf 140202699579551) (lf 3424633)) (node (lf 954862087519248530) (lf 47834058006599) (lf 9298240007368016167116) (lf 116558836432926)) (node (lf 53328528744465) (lf 14966972615) (lf 1711436585126035516) (lf 15033172035)) (node (lf 7449485359) (lf 136903762026697) (lf 3178813) (lf 7449485359))) (node (node (lf 110510650499205) (lf 12953575611) (lf 141302345474265) (lf 3408255)) (node (lf 50029859676187) (lf 12101532530700077023300) (lf 62129856946281) (lf 15301640227)) (node (lf 417827) (lf 123709085573321) (lf 141304358969585) (lf 123159530176596)) (node (lf 132503030849681) (lf 68725987057749) (lf 3244363) (lf 132503030849681))) (node (node (lf 96217938927759) (lf 141300197744829) (lf 13134568226422340206628) (lf 548888)) (node (lf 103914654638235) (lf 12175328519692063703106) (lf 1153054011597390000) (lf 1925288)) (node (lf 11745435815) (lf 8855378520966094717072) (lf 9482770506746634698944) (lf 138553498501216)) (node (lf 4094074917) (lf 139103322218701) (lf 3359067) (lf 4094074917)))) (node (node (node (lf 4630585349) (lf 68723570860085) (lf 69825364418591) (lf 3309935)) (node (lf 46732801155093) (lf 55531042054213) (lf 1941613) (lf 117658213859356)) (node (lf 18144022470673) (lf 6376005711) (lf 17181909208) (lf 109964048269376)) (node (lf 7315365933) (lf 122610110881991) (lf 3522845) (lf 7315365933))) (node (node (lf 11208302727) (lf 139101174472885) (lf 53332690051153) (lf 3539321)) (node (lf 14429708435) (lf 118211393167559) (lf 1957999) (lf 131951999451166)) (node (lf 106113677910173) (lf 8781650092566125265038) (lf 1720444884832075838) (lf 16644595832)) (node (lf 16040468655) (lf 1117015867454554312) (lf 3522881) (lf 16040468655))) (node (node (lf 900799099506311300) (lf 12953575583) (lf 9445746397716005191888) (lf 9663873040)) (node (lf 120407194837147) (lf 114912455614661) (lf 13577312605488510992432) (lf 16912449571)) (node (lf 55528894275589) (lf 123709085573265) (lf 141304358904001) (lf 136353669906516)) (node (lf 106114751766673) (lf 68725718556749) (lf 3375445) (lf 106114751766673))) (node (node (lf 1187857) (lf 106115557105825) (lf 129757741613220) (lf 14362001432)) (node (lf 8117414157133615939724) (lf 1925325) (lf 811091) (lf 17047027838)) (node (lf 1433767) (lf 5704933395) (lf 3252619) (lf 138553766936676)) (node (lf 11363464594523139899412) (lf 121510330736797) (lf 3408225) (lf 11363464594523139899412)))) (node (node (node (lf 13221568645) (lf 68723839311901) (lf 140202833862875) (lf 3457393)) (node (lf 117108525670547) (lf 112713432342661) (lf 68727060930605) (lf 136349911810076)) (node (lf 53328528793617) (lf 7449731143) (lf 8523833435) (lf 125357211287616)) (node (lf 12684992677) (lf 122060287959238) (lf 3260715) (lf 12684992677))) (node (node (lf 13356032135) (lf 103915996946589) (lf 1585320401457348640) (lf 3391869)) (node (lf 1761439) (lf 13490512007) (lf 17114734831) (lf 1376291)) (node (lf 123708011454623) (lf 44535523123217) (lf 141304358887615) (lf 117661166649416)) (node (lf 16040452239) (lf 122060556427418) (lf 3227975) (lf 16040452239))) (node (node (lf 24740957921293) (lf 140200686117023) (lf 9445746397715736690848) (lf 138548129792016)) (node (lf 837756402579759250) (lf 119311039013001) (lf 141303419363537) (lf 1376323)) (node (lf 99517145063557) (lf 132506252353741) (lf 141304224751809) (lf 125358687682646)) (node (lf 132503030800529) (lf 123709890978005) (lf 3490133) (lf 132503030800529))) (node (node (lf 7674638256168252850316) (lf 1153027620231151776) (lf 1622182) (lf 1925144)) (node (lf 10551960966121102983182) (lf 1053962173398220994) (lf 2040037) (lf 109963242962996)) (node (lf 92919873962120) (lf 51132995625029) (lf 3416479) (lf 136355548954736)) (node (lf 1556646) (lf 9298167940976408625308) (lf 3514795) (lf 1556646))))) (node (node (node (node (lf 1106053) (lf 171531867521076) (lf 69825498701911) (lf 3391845)) (node (lf 10403094675) (lf 581699) (lf 66528037642313) (lf 86871887822876)) (node (lf 14966595743) (lf 14832771277) (lf 2072757) (lf 12080472116)) (node (lf 1532077) (lf 1531274456545656852) (lf 3383707) (lf 139654889193596))) (node (node (lf 13221666949) (lf 106115557187765) (lf 122610245099679) (lf 3252619)) (node (lf 117110136283269) (lf 8412634141899923931268) (lf 132507057823917) (lf 105563719991326)) (node (lf 53328528777233) (lf 14027448519) (lf 1711436586065690684) (lf 139650862661696)) (node (lf 15906218125) (lf 136904298930391) (lf 3211577) (lf 15906218125))) (node (node (lf 92918464454791) (lf 69823216705567) (lf 123710025212065) (lf 3539325)) (node (lf 1261025489527668744) (lf 57729259987013) (lf 16040714415) (lf 14227767331)) (node (lf 864779649745649808) (lf 53331750363153) (lf 141304359002361) (lf 136352864600136)) (node (lf 132503030849705) (lf 51133398294557) (lf 3457353) (lf 132503030849705))) (node (node (lf 95118293049477) (lf 17114325151) (lf 59930430971973) (lf 1376280)) (node (lf 85837127663781805736280084) (lf 972891882211819656) (lf 1085498367919390896) (lf 15033761888)) (node (lf 1026915284316102788) (lf 132506252353681) (lf 141303956119745) (lf 15033262176)) (node (lf 1482805) (lf 139103053766813) (lf 3473751) (lf 1482805)))) (node (node (node (lf 1597575) (lf 104466222637210) (lf 69825364451359) (lf 3178861)) (node (lf 29139004497941) (lf 1630403) (lf 1007723) (lf 13087506460)) (node (lf 8191210140627843104910) (lf 15906480269) (lf 2039929) (lf 139650057355316)) (node (lf 4094042157) (lf 188022797295698) (lf 3473689) (lf 4094042157))) (node (node (lf 4764852231) (lf 139100906021045) (lf 9371954918371161129118) (lf 3449251)) (node (lf 954862087049461892) (lf 47833655336967) (lf 8855504637150434525356) (lf 117658348077086)) (node (lf 53330676293657) (lf 16040714439) (lf 1153060608667254972) (lf 15033983072)) (node (lf 7449600047) (lf 136904298930377) (lf 3211583) (lf 7449600047))) (node (node (lf 110512261111941) (lf 106115691405471) (lf 123709890961569) (lf 3441023)) (node (lf 10404369013426366930962) (lf 12101532526851584983048) (lf 62129856946257) (lf 1925155)) (node (lf 811043) (lf 132505178595529) (lf 141304358969569) (lf 125358553464916)) (node (lf 106114751766697) (lf 53332555767837) (lf 3293515) (lf 106114751766697))) (node (node (lf 113810124972175) (lf 106115691323553) (lf 13134550210374361710628) (lf 1597464)) (node (lf 6936696433977169445004) (lf 1695949) (lf 1007715) (lf 16107503728)) (node (lf 11342766215) (lf 8855446076609906966672) (lf 3162371) (lf 139653010145376)) (node (lf 4094074901) (lf 123709890863261) (lf 3211615) (lf 4094074901)))) (node (node (node (lf 9463472261) (lf 68723570860061) (lf 69825364353055) (lf 3342703)) (node (lf 46732801187861) (lf 55531042086981) (lf 68727060930661) (lf 123155772080156)) (node (lf 53328528793629) (lf 7449747535) (lf 8523849851) (lf 116561118134336)) (node (lf 11879686309) (lf 14967054551) (lf 3522847) (lf 11879686309))) (node (node (lf 13355786375) (lf 106115557073053) (lf 53332555735073) (lf 3187075)) (node (lf 1761427) (lf 13893181639) (lf 69826572574799) (lf 136350046027806)) (node (lf 123705863954589) (lf 1712209) (lf 1720444884831944766) (lf 16912449603)) (node (lf 12819226791) (lf 104576584825608357357961242) (lf 3547567) (lf 12819226791))) (node (node (lf 900812293645844612) (lf 17114341567) (lf 8302034753247350751392) (lf 11275468816)) (node (lf 102814874558611) (lf 110514274869385) (lf 13577312605488510795824) (lf 17046683683)) (node (lf 99517413531813) (lf 132505178595473) (lf 141304358772929) (lf 138552693194836)) (node (lf 132504104607917) (lf 51132995575837) (lf 3391829) (lf 132504104607917))) (node (node (lf 44531361882121) (lf 141300197728433) (lf 16040648871) (lf 15033171992)) (node (lf 8117414155484147122316) (lf 1695939) (lf 811059) (lf 105565196386356)) (node (lf 1368199) (lf 6107619411) (lf 3293443) (lf 139653278580836)) (node (lf 12148056213) (lf 139103053717661) (lf 3440993) (lf 12148056213)))) (node (node (node (lf 10000375941) (lf 68723570810925) (lf 123710025162959) (lf 3482023)) (node (lf 117110136283283) (lf 117111478853765) (lf 68726792429645) (lf 138548935098396)) (node (lf 53330676293663) (lf 5302181903) (lf 8523833403) (lf 15772155968)) (node (lf 11611185293) (lf 123709622509781) (lf 3309867) (lf 11611185293))) (node (node (lf 1122313) (lf 139100905971885) (lf 12986944728738600452128) (lf 3416479)) (node (lf 1761415) (lf 14430101703) (lf 16175194319) (lf 12080021539)) (node (lf 106113677893777) (lf 62128917192783) (lf 140754603065566) (lf 123158724870216)) (node (lf 1450033) (lf 1810525) (lf 3342663) (lf 1450033))) (node (node (lf 42333143965709) (lf 12819325087) (lf 9445746396616225063072) (lf 139647641436176)) (node (lf 981871590655615122) (lf 972891882211819716) (lf 141303419363505) (lf 1597608)) (node (lf 125905424130181) (lf 123709085556881) (lf 141304224686273) (lf 131955757547606)) (node (lf 132504104607889) (lf 139103322218715) (lf 3539285) (lf 132504104607889))) (node (node (lf 7674638256168252850312) (lf 9445602264933595480224) (lf 15973531814) (lf 16107044888)) (node (lf 10551960982613844549646) (lf 7315529805) (lf 2040021) (lf 116560312827956)) (node (lf 96768366002312) (lf 51132995624981) (lf 3449251) (lf 138554572243056)) (node (lf 4362510361) (lf 1826911) (lf 3539297) (lf 4362510361))))) (node (node (node (node (lf 1204357) (lf 4228358203) (lf 53332690001951) (lf 3424613)) (node (lf 1269907) (lf 680003) (lf 893035) (lf 11275567132)) (node (lf 10671579279) (lf 15906513101) (lf 1876181) (lf 131953475846196)) (node (lf 128655344124076) (lf 990910679573102740) (lf 3522835) (lf 128655344124076))) (node (node (lf 13221798021) (lf 106115557187741) (lf 140202699579599) (lf 3375481)) (node (lf 810733704834072708) (lf 8412670172895966150788) (lf 139104396091565) (lf 13087522846)) (node (lf 53330676293661) (lf 14966989007) (lf 1711436586065559612) (lf 13422362691)) (node (lf 8707709976289488437388) (lf 136903762043081) (lf 3309881) (lf 8707709976289488437388))) (node (node (lf 110512261111943) (lf 69823216607263) (lf 123710025179297) (lf 3359103)) (node (lf 17044376608787) (lf 57729796874311) (lf 9372026984762365821102) (lf 14362001443)) (node (lf 1008894837821505680) (lf 62127843385361) (lf 141304359002353) (lf 138551887888456)) (node (lf 106114751783057) (lf 68725718605853) (lf 3490121) (lf 106114751783057))) (node (node (lf 918828892453732493) (lf 1581121) (lf 59930430971941) (lf 12080021528)) (node (lf 85837127663781805736230924) (lf 972891882211803272) (lf 9445818464107209818288) (lf 15302197348)) (node (lf 1026919682631049348) (lf 8855446076609906966728) (lf 141303419248833) (lf 131956428636256)) (node (lf 3557187621) (lf 123709890928845) (lf 3490135) (lf 3557187621)))) (node (node (node (lf 1597587) (lf 1548349) (lf 69825364418639) (lf 3211631)) (node (lf 46731190542357) (lf 1613893) (lf 1941739) (lf 109961632350236)) (node (lf 1318945) (lf 8707854109071898083468) (lf 25233924200) (lf 12885450816)) (node (lf 7315267629) (lf 188022327492678) (lf 3522841) (lf 7315267629))) (node (node (lf 9597689991) (lf 106115557138605) (lf 9371950412022486253726) (lf 3473785)) (node (lf 954862087519248516) (lf 12027628456416746422278) (lf 9298240007368015970476) (lf 123155906297886)) (node (lf 53330676293649) (lf 13893165199) (lf 2089087) (lf 15301640259)) (node (lf 11879702695) (lf 1008925627905638600) (lf 3309887) (lf 11879702695))) (node (node (lf 110512261177481) (lf 140200686117051) (lf 141302345474257) (lf 3506559)) (node (lf 87421711769747) (lf 12101532530700077023240) (lf 62129722695761) (lf 16107044899)) (node (lf 1351717) (lf 114912858284177) (lf 141304358969537) (lf 14227955796)) (node (lf 97318390276241) (lf 68725987057741) (lf 3342667) (lf 97318390276241))) (node (node (lf 927837190414786694) (lf 141300197744817) (lf 13134568224772871192612) (lf 13422362648)) (node (lf 8117288054694580748428) (lf 1679555) (lf 1007699) (lf 16644374648)) (node (lf 1384615) (lf 5839167571) (lf 3187075) (lf 131956697071716)) (node (lf 3557072917) (lf 139103322218653) (lf 3318163) (lf 3557072917)))) (node (node (node (lf 10000343173) (lf 68723839311925) (lf 105785658223678075989245982) (lf 3408241)) (node (lf 46732801122309) (lf 97926681079912863791333380) (lf 62129722662957) (lf 125354795368476)) (node (lf 35736342749209) (lf 5436465167) (lf 8389615707) (lf 117660629778496)) (node (lf 12685025453) (lf 14564384967) (lf 3162411) (lf 12685025453))) (node (node (lf 1368199) (lf 139101174472877) (lf 1585320401457348688) (lf 3219847)) (node (lf 1302663) (lf 14430052551) (lf 69826572574767) (lf 138549069316126)) (node (lf 106113677910161) (lf 53331750412361) (lf 1720444884026638398) (lf 16913031292)) (node (lf 16040452263) (lf 14967087323) (lf 3178821) (lf 16040452263))) (node (node (lf 900812294115631238) (lf 106115691307167) (lf 9445746397716005191840) (lf 98965710602256)) (node (lf 120407060603027) (lf 114912455614601) (lf 13577312605488242360368) (lf 12080971828)) (node (lf 95119098552453) (lf 123709085556937) (lf 141304224751857) (lf 139652204838996)) (node (lf 106114751733905) (lf 68725718556701) (lf 3424597) (lf 106114751733905))) (node (node (lf 6493974569610265067656) (lf 869299194305052832) (lf 1949894) (lf 15301640216)) (node (lf 8117414157133615890572) (lf 1794255) (lf 1666398938913718322) (lf 12080144436)) (node (lf 792726454291169416) (lf 5839151123) (lf 3326211) (lf 16643981419)) (node (lf 103366241058964) (lf 9298167940976811344076) (lf 3473761) (lf 103366241058964)))) (node (node (node (lf 11074117765) (lf 68723570810909) (lf 140202833862871) (lf 3539313)) (node (lf 99516339626117) (lf 125907571875973) (lf 68726792429613) (lf 10603487262)) (node (lf 18143888220177) (lf 7449862223) (lf 2072701) (lf 131954281152576)) (node (lf 15906218149) (lf 119311441764553) (lf 3326251) (lf 15906218149))) (node (node (lf 13745036271623) (lf 9298023808194401697964) (lf 1585320401457250336) (lf 3441021)) (node (lf 117658348568710) (lf 14430036103) (lf 16175194287) (lf 12885426211)) (node (lf 123705863938193) (lf 53331750412305) (lf 140754603065534) (lf 125357748158536)) (node (lf 62126769446929) (lf 53332555817045) (lf 3375433) (lf 62126769446929))) (node (node (lf 86321394720901) (lf 17114325179) (lf 13060772240729089523746) (lf 10469212184)) (node (lf 981886983952621714) (lf 7969930299079227113608) (lf 132507057660081) (lf 13423149128)) (node (lf 99517413499013) (lf 132506252353737) (lf 141304224555201) (lf 136353804124246)) (node (lf 8855234388183685070992) (lf 123709890977949) (lf 3359063) (lf 8855234388183685070992))) (node (node (lf 7674638256168252833928) (lf 1153027620231053472) (lf 66528037642341) (lf 16643981336)) (node (lf 10805829787) (lf 7315497029) (lf 2039989) (lf 117659824472116)) (node (lf 96768365985928) (lf 1531274456545771588) (lf 3482023) (lf 139654083887216)) (node (lf 8120705077) (lf 53332690034775) (lf 3309923) (lf 8120705077))))) (node (node (node (node (lf 1597573) (lf 12819341499) (lf 69825498701903) (lf 3457381)) (node (lf 1220629) (lf 811075) (lf 909419) (lf 98966515908636)) (node (lf 12819095707) (lf 15906480325) (lf 1876149) (lf 136351522422836)) (node (lf 1417261) (lf 1761367) (lf 3375385) (lf 1417261))) (node (node (lf 7231862348606289805445) (lf 139101174472891) (lf 122609976598687) (lf 3408249)) (node (lf 954848892909928580) (lf 1630279) (lf 132507057627309) (lf 109961766567966)) (node (lf 35736342700049) (lf 16040730831) (lf 14020088513050138345532) (lf 14228676692)) (node (lf 4228259887) (lf 123709622493385) (lf 3326265) (lf 4228259887))) (node (node (lf 92918464454789) (lf 11732417495893935505438) (lf 123709890961617) (lf 3383707)) (node (lf 32437673631771) (lf 44535120453641) (lf 1974385) (lf 15033172003)) (node (lf 303139) (lf 62128917192721) (lf 141304359002305) (lf 139651399532616)) (node (lf 132504104607919) (lf 53332555767885) (lf 3195211) (lf 132504104607919))) (node (node (lf 43432789811215) (lf 11806208975238779502624) (lf 13134568226422340206660) (lf 12885426200)) (node (lf 88521223397525) (lf 647245) (lf 1153054011731607728) (lf 1376363)) (node (lf 11745435815) (lf 8265082710607389065360) (lf 9482770506747171700960) (lf 136354475212896)) (node (lf 33538661834773) (lf 123709890928797) (lf 3539287) (lf 33538661834773)))) (node (node (node (lf 106662426886276) (lf 68723839311931) (lf 52232641437727) (lf 3285391)) (node (lf 29138736029701) (lf 46734412161093) (lf 1958123) (lf 116558702215196)) (node (lf 18144022470681) (lf 5436465223) (lf 17249018073) (lf 13087801408)) (node (lf 4094009381) (lf 188022797295686) (lf 3277083) (lf 4094009381))) (node (node (lf 1122439) (lf 106115557138589) (lf 1843297) (lf 3506553)) (node (lf 1302675) (lf 12027664488512300269574) (lf 9298226494919463764140) (lf 125354929586206)) (node (lf 88521357631633) (lf 16040714383) (lf 1720444884832075870) (lf 16643981379)) (node (lf 12819243183) (lf 1117015867454570708) (lf 3350935) (lf 12819243183))) (node (node (lf 756683911430455428) (lf 12953575599) (lf 123709890896033) (lf 3539327)) (node (lf 102815008792731) (lf 12101532530700077006856) (lf 13577312605488510992464) (lf 16643981347)) (node (lf 55528894341157) (lf 132506252353743) (lf 141304358904033) (lf 131955623329876)) (node (lf 132503030833321) (lf 68725987057693) (lf 3359055) (lf 132503030833321))) (node (node (lf 927837191354310790) (lf 141300197744801) (lf 13134568226422339960868) (lf 14227767320)) (node (lf 8117414157133615939732) (lf 1794253) (lf 1007667) (lf 16912810108)) (node (lf 11342766215) (lf 6107603027) (lf 3227907) (lf 136354743648356)) (node (lf 33538661720085) (lf 139103053717709) (lf 3375457) (lf 33538661720085)))) (node (node (node (lf 11074084997) (lf 68723839311917) (lf 123710025195735) (lf 3441009)) (node (lf 99516339626131) (lf 117111747322053) (lf 68727060930637) (lf 131951865233436)) (node (lf 53328528793625) (lf 6375989319) (lf 8389615675) (lf 123158187999296)) (node (lf 15906250925) (lf 14967038151) (lf 3195179) (lf 15906250925))) (node (node (lf 1630343) (lf 139101174472861) (lf 12986944728738600452128) (lf 3375485)) (node (lf 14429708423) (lf 118210990497927) (lf 13503521126143666798638) (lf 139648580960286)) (node (lf 123705863954577) (lf 62127843434569) (lf 14093884496544365527102) (lf 116561655005256)) (node (lf 16040583343) (lf 14832853147) (lf 3227973) (lf 16040583343))) (node (node (lf 900812294115631236) (lf 140200686117039) (lf 9445746397716005126304) (lf 136349106503696)) (node (lf 120409073885339) (lf 119310502125705) (lf 13577312604388730732592) (lf 12886278208)) (node (lf 125905692598437) (lf 132505178579145) (lf 141304224751841) (lf 123159664394326)) (node (lf 132504104607913) (lf 68725718491165) (lf 3473749) (lf 132504104607913))) (node (node (lf 7674566190327676371080) (lf 1153027620231151792) (lf 1949862) (lf 876568)) (node (lf 1302559) (lf 1794243) (lf 2072825) (lf 13087703092)) (node (lf 96768366002340) (lf 1744981) (lf 3350935) (lf 16644923512)) (node (lf 1564839) (lf 9298167940976811344028) (lf 3490145) (lf 1564839)))) (node (node (node (lf 13221601413) (lf 68723570745373) (lf 123710025162911) (lf 3359091)) (node (lf 117108525670533) (lf 117111747289221) (lf 110016382146554406048989228) (lf 11275583518)) (node (lf 35736342732825) (lf 7449731087) (lf 68727732019261) (lf 136352327729216)) (node (lf 12684992653) (lf 136903762043093) (lf 3178801) (lf 12684992653))) (node (node (lf 13745036271621) (lf 1564735) (lf 1585320401323032608) (lf 3473789)) (node (lf 2214797333) (lf 7896134315035445444742) (lf 140203907735727) (lf 1597475)) (node (lf 123708011454621) (lf 44535388905489) (lf 140754602934462) (lf 13422649416)) (node (lf 11215908654132681342992) (lf 68725987057755) (lf 3408201) (lf 11215908654132681342992))) (node (node (lf 95118293082253) (lf 12819226783) (lf 1876069) (lf 10603446296)) (node (lf 1286173) (lf 936859236700815496) (lf 1153054011731837136) (lf 14228455508)) (node (lf 125905692565637) (lf 123709085524113) (lf 141303956250849) (lf 139652339056726)) (node (lf 3959857203) (lf 139103053766869) (lf 3408215) (lf 3959857203))) (node (node (lf 10109185075051814354963) (lf 1153027620096835744) (lf 62129454227529) (lf 16912449560)) (node (lf 122606352326811) (lf 7315628109) (lf 2072805) (lf 123157382692916)) (node (lf 10994736881380318609442) (lf 1531274456545771540) (lf 3514795) (lf 138555109113976)) (node (lf 8120606745) (lf 69825498701915) (lf 3342691) (lf 8120606745))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2740ae823903e9 0x2740ac81f482bb 0x1e1e28985328f0b 0x3aa3c4c36d0715) (w 0xdf23c5c1990336 0x175c3c6c52109da 0x181c2bd857d0c7a 0xa4423f846f0c0a)) (q (w 0x95c0c2478f8926 0x13b4299424d849a 0x1e4e31d86028f23 0x17723cac405071d) (w 0x18ec31c47978c8e 0x14843cdc5f10f33 0xf343cfc4390f3b 0x6e403647a18936))) (q (q (w 0x39c04180d880db 0x3d410480dc8107 0xdb41bf40dd81da 0x1e8e323864481cf) (w 0x1e9629285330c6e 0x133c29087990c29 0x13f4281877e8f4f 0x15642ab87168f53)) (q (w 0x1da42b187208aaf 0x9540c245578aae 0xea437d424b8496 0x19ca12ac7070df2) (w 0x1eae33e866d0756 0x1eb632286470c49 0x17743d7c6470ba1 0x1acc09c871e8f63)))) (q (q (q (w 0x187c27a47b38ece 0x150c390461f8b06 0x156439145438a9a 0x171a2a1c5430f06) (w 0x191c2f747b58c6a 0x1c7a3dcc6450f6f 0x150c3bf87810a8e 0x1eee25c853c8a87)) (q (w 0x174a3dec4f108d5 0x1f062f887bf8c76 0x10fa3dbc7b70bb9 0x1f0e2e985790be2) (w 0xad43e2c16d08f1 0x19c433686630f8f 0x17de2fc85f68f93 0x17523e5c5130a5d))) (q (q (w 0x13b429747cd8c56 0x6123e8c3890f9f 0xa5c1c247d38396 0x1f5e27b87088fab) (w 0x14043a847d989fa 0x140437d47db89ee 0x17b42e547dd8a06 0x1f7e0bf82e90b36)) (q (w 0x1f863a184fd0df1 0x1f423f1c4fd0da9 0x9da18dc31b063e 0x54c0fa47d183ae) (w 0x5fc2bb859c8fcb 0x1f9e0c981848b3b 0x175a398c731001d 0x19d23f4c6070c36))))) (q (q (q (q (w 0x11ea3f5c67b08fa 0x9740c247ed82da 0x1f0e3e183828fdf 0x19fa3f8c5f90bb1) (w 0x75c0be47f38792 0x1fde31586288feb 0x14ca3fcc7bf0c4d 0x166c0bf45198a32)) (q (w 0x1fee0b7817a8b37 0x143206ac0d50771 0x54c0be47fd8ff2 0x75c13e47ff8396) (w 0x12940e784e89003 0x19143c8838a9007 0x10f42f785830bba 0x1a96352800e8b07))) (q (q (w 0x160a402c3cf01c9 0x75c0bd45838806 0x2026315863c900f 0x1b82405c3cf0a49) (w 0x5b436f480d82da 0x204631585e0901f 0x18ac2e048138c96 0xb3440bc5f3102b)) (q (w 0x6740be4819887a 0x198a40dc4ad032e 0x8ec0c2481d82da 0x1e7421a422b8456) (w 0x15e431c85248477 0x1e6e3cd85248f3b 0x11a240fc6230b91 0x100c1c4482189d6)))) (q (q (q (w 0x174c31d85be9047 0x5f2412c2c90c77 0x1ee42994827808e 0x15d62bb85749053) (w 0xdf42bbc4f108cd 0x180e2bc85d30c06 0x1792415c7970c6d 0x144c290482d8bf2)) (q (w 0xf2c049837e905f 0x20ce28985249063 0x144241ac24904f1 0x1c4241bc53b0722) (w 0x10e241cc7190522 0xd0421f483b8f82 0x1e6e3cd8438907b 0x1e5441fc7b70871))) (q (q (w 0x98c34f86e1022e 0x14ec29e83fb0722 0xa9c1e4816d0a22 0x203a1c8c81d08e6) (w 0xe461c8884189f6 0x1712421c4990a45 0x16042c645c58bf2 0x9f4119824a8b1b)) (q (w 0x10f2422c13104fe 0xa441be4847868e 0x212e04686869093 0x2426c7cd0c79) (w 0x1bc22b7c5710ade 0xe461c8857182da 0xdb41bf87b11045 0xb2419984de909f)))))) (q (q (q (q (q (w 0x124424984650dd6 0x15ec2df863d0a42 0xe0c2e985d50af2 0x119627c86e50522) (w 0xccc3298129087d 0x1b5c27084df03b6 0x149429082150922 0x15e42bd85f10c7a)) (q (w 0xe0c37585d30baa 0x2441e482910f1e 0x214627c86e489bf 0xad436e846509be) (w 0xe44289884f0dc2 0xf2423982a70122 0xe4640e884102da 0xe461c8816d0fc5))) (q (q (w 0x119637c82910e01 0x1b5226fc59d0c25 0xa44372484182da 0x214e27c816d0dba) (w 0x1b5242ac3430ca9 0x7ec42048578122 0x5a40c2484189fa 0x2106420881c82d3)) (q (w 0x15ec2ea88570705 0x1c122bdc5210c7a 0x1c0437984930ac2 0x1bac2b086d68bab) (w 0x15ec42bc6e50926 0x15ee0b6851309f2 0x15ea42cc23f0a61 0x15ee1e482b510a6)))) (q (q (q (w 0x1682429c0cf01e1 0x75403e45818b02 0xe442bd881c8b43 0x7ec36a457b9082) (w 0x152439148418dae 0xa44412838290b7 0x1df43b9847f0682 0xd0416448258e8e)) (q (w 0x15f42e1871108fe 0x20e438e83830bae 0x15f6412854d0e32 0x15ec2be856110b5) (w 0xa9c0f1809103f6 0xe441e482b5103a 0x21341bf457d89f2 0x119a41cc521104b))) (q (q (w 0x5b436b485b89d6 0x17262e482e890bb 0x61242fc2230309 0x15ea114c2390452) (w 0x13b4292423989fa 0x15e42e9863906fa 0x15ee30d86188af3 0x205c16445d38bea)) (q (w 0x4ac1a0847f087e 0x15342a486f30e0a 0x1be4385870108ca 0x13e42be823909fa) (w 0x207415383910792 0x11fc1644239856a 0x5b4377457d8522 0x170e30d85c28c33))))) (q (q (q (q (w 0x244425458b8b16 0x13be27785328c73 0x22c4c7bf0b11 0x9d22b5c56d0ad6) (w 0x13dc30c456d84a2 0x94c29e42398472 0x21862a686f09097 0x20322c4c58906fd)) (q (w 0x2fc41f42398472 0xdb4201884f1046 0x20340b68860901b 0xe441e48239054e) (w 0x210211cc81d0c32 0x20740b6823909fa 0x100c41f88228473 0x18661b688228723))) (q (q (w 0x8e640784f70471 0x10f22bfc57f0c81 0x1bc2406c38f0f6e 0x8e2407c6e10806) (w 0x13dc377423989f6 0x874089879a903b 0x20fe24985209047 0x13d425b814b09bd)) (q (w 0x8440f383130356 0x1e1c24281910996 0x148429284350a5e 0x18dc2f7864b0c42) (w 0x1794323862b0bf2 0x186442785dd0bc2 0x100c1e4851306da 0x126410d852283cf)))) (q (q (q (w 0xba43da85ea8437 0x6f41334415882a 0x137e320883e8933 0x1b8a27ac22d10bd) (w 0xafc1d585dd82da 0x144441b853b0652 0x8e423980390516 0x21341be45e18ae2)) (q (w 0x17722f2c2910a52 0x17842b8854b0472 0x104412085328ae3 0x178642685248bbb) (w 0x17ae273830509c1 0x17e604683d501cd 0x9e413f81d10499 0x18861a282cc8c33))) (q (q (w 0x1f7a3dac3d506fd 0x2f2063c0c70192 0x77241bc0050006 0x9f413c81b1032a) (w 0x18ee31d82ce83bb 0x148c420c8090c09 0x106c1cc484f88de 0x218620b839890bf)) (q (w 0x1ef614887bd0701 0x14fa431c0b30e61 0xdfa432c253083a 0x6123d8c7890f62) (w 0x30a433c2250466 0x162406148698b1a 0xf5441285248b13 0x234435c513104b))))))) (q (q (q (q (q (q (w 0x21be09f827e90db 0x162e166858b0185 0x1312438c14d03e9 0x18ac30b48738656) (w 0x21d60e3827c8c2f 0x9f413f824f10cd 0x614433883490ef 0x20d643b81d3038e)) (q (w 0x1812293c84d0a4d 0x1fa423346058c56 0x19163d786448c57 0x213a3d7c4930a45) (w 0x181a3f4c2910926 0x157c28846078c36 0x170630b85c08c37 0x9e413f81d10495))) (q (q (w 0x93c0e981848c2f 0x213e13c827f0492 0x18a243cc17103f1 0x143429286299012) (w 0x189243dc5131013 0x1eb4286487d8f2e 0x143443e838a8f5b 0x9240c2487d86da)) (q (w 0x2206067820a90ff 0x7e2441c8130f11 0x1eb43c3488584a6 0x5400b81f4910f) (w 0x222e04388709113 0xdfa432c55310c9 0x1f9a3fcc50d0ff2 0xcc23c47e7835e)))) (q (q (q (w 0x223e3248530911b 0x2448c345059d 0x16406345758aea 0x16608880e301ca) (w 0x13d2063c6290a19 0x93c27a4893838e 0x1aa244ac27f04fa 0x9843f748978822)) (q (w 0x22661ea85248fdf 0x1ed244dc1b503f1 0x189c286489d8ffa 0x22861068870913f) (w 0x16c2451c4b10a81 0x8fc0fc45b18b66 0x229e1a284d6914b 0x10442ee88130715))) (q (q (w 0xd7417148a98a26 0x22b61b6886c9157 0x22be09c824b04f9 0x22c611a82270309) (w 0x1ec2459c0930f69 0x15fc29447b186da 0x16cc2c9457f8bb2 0x17661d585108b27)) (q (w 0x177215cc2b91155 0x207c2db45dd8a26 0x213a2dbc29505d2 0x9fa40fc8951126) (w 0x1dc2449c22d03a6 0x1e1a44ac7450522 0x66c0b148ab8822 0xcbc0364163803a))))) (q (q (q (q (w 0xafe14582be80db 0xa92150c2890541 0xa2415142a58512 0x131624784c48547) (w 0x12aa254c48d0951 0x123425644ab891a 0x12be24684ae895b 0x1762439c48f10e5)) (q (w 0x121425048b58abe 0x127e242849e8943 0xaba14ac2810529 0xa0c15642af8506) (w 0x12de24384b6855b 0x1fea22ec48908b9 0x123440d47fb808a 0x185e09a8616891b))) (q (q (w 0x208a18dc40d0635 0x11fc3f4481b879e 0x62b980008fd3 0x5fa03fc58500fd) (w 0x165c0bf45738b2a 0x5fe2cc817e8b0b 0xba22cac5c705d1 0x173417445978b96)) (q (w 0xc862e7832085d3 0x11721d9c5e90765 0x17f422e45998bfe 0xc86323832088bb) (w 0x16421d9c6470765 0x16cc03f45918b66 0x15ce319857280ff 0x16522c2c6350b09)))) (q (q (q (w 0x188c2dc45958c6a 0x5fe307817e8b67 0x165a000c5ed0001 0x16bc2d345978bda) (w 0xbce179800e8b4f 0x3a144c289001d 0xa2c00745af8d7e 0xbb6176800e8517)) (q (w 0x3a17bc2f7001d 0x1c9c00745b98db6 0x172e387800e8b8f 0x3a2e6c735001d) (w 0x1cac00745cf8cd6 0x17b637b800e8bd3 0xbe2007c68b001d 0x1c17c400d801a))) (q (q (w 0x2e00582f8800f 0x117217cc14b0b31 0x34398445d8296 0x16663bb80070016) (w 0x1fec0bc819302c9 0x124c45345fd82de 0xaac2b745ff837a 0xdd61c5838f06ea)) (q (w 0x15be382847d0e01 0x183e35784810d4d 0x188e23e84830e79 0x18ce3a5847d0e9d) (w 0x18d610a82190d0d 0x191e37c84810e01 0x21fa335c16d08ed 0x9fc13c81c503a2)))))) (q (q (q (q (q (w 0x1afe127827c8d17 0x1b6e34588b1038a 0x58e0fa816301e9 0x1e6423484eb0a41) (w 0x2341c146f78f26 0x1c9e1a082ce8e1f 0x1cae1e5808d0f85 0x13c40fa814d08d5)) (q (w 0x1e4c1c1837d010e 0x7140c247358f7e 0xffc28c41d183a2 0x171e04b85c687ff) (w 0x1aca3bbc7b90871 0x94c35b48238172 0x1e441bf487f84a2 0x17c42f787bf0f46))) (q (q (w 0x12c426a48a78872 0x22e62e082ce916f 0x1c005800d0b95 0x174024807c9177) (w 0x22f62a3853e8093 0x1a8a45fc2430a65 0x124c23348c18172 0xa04143872d0e66)) (q (w 0x230e1e4843e8503 0x882462c5130f5d 0xf2437b48c78b52 0x7c15148c98926) (w 0x145c29243098612 0x2ec43148cb8426 0x69c0d4853090c7 0x69c0d48534919b)))) (q (q (q (w 0x233e15a8398834f 0x11a2468c2630a7d 0x94c29f44898912 0x139a46ac55111a7) (w 0x94c13b48d78972 0x122c243852e91b3 0xbfe17f84668917 0x11d246dc5090ea5)) (q (w 0xc4c29748dd856a 0x122246fc407087a 0x62c2914489890a 0x216c291418b893a) (w 0x238e012828891c3 0x62a472c343059d 0x221a0c5c49d1042 0x140c46d48218812))) (q (q (w 0x1c6e38d88ba91b7 0xcc242cc4b110b1 0x1ac1a984bb0576 0x341454331884e) (w 0x154412c853e9177 0x184e30984b691cf 0x11da474c33305c5 0x5c423b48eb8972)) (q (w 0xb3a477c4bd11db 0xdf240bc43d102e 0x93429e48f186de 0x119a479c55103a6) (w 0x12e42f548419082 0x17ae2a884b911e6 0x9da47ac39d119d 0xb8a47bc20d047e))))) (q (q (q (q (w 0x1ddc3c348f9856a 0x23ee289879a8eef 0x12e429d48fd8812 0x229a480c54911ff) (w 0x1e1a481c3cb011a 0x124c26b49058f46 0x241e191836489af 0x612484c3c90871)) (q (w 0x15e2485c1d3038e 0x180a39ac735041a 0x3a301c3c90926 0x119a007c0a10146) (w 0xadc45d40a18f26 0x72403c40a38562 0xa6614c82e48393 0xe6215bc5150a41))) (q (q (w 0x3a45dc2b1084e 0x6416d400f8136 0xa9416d409b85c6 0x10e43e0837e85c7) (w 0x243e2fb8438921b 0x244621c87b90a5d 0x1e1a489c25f10f1 0x12fc29e47b98f72)) (q (w 0x1e3a25fc27709ea 0x104472478f8792 0x126c149878c91cb 0x1e7a24dc7990f7e) (w 0x4c03c491588c6 0x59c0fc407b80f6 0x20262768808922f 0x24662f987f70a19)))) (q (q (q (w 0x15c423b491b8872 0xafa2b8c52d08ea 0xca601b8329072e 0xfde1fc82ef07ed) (w 0xfe609083cf0f3d 0x144248ec5610a21 0xd0c21e491f8752 0x158c28849218252)) (q (w 0x1fe61b687f89247 0x1044492c3d50f61 0x22c448586be924f 0x133a494c84f044e) (w 0x1cd444f492b8af6 0x22e42ff47358522 0x1e4c44f48b9868a 0x23ce25c88f2913f))) (q (q (w 0x9e2018c0311119 0x1e5c1c5488d84a6 0x206a497c5ef125b 0x24bc21c481b8a26) (w 0x24c648c843c925f 0x24ce372847d0dd5 0x192240dc4091035 0x8743c385130f3a)) (q (w 0x151c29e479d879e 0x24d6241850c8a8f 0x24c2494c55b1251 0x1ec2498c4830682) (w 0x1e5c3c449378796 0x24ee2a485109273 0x24f601788890b71 0x9e2438c8711191)))))))) (q (q (q (q (q (q (q (w 0x9da464c893049a 0x246421f493f91e6 0x15ac2da82949283 0x15ae49c85ee852b) (w 0x16d620289190869 0x96432981190d3d 0x43437482790c32 0x127c17384b68c33)) (q (w 0x11d411c847685cf 0x1cd624087348473 0x1f8a44dc1b71135 0x1f8e10086ed03f6) (w 0x198a0b9c17308f1 0xccc27249438fc6 0xa4438749458922 0x7fc28486d48e1f))) (q (q (w 0x13ec37649478cc6 0x25261e486df128e 0x17c443386191211 0xdfc42587bf1136) (w 0x1b54370809106da 0x144436f84fd074a 0x252433186e909f6 0x18664a186d70a9a)) (q (w 0x212e12983930a7d 0x153428884fb075a 0x18644a186d7085e 0x252e08b891a8c33) (w 0x21f437080b90d3e 0x1bb44a386df1292 0x24fa43ec6630c32 0x21f423e86eb0aa2)))) (q (q (q (w 0x7fc36a822f04a6 0x198c37486190dda 0x14fa30cc9430dae 0x242c0a2820b01fe) (w 0x1ba4464827703b6 0x250c36b842f04a6 0x11f448c40ff8c32 0x21f427e86ec90fb)) (q (w 0x48421c80ff0dd6 0x252433186190d0a 0x1bb443e86ea81ff 0x12fa49fc54d0aa2) (w 0x95c24986eb038e 0x3fc10684f50a52 0x24fc2f887990dd2 0x186434281210872))) (q (q (w 0x250c36b89490cc6 0x14f425c86ea81ff 0x87429482530926 0x1e6449f80ff0daa) (w 0x1a1409084390be2 0x1b5c33189490c32 0x74442240ff9286 0x3fc42841c7844a)) (q (w 0xf244a386de844b 0x7fc28386d484af 0x3fc37282250dda 0x89640e80ff8cc6) (w 0x12fe0ff85030da9 0x3fc37782250dda 0xd42dc40ff8cc6 0x10e2112c1f90102))))) (q (q (q (q (w 0x12fc33146199052 0x193408b890e897f 0x8fc12887870d3e 0x194c0ed86ea9053) (w 0x43409484cd04ea 0x14842868439086a 0x19343cc87f70bee 0x20a428986490c96)) (q (w 0x1bc425f86ef04ae 0x198c4a186d701fe 0x194c0ed8566899b 0x434094827904ea) (w 0x1bbc12b8829085e 0x3fc37886ed097e 0x243e33189430dae 0xcf6264833d096d))) (q (q (w 0x118c39585090dbd 0x141c372493f8cc6 0x76c329833d127e 0x6ac33181ff0daa) (w 0xb9a19ec4c90dd6 0x5141b086dd0902 0x1bac19e827509c6 0x88426480f701be)) (q (w 0x16a4305850d048e 0x15cc3fb85ab0c1a 0x64410285f30b0a 0x1e7c3cd84390922) (w 0x14bc0d584b1121e 0x95c41484cd0f0e 0x1ae425f86ef0a26 0x250c36b842f0dce)))) (q (q (q (w 0x1bb407f86f103fe 0x4843cd42218cc6 0x1bbc342851304ae 0x8841068231045e) (w 0x198c37681ff0daa 0x3fc37889430dae 0x16142d182028443 0x1ae448887870356)) (q (w 0x1e8c28589430dce 0x1e7c0c884390bde 0x3fc37885130f36 0x1e8c3c382050442) (w 0x144c3cd84390bde 0x3e2118c0ff0de2 0xbf406587df063e 0xdfc1c1837106de))) (q (q (w 0x1efc2fd85930db2 0x5fc2c784390be2 0x144c3cd879f0322 0x30a065c6b90dce) (w 0x13ec36f417f8082 0x16ac12380cb05cf 0x24443c381ab0b0a 0x8844a186e70d72)) (q (w 0x64421c85ef0f46 0x7ac108821d0f3e 0x3fc37885130f36 0x32e110881d0462) (w 0x12cc154831b0641 0xeb2118c7a30f2e 0x207218dc51109f6 0x88427d86df0792)))))) (q (q (q (q (q (w 0xf2417340cb8196 0x4ec0e8827e85cf 0xc8615a82da863f 0xa343d886e1074a) (w 0x1f3427d86df0706 0xccc21985210c7a 0xb9c11d433d8a26 0xcf6289833d05cf)) (q (w 0xcf436e834105cd 0x198c06580bf10ae 0x1bbc28985610dd6 0x8844a186d70ab2) (w 0x88427c80ff0de2 0x3fc0e3861681ff 0x4a432981210d0a 0x198c06581170d3e))) (q (q (w 0x32e4a186d70dd2 0x1b5a07fc7ef0a7d 0x88633181c78fc6 0x203c20480b90d3d) (w 0x153429f42e78de2 0x1bc4204869e867b 0xb9a1b8c25304a2 0x32c1fd8371067a)) (q (w 0x238c0fa44338442 0x10fc19982df0046 0xe6448c893d0762 0x11cc23e825709ea) (w 0x150437286ef1136 0x1ba428385090a06 0x1bac4428371085e 0x2cc2dc83fb11aa)))) (q (q (q (w 0x1a7c08b80cb05ce 0x7fc36a82210172 0xdc633184330dda 0x2214374817109e9) (w 0x1b5411080cb05ce 0x198c21986ed03fe 0x21c438862682e3 0x11ce23e87f90a1a)) (q (w 0x11cc01a83710dc1 0x1b9436f86ef04ae 0x5c428385090a06 0xb9c46a88850dd6) (w 0x10cc37681ff0daa 0x198c06583fb0442 0x7d40a686f68197 0x1fe428680870c4e))) (q (q (w 0x14820b8c47d0926 0x1bc4289850d0c52 0x1b8c0b886e110ca 0x124c28486df0196) (w 0x1b9423e85030dde 0x5c627e86ed0a0e 0x221c20880bb0dc1 0x94c12886f10d3e)) (q (w 0x25c11285b9047e 0x1a1409f8163013a 0x11f40b883bb07aa 0x141c37280cb0dc6) (w 0x142436f85030dde 0x23e20b1c4fd0dda 0xd741d080b3127a 0x189c3df870f0dba))))) (q (q (q (q (w 0x1a141ea85070dca 0x1bac2b2884f027e 0x142436f86e902c6 0x1bbc33180cb0dc6) (w 0x26c02741718a06 0xe8415a88f90176 0x143424086dd06ba 0x50428386e502e2)) (q (w 0x58c3758565109e 0x1b8c37484fd0dda 0x2354378404f8196 0x1b843d883fb0822) (w 0x1a7c1ea808d009e 0x213c09f81390d0a 0x1ba40b186eb0aca 0x140c37780cb0dc6))) (q (q (w 0x13e33185090dbe 0x13d40b1c24f10f1 0x2242027c6e9009e 0x23406141718082) (w 0x4fc32986850082 0x1b8c331810d0282 0x104449c42218196 0x4e4110869f0b0e)) (q (w 0x13a2110c0cb0dc6 0xdc1cc422586ba 0xf5410e87a484af 0x13dc37643718a26) (w 0x198c02786d503fe 0xb3c40a864a8867 0x1041a2847f0f0e 0xc7c41a86530dd6)))) (q (q (q (w 0xdc4342813f0466 0x158c27d86df0522 0x7fc37680cb0dc6 0x61412986f1047e) (w 0x1b5412786e90492 0x1b72119c663009e 0x1b8c2b182330bb2 0x1b540ff86ed0196)) (q (w 0x1bb44288663009e 0x198c02786d503fe 0x8cc21986ee8467 0x1b841d185108467) (w 0x1b8c2b182330822 0x1bc40ff86ed0196 0x1b54128869f04a6 0xe02119c663009e))) (q (q (w 0x7a4470431f8c56 0x1fc4303864108de 0x248c37141e98bae 0x1b540ff86ed0196) (w 0x42a1b8c663009e 0x82423a869f00da 0x76c15383fb0822 0x9f41c687891216)) (q (w 0x1744110879704f2 0xa443dd83810de2 0x13e40fc86e5006a 0x1b7411980910dd2) (w 0xe8c370836d0756 0x1b8c2b184fb0dbe 0x1b540ff86ed0196 0x1e2201ac663009e))))))) (q (q (q (q (q (q (w 0x7a41c0406d87f6 0x1b94148849308fe 0xeac36e809109f2 0x1b7c1d186e106da) (w 0x1bb406586e309f6 0x198c02786d503fe 0xd61b880350dd6 0x2072065c1410db5)) (q (w 0x1b540ff86ed006a 0x198c0e38663009e 0x13e01b8172806b 0xe0a0e3c5770701) (w 0xdcc49741e98522 0xa02110c3bf07fa 0x8ce396847d113e 0xa0604683cb0705))) (q (q (w 0xdc604f829b0709 0xb8a1b9c2370a55 0xd4422c42e38136 0x10ce08d843887fb) (w 0x9f2239c1170871 0x68c25644bf847e 0x132620b83b8895b 0x210a266c2b508f5)) (q (w 0x101421c458f842e 0x16a6240850c8b47 0x10aa2f9c16d02f1 0x34c105442b85de) (w 0x17ee025817881a7 0xb6c04d83070549 0xc1e0d884c4854b 0x1e7a30bc1c10fa5)))) (q (q (q (w 0x2442314c3c90a26 0x15d2329c3c90a26 0x173a36cc089012a 0x19e4003800b001a) (w 0x13261ed84c88cf3 0x4e00e801302e9 0x76010801502e9 0x1b6e289821d1015)) (q (w 0x24ba373c82d0f11 0x1ec2396c36d0792 0x5b40fc47a58776 0x11ec153838e8fa7) (w 0x1fe612789168fc7 0x1982405c16b0b5d 0x540bc480f8402 0x7cc0bc481582b2))) (q (q (w 0x7dc40a85af005e 0x1b3a0f9c7d30102 0x2f22d7c4fd101e 0x202a407c16b010a) (w 0x92410581f9010a 0x7d40ac8153030a 0x1af40f986cb09ea 0x16bc35e87f90b5e)) (q (w 0x1f3c1c541f38d72 0x1b2e0a981768b5f 0x1f3e28984030a5d 0x21d2073c3c901cd) (w 0x232444984f5049a 0x205612988009017 0x207623b832b057d 0x20a60f981fb0d75))))) (q (q (q (q (w 0x168a421c1ff0d9d 0x7fc33045a3822e 0x1982427c1f30d76 0x214635e88299052) (w 0x5ea42bc15502f9 0x213c367487182da 0x1b4c455869c90eb 0x1a7611f825304a2)) (q (w 0x213c36784fb0d85 0x213e25c85708d9f 0x1eba448c15b08e1 0x1b34289861f0c6e) (w 0x5242a5855f0da6 0x85435e489f8296 0x7cc35d8563113e 0x7c428f846c913f))) (q (q (w 0x175c2c0861f0c0e 0x5241c085db0ba2 0x7cc35d814b028e 0x1534036853e8a3f) (w 0x187c28986d30d3a 0x52c0a487970f46 0x85435e86cf06da 0x1762036c1f30d76)) (q (w 0x1b40f8469d913e 0xdfc2ed85d10b02 0x1b0434e86c70792 0x13e4364851f0522) (w 0x2441b681470292 0x1b3c33081f30d76 0x7cc35d86611086 0xc2c0d184aa80db)))) (q (q (q (w 0x5b440e87c48a3f 0x1b4427b88748d3b 0xe9c22d406d80da 0xdc15f46cf86ba) (w 0x43419987c28da7 0x834248827f09d2 0x160430381f108da 0x2440f485db0bae)) (q (w 0x198436083c90522 0xe9436886c90d8e 0x13dc36184f90746 0x5240eb84fb0a22) (w 0x7cc35d814b028e 0x1af42b0806d0d8a 0x1f120a4c6b91052 0x1f1c360414b872a))) (q (q (w 0x51c2b186c70f1e 0x524366806d0d8a 0x1b2427d86c30d72 0x7a627b86d109f2) (w 0xe94363878f0d81 0x1b440f485110746 0x51c27c84f70d92 0x524366806d0d8a)) (q (w 0x1b642884fb0d86 0x210a0a3c3bb0a55 0x19840f986bb00da 0x5260b6817680db) (w 0x3d41c285050611 0x7ce143845c83d3 0x12b2143c28705f1 0x15143dd42f98616)))))) (q (q (q (q (q (w 0xc2e23f85fe8613 0x17f222ec3d10935 0x1544405446d8006 0x32e2ae80ca8937) (w 0x62a256c1210e55 0x11fc45c41898312 0x8c620682308317 0x15a206c1211205)) (q (w 0x2b202ac0550006 0x11b202bc0a9000a 0xbc42f540a9808a 0x8c619b8230815b) (w 0xbc6376804d0cad 0x11b637680450e61 0x15161de83c705d1 0xa5228fc51f01e9))) (q (q (w 0x1b642a2429580da 0x151603688490702 0x17ae20484050ebd 0x17ac35584030d6d) (w 0x17f6278838a8bd7 0x188c3b684810e81 0x181e3db838e8bff 0x15ae1e4856b0869)) (q (w 0x1f7a311c16d1109 0x11ac23482fd092a 0xad443042fd80da 0x16be20885ae88d7) (w 0x19861ad8351000d 0x15d202cc06d00b1 0x1b4000457580da 0x166e036859a8003)))) (q (q (q (w 0x15ca2cec06d0b39 0x1b42c2457380da 0xdd603683748b0b 0xd2036c06d0fbd) (w 0x13dc33f46ab82da 0x10243c381fb0d73 0x7f40fd867d0482 0x1af61a087388d77)) (q (w 0x1b061e484fb0cdd 0x1b0e336804d0ca1 0x7ec21c86c10d71 0x46c35d864d0bee) (w 0x21c401a46b98812 0x7f435c867c8d77 0xd0426a46b983f6 0x100c44187ce89ab))) (q (q (w 0xcd415482c88d83 0x1b1e433886e8d8b 0x5ec364c04b0b9d 0x5c0bb46cd8ff6) (w 0x65c13d46d182f6 0x57c23846d98342 0x14bc18884ce82bf 0x15ec31287a30966)) (q (w 0xaf423c43118c5a 0x5416e416f82de 0xe2a395c29b070a 0xcc15f478f8822) (w 0x1ba60b686e88067 0x1f0e2e485b30559 0x11da3efc5630bb1 0x11a2247c48f0dd2))))) (q (q (q (q (w 0x1482374c18f0322 0x148a28ac5150782 0x100c21a47fb8a26 0x2134424480b8682) (w 0xa441c048298a42 0x21461e487349087 0x21be14883c111e1 0x148a305c5730c15)) (q (w 0x9f2438c5170422 0xfb41b9487584a2 0xb4c23843738aba 0xfb61b184e485a7) (w 0xa4e14982ff06f9 0x16ec174886f0559 0x145c29142ad8aea 0x4c409f86ac85ff))) (q (q (w 0x83e10782fe89cb 0xbfe1878319099d 0xa1a187c51b117d 0x14ca143c575055a) (w 0x11d228bc51b040a 0x123c3f745bb8972 0xf441e085c88fdf 0x227e12988bc90df)) (q (w 0x612126c48f0499 0x123c1254185891e 0x211624788448497 0x13d2114c48f0451) (w 0x123c43344f5891e 0x21de247887690cf 0x1f9a40fc48f103d 0x123c45747e7891e)))) (q (q (q (w 0x22c624788b0915f 0x1a115c48f0455 0x123c3454007891e 0x74624781d08d17) (w 0x32005c48f0015 0x123c485400d891e 0x126e247849a9173 0x24a245ec48f11e5)) (q (w 0x123c41a48bf891e 0x28e24780a2906b 0x32a07fc48f01fd 0x123c30b40cb891e) (w 0x198624786608c2f 0x5a2363c48f0d8d 0x13d40fa4169891e 0x207e2b2881e891f))) (q (q (w 0x14a2464c0070bd9 0x231a37bc6f71142 0x140c33f48a18ae6 0x9443e948c78cca) (w 0x23c60eb887491c7 0x1bda03fc0c500fd 0x188c01a40c58f32 0x1bcc0ff86668def)) (q (w 0x23e60e0886691e7 0x154c481c27d04f2 0x189a485c13f04a6 0x316249850d018a) (w 0x15940eb8893115d 0x22be28386749127 0x139434981390d05 0x24a601d8588921f))))))))) (q (q (q (q (q (q (q (q (w 0x2326006800b1191 0x24e6125861704e9 0x185a49ec2270c2d 0x24fe13f82790492) (w 0x89c45886170d7d 0x3f440746bf927e 0x203e0c2820b03f2 0x14a24a1c7ef0fa5)) (q (w 0x24437f4947842a 0x7f433249498ce6 0x804332494d8402 0x19ec0488704929f) (w 0x1974049866492a3 0x6ec45b46398c72 0xb7c368847b0666 0x24ac31648b782da))) (q (q (w 0x124c237492b8a1a 0x255613187d292a7 0xbc3f7815302f1 0x1f924abc16b03f2) (w 0x1f9613087ef0452 0x1d24acc2010e41 0x227c36b495b80d2 0xa9c3e2495d8dde)) (q (w 0x6124b0c38d12bf 0x24fa12dc25f04b6 0x21d24b1c13f046e 0x72c407493d927a) (w 0x70612982770382 0x203e37f890b0de5 0xb7e246830505bd 0x197404b809d0b9d)))) (q (q (q (w 0x25961ae84e6860b 0x187a03fc1e100fd 0x9240c241e188c2 0xe344af803488c3) (w 0x1434312879706da 0x33e067893892cf 0x24e613a81cb01de 0x157409c893d127d)) (q (w 0x258e2ae8962927b 0x1182125c1cb0495 0x96c48b4461849e 0x25a63c2815d0452) (w 0x17a605780b50bd1 0x19aa4b5c4b50a61 0x5924b6c7c510e6 0x24f4333496f80be))) (q (q (w 0x159441a49718cfe 0x9442b2880092e7 0x134625a84d092eb 0x173c153804b116d) (w 0x19724bbc0af071a 0x5da4bcc67f12c6 0x1f4a4bdc6d102ca 0x23e443b497d847e)) (q (w 0x87429348f9927e 0x1cc2293c8b307aa 0x13f44bfc0b5015e 0x6540bb498192d2) (w 0x1e2c03180eb1307 0x17b40fc825b020e 0x4cc0b680b5015e 0x259c04389810f17))))) (q (q (q (q (w 0x207640e8478930b 0x1a82439c87308ed 0x19f24c3c6b309fa 0x13f44c4c699011a) (w 0x261c4c286391317 0x1bfa4c2c9670822 0x26144c6c76709fa 0x1c1a4c2c40312ce)) (q (w 0x214105498f8fb2 0x54c4c8c731030a 0x5ac11481f50f0a 0x1e043f281f902ce) (w 0x259c4c9c4fd0fcb 0x207401b8478932b 0x14fc0fb83870582 0x1c1c2a585d90df2))) (q (q (w 0x2654385899792ce 0x263e3d4898e9333 0x9a4cdc5eb0ed5 0x255435042f985f2) (w 0x1bfc202899d8e16 0xfec4b389991326 0x5d40ca87ee9327 0x259c4c4499f83f2)) (q (w 0x26144c9863909fa 0xdb44544985810e 0x259c281877f1343 0x1acc4b4897e9347) (w 0x26244b4c9671346 0x261a4d1c4fd12ce 0x259c1b688a90f16 0x1c1c3ec89a3010e)))) (q (q (q (w 0x19923c5c9671346 0xf2449789878256 0x1f5e37f87d706da 0x268c38389850f16) (w 0x1e2e4d1863912ce 0x21c4b389951315 0x176419487c49317 0x1c1c04389990a96)) (q (w 0x1c12194c70b12ce 0x46c4974995909e 0x1cb639687d89333 0x262c38383290fad) (w 0x18e44b389850f16 0x2622194c78b1316 0x104427e86b31302 0x61406980bc8f17))) (q (q (w 0x8fc0fc816702d6 0x1e24416864d0f0e 0x7d43c2815312fe 0x140c3bf8387045e) (w 0x21c38f898901a7 0x240a3c5c4fd0f16 0x1a84272856304a2 0x139620184110dfe)) (q (w 0x1f5e09f856311f1 0x6ac450c1911141 0x149429082051207 0x144c1e487870f96) (w 0x190432687d91303 0x13943eb86ff0dce 0x1c1c31c86f301be 0x1f944c446e78f16)))))) (q (q (q (q (q (w 0x1fe427a478b810e 0x1e2e27e878a930b 0x4c435084050e59 0x153440788f9021a) (w 0x18e4396c6f30e16 0xca4373878b0e0e 0x864412432992ce 0xdb43d486e78a26)) (q (w 0x25a44b3869912ce 0x1040c5478b8652 0x255c398418b8522 0x1e043f28097013a) (w 0x24a2407c9670f16 0x54c3bf899f07aa 0x7e413087ef0456 0x8ae4b3836d02da))) (q (q (w 0x8ac0fa81531285 0x8ae4b38699023e 0x2040538955106d 0x8ac130c38706ee) (w 0x1e2c3c0880f0cfa 0x8ae27e832912ce 0x29e0408003014d 0x34e3f2841101a5)) (q (w 0x1e2e0fc823f1155 0x11840fc47a98f52 0x20b432687a88fcb 0x22143c084110f12) (w 0x34c04b873102d6 0x8bc3c2897f0d66 0x13f44b3871f12ce 0x22143c040d38456)))) (q (q (q (w 0x13d429281670a26 0x5ac4c847a9841a 0x56423081f902ce 0x19043d481f502a6) (w 0x1dfc1ea87b50fe2 0x20fc3b7416b8a06 0x1ecc44985070ef2 0x1fc420186410ece)) (q (w 0x144c1ea87b50f62 0x140c07b87810efe 0x29c398883704c2 0x5ac1c383770102) (w 0xdb44b3871f0d32 0xca411580d309fa 0x34e0cc8982814f 0x13dc0fb8207047a))) (q (q (w 0x9943e989670e0e 0x1e243db884682d7 0x5ae053816a8457 0x14d411ec4b10cd5) (w 0x1e24416864d04c3 0x18c07547a98822 0x96c08381010bda 0x1ea435080b5015e)) (q (w 0x18e0b580a7047e 0x4060aa85fb1039 0x1192031c06303f1 0x1bfc1c0854b0bb2) (w 0x1ec42ef83c90f7e 0x1f6427c836d0f12 0x1c2c4b3870702d7 0x29c19480631326))))) (q (q (q (q (w 0x404055406382da 0x22a435080b504b6 0x2041c387d903f2 0x29c383836d06ee) (w 0x1bfa031c06312ce 0x5ac1fd8405132e 0x1c1c0fc82630d42 0xca4031870b12ce)) (q (w 0x5ea031c16d014e 0x1b9c3ec40338066 0x124c4ca410186da 0x1ed43f886410a52) (w 0x1f64380863507aa 0x404385836d09f2 0x18c4b387070d0e 0x2602031c0a70652))) (q (q (w 0x17443f887a30c82 0x1bfc3ec83c906fe 0x37c39687d709ca 0x1382080c6f306da) (w 0x75c13b84e590b2 0x124c2928705041a 0x1e8c32084910baa 0x144c2e887f11072)) (q (w 0x1f6438083d50f6a 0x1c1c1b686f309f2 0xfec0b545d592ce 0x17543858253067a) (w 0x18c37981010d0e 0x259c19480a70e0e 0x29e1ee859880c7 0x2662080c1c302f9)))) (q (q (q (w 0x4a432b416b880a 0x175642d883e8653 0x1342396c4930cf5 0x45c49744d1919a) (w 0x207400181648f53 0x1ed60bc817b0326 0x1ede1ee83eb0019 0x137a315c62b06f9)) (q (w 0xdf431587f109d6 0x96419e44df8926 0x10143d4433d8d42 0xbf627582fc8f53) (w 0x8c611885bd0d89 0x29a362c13f11f1 0xa4431540a787d6 0xfec202833c8c57))) (q (q (w 0xf6c1f488c8867b 0x1f5e0fd867c87d3 0x2096031880f92ce 0xbfc1558089050d) (w 0x15ec1c6838108ce 0x18fc3cb87cd0c0a 0x1ebc0a886370c7a 0x17941e882910fd2)) (q (w 0xab20a8c36d0926 0x18541c682ff0556 0x18243c987970fe2 0x119c04480950c02) (w 0xf440a884eb063e 0x124c1b682910bca 0x157c0fd867a8113 0x2a44bb409580c6))))))) (q (q (q (q (q (q (w 0x1fa44a9866d051a 0x181431b879706da 0x1ebc31f857b0c7a 0xe020a8c6810a26) (w 0x5440f681e503c2 0x1e8c3e685dd0cbe 0x144c3d786370c7a 0x78c1b681fb0d02)) (q (w 0x18c2a58095042a 0x11dc15984c4812b 0x5460b687c51226 0x78603181fb0cfd) (w 0x19d204ac825012a 0x18a0f2c06303f6 0x2540f2428783f6 0x56c14e8470812b))) (q (q (w 0x56c14e82f903cb 0x1f1401b869c8557 0x209427c8094855b 0x20cc4158788812b) (w 0x10ca17cc3c90806 0x16fc2be431f880a 0x11c60fd86728867 0x25da04ac063012a)) (q (w 0x18dc31f87970af6 0x2244a3828d0cda 0x2d433d849309be 0x5ac340865f0a92) (w 0x7ec334821505f2 0x2261b683c900c6 0x19d217cc21505f1 0x18c04a81fb0112)))) (q (q (q (w 0x17ca044c1e1104a 0x13e404440958096 0x41c0774089904a 0x2d434e40ef9272) (w 0x1b2083c2c1070e 0x14bc18782450966 0x1e64326821b1156 0x177c41683d10782)) (q (w 0x24420887890f62 0x59c36841e18a26 0x3bc2eec27310ce 0x149c41c86990776) (w 0x1de4155876f0926 0x3c2155c97f0096 0x3c60e58273019e 0x7413a816710cd))) (q (q (w 0x42c19682dc8bcb 0x11042268449014e 0x72c13980f1019e 0x15c011801b0bca) (w 0x9444bf804b0556 0x2442b281e306ee 0x154c3c085130cfa 0x1acc3d981070e86)) (q (w 0x154c3bc878103c2 0x1cbc38f867d0aca 0x224031896706da 0x2d442e881c814f) (w 0x78435182c1070e 0x157c38e854b0e46 0x224031870d0cce 0xf0403640cf8ac6))))) (q (q (q (q (w 0x544388427387a2 0x1c8c0f086a3019e 0x157c386871d0cce 0x18c05385630a96) (w 0xe1c34e40a78112 0x41c35640cf8582 0x18c394867303c2 0x9d400d80f0820f)) (q (w 0xeec077c5dd01de 0x149c41c8693121e 0x3c635685e904a2 0x124424981e50ec1) (w 0x1cec35685e901e2 0x1d9428981e1020e 0x19cc2a685610ed6 0x1d9c39487171292))) (q (q (w 0x78c4b3836d014e 0x21b2053c08900c6 0x155c3bf40f1843a 0x29e0448967014e) (w 0x2582024c1d50091 0x2441bf85d10f2e 0x1dfc1e4836d0cfa 0x7b4234410792ce)) (q (w 0x18c08380a682a3 0x7b6305849e820f 0x199c155c0910f61 0xf2403187230806) (w 0xb7605380890e42 0x22da196c0890ccd 0xf0602584df051a 0x1c640f2829d05bd)))) (q (q (q (w 0x33c388804b0782 0x1c7405a80af0b96 0x175c2bd81070a92 0x22439083c906fe) (w 0xe34153836d014e 0x1a8c2e8879705ba 0xdfc3df85f10b46 0xf24031836d0122)) (q (w 0x22419680a70e42 0xb762b0867a819f 0xd1c33680490ca1 0x18e408683330682) (w 0x100c3d8892f0ad6 0x2d405785cf0d02 0x1482024c3c906da 0x1a0428987cf0996))) (q (q (w 0x177c41687990c9a 0x1242f587890ad6 0x1261e481e3070e 0x144c3e784cb1071) (w 0xb7216fc3c906da 0x33c2a680630092 0x10d2024c0a7020e 0x1efc3d185f105be)) (q (w 0xf241b6837f0ba2 0xb24014854485bb 0x22543b882310e4e 0x170c2ef87bf06da) (w 0x8c61a082c10bc6 0x182a024c0490cfd 0x6340d384a10a36 0xf1c26a84cf0a5e)))))) (q (q (q (q (q (w 0x117c11c880b0962 0x8c42bd85ef0c9a 0x100c2f18797105a 0x100c3d8418d8682) (w 0x2441e4877d034f 0xb7620182dc8463 0xb7e0948347087d 0x14a424984f90ee5)) (q (w 0x4d443f8275041a 0x1adc16f865b03aa 0x19042d1823105ba 0xdfc3df87f10be2) (w 0x8c6048836d0792 0x2bc09880ef0b99 0x5f2077c0b504a2 0x4ec03e845f12de))) (q (q (w 0xcec32c85b703aa 0x211c01d80110666 0x20dc08b80c3087a 0x1a6c1c080ef0d6a) (w 0xef42c687bf0bde 0x6341dd83cb078e 0x1ec42f385df0f2e 0x78c1b683870f12)) (q (w 0x100c3bd87330122 0x158402482310a86 0x18c08380cf0a9a 0x12605389670112) (w 0x20c41e581211075 0x29e13681f88113 0x33e1e4836d02d5 0x1c7a077c9670cf9)))) (q (q (q (w 0x41e0318967101e 0x25cc34c80931249 0x1e0447886b30822 0x188c3c0418d92ce) (w 0x1a64106809310d6 0x24e3bf86c5127e 0x23c2196c35908b5 0x4fc0c643c18272)) (q (w 0x10443d883d50d32 0x259c3c083c10d66 0x1042c4418d8122 0x1a6432b83d50783) (w 0x2054086813f0282 0x2444b3836d031a 0x10d42588944831b 0x144c20187cf0a42))) (q (q (w 0x4d40bf86568883 0x176c2c688f1021a 0xf241b6809106fe 0x259c031818d0ece) (w 0x162416384368893 0x1acc20281170f2a 0x1efc3cb85f10892 0x1d9c1e4837f0ba2)) (q (w 0x2444b3836d031a 0x4fc478418d80c6 0x1e0428985270d32 0x14da163c36d0922) (w 0x1e24416864d097e 0x4fc16386b30822 0x1e0428985270d32 0xb1e24881d706da))))) (q (q (q (q (w 0xf543d883fb11a5 0xb1c40a813f0d32 0x2444b282250962 0xfec07f42c783ae) (w 0x1cc0be84370332 0xd5c27440738076 0x9dc03980c281ff 0x1a6432b821d100a)) (q (w 0x23c40868131026a 0x176c2c8858d04b2 0x1fc432084410f02 0x17443d187bf0be2) (w 0xf241b6809106fe 0x75c3bf82c70ece 0xa9c01d88e880e7 0x45c3ca8589086e))) (q (q (w 0x17c403986b3080a 0xdfc2e887bf0f2e 0xb1c3b383af0792 0xe1c1bb818d0e86) (w 0x259c3bf804906da 0x18c0778091020e 0xdb409c809280e7 0x259c083804900c6)) (q (w 0x24e1b68092831b 0x324174840f0f61 0x394071857500b6 0x164403f803d007e) (w 0xf5410e85db0b12 0x50434c86571166 0x1acc049810d027e 0x1cbc024836d031a)))) (q (q (q (w 0x24408389670efe 0x21d2049c06301de 0x1acc32b81d5026a 0x1efc2f885a305be) (w 0x24c3b383c906fe 0x3bc04880730ef2 0x124031836d020e 0x1ed2039c9670efe)) (q (w 0xc60b6869d0062 0x78c1c384f90bb2 0x24e03180730092 0x1c82018c4f90061) (w 0xb0401840e383f6 0x78c1c38030820f 0xb1e0398063031b 0xbe432f89550d01))) (q (q (w 0xb0428887ab019e 0x1240318967058e 0x1f9a067c66700e6 0x17cc0bd872304ba) (w 0x7e425882d70f9e 0xc428882390f8a 0xdfc2e887a302da 0x24414387170792)) (q (w 0x78c1b68387019e 0x24c039804900c6 0x1c840fd867f019f 0x1442067c063019e) (w 0x259c1c381070f56 0x53c036410783c6 0x124083806284bb 0x188c340410780e6)))))))) (q (q (q (q (q (q (q (w 0x8e425886c1050f 0x41e03980cf020e 0x5b43e282d702f5 0x103e0eb851105f3) (w 0x1cc0678049031a 0x243c47c418d80c6 0xdb407881e10d26 0x1daa078c7650e52)) (q (w 0xb1c2ec80f10c46 0x1cc0678049031a 0xbe2078c063020e 0x14441d6818d83ae) (w 0x33c024838706ee 0x786078842f00e6 0x8c2163c3ad0a21 0x41c07881e10c46))) (q (q (w 0x3c603980cf00c6 0xb0416341078cfe 0x19620f0c38706ee 0x23e4086813b0456) (w 0x6343bd80890d36 0x1d14288840306da 0x41c049876903c2 0x1cc067804900c6)) (q (w 0x188c3c1404981e2 0x12606780f10092 0x1d9a039c5c1099d 0x1c7c2a1855d0806) (w 0x1240fd80938a3a 0x33e03180ef12ce 0x1574078c1fb0e3d 0x3bc4b380490ece)))) (q (q (q (w 0x4a4061410780c6 0x5ea0c6c03b05e2 0x1c7c0b680a7814e 0xe041488743031a) (w 0x16341b685df0f7e 0x33c41287890bce 0x3bc0318091020e 0x7542b641e192ce)) (q (w 0x4a408b86570d66 0xcec2db4231821a 0x30c21e80110682 0x1efc2f783810462) (w 0x179c2ef87970b1a 0x1de43c483c7077a 0x1c7c2ad82370f62 0x1a64048872f03f6))) (q (q (w 0x784008c36d0112 0x18c07780cf020e 0x362044c9670092 0x23443c040cf810a) (w 0x83407a41078806 0x41e1fd810683c3 0xfec208889f0f01 0x1de413882248463)) (q (w 0x11a424884950a56 0x166c0a781f109e6 0x3e4121824501c2 0x1d0c174806701f6) (w 0xfc02085750002 0x1fc3c980c3007a 0x177c2c685930b02 0x1e241e983c30bce))))) (q (q (q (q (w 0x244397836d0f62 0x195c4b1869900c6 0x22435f810d0196 0x24f4359823101de) (w 0x259c02488250e3e 0x14f426088b08003 0x43c082530382 0x209438f86bf070e)) (q (w 0x602489670112 0xf401f80410529 0x1fc3df80c30702 0xf4c2f385df0b1a) (w 0x2441b687b10f12 0x1cbc0318001007b 0x195c4b1869901de 0x22435f810d0196))) (q (q (w 0x1c7c49e86b30462 0x1e944b38049104a 0x12449e86b30462 0x1c7c03180ef0122) (w 0x259c3b38967104a 0x101408386b28003 0x19e2308276807f 0x1afa03fc1d7094a)) (q (w 0x1fc29540e18382 0x1ec411583bb0ef2 0x43411b813b0cae 0x1a6207cc03f0d7e) (w 0x24401f80f9126e 0x209438f8001007f 0x18c4b3808901de 0x12427b80018092)))) (q (q (q (w 0x133c2e9843c8093 0x9fc12582788113 0x89c0e840ef8272 0x94409a868b04fa) (w 0x41e25d847a81f3 0x13ba0a7c4a50499 0x12cc17e41c1914a 0xc3c29a8533096a)) (q (w 0x259c00086ec8457 0x53c270424b89ee 0x53e45e84b90612 0xa563b7847f0ef1) (w 0x200a163c4f70cf9 0x8fc23085830666 0x22fc086816d03f2 0x12f4458807e85e3))) (q (q (w 0xbc4339822512ca 0x5a43f242f183ae 0xbf627f867482d3 0xbc4184c67b08fa) (w 0x92c163866d0cc6 0x1a040a7830885e3 0x53e163824b05e2 0x151a178c61702f5)) (q (w 0x100c497433b8982 0x120417e438186da 0x53e163824b029e 0xc2217ec16d0fc9) (w 0x92c163814f0ab6 0x92e2f88434829f 0x1620a7c677029d 0x23b202cc0e500b6)))))) (q (q (q (q (q (w 0x21cc23c405b8362 0x7e412482f081cb 0x1634061803b0363 0x1ecc20887890bce) (w 0xfc35f816d021a 0xb1e0a7809109ee 0x1bb416380e10f01 0x1c1a163c4f7070e)) (q (w 0x13dc16382f18a06 0x8d4126833a858f 0x5a4376424d9162 0x13dc1638235044e) (w 0x5b40c680a682d3 0x16342ae87670122 0xdb4376838b0bce 0x13dc049814f05e2))) (q (q (w 0x29e27b874302d2 0x2fc497807f028d 0xdb404889510daa 0x1fc0a3890c82d3) (w 0x1c140eb827f021a 0xdb40b481ff0daa 0x5a60178050828f 0x636065817b0da2)) (q (w 0x1bfc0eb807f0449 0x7fc36a86f90e0a 0x15ba0a3c503028e 0x259c0ff822789fe) (w 0x51c28184c7058f 0xbc627f8772828f 0x1bfa184c0e10ef9 0x1afc0ff86a10272)))) (q (q (q (w 0x51c2018411006a 0x2574378433b8a06 0xcec0a383fb0a3a 0x266a1d6c14f014e) (w 0x1fc1288747044a 0xc240eb87d101c2 0x51c4b3838708fa 0xeb40a780a70676)) (q (w 0x51c07082f0828f 0x53c053833b070e 0x59c4bd4147875a 0xd4230891685e3) (w 0x51e0a382351162 0x156c05382c7029d 0x1d9a053c503028e 0x75c01f816d031a))) (q (q (w 0x4160847f0ef2 0x8c401e41478eea 0x4343d986990cae 0x1d9c35f86c50196) (w 0x1c1c3768147007e 0x29c0a784f70e5e 0xfe27f8646807b 0xf40a3c96703fe)) (q (w 0xf605382c1029e 0x1bb4000847f0021 0x1c1c04987790ece 0x29c0a784f70eea) (w 0x601e855d0ab6 0x5b402d84c30065 0x1bac3e2896d0cd6 0x156c00089670906))))) (q (q (q (q (w 0x29c1608387007a 0x382000c5030a5a 0x1e041c386ed049a 0x427b851d0a86) (w 0x53c05382c1028e 0x4633380018a06 0x42019c2b3020d 0x13dc38f86f303fe)) (q (w 0x1c62000c5030002 0x4638e847d0a0e 0x61201ec2a509d1 0x16e477852b094a) (w 0x25ca049c3a108d5 0x154440a40a7827e 0x41e14187c281c3 0x31203fc55b00fd))) (q (q (w 0x7ec00040c588fa 0x140c27b87070cfa 0xd541a48006828f 0x1b7424086e4829f) (w 0x8c6201892c831b 0x7f40a3894f0001 0x628181470002 0x25b20a3c28b0f89)) (q (w 0x48c32e424d836e 0x3e413c8651046e 0x1a2a07cc10d04a2 0x46432e8651046e) (w 0x43407c865f0226 0x86010838481f3 0x9e602e809f01e9 0x344082866100ed)))) (q (q (q (w 0x1b440ce8164820b 0x6bc0c242a582ee 0xb1e00087da835f 0xc260eb807f09d1) (w 0xcee4a681ff0de5 0x13b429784b10fc5 0x1e5c2018231075b 0x5542f942318f46)) (q (w 0x2d4057814704b6 0x936126866a877b 0x4120ccc1990309 0x1f72082c05d0266) (w 0x4ce163800103fe 0x1e5c3d183ad0715 0xe2e280866e858f 0xeb6335889b12d9))) (q (q (w 0x4ce00081330715 0x3c21c5c0990bd9 0x5b411840f183fe 0xa0c14283888787) (w 0xa164a687068507 0xe261ef83ef1191 0x1de00f801900ed 0x19ea1e3c59d0c25)) (q (w 0x1043a143d383fe 0x20405243df8cae 0xe9c1aa845087df 0x110636c84aa886f) (w 0x112629781ab096d 0x11a62aa855b0e3d 0x180a115c5190455 0x1eea235c47f0522))))))) (q (q (q (q (q (q (w 0xe6223dc2530aa2 0x124c31444958736 0x12863e28034893f 0x11e425d83950da5) (w 0x3a406c44bb88ee 0x82607e80850412 0x68c0ce8083004d 0xb4416a828b0306)) (q (w 0x13fc1cc82570956 0x21407e82090a56 0x13220d1c4c90107 0x1f6c000875d01fa) (w 0xb4628883db08aa 0x12fe33782010e25 0x1c54261c2010ce1 0xf6c07e845489ab))) (q (q (w 0x3f426484d481fb 0x115409c82d10266 0x7fc37e40fd87b6 0x4338850305a3) (w 0xd74041845489bf 0xbbc26f84c908a2 0x3a402d408387b6 0xf6c22a84c901ae)) (q (w 0x3a600084d480b7 0x3f422a814300b6 0x137e1ed845106c6 0x824295807f0cc5) (w 0x137c00086710992 0x9da277c3db08aa 0x364295824909ba 0x114426480850412)))) (q (q (q (w 0xf6c22a813f01fa 0x140c27782d109bb 0x12aa168c00109be 0x364295818309fe) (w 0x3a426480850412 0xb441b48141027a 0x114417782f50106 0x20e07e83db08aa)) (q (w 0x12ac1b184dd0285 0x364295818309fe 0x115417780850412 0x132407e83db08a2) (w 0x4f402d836881d3 0x115417782f501d2 0x1d7202dc3db08a2 0x20c000805b0a22))) (q (q (w 0x17640d1875c80b7 0x1154177805b06ba 0x20c00083db08a2 0x7fc28186fa80b7) (w 0x20e02d85010cde 0x1f6a074c1ff0cdd 0x1d202dc05b0106 0x71c380408380de)) (q (w 0x1b4401a40fd88ca 0x12ac0c180ce8287 0x824295807f09fe 0x9c05d82f680ff) (w 0x19427f82a102c2 0x9e17780d90306 0x19625282350a55 0x15c02a8085004d))))) (q (q (q (q (w 0xe6c26480cb0a06 0x1afc20b805b0742 0x118413d40278aba 0x20a02ac8b9094a) (w 0x2ac00a824f0006 0x1104255805f03a2 0x13fc02a83690a3e 0x35411b837301ae)) (q (w 0xbbc17a80b9004e 0xe841cd84c90a06 0xf6c2ae845700b6 0x1fc01a4027882e) (w 0x13240138139027e 0x9e1ed82ef0aba 0x15637d80010df9 0x15e33881ff0eb9))) (q (q (w 0x15c00080e90ea1 0x140c27b850100aa 0x234a013c02700ab 0xac41cc405b8832) (w 0x9dc105861680ff 0x55400981a48107 0x2322055c3990516 0xa92065c59903fe)) (q (w 0x112c05540cf89fe 0x7dc067852b0886 0x1afc041846104d6 0x157436280b301b6) (w 0x2ae05d8027127a 0x1b4417982ed0195 0x9c4458816709ee 0x140c05980bb0156)))) (q (q (q (w 0x2ae013855d0d7e 0x9ac30b82710415 0x32c0b686d08197 0x173c2ae86bf01b6) (w 0x9944b880b30176 0x1474055897901be 0x1fa013c055004e 0xd202ac41b0742)) (q (w 0x106c1fe4027804e 0x2ae0ba803480ff 0xa22022c0450069 0x23aa065c0bb0166) (w 0xe6201cc5bb0072 0x259c38a40cf8516 0x35e1a1881881ab 0x19ba074c15502e9))) (q (q (w 0x20405e416183f6 0x60e27e8030817b 0x186a0d1c13912e9 0x108446441c78746) (w 0x4cc37e4209884a 0x8d63d687ca8417 0xd041e4846b0495 0xa3c24b878c8497)) (q (w 0x9c61df82b684d7 0x9ee1ea88091139 0x11d2144c1470b71 0xf4413542a18962) (w 0x11d40da84c484d7 0x1a443342b788f2 0x1c9c060843e85a3 0xf2423585bf0be2)))))) (q (q (q (q (w 0x306148847f0682 0x1534179c3a50a21 0xb84026836a8687 0x4844a042e185b6) (w 0xd04235843286e7 0x11bc0f788e087a3 0x1efc3c987991086 0x134403641ef8522)) (q (w 0xf5c1e28213043e 0xf5e2a788fe878b 0xf6e27684eb0c55 0x20bc18883c50f5d) (w 0x189c3cc84930a26 0x18b42bd86250f46 0xff61ed8520878b 0xb8a20cc3d50e69))) (q (q (w 0x9401042b38566 0x960e288668043 0xb8e20083351019 0x1a200c1310ad9) (w 0x217a212c3f107c2 0xf9419644338576 0x11062b287d0865b 0x110e040808501d5)) (q (w 0x1232225c1d702ed 0xa740f282e506aa 0xa762a788d683cb 0x23ea07fc4a701fd) (w 0x13432a44578806 0x28c1588006891b 0xac624682e48147 0xadc17583270565)))) (q (q (q (w 0xc0c46442b388ea 0x232215bc3b5064a 0x1ba172c35b06a2 0xf6c414406f8372) (w 0x7760ee853c8373 0x1e9c30a84eb0141 0x612050c493099e 0x13e43804185836e)) (q (w 0x123605c86a087b7 0x125e05b80b1019d 0x2322052c0030149 0xb921a7c34f06b2) (w 0x116e22a845b082e 0xf7403f83eb1191 0xaca03fc13d08b6 0xad41d584c708be))) (q (w 0xace1ed86f909f6 0x13a427381a10309 0x11fc1ed4185840e 0x248c1d1803087b7) (w 0x18c2c1006a 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,16979255381),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,959366236432547868),(8,8855301946022963257408),(9,792726454290980997),(14,792726454291046533),(16,990910679572848773),(18,869298643810885777),(19,16980385985),(24,1121520015226863689),(25,132505044328614),(26,168),(28,17114734727),(30,5192893614550504848174186893983920),(31,9334953320186674749492),(34,13490004103),(36,761166618121920597),(39,135),(42,123709488226505),(43,136353803845685),(44,3166850113202627106908418604445470220431294481),(45,1153061707440677057),(49,6235476935654773530676),(50,9445872508950931841197),(51,1153027620096835756),(54,262470492037476332793191841836),(55,1076473571243581574),(57,12138466567739165966416),(59,7674732831760427630725),(61,7674638256168252850309),(63,633893310161429836368423559220),(65,9445602264933595422874),(68,279807698323500492044639010848),(73,123709756727497),(74,110512261333125),(77,972891882211819653),(80,309519166034501308107826266180),(81,981902929958609095),(82,810733704834072711),(83,132506252222621),(84,1026931228040044679),(85,96768164659336),(86,140203907457217),(94,117658348593286),(96,37783101282034714451451929),(98,54709354136824269641654364),(99,25569468520),(101,14430019716),(103,8191327264453851922564),(105,103915460042918),(106,7896071221203576725568),(107,257520848090801439051752808456),(110,544759509646406076895413289100),(112,1148550409084018848),(113,1135012667535564825),(114,139654084280486),(115,12544348973408069525524),(116,6494033129601170997381),(119,9445746381770938720415),(120,136352327180313),(124,9445872482554397073432),(126,59157542396255108758592005536152453140),(127,9445818445962918887597),(128,1085463728806461576),(130,68007944125088694094856325),(131,32039854985043498058178566),(153,2072663),(161,11812520069),(163,92918531539076),(164,11812544676),(165,14564384937),(167,1013429776953188485),(168,107598382910851810972835861),(174,99517413433477),(175,1062975419295572101),(176,116553870221365),(177,1581231),(180,109960827576452),(181,3579082729299630366751),(183,14429790343),(184,99136086640974748669124625),(185,1622151),(191,10330505461644010881041),(193,136903560593577),(194,9445818447611515347120),(196,114861087508177387602190381),(197,309519165702374330993159118865),(198,1026930677478531177),(204,103916332499109),(209,1085491218207809695),(211,4685909894469455093780),(215,105015844151468),(216,106114214838408),(220,309517654655852345189689081929),(224,1720466325644230707),(227,136905372737751),(228,72845455265533976401526924),(232,106115355779217),(238,633902377990421587931786641552),(240,8117288054694178029629),(242,5111761500558383110025380226990213),(243,38388006895679902000398389),(244,544758907139040309621623595156),(246,277331515939669825596911108140),(247,8458074322377402419127344983253045),(249,27112800355),(260,9408843898519966613556),(261,139102583685172),(263,1711436585125814331),(269,14020088513050473570349),(272,563003285842878496),(274,9445818463006959935664),(275,9335133464171769569332),(276,103915996954781),(277,4259926916113631044250770283098939186424872991),(280,1860077914092740695),(281,1135032458544029763),(282,4686036011203483730014),(284,16712056929),(285,37783433354953239219109968),(286,1384559),(293,37783101282034715055530057),(294,139654084419753),(298,8006697641899207491636),(299,122060287959175),(301,12819202207),(302,17614319690372888063741565640496234533),(304,1720467974911672382),(309,114860497212371975625351241),(312,1711436585126076507),(313,2535563671855448907461402672087084),(316,66498779238544706290983045),(317,37783396443444093938540564),(320,12544222866020157857817),(321,188022797295683),(322,136351521972276),(323,106114214510616),(324,9798992004),(325,109411205955716),(329,881516070503235683983752314957),(330,9150666049822886010953),(332,7969930301278451204229),(334,1148550411231822000),(336,1622127),(337,1026932878649892996),(338,8744783610621226983590),(341,3468402264857574285337),(342,14362935465),(343,1468220762757849094),(344,534852968530378161599099076624),(345,628948803891247396367693840436),(347,1004424226965717044),(348,8892344072204908036231),(351,963883583378350214),(355,1860077914092716119),(360,7121294480203171635343),(361,8707894637619850805385),(366,38388006967742993730805780),(367,12987016787981905371153),(368,4868332967303595988703677077029033),(369,3579060206902843064352),(370,8302016732799110881332),(371,139649251811423),(372,15053020595190753755202),(374,112709740839044),(376,8412526042313250930857),(377,140754200223945),(379,120406322233476),(380,119310501937321),(382,12953419945),(383,13577312604388730724423),(386,815233455163146264),(387,1144046262788145329),(388,77380587593319436573442217),(389,111225787599526599590420497),(391,1720444882952609823),(392,113945944521174806136946767),(397,1153058408838643912),(399,12986944727638753157151),(400,972895730972303556),(404,9150233644883486449689),(406,77380144799408472895103136),(408,1085485721589112977),(413,105565196853273),(414,631424682789068864582182428724),(417,1148554808607187137),(423,8892344073304956895284),(440,8117540287063193264261),(441,36573843403009610880360473),(442,119998505593084561551015940),(448,4685909894469455093792),(452,9335047913926496256052),(453,64381941429492603098791988),(456,38386973855493775927328800),(470,17047617705),(473,124826092304153396034289690),(478,105014703153288),(480,227806659927771589906429804561),(481,1860079563360182359),(482,7646782895129759540974500065067037),(483,33854018603818425759678508),(488,37783101282034714451451974),(489,131949516423221),(491,140203907621086),(493,9187289258769737392180),(495,9150485859658302169097),(500,9335065932723052249140),(502,77380144857966263972266129),(503,98966516703364),(507,1135030266232471708),(508,37783433354953239218593817),(510,940872212773717115899065573449),(511,1720444883154198590),(512,869298093987979421),(518,38386973864499874327928857),(519,9445854494551147290793),(522,2555846082063747991168796903096350),(524,54708505568571483497242653),(530,995412629462950021),(533,9371954918370355814558),(537,123709555400911),(539,77379554490089514330595529),(544,8892344059559786545321),(545,846764701413171340),(548,945896811412547764048141860927),(549,1085473624411127972),(555,38388006895682650913603616),(558,1878069770868924493),(560,12953575596),(562,8412616116498780954676),(564,1157564208629350464),(565,126035128889805808591347785),(566,9150490364358582894712),(568,123151745294389),(569,12986944728738600050713),(573,17114734785),(580,1603340298196131876),(581,210015244607582),(582,118209580007454),(583,869294245563105428),(586,1013431976379195590),(587,999917878961758340),(588,96718234826099057001496593),(589,1148550409084117152),(591,314474553079768624539433082912),(592,198),(596,1135039063399366860),(598,3579051200253008257049),(599,1135037413527748780),(603,1648379043718479918),(605,132505715409062),(607,116561118437460),(609,117655865049153),(610,1144046262788145326),(614,130856313757862),(616,945897415875457571913424764975),(618,117660630065238),(619,111225787599528250737033264),(626,945863570158879464345348071546),(634,106115557138606),(650,1711436585126027349),(651,1720444882952626235),(659,37783433354946641343717405),(694,869298093987987615),(695,8855464075059792781364),(696,17114800366),(697,1751958533056086060),(699,13134568226422340083780),(700,15385147558010427047996),(701,3481969),(702,99136086627470547662479430),(703,1535796199658586172),(704,3547445),(706,1769972931565568044),(709,257515709381291294091886362632),(710,3547417),(711,14020088513050473668653),(712,3547421),(713,3547423),(714,14499618272979467206722),(715,14942340130748496445506),(716,1117012568181407864),(720,62871263824369476659413128),(723,3350841),(724,206716307021897),(727,14094852773213029195807),(728,3547457),(729,3252551),(730,36573843403009611350540319),(733,17114734790),(738,3514697),(739,64079746868077093224218708),(740,14610298737421724516418),(741,864771401797632064),(743,80273342496792),(746,7708197100478707265419444872773700),(748,140754200305865),(752,1535796200598110268),(757,1144031963700273247),(758,810728206269186100),(761,11342741640),(763,3514721),(764,12544348967910376710169),(765,905316444975431813),(766,188023132897367),(767,1080989268317249641),(770,3449189),(771,194070111248454),(775,8412616104406569263134),(779,106115355779241),(780,38387896215219308503482400),(781,136905372737752),(783,1860053722890649650),(784,99136086640974748803276808),(785,17114341545),(788,38388006945224996063715360),(793,8855464092651978825812),(794,810733703222796349),(796,98966516178965),(797,12581147876616525348872),(802,3137877),(803,8412616116501197168692),(809,38388006954232195318456352),(821,1949865),(828,119860593524760),(837,1153027620096704657),(850,711649014467035166),(853,167),(860,572010483352510495),(861,1441928),(862,7896107245602079424593),(865,761183658404151312),(866,1153045212618367133),(867,9445746381770133455005),(868,7416352306241809203224),(869,815248301188522150),(870,7416383844085530771480),(871,77380144799410671918325920),(872,96768366002309),(877,14020097521897922011165),(883,38388006841633956350369812),(884,13134550210374361653293),(891,2089153),(903,102762421323924269040902169),(909,981897982156210240),(917,66498890031625530464845957),(918,1080932637361348632),(920,1116972980930379896),(922,54708505568571483967103049),(955,38388006895683750760792096),(962,846776247090651269),(963,1720444885033271358),(964,188022797295701),(965,14094060139679618621471),(967,1540300897388216351),(968,1720444882952806462),(969,3416421),(970,1540284404713701407),(971,3383639),(972,3416445),(973,37783433305411993916112928),(974,38388006895683748747452445),(975,37783433354953239219109920),(976,37783433323428041827393568),(977,3383679),(980,3579082729299630088217),(983,14020088513050473963580),(984,423388948346871828),(987,1013431426018943123),(988,1589840495839526974),(990,881516070503235676836121051156),(991,3416405),(992,2892117),(994,1622185),(995,14430052521),(996,5771952152),(997,1720444885033402462),(998,3449173),(999,14093884498193632993367),(1000,9445818439365111021737),(1001,1556649),(1002,8117540287063462060180),(1003,136347495440437),(1004,16711122996),(1006,16979230772),(1007,136904298799297),(1008,109959216431156),(1010,12953419942),(1013,1080989263015518232),(1014,15973531817),(1015,17114325164),(1016,3514709),(1017,1134960438653132824),(1018,1085473624411111560),(1019,3449209),(1020,12953444521),(1021,1711437685778645052),(1022,22885113960),(1023,869294245496037512),(1024,9445818439365110866080),(1027,1085473624411127944),(1028,4612231011163079073852),(1032,3449175),(1033,3137879),(1035,257520848090832965900827885576),(1036,257520848090832965900962103304),(1037,4686035998005518393373),(1039,1085491218207908000),(1040,38388007003775639711367199),(1041,136353871233054),(1043,792726454156796037),(1047,1711437685778645084),(1049,1711437685778513980),(1050,1153054008711315613),(1051,14362591365),(1054,12987016787981905764384),(1055,14020088513050473963612),(1056,14056905430107817787460),(1057,12544240880419607224340),(1058,1153027619291390109),(1060,12544240884268099321929),(1061,1153061706903773377),(1062,3121493),(1063,17114800369),(1064,54708505568571484302647369),(1065,66497856896837421320347788),(1066,6641476438213530296372),(1067,792728653515522181),(1070,12886270016),(1072,1013430327178879174),(1073,136353871331448),(1074,140202833797313),(1075,106115557081245),(1076,1950076232515354632),(1079,119688268305299409180672066),(1080,1711436585125765173),(1083,1153027619291398301),(1084,1556655),(1085,4686036011203080978492),(1086,194071923400805),(1088,855787295844065437),(1089,210562785665109),(1091,4686036011203080994878),(1092,103366240837765),(1093,103366240018453),(1094,1153061705292939424),(1095,1873567272162672702),(1096,1062975419295539333),(1099,7822131125819338842196),(1100,14020088513048594579485),(1104,269902967459890680502558244892),(1105,140202632265839),(1107,314466089898014508338383159316),(1108,4686035992509906690079),(1109,14093884498192089202719),(1110,38388006850642804537008153),(1111,12147523608),(1112,139101174472878),(1113,12544348966810663952413),(1114,136905372737737),(1116,132504104681649),(1117,972895730905194655),(1118,140203907358897),(1119,139104395731104),(1120,118210385412126),(1121,12987070831176964505632),(1122,14020097521898996146236),(1123,8321925144),(1124,981897982156111924),(1125,1711436584052023325),(1127,122060287959241),(1129,140754602934465),(1130,140203907596481),(1132,1153061705292939440),(1133,12147720276),(1134,15973671113),(1135,115465402853049207104331808),(1136,940942028867007175288410374204),(1137,12953395359),(1138,99135754568056224505602065),(1139,1148550411030372511),(1141,17114734758),(1143,1974447),(1145,105565196853312),(1146,122060220833993),(1147,1153027619290603581),(1148,1153027618821636253),(1150,38388006895682649101434911),(1151,140754603090142),(1152,140204444623070),(1153,2251617368972795316747496375877660),(1154,1860056473481756734),(1155,8855446076609772716231),(1156,12987070831177568526368),(1157,1148541612990996637),(1158,29319919527918515347783700),(1160,38387896273767753061204000),(1161,1433759),(1162,2535603289564073879868234038550560),(1164,23690420328),(1165,4464580493531580956704),(1166,136905372664001),(1167,140754200207561),(1168,12986944728737324933137),(1171,38388006850642802590851092),(1173,4464621033075992494160),(1175,3579091739247999860768),(1176,4464621025928227135520),(1177,1080989266169765993),(1178,206716307120201),(1181,140204444623064),(1184,4464580493531446640672),(1185,17114169513),(1189,36573843403010711197311001),(1190,12080586817),(1193,107599010140684363212816420),(1196,1135012667536121881),(1197,53199193144132843315757192),(1199,1384519),(1202,9445818464106471563440),(1203,66527433515093),(1205,14093884496544566591535),(1206,139654084280489),(1214,1384511),(1215,136350113235064),(1218,106115557138601),(1219,810701263603138593),(1220,1116978477548609557),(1222,123153356161076),(1223,8322482228),(1226,1148554806257647668),(1230,810740850115379230),(1232,4686035992510108016671)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720983,get4 s2720983 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720983 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x83411f8579111d 0x116e289827f04fa 0x199409a88550959 0x43448884090d42) (w 0x1bec14884b108b6 0x13e427d87010472 0xf3c2b081d70a26 0x129601886ff0fb2)) (q (w 0x12c422d810d0ca5 0x1bec14883c90472 0x102427c84fb0e02 0x129434388450d42) (w 0xc437f856103ae 0x304332445b8fb2 0x13e427d87010df6 0x75441340c18fb2))) (q (q (w 0x12ae204848c894b 0x1bfc22d80c10e09 0x1bea060c7070062 0x1bfc125845b89f6) (w 0x1f6427c87010062 0x12c405044ad932a 0x213c38283db0a76 0x1f641e483fb0e02)) (q (w 0x12b427d86fb08ca 0x153427c80310dfe 0xd044ca40a18582 0x1bfc060870b0142) (w 0xc636a87070062 0x24ba050c45b0e0d 0xf241b681a7017e 0x1bfc33287d90142)))) (q (q (q (w 0x1c1c01886f90fbe 0xf241b6890c8143 0xe0c14683208183 0x8ec31e83330f9a) (w 0x127c249883f017e 0x13e438083a50a26 0x1c1205fc7d90792 0x13ec37d80bf123a)) (q (w 0x199405086fd074a 0xc437c87df0dfe 0xe9446740a18e0e 0xfec20186fd017f) (w 0x1be43ef86ff0142 0x1be2050c7070062 0x484060423b8686 0xc8633286870c72))) (q (q (w 0x223409887a90d41 0x15c4260832110ce 0xf241b68665067a 0x8ec37e84fb0df6) (w 0x1be43ef86ff0fb2 0x284385854d0062 0xf243d440318e0e 0x17c441e40a186da)) (q (w 0x13c4420423b88d6 0x124c23f8849107e 0xc86160870108ca 0x9643b80250d15) (w 0x32a19ec0b30bd9 0xd0e15a82db0136 0x5b405986d105ed 0x2a41edc33b03ae))))) (q (q (q (q (w 0xd5c19288c90cca 0x15bc36a88f50686 0x191a054c5050c8e 0x2a6054839d0a0a) (w 0x1c12037c32f00dd 0xd8c192c6f90906 0x4b4379432f86be 0xd5e0948664825b)) (q (w 0x11ae02088690c61 0x11d6193832308e9 0xeec199803f1281 0xfa437f86650242) (w 0x11d446483e30d0e 0x2e40a2403f8606 0x89c1b0833b117e 0x1a1c332803f06e6))) (q (q (w 0x23241f483e30dfe 0xeec199820b08ea 0xf6c2b7403f8606 0x12c0be420b8176) (w 0x12941b5836703ae 0x2ec17b820b02b6 0xc0c1fa82f50166 0x199419d8035007e)) (q (w 0x1be447382e08417 0xb0c350828d0e16 0x1ea41be8403054e 0xebc1b68789071a) (w 0xd419d820b0dfa 0x17c42f787bf0f2e 0xadc1dd8333087e 0xbd437d86ff0a16)))) (q (q (q (w 0x199401f830307ea 0x9d4168810a8417 0x1a8401a81d504a2 0x195409586f3022e) (w 0x82c08686650252 0xfdc18183f5076e 0x42e37f803f056e 0xd942dd8039057d)) (q (w 0x18e408e83c08073 0xd3c1ee86870cca 0xeec37c84830e0a 0xdb4085832f0caa) (w 0x9f2105c6fb0dfa 0x16c126866b060e 0xd241ae88c90daa 0xc0c4a686f30416))) (q (q (w 0x16e085844f089a 0x82e1a480931191 0x5bc1a783db0cc9 0x1be424186d50e0a) (w 0xc0c085805b0416 0xd3c1a4832480b7 0x16c18183d91192 0x2324193866a8217)) (q (w 0x17ba0b7c6d50606 0x1c2c20184350786 0x1b540b782f50072 0x1bfc18183bb0666) (w 0x16c05486fd0216 0x5be282856e8073 0xcec1e1847b0e15 0x48c21f85ef0cca)))))) (q (q (q (q (q (w 0xe40b783610caa 0xccc1dd83e10d0e 0x2a437e810b0dfe 0x5ba085c6d500b6) (w 0xe408588c90696 0x250201cc30300b6 0x1bfc02dc65506ae 0xccc4648349069a)) (q (w 0x42e01c83030776 0x2504091c1210cc9 0xf641f086ff0d0e 0xe41dd83330216) (w 0x1bf43e380348217 0xe408586fb12ce 0xd4471833a8217 0x1414380416f8cca))) (q (q (w 0xbd421f83f510fa 0xccc37f8365022e 0xfc38283030776 0x5bc350810b0cca) (w 0x89e335803482df 0x2194106887b0e15 0x1b5419d81d504fe 0xf6437d89670dfa)) (q (w 0x113c23a88c906d2 0xeec332816f089a 0xfc38480390606 0x104332410b8216) (w 0xa9c31785c5059a 0x259c37e83990a1a 0x1be432a83d90df6 0x111c1ae8363069e)))) (q (q (q (w 0x42c01c82b70666 0x119444886d482df 0xb2424b8491051a 0x1e642e286a1105e) (w 0x2504313862f022e 0xcec46a870b0a1a 0x1be41cc82a70cca 0x42c37f86fb0762)) (q (w 0xeec15b87090072 0x5bc01f850b0666 0xfc1b0805a807f 0x42c01c83bb0666) (w 0x1a1a01fc16f0dfe 0x195202dc3e10246 0x16c464833106ae 0x17dc21a84090d42))) (q (q (w 0xccc28689410c5e 0x42c01c83030776 0xfe01f816f0dfe 0xadc33288d50675) (w 0xfe085803f0e16 0x1a1c46a81250de5 0x4b432a405b87c2 0x16c464835311ce)) (q (w 0x17dc21a84030e16 0x14344a086a10c5e 0x1bf44b385b50df6 0xadc1dd8333007e) (w 0x1bfc08580390606 0x1444383403982de 0x111c226803f8072 0x98c350405b8dfe))))) (q (q (q (q (w 0xd92085c36d0f52 0x42c37e83a51202 0xfc27d86fb0cca 0xc0c15b83bb0a7e) (w 0xe4383805b085e 0x1ee421d403f85ea 0x42e24684090482 0xfc38583bb0666)) (q (w 0x16c09587070fb2 0x48e01c80310de6 0x1bec41983e10c69 0x1e5c20183bb0f12) (w 0x10ec2f885ef0f32 0x4ac09186fd0806 0x1bcc02d83bb0666 0x1f6401f870b0062))) (q (q (w 0xfe33280390e0e 0xfd2091c39f0731 0x1474181803f09f6 0x1c1c3ec805b085e) (w 0x64c4a1403f8072 0x17cc385817b024b 0x4b636a83c302da 0x148428987a91339)) (q (w 0x124380837d08c6 0x13ec37d84f906da 0x1b543ec83bb0e06 0x10fc2f887990f7e) (w 0x16c09583330776 0xe401886f30e0e 0x5be26c82388093 0xfd2024c0490cc9)))) (q (q (q (w 0xd9448382f50246 0x42c3ec41238606 0xfc09185490e16 0xccc1dd80310de6) (w 0x1f6428e805b085e 0x1bf401c8707056e 0x1bf44c380bf0092 0xc4379805b0092)) (q (w 0xe615b80390e0e 0x232201fc33b0e0d 0x17b2024c423084e 0x45c21e405b8162) (w 0x6d423c40bf8812 0x10aa085c4c5056a 0x2dc02d412385d6 0x64e224853280b7))) (q (q (w 0xcd429783190591 0x120448d42b7880e 0xb3c01482ae857f 0x14bc21880298592) (w 0x16542d9860d096e 0x1f2a157c2b70b92 0x1e643d185211206 0x21ec3138625040a)) (q (w 0xade289850d110e 0x17bc3d1897d0f0d 0x116401c84548587 0xb3e11f8886859b) (w 0xb4608b80b70d41 0x11c0ba81550fc9 0x1c22170c0b30bda 0xbd61e583cf0fba))))))) (q (q (q (q (q (q (w 0x22fc13a82cf0e11 0xbd4343813b10ce 0x76c01a82e102ce 0x76c2b283ec859f) (w 0x10742a982cc85c3 0xc0e054850c85eb 0x246a192c09f0715 0xeec1f886870242)) (q (w 0x1244a586a0864f 0x1c1c0548665064e 0xcbe1dd83fb09f6 0x1bfc20d83e51191) (w 0x32a197c3b5065e 0x106c4648331853e 0xcd61978385082e 0xe14091829f00b5))) (q (q (w 0x148c0c7846e8247 0x237c1df806d093a 0x45c12184390f42 0x6ac09180490d42) (w 0x1e643d185f70f96 0x189c312862f0f26 0xcd437f850d110e 0xa3438487010a26)) (q (w 0xcbc1c285010a0a 0x199438186f507f6 0x13ec38380a90a5a 0x1be449882ae8093) (w 0x91421c829b077e 0x1e8c2e285f70196 0x18bc28988870f42 0x143438487010c4a)))) (q (q (q (w 0xe142808505051a 0x2a41c387030dea 0x45c20484fb0e0e 0x18d437941238cca) (w 0x10243508135025e 0x1b52097c10d0872 0x7c097807d03b2 0x239415186550032)) (q (w 0x7e43d828d0582 0x1be405d829b0679 0x20fc00f8704825f 0xcea00fc7010a26) (w 0x1a840358077026a 0x1a1c09084390812 0x7c38483f30712 0xb0447282a30caa))) (q (q (w 0xeec01c8505025e 0x171431387990152 0x1bfc181862f0bee 0xa3427d87070cca) (w 0x7c091848c803f 0x48415b401f8dfe 0x1ae20484728073 0x7c1c283bb091a)) (q (w 0x1bfc181862f0bee 0x7e27d87070cca 0x7c1ec84331191 0xee404282f680ef) (w 0xcea051c0a30536 0xccc32a84530282 0x171416582c90082 0x28c37c850d0c5e))))) (q (q (q (q (w 0xe641468257054e 0x199400f8077070a 0x12427d87070152 0x7c1988384803f) (w 0x1bfc25583268093 0x7c024807787ca 0x13ec38380a90cca 0x2a403b8664803f)) (q (w 0xe2024c4fb0e0e 0x18bc2fb84390256 0x85c12340398a1a 0x1f2c0d5851700da) (w 0x165c2d685130a66 0x48e0a085a080ef 0xc92097c5650659 0xf14286418f8176))) (q (q (w 0xcec09781d98e0a 0x2a433287030dea 0x140438486870e02 0x1c1c00f8505031e) (w 0x1bd40ec412f89f6 0x1a1c38080a90e06 0x14140c785010e12 0x76600f84fb0e0e)) (q (w 0x20c10680c70a45 0x7642b284a708c2 0x8c054830d0922 0x144c02483ef0036) (w 0x36c01a85010e12 0x4bc332833b0272 0x13ec38382ef031e 0x24d2011c01f0102)))) (q (q (q (w 0xd5438286f9078a 0x8c38186f506b2 0x63c34385010e12 0x1c1c05485050e02) (w 0xe2011c01f09f6 0x1262808709079e 0x12ac05d83250d0e 0x199438180230dfe)) (q (w 0x7c27d87070152 0x20e28087088047 0x1c1c05484ab0091 0x126381866509f6) (w 0x7c024818f0d0d 0x2600480a48093 0x29620b841b1191 0x48c286846b0ca9))) (q (q (w 0x6c00a83230df2 0x2cc067839900aa 0x199408780350676 0x2404387070152) (w 0x13ec464848d01be 0x12437f80a5003e 0x159419d40098046 0x1bfc04980088037)) (q (w 0x4740bf40c78092 0x1142067c3630caa 0x163438280cf0036 0x1c242868631078a) (w 0x1c0406386f90a02 0x1bd400483d90a0a 0x1c1c05486650e06 0x29400f808709f6)))))) (q (q (q (q (q (w 0x2601180490dfe 0x2434382570649 0x8c02486ff014a 0xb3c3824009803e) (w 0xcec05f806b0682 0x1be405d89190812 0xe7c38380a9073a 0x241cd86ff0cca)) (q (w 0x2464490401b8d42 0x1a8400d84090caa 0xe7437c86650172 0x1c1c1cd86ff0152) (w 0x214a004c009073e 0x6e0e281d110ce 0x17b403a80470da9 0x3b443380cd00d2))) (q (q (w 0xbd200fc32501ea 0x8e004870b0736 0x1a84168801b003d 0x43401186ff022e) (w 0x17402d401f8cca 0x1bfc08b86a1003e 0x1a1c332810d0046 0x1bfc09486550242)) (q (w 0x7e332810d0046 0x8e34383cf0105 0xe141eb830106d1 0x1be4020858b010e) (w 0xccc19182a70cca 0xd5410540498caa 0xb3422881410092 0xe6c20e8553092a)))) (q (q (q (w 0xc405480090e16 0xa5c0514049803e 0x2ec1cc8325070a 0x12c4495405b873a) (w 0xd0424982530a82 0x1c0401885510e0a 0x1c2405488d30a0a 0xc4004870b0a02)) (q (w 0x16c37c80490dfe 0x14c00280dc80b7 0x1e403e802d064a 0x4ec03081db01c2) (w 0x10f449083330caa 0x24c431787050bee 0xb0401886650a1a 0x1bfc018801f0152))) (q (q (w 0x82421483fb0092 0x16004870b0842 0xe7414b83250709 0x82400286f90176) (w 0x12437f802300b6 0x161dd80090e16 0x199400284fb007d 0x1e4c3cc88e0800b)) (q (w 0x8e0db84c4803f 0x3f2024c29b0195 0x1e4c3df87010926 0x124c2bb884280a7) (w 0x16e3c987bf0522 0x20e1038195035d 0x5b423081cb0d95 0x8c23b40a38fa6))))) (q (q (q (q (w 0x2fe15e81728153 0x25e04b809d0511 0x31e33780010ce1 0x1bec33285f90d0d) (w 0x81445040cf8e12 0x1e1c0d587ca81b7 0x3d61f2843681bb 0x61207ec47d0a19)) (q (w 0x121406d410f8106 0x47624383c681b7 0xb8a091c18105e1 0x4ec00d412f8552) (w 0x5ce14183748037 0x7920bfc55b0611 0x11f41e241818096 0x1660888058830b))) (q (q (w 0x8aa03bc48b00ed 0x23ac3f541118912 0x80401a816d0a0e 0x22a4340418f929a) (w 0x19fc4b3836d031e 0x19fa0c7c2010002 0x1f4a0cac0011342 0xd40c7865f0212)) (q (w 0x120445741098402 0x63e100894d0cda 0xef20d7c5071299 0x197c05780b50d92) (w 0xf5c3e98681032a 0x4240c781af0fd6 0x42601a89670402 0xd20c7c8831155)))) (q (q (q (w 0x10440c741958146 0xef40258146831f 0x63c35180af016a 0x1f4c240823f0e22) (w 0x141c0ca87210e32 0x4244b380350002 0x460e78010832b 0x54c008885d02ed)) (q (w 0xd439187d30fde 0x259c08481950146 0xa1c01a4011806a 0x7fc311870a832b) (w 0x6560088035032a 0x22cc1ea821d0bc1 0x7fc33f865d0a26 0x3bc2d786a0835f))) (q (q (w 0x174410687970f46 0x1c2434380cf115a 0xddc36281af0cca 0xd4008836d0002) (w 0x15941d640cf832a 0xd433584b1019e 0x13a2067c1950a5a 0xd742b281d7054a)) (q (w 0x3be01a86470ade 0x42400880cf11e5 0x33e45e829c8023 0x334003c0070511) (w 0x4438a40cd81a2 0x20fa084c71f0e26 0x1cd436e41958a26 0x6de25884e0835f)))))))) (q (q (q (q (q (q (q (w 0x6bc22081d709c9 0x1d0441785650922 0x18940c287990f46 0x21ec286820d0c4e) (w 0x1cd4392873f0a26 0x6bc051818c835f 0xc4c08e418d8a0e 0x1f2c21a81ab0996)) (q (w 0xd8c0e441af910e 0x20dc1de87d2838b 0x152c2af80a88393 0xeac288816d0fa6) (w 0x1efc3c987bc8153 0x766025885683a3 0x76e0b682f90975 0x79631187f912d9))) (q (q (w 0x81648e81d703b5 0x28c38441e583ca 0x8040ff80350e42 0x5f2104c67f0efe) (w 0x94c0ee420b82b6 0x8240f286ee83bb 0x8243ec867f01c6 0x6c60b681b081c7)) (q (w 0x924230861701d1 0x127437487fa81d3 0x230a0f2c7990f26 0x1437d42098256) (w 0xa7c1c240058792 0x11dc19580a8842f 0x1c0423f86f90f8a 0x1b54031816d09f2)))) (q (q (q (w 0x2a638184fb0df6 0x157c1c385d90305 0x2a636a80a90e0a 0x8ae05481c70df9) (w 0x18d41ea857f0e1d 0x62c32a807f0d0e 0x13e437d87010926 0x142c01886f309f6)) (q (w 0x2a437e83a30cca 0x1fe3ec822b0e0a 0x1fe03f85d90df1 0x144c190884d0329) (w 0x21c02942438e02 0x1742be80ed0b7e 0x21840688497054e 0x4dc229833305ca))) (q (q (w 0x1be4380847f083e 0x1e1c209827281a3 0x1e8c2c7820f12d6 0x15f42df85bd0f32) (w 0xccc1728861054e 0x124c28986f50e06 0x1a1c06886a10482 0x195412183bb07aa)) (q (w 0x1be427c87010316 0x1c1400486fb0cca 0x2a437e83a30456 0x142c01886f30fb2) (w 0x4de03f854b0e16 0x14c3d7808703c1 0x1be4380847f0f32 0x14c324826080a7))))) (q (q (q (q (w 0x114c1fd80a500c2 0x4f43508241026e 0xeec1ea868701a2 0x62c36a86550486) (w 0x1bcc37c84f90e02 0xe8c332850b0062 0x1f64289822b0e0a 0x152c38580090df6)) (q (w 0x2605486fd00fe 0x8ac38282c10565 0x1fc2a580a90dfa 0xccc15840098012) (w 0x186025829880a7 0x1fe08d84090c31 0x142c01889870de5 0x1f62052c0090dfe))) (q (q (w 0x1600486ff000a 0x2e4350824100fd 0x14442a4870b0a26 0xc437980090dfe) (w 0x1c143ec80050a16 0x2437f87d90476 0x1427c8701014a 0x1b543e3845b0df2)) (q (w 0x82416f8052800b 0xa3428580310de6 0x13ec37d83c90daa 0x14e00486ff0fb2) (w 0x1bf4004812d0dfd 0x8f4269407f800a 0x6f427c87010926 0x1fc0268655068e)))) (q (q (q (w 0x14c2f785f50af6 0x1bcc3ec80090dfe 0x13636a850b0062 0x1c0428984031229) (w 0x4ac49d84f90e16 0xf2428580310de6 0x18c00486ff0fb2 0x1437e84fb0df6)) (q (w 0x13438287030daa 0x13e423286fa809b 0x7e2026c04d09f6 0x19ac0b685690a72) (w 0x1f6436a851d0a22 0x14e004850b0062 0x100c1be87c11211 0x1bec38583c906da))) (q (q (w 0x4ac3ec84fb1276 0x1bfc28580310de6 0x13400286fd0012 0xc7a002c66500a6) (w 0x1b52026c4050c0e 0x52c36a4053855a 0x17ea029c00500a6 0x2d405785ed02aa)) (q (w 0x1c2c36a816d1286 0x1994095836d0722 0x9541e4804d0d42 0x14c1d286fd0582) (w 0x2437f87d9000a 0x257c28580310de6 0x1f4c01a40058daa 0x41a018c23f0013)))))) (q (q (q (q (q (w 0x1e5418a802b058a 0x944004402b81f6 0xac029c6a1009b 0x164c40885f7087a) (w 0x221c327864b0c9a 0xefc1e680310a66 0x80437984030a26 0x1438381330e12)) (q (w 0xb0c01a402b8e06 0x4cc384802b0872 0x45c029402b8806 0x1c1c10086f30056) (w 0x1b3a015c70b000a 0x3ba029c5650272 0x1c1c286833b0a0a 0xfa031c16d000a))) (q (q (w 0x1e2c350403f800a 0x18943d1803f0346 0x4cc384816d00c6 0x1438380110df6) (w 0xfe37f86d50e0a 0xac01f84c70759 0x17f2015c6d50e16 0x14142403f8822)) (q (w 0x1b4405d85ec80c7 0xcec0b681d70166 0x1c1c01586fd075a 0x1633286d5000a) (w 0xb4c028801902bd 0x5dc2f981cd032e 0x1f1401b894302ae 0x188c379402b82da)))) (q (q (q (w 0x1636a800500c6 0xf3421a82fb0a41 0x18e025820a806f 0x154c485802503b9) (w 0x296400803480ff 0x1d4a054c35d019d 0x6c4ad40cf8796 0x7ec002401b90ce)) (q (w 0x7e4015824c81a3 0xf9410b402b82da 0x3ee3ef876481df 0x1d02083c4fd0009) (w 0x1b6c3be411b8fbe 0x1bac47c86230d2e 0xf241bf87f10c82 0x24400080e306da))) (q (q (w 0xe941d4875b0e9e 0x4b63b2867b0a22 0x10243ad80b90d61 0x72c17e41378806) (w 0x229c106823f04ea 0xf2404885130f36 0x1d6a09ec4fb0e9e 0x45c35880b90f62)) (q (w 0x2441e48137027a 0x15343be84fb0e9e 0x4b437585590ef6 0x1d0433d811b0eca) (w 0x6cc0cc411b820e 0x43c16c88070fea 0x144413e827f040e 0x46c01a856103ae))))) (q (q (q (q (w 0x1a9c40d8746821f 0x20d405c80e10d1a 0xc6c27b87450ac2 0x46c36e842f0ac2) (w 0x1b72070c107021e 0x1cec30d83a30306 0x38608d80e1021e 0x1ce43a384110555)) (q (w 0x4e40e388d30d4e 0x13ec39b8511088a 0x212c3a3410f8ac2 0xc6c05c86a711fa) (w 0x1cdc1ea810f0e76 0x1444086821d09f6 0x13dc3a2410f8ac2 0x1024453410f821e))) (q (q (w 0x236413b8747047e 0xf2427c812310ce 0x75c0f187370122 0x13dc3a2873b0ac2) (w 0x4fc09886a709f6 0x1b74086810f0d1a 0x100c060410f81c2 0xd42b0840e8237)) (q (w 0x23dc30c410f821e 0x1a04201851308ae 0x31c07183c9109e 0xbcc339866f0ce2) (w 0x4343ef81d7123e 0xf241c040c78ac2 0x19b406386628247 0x31e08380e1021e)))) (q (q (q (w 0x46c3be86230dd5 0x43404880010ef6 0x43c27d874e821f 0x14063867b01c2) (w 0x31c3a080fb09fa 0xbcc13787d281f7 0x38407d875b0dd6 0x1092063c0c70e82)) (q (w 0x2c414483711176 0x1f52058c39d016e 0x28c00240b787ca 0x1de41e986eb01c3) (w 0x28c49940c7818e 0x43e0ff800481f7 0x2ec08dc0b30511 0x4de02581b0825b))) (q (q (w 0x18c03081d9095d 0x159401a81d7044a 0xad404d406186ba 0x52e10e865c827b) (w 0x57e01383a100c1 0x1b7a07fc1d301fd 0x19c20c5c6e10022 0x62a0cbc66f0022)) (q (w 0x10b209bc15f026e 0x3d41f28053015a 0x159417582ef026e 0xe9c030405382be) (w 0x443aa4061804e 0x18c25740ad8ebe 0x9c0eb822503b2 0x14c030818b0aca))))))) (q (q (q (q (q (q (w 0x1a3a029c0c702be 0xa92030c6910022 0x894051850502da 0x18e2b2803503ae) (w 0x144c29888690c9d 0xec04380ad047e 0x1ffc0fa88d90fa2 0x38c0eb819d0342)) (q (w 0x207c0868565004e 0x3d428384ae81eb 0x18c0cb81ff000a 0x75c4b282250962) (w 0x31c2b28027006a 0x32c14582da80c7 0xe84065c0bb0166 0x14c063806306ba))) (q (q (w 0x2ec05982ec80c7 0x2de1d380b681eb 0x2dc07f82fd0315 0x62a040c5650102) (w 0xbc15c81b1074e 0x18c07a808105da 0x43a017c0c700a6 0x18e33680538a12)) (q (w 0x18a040c6c50db9 0xf540c64063805e 0x31c2b28080816f 0x2dc3a34081805e) (w 0x141c4c2873d11b2 0x75c08780270e8a 0x19b4040868d0dba 0x18c39b80c70aca)))) (q (q (q (w 0x145c0d7402f805e 0x17dc31287a30812 0x1e6441781910c5e 0x2061e4850d0c4e) (w 0x1205bc87100d9 0x14c39b40f58a12 0x8fc28986190792 0x9443538409022e)) (q (w 0x12029c2530e8e 0x1d140ff80ff8a06 0x1f4c36e405380a6 0xbc39d866d00a6) (w 0x138c1b0814480a7 0xd407b81d704ea 0x6ac2c285ab048e 0x87c1098491047e))) (q (q (w 0x18642588487041a 0x994488879b0f3e 0x43e09080df0a26 0x31c08780a305cd) (w 0x14b40028053005e 0x4de29682e6821f 0x2e42b6822f0d21 0x1e1405986a482bf)) (q (w 0x17ac34180bb045e 0x57c09886908317 0x4dc0eb818b0172 0x14b406384090806) (w 0x57e1178400826f 0x1e7c30c81ab01b5 0x144c08b88fd1222 0x63628380048317))))) (q (q (q (q (w 0x9440af88811171 0x1a7c48984f50d0a 0x43c09b818b01c2 0x43e00280c704ca) (w 0xf2428480a30dbd 0x1bba087c005021e 0x43e002810f0146 0x197a09bc0a30cc5)) (q (w 0x4dc002415f8172 0xf241e7868e826f 0x43e08781368317 0xbc08780a30dc5) (w 0x22f413b410f800a 0x5141b084e6826f 0x154424d88d50206 0x6d411188b9045e))) (q (q (w 0x13d40b386f109ea 0x1bc2081c22d0fca 0x154409b40a38146 0x43c08180a304a6) (w 0x14029802f018e 0x11e2051c0050a06 0x5fc0d8816d05aa 0x14e0638053006a)) (q (w 0x1d5a081c15b0069 0x4942f9410f8002 0xbe419582d7060e 0x4960b687c508ee) (w 0xcac28885390045 0x7e43e28477024a 0x14e4288412582da 0xcac1568023072a)))) (q (q (q (w 0x5b40fc87c508ee 0x21341fe4023824a 0x124c23f81b8824b 0xa9c1fd8398828b) (w 0xd20adc3d10496 0x4fc03f40238046 0xf54092870e80ff 0x4c432e41258926)) (q (w 0x10fc20283cf0cbe 0x1c5a0bfc10d087a 0x8c3718471040a 0xab401a4191820e) (w 0x66630d88b50746 0x5920c8c1910046 0xb5c0e785f30392 0x11e40ed84bb056a))) (q (q (w 0x13f427c816d0a22 0x69c38a41a38046 0xf240fd80910e46 0x39c32287ce834f) (w 0x7ec04887230e2a 0x68e0d1803481cf 0x2fc26d86d10515 0x64401182390f8a)) (q (w 0x21740c180b30346 0x68c2b082c10dae 0x5bc04d41af8046 0xad405980bb0b96) (w 0x68c2b08191074a 0x69c083416f8046 0x155439081910a92 0x1c4c01181a30ac2)))))) (q (q (q (q (q (w 0x15840d7871102de 0x4720b7c0230346 0x13ec0b7411d8632 0x8c0d185610cce) (w 0x60e0c186e082df 0x1435c81fb02bd 0x60c0b7819109fa 0x60e05c86a882bf)) (q (w 0x5ba068c4fd01a1 0xe1c15641a783f6 0x41c0d3866302be 0x1a3c04e85c682bf) (w 0x1e8c3e78670834f 0x8541e485250c6e 0x13f4002816f0a26 0x32c27d866f0962))) (q (q (w 0x143c0c8823909b2 0x38c011815f0346 0x6be01181a30aaa 0x38c15381e70ce1) (w 0x19bc0d7813d0136 0x143c27d815f0aaa 0x8e426c84fd000a 0x4f60d180230322)) (q (w 0xd0c07180e702c1 0x1425884d9027a 0x13f427d850f0472 0x15540c8816f02be) (w 0x8c0d185490ac2 0x39c068872281cf 0x8c0d185610a92 0x68c2a480e70d02)))) (q (q (q (w 0x1e642ea40238046 0x1942068c4930f26 0x86c05b40e78616 0x16c1bd81ee816f) (w 0x34623f849301a2 0x7a087c10f0e91 0x51200fc4930522 0x18f4302846709e2)) (q (w 0x5160a7809a827b 0xf74003c00b000d 0x1a005c3eb0f6e 0x4f40ca4007801a) (w 0xbfc164400d8926 0x4f630a85bf066e 0x334076805d06d1 0x83444540cd8006))) (q (q (w 0x1e4c00f805b12a6 0x3202dc47f0522 0x492006c29108fe 0xd5400340ed88fe) (w 0x53e1178004824b 0x21ea03ac06f00e9 0x512040c3c90102 0x156c03240938126)) (q (w 0x5160a9800480cb 0x120a9c15d0009 0x274002415d83ea 0x5660ac8004813b) (w 0x120afc1e302c9 0x222400241618452 0x5be46d800482cb 0x12007c00f0009))))) (q (q (q (q (w 0x314002419190a2 0x68e4c28004818b 0x120d7c3050009 0x207c00241b3891e) (w 0x6e60f1833a836b 0x120dec1e30549 0x10640024097812e 0x3ee07d80048393)) (q (w 0x120d3c1a70009 0x8c3a8400580b6 0x444149825c80b7 0x189c3c987bf08fa) (w 0x12cc29984eb0f22 0x18943d18535096a 0xd402b80e08223 0x2da070c50b00af))) (q (q (w 0x124c188851509a2 0x1e8c31387990a26 0x1174316857b0c4a 0xf841f88006839b) (w 0x766011875c83a7 0x1cac43083490249 0x7fc3e441258742 0x76e1c382c101ea)) (q (w 0x76c39882b50249 0x49605984fb0176 0x1a063c0c70e39 0x4941f283d900aa) (w 0x51c0698164800f 0x2bc05a825b077a 0x38a02ac16d0fa6 0x6e438f40d38002)))) (q (q (q (w 0x6e607a81258046 0x51c240809b0e21 0x1c6405d83970726 0xfec443818d0166) (w 0x1c8204dc0230e3e 0x25f404d814781fe 0x10743918359024a 0x26e20d84170e36)) (q (w 0x120c388810b11b9 0x42e38e80230e3e 0x9820edc2b50fd9 0x143431287a312fa) (w 0x106c1fd809b0216 0x8c38f841d0e46 0x7fc0c6409b8dae 0x49400281468217))) (q (q (w 0x1434313810b0e32 0x1c740dc87130906 0xe62002c0230e3e 0x1438882b50742) (w 0x87444c40058136 0x18603086988217 0xd2092c6bd1281 0x12c01a414783ae)) (q (w 0xd20ebc46d0373 0x102418741d583aa 0x102c20982e883bb 0x78e20b859883c3) (w 0x5220f3c1590069 0x250c0fe8145039e 0x14a40c686750e5a 0x8640fe86270f32))))))))) (q (q (q (q (q (q (q (q (w 0x86413d414987aa 0x1540b5865e83df 0x441b686730792 0x3d4337405581a6) (w 0x7f401a805502d7 0x5942f941f58cce 0x2ec05985cf02b2 0x7f401a81f50986)) (q (w 0x52432e41f58cce 0x12c080850d02c2 0x21ec42486810cda 0x56410688090ffa) (w 0x70c0bb404b83fa 0xf5432e816102ce 0x12e0fe81590096 0x19d424080950cd9))) (q (q (w 0x173c02581f4812b 0x130c05980350176 0x56404a88c70cce 0x130c05d80b30b9e) (w 0x199c0fe803500aa 0x199c0fe816b0cea 0x12e33381fd031a 0xae025802b0069)) (q (w 0x1fac07f81ef0cfd 0x199c0fe81af0056 0xae043866f0096 0x39a02ac18d0fd5) (w 0x7c0ba8615008e 0x19fc336820d0106 0x56407f85fb02ba 0x19ec3e9816d025a)))) (q (q (q (w 0x2ec015818d0cea 0xd433789670986 0x199c0fe804b00aa 0x7e33381fd01ea) (w 0x3fa015c0230cf9 0x1e8c0ee83ff0222 0x19bc02ac0fd0c4a 0x156c33e867b0a02)) (q (w 0x8fc33b86690ab2 0x1a0401386730812 0x19d4128865f04a6 0x15433d409589fe) (w 0x19d420486770cd2 0xafa02ac0270ce6 0x19402983bb01f2 0x19cc2048055098e))) (q (q (w 0x19d43378681004e 0x13fc04a85010056 0x93c129823f1162 0x14e128865f08c2) (w 0xe141ec84330cf1 0x3a400e801901de 0xd41cd82490c2e 0x2cc05d81f70b9e)) (q (w 0x3d4362814a8033 0x16a403187af006a 0x192432587990fee 0x8fc00c86711156) (w 0x19d428982510cbe 0x14c33f82530d02 0x5b40de84e88033 0x221c0bf87eb0666))))) (q (q (q (q (w 0x21dc3c3864d0bee 0x1b3202ac79d0cba 0x12040b6866d0166 0x15433888870cea) (w 0x1024124861701ea 0x94432f80190ce6 0x1a04029867f047e 0x8c33e803504a6)) (q (w 0x112c0cd84428033 0x1e740b6865d0d9a 0x3f42b380a30cc6 0x16a4336867f085e) (w 0x15633a86810cfa 0x19cc2b2896d0069 0x192c3fb802300aa 0x19fc34084111156))) (q (q (w 0x3bc25481a480ab 0x4b40aa801d0026 0x159401a839b02da 0x19d424088210ce6) (w 0x136416d40138cfe 0xad42b381f7099a 0x19b4003839d0092 0x19c4011867d0026)) (q (w 0x9a4136826f00aa 0x1184127823f0032 0x94432f82530d02 0x1942009c50500a6) (w 0x46443381a500be 0xd430c865d02ae 0x144c45c84a30f3a 0x6633783c90812)))) (q (q (q (w 0x63400c824d0069 0x197c029867f0026 0x1184129868104a2 0x6611f824f0492) (w 0xd41d081810259 0x74263802e803b 0xb0427c867d032e 0x29c085865c803b)) (q (w 0x144c29886490f32 0x159445c84a3036e 0x1a04029818d0cfe 0x8fc124846104a6) (w 0x6433980130cde 0x187c1bc85248093 0x16cc0ef82110052 0x172403684cb03e6))) (q (q (w 0x25ac29880b70b2e 0x1e643d185c504d6 0x18bc209840b0f7e 0x24d444386270c4a) (w 0x44024867b0906 0x94432f86770cd2 0x19fc3378513030e 0x19cc00e866d08be)) (q (w 0x14c009818d0032 0x8fc23082530d02 0x42c0e440198056 0x189c3cc80a70cba) (w 0x131c01784810a1a 0x734313401d8cde 0x14c425881da8093 0x12428640558a26)))))) (q (q (q (q (q (w 0x152024c6770cd2 0x20fc33686370f46 0x6cc0d783d50392 0xd428981450176) (w 0x7433d87eb0092 0x8c33e80110ce2 0x7633a866f0a26 0x144c41f89050c6d)) (q (w 0x44c41a865c8093 0x10242b08619021a 0x1b0c0d840558cf6 0x186433184810232) (w 0x12402a867d0102 0x7433984090792 0x4c33780190cea 0x197c029867f0a26))) (q (q (w 0x93c12884610d02 0x7c009c23f04a6 0x62c067869a8033 0x1260be8034803b) (w 0xd2029c1450069 0x5e401a40558346 0x18e046827a80bf 0x1740b2810501d5)) (q (w 0x236100801e8103 0x41c33e409584ca 0x2dc095898c816f 0x2c06640cf812a) (w 0x7141a8835b06be 0x1a404e805d00f6 0x2bc05a81ad0512 0x202005c25f03f2)))) (q (q (q (w 0x8c4bf4069813a 0x2e005816100d2 0x8c35981150cf9 0x25408680cf0016) (w 0x1a604a80b68017 0x1a409380230cad 0x19f2005c0950016 0x2540118699023e)) (q (w 0x3c0d3400b8016 0x1a62b280a4801f 0x9203dc90901a5 0x30406940258276) (w 0x28605080d28103 0x34a052c48503d9 0x4d400d40b78246 0x3060e580348037))) (q (q (w 0xd2066c1cf0069 0x11c01a40cf82aa 0x10e0218034808f 0xd2073c1770069) (w 0x944034403582f6 0x5c08d40698272 0x1fbc067805e81d3 0x33c23040eb8372)) (q (w 0x78a067c05f03f2 0xf7c31040f98836 0x1e2080c7430cae 0xb1a016c07d005a) (w 0x41e31281058d56 0x57a081c10301cd 0xd402f80c1019e 0x33407340cf8d56))))) (q (q (q (q (w 0x42e0118766819b 0x20e0fc808301cd 0x2aa086c253026d 0x9c3894111829a) (w 0xc02380748227 0x1d60ff801e8007 0x1d6a06ac0d50e25 0x4564b383c9024a)) (q (w 0x219a007c00f02b9 0x436129810d10f2 0x1a4c031c21900c5 0x1c7424180d48233) (w 0x1433340d58e22 0x153c20e88fe823f 0x1d637b80748247 0xd2068c29101a1))) (q (q (w 0x256433f40358182 0x1c62092c07501fe 0x49e046871102b6 0x1a5a08cc1190e2d) (w 0x464093871d00c6 0xa243f7801902a6 0x2cc05d81f90bfe 0x1d41d886ab031a)) (q (w 0xa22031c50b024a 0x2cc05d81f901d6 0x89a031c0630d56 0x18e03180eb8972) (w 0x135208cc08d0e2d 0x452092c06301a6 0x3540c6800b0bfe 0x57402280bc81ab)))) (q (q (q (w 0x98c029808300be 0x35435581f90fde 0x4640318075024a 0x12022c6f701d6) (w 0x1aac0fc80190402 0x130c0844005808a 0x44002850b00c7 0x48c0314005808a)) (q (w 0x114008850b000a 0x99425f80058dee 0x11437b8712808b 0x11c1444005800a) (w 0x3a407340438086 0x2ec0a386ab0d76 0x18e0fd802a808b 0x208a03ac4091045))) (q (q (w 0xf2439040d58482 0x205a074c7130e2e 0x19ba020c2910082 0x1aac08840eb8fe6) (w 0x17c401d81d503a2 0x10421e88170cae 0x1de414a83410522 0x2cc0eb40418ede)) (q (w 0x4463a180cf819e 0x45c020c0910082 0x13fc03a80b90d66 0x1d9c28087510cfa) (w 0x1d603180230e3e 0x19411b814700cd 0x1a641dd807508d2 0x1d9c28087510796))))))) (q (q (q (q (q (q (w 0x19603180230e3e 0x1e04033c6f70e3d 0x196011806300ca 0x206404482a70541) (w 0x124c3a183df052a 0xd1c282876f019e 0x1acc32b8409022e 0x18c38f80b9004a)) (q (w 0xf3c34c83c90ea2 0x19f42b3877f0ef2 0x14b4011876700ca 0x174023801a80eb) (w 0x35a00dc13104f2 0x2463a1865707be 0x51c06bc6ab0285 0x18c38f811590c6))) (q (q (w 0x4961ce83708247 0x1d6011812300e9 0xc5c14a80730201 0x6c20a8743063a) (w 0x1dd41c380f70162 0x1ce28287790e5e 0x75402e80030a81 0x54406140038276)) (q (w 0x187430a858d0f26 0x94c45184ce8163 0x30c0f587ae81ef 0x2c42c6879909d6) (w 0xf7c07b861d0c2a 0xb04282876f0926 0x19f414a82530006 0x222001c5050ef2)))) (q (q (q (w 0x1cc32b81291146 0x1e0421482590036 0x1d0c14a87790682 0xa00dc505024a) (w 0x4943a1834107f6 0x19f435981170ef2 0x6fc03880908007 0x15cc036859f05fe)) (q (w 0x21c426b81a90312 0x17d43c987990af6 0xc044843d0be2 0x1c7c00d86b3022e) (w 0x19f4397877500c6 0x1d43c083bf079a 0x1de41a0876f0926 0x14140928743052a))) (q (q (w 0xf243a883cf0d32 0x8c3b380650efe 0x432001c12d0776 0x18c38f80030aa2) (w 0x1943bf83cf0d32 0x8c03a87810ece 0x6e0b188668007 0x1c431809f03d2)) (q (w 0x40a032c13f0736 0x11dc15d8289060e 0x1aac25080bf0166 0x1f4199802880e3) (w 0x1d42014c05d008e 0x1dfc34c83d50a0a 0xc031871f004e 0x54077859880bb))))) (q (q (q (q (w 0x30406c80ab0772 0x10cc0fc84610492 0x218c05980210d56 0x1d4405c839b0776) (w 0x9c3bf869907aa 0x8600180630e3e 0x118400a80c10155 0xa240a681f901de)) (q (w 0x70405981f10176 0x841fd80f90d56 0x190c31b85810f46 0xe6c02e876f0f5e) (w 0xf54045821d0ea2 0x1de43c085130d32 0x18c38f80270efe 0x218a02ec67d0006))) (q (q (w 0x195c2d981d50052 0x16fc09e817110de 0xe1c14a829101a2 0x1d4409f872f0eea) (w 0x1dbc24983bb00ca 0x18c38f80270efe 0x1c7c03881110ef2 0xc33e805d00c6)) (q (w 0x18c432871e8053 0x82014c0290006 0x18c38f8003014e 0x1aac3f240218052) (w 0x51c2b284e9094e 0x3e41ac80630e3e 0x8c00180290042 0x102403880408007)))) (q (q (q (w 0x2e435981170a5a 0xa637b87808043 0x19f428087510042 0x124c3cf40218ece) (w 0x1c428984090ede 0xc37b87790f02 0x1dfc05c86b3022e 0x1143b3867d0042)) (q (w 0x162010c67d01e2 0xd1426784b50966 0x1aec05980428083 0x1dd4020865703aa) (w 0x18fc2bd87430e5e 0x19f404580b90d66 0x124c29486430b22 0x9c3bf821d0ef2))) (q (q (w 0xa5401480030042 0x1a643a185050ede 0x1dbc37b80708053 0x1dfc34c877901da) (w 0xa43a88021004e 0x192014c7430cfa 0x106014802107ce 0x1e0400680710edd)) (q (w 0x84013877f0006 0x1043a887430ef2 0x1c7c014807f0e3e 0x219401040038042) (w 0x3403880ce801b 0x1c7c08a80030e3e 0x1e403782e08007 0x11840cf81a1005a)))))) (q (q (q (q (q (w 0x504345827d04a2 0xa006c56506c6 0xad404940038fae 0xe01180028043) (w 0x392014c63b0705 0x7ec38f86ab02c6 0x7ec38f86f70cfa 0x5c144402d8cfa)) (q (w 0x1aac35d80b501ce 0x1c7c01680af028e 0x5cc40981928083 0x165c2e4808f0c22) (w 0x161c2f780370186 0x8c409782210c6e 0x1aec3c0803b0a26 0x1cbc0a386ab0dee))) (q (q (w 0x1c7c01684c70eea 0x1acc202867d022e 0x4cc3bf87430082 0x3ca01dc0030eba) (w 0x219c23080850336 0x58c0fc809903a6 0x2dc40d87510d32 0x39c3c081b908da)) (q (w 0x1aac23d86bb0066 0xb40a381330efe 0x45c001875d0e3e 0xec02086b30cfa) (w 0x39c00b81688067 0x51c35586bb001a 0x1c7c0198767005a 0xee1b68526802f)))) (q (q (q (w 0x1414073819d02bd 0xec3a886ab01ae 0x1e04013877f0a26 0x1244001875d0152) (w 0x159400b8147044a 0xb438f80330ece 0xc36386988007 0x15940a384e7097a)) (q (w 0x1d9c016871f06ba 0x19f40fd80170066 0x5e08285ee8007 0x43a001c0230005) (w 0xa000c0010226 0x4c0fc402d83fe 0xb435586670067 0x22001c00303fa))) (q (q (w 0x1aac01940098032 0xe8404d83988033 0x143aa402d856a 0xee02b87148067) (w 0x1c52020c02f0e21 0x38438a402d805a 0x15e001818c8087 0x62c1e7814f001d)) (q (w 0xc0a9400f8006 0x176001815c80b3 0x3fa031c0030405 0xc07a40658006) (w 0x1c6001898e80df 0x582039c0030fc1 0xc0b240758006 0x1f6001816e80f3))))) (q (q (q (q (w 0x31203fc0030321 0xc0da40858006 0x22e00180da8113 0x72201cc0030071) (w 0xc07d408f8006 0x24e00180a28123 0x27204bc003012d 0xc0f340998006)) (q (w 0x2e001800a8137 0x152029c00300a5 0xcc3a840038006 0x1d74002875e8067) (w 0x27600280ac80ab 0x7e132801f0cf9 0x27e4c486e70d31 0x1d42051c4c30eb9))) (q (q (w 0x2a60378713011a 0x22a051c0a30e29 0x194c31487770356 0x1c8408b840911fa) (w 0x2e403286a301d2 0x22e38b837701be 0x2302018c0310819 0x22c34480310812)) (q (w 0x2a404687170cce 0x10241e487768063 0x194359877f0482 0x1c7c3b3800b0172) (w 0xc605180a90062 0x22e144809b00b9 0x22a051c06f0cdd 0x26c08d408b812e)))) (q (q (q (w 0x120404940a98176 0x1ac01c887d015b 0x102405d80a9001e 0x60c02b874d0e96) (w 0xc4051807d00de 0x3c0378748801f 0x2a404b805c801f 0x1ad201cc01b0176)) (q (w 0x17dc03586af032a 0x15c313862f0f32 0x28c048850c8147 0xe400e8093098e) (w 0x28e02b801906ee 0x15c357807f0d69 0xa3c10f80a4815f 0x14842928931048a))) (q (q (w 0x103414088cb0a26 0x1a543b887bf0f32 0x102403582bf0be2 0xe400e80af022e) (w 0x15c00c83770146 0x61407e401980ca 0x3c05c8018803b 0x7404940198062)) (q (w 0x1da404b8693011e 0xc054806500ba 0x1d8439487630176 0x15c00780310032) (w 0x3c0708030801f 0x124c0228778801f 0x45c20487510c52 0x1dbc33e882300de)))))))) (q (q (q (q (q (q (w 0x1d7402b87670efe 0x8c0328031001e 0x2c2f7807a801f 0x15c201874b020a) (w 0x26004867c8033 0x3c00ec0d300f9 0x96c02980cc8063 0x28435186ab03f2)) (q (w 0x80438e806f0e26 0x242201cc00f0012 0x4ac0378751002e 0x2401880390e3e) (w 0x26011800f0806 0x24a00bc06501c5 0x2b44b340318582 0x15c33e86750cde))) (q (q (w 0x1ae09080808073 0x2840fc82510c1d 0x15c3a586ab12ce 0x1ec08385a880f7) (w 0xc601880930806 0x1ae34c898900d5 0x6c09881470ad9 0x1d4405086b300d6)) (q (w 0x1bc01c80310ef2 0x8c004800f0806 0x6e08380fc8013 0x792018c0570ce9) (w 0xdc0368077007e 0x121c46282710a2e 0x1e5c3d185f70356 0xc4444382350f32)))) (q (q (q (w 0x11f431386250c5e 0x1474201823301fa 0xde02b84930a26 0x6602b80190e31) (w 0x18a200dc4030035 0x6c38f87510016 0x1bc20180190926 0x8c004800f002e)) (q (w 0x34c00d874a802f 0x3c069805b00ae 0xaa00cc06f0012 0x3ac16e8087010a) (w 0x15c28e86750cde 0x1d2c04889668037 0xca2015c0570ede 0x1d4434c8629004a))) (q (q (w 0xac249803707f2 0x131c201852d0ace 0x6400d85130a3a 0x3c004801700de) (w 0x24c08c40098046 0x1d243b089670902 0x15c004800f00de 0x259a00bc0090216)) (q (w 0x5c085801988fa 0x243b0806f0e92 0x1dba004c057001e 0x11438c400f838e) (w 0xc43ac876d0402 0x243ac800f00ae 0x1d2a007c0570eda 0x3c004801100de))))) (q (q (q (q (w 0x6643b7400f80ae 0x15c004876d001e 0xe8401080ca801f 0x1bc389401786ba) (w 0x8604b86968037 0x1d2012c0170011 0x26c04c805d11de 0x24053808d10c6)) (q (w 0x26c041805c8057 0x25c42e80b30512 0x24053802b0176 0x994025867c8057) (w 0x51c00182768063 0x19f402580130aca 0x19439040138012 0x23c0168040806f))) (q (q (w 0x24344801b006e 0x6e0228201001e 0x1f3438780170e85 0x8641ea85250c7a) (w 0x1a6438f806f0ea2 0x5e00480710a26 0x165c064836f0765 0xcfc19c85d103c2)) (q (w 0x26241ea80290706 0x169c32b83df0522 0x504039805b0b4a 0x224037802500c6) (w 0x1c4289801704ca 0x1dd439786b30d32 0x3c01580130036 0xea009c0b90012)))) (q (q (q (w 0x4c00dc75d0986 0xf2009c0090332 0xd742b28147056a 0x19b402580070742) (w 0x1e240800900ae 0x1c10080250081 0x4c004800f0902 0x1743558082800f)) (q (w 0x2ec43180970136 0x12403c80508027 0x2a40018025001a 0x2405d8017028e) (w 0x3c003867d0026 0x6a003c009038e 0x172003c0070046 0x1d3c001808f0042))) (q (q (w 0x1bc05480bb0ef6 0x80438e80c7004e 0x1d6c004800f0cf6 0x8c3bc400d800e) (w 0x472003c007001a 0x16bc1c7830f01ba 0x792006c0070822 0x363c7800d09e2)) (q (w 0x25c02e809b12fd 0x21e403a4013816a 0x1644bf40138026 0x3a009c01304b6) (w 0x1aca006c007001a 0xdb404f88a90026 0xc4100875101a6 0x240cc800700de)))))) (q (q (q (w 0x189c240800c8027 0x16a431287a30f2e 0x4401786a9001e 0x249a006c0070012) (w 0x343a886b31312 0x38c053806900c2 0x10bc03780010212 0x4c0048007070e)) (q (w 0x1d3a000c0090332 0x243bc801100de 0x60118001000e 0x1c2003c023003d) (w 0x1a62006c0070402 0x3e10682190116 0x6ec32b80470155 0x190c2d882670932))) (q (w 0x218c04d800f118a 0x2c05d86ab0166 0x80400080d50ede 0x340ec802300ae) (w 0x3c0070402 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1040496),(1,1581245),(2,17114497145),(3,8523530305),(4,1835135),(8,123703179010133),(12,544997684097507413),(14,1015895),(17,249),(25,136353669955668),(26,106114483273864),(33,117655865049152),(38,1581215),(39,135),(41,1417381),(42,1117010369560166486),(43,229),(46,12617810068),(47,11141415048),(50,253),(51,140204376522816),(55,213),(60,12617588869),(63,4612231009514147192905),(65,12684935332),(73,106110993170504),(74,991297),(77,1351813),(78,1013427578130645113),(84,1761445),(94,117658348593286),(114,139654084280486),(130,227057674731607),(132,9150598488138068787264),(143,1080987620057022528),(150,1761412),(199,4686035992510107992095),(236,14362280022),(793,8855464092651978825812),(853,167),(1010,12953419942),(1015,17114325164),(1099,7822131125819338842196),(1161,1433759)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2720983 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (w 0x1f9401a80150259 0x2a4001805d0d56 0x4263811e8007 0x2e0018009000e) (w 0x2c0ec80070086 0x4140268896800f 0x424319850d0c4a 0x142c008809500de)) (q (w 0xe1c00084c70012 0x1a004c057000e 0x63c003400b803a 0x8fc03787510016) (w 0x1e00486ab03f2 0x1c359891301c9 0x4263852d0d56 0x1e2000c0230012))) (q (q (w 0x1aac04d805f0106 0x13c05e4007825a 0x14c131800700ba 0x1aac0fc87810fde) (w 0x14c0418001012a 0x1e0435581f90fde 0x1e0118001012a 0x26000806f0065)) (q (w 0x1dcc00c800300a9 0x1c8c3c0800906ee 0x2e02b8001000e 0x24c032807f0f05) (w 0x1c8c3b987810016 0x15c0008009000e 0x1dac001809c8017 0x1e0400483770016)))) (q (w 0x600080070e46 0x241bb800500cd 0x1180070002 0x0) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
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
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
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
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h28 h44 h58 h59 h64 h75 h76 h81 h91 h115 h116 h122 h123
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2720983 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u28 Z1413 28),Z2387,Z3775⟩,⟨(R u75 (R u65 Z434 65) 75),(R u37 (R u1 Z1666 1) 37),Z2661,(R Z3939 u76 76)⟩,⟨(R u75 Z756 75),(R u101 Z1932 101),(R u122 (R u121 Z2978 121) 122),Z4042⟩,⟨(R u85 Z1060 85),(R (R Z2141 u44 44) u58 58),Z3339,Z4166⟩⟩,⟨⟨(R u65 Z69 65),Z1521,Z2420,Z3840⟩,⟨Z504,Z1759,Z2778,Z3964⟩,⟨Z790,Z1983,(R (R Z3179 u58 58) u64 64),Z4077⟩,⟨(R u85 Z1111 85),Z2254,Z3570,(R u85 Z1111 85)⟩⟩,⟨⟨Z159,Z1563,Z2464,Z3878⟩,⟨(R u28 Z582 28),Z1818,(R u115 Z2850 115),Z3993⟩,⟨Z823,Z2028,(R (R Z3263 u123 123) u125 125),Z4110⟩,⟨Z1213,Z2335,Z3654,Z1213⟩⟩,⟨⟨Z288,(R u91 Z1597 91),Z2551,(R Z3920 u76 76)⟩,⟨Z681,(R Z1868 u116 116),(R Z2907 u116 116),(R Z4024 u20 20)⟩,⟨(R Z931 u81 81),Z2056,Z3308,Z4133⟩,⟨(R u57 Z1245 57),Z2362,Z3719,(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1481 85),Z2392,Z3782⟩,⟨Z469,(R u101 (R u65 Z1692 65) 101),(R u37 (R u21 Z2719 21) 37),Z3946⟩,⟨(R u75 Z769 75),(R u101 Z1938 101),(R u122 (R u121 Z2982 121) 122),Z4048⟩,⟨(R u21 Z1077 21),(R (R Z2191 u44 44) u59 59),Z3433,(R u21 Z1077 21)⟩⟩,⟨⟨(R u1 Z92 1),Z1532,Z2427,Z3860⟩,⟨(R Z508 u76 76),Z1770,Z2800,Z3970⟩,⟨Z795,(R u101 Z1995 101),(R (R Z3184 u58 58) u64 64),Z4085⟩,⟨(R u21 Z1133 21),Z2263,Z3598,(R u21 Z1133 21)⟩⟩,⟨⟨Z180,(R u91 Z1580 91),Z2473,Z3882⟩,⟨Z622,(R Z1839 u44 44),Z2860,Z4001⟩,⟨(R u21 (R u1 Z847 1) 21),Z2042,Z3295,Z4115⟩,⟨Z1218,Z2341,Z3665,Z1218⟩⟩,⟨⟨Z334,Z1636,(R Z2563 u58 58),(R Z3926 u76 76)⟩,⟨Z700,(R u37 (R Z1888 u5 5) 37),(R Z2911 u116 116),(R Z4029 u20 20)⟩,⟨(R u115 Z969 115),Z2060,Z3314,Z4139⟩,⟨(R u28 Z1299 28),Z2369,Z3733,(R u28 Z1299 28)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1507,Z2401,Z3824⟩,⟨Z475,Z1726,Z2753,Z3951⟩,⟨Z779,(R u37 Z1960 37),(R (R (R Z3103 u92 92) u116 116) u123 123),Z4067⟩,⟨(R u21 Z1085 21),Z2201,Z3458,(R u21 Z1085 21)⟩⟩,⟨⟨(R u65 Z117 65),Z1539,Z2437,Z3864⟩,⟨(R u75 Z551 75),Z1796,Z2806,Z3977⟩,⟨Z806,Z2009,(R (R Z3233 u59 59) u64 64),Z4098⟩,⟨(R u85 Z1159 85),(R Z2275 u76 76),Z3619,(R u85 Z1159 85)⟩⟩,⟨⟨(R Z189 u76 76),(R u91 Z1585 91),Z2482,(R Z3895 u76 76)⟩,⟨Z648,Z1845,(R Z2881 u64 64),Z4013⟩,⟨Z903,Z2046,Z3299,Z4121⟩,⟨Z1222,Z2346,Z3707,Z1222⟩⟩,⟨⟨Z353,Z1646,(R (R Z2590 u113 113) u116 116),(R Z3930 u76 76)⟩,⟨Z721,(R u101 Z1892 101),(R u57 Z2926 57),(R Z4033 u20 20)⟩,⟨(R u115 (R u91 Z980 91) 115),(R u57 Z2074 57),Z3322,Z4146⟩,⟨(R Z1313 u58 58),Z2373,Z3759,(R Z1313 u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1516,Z2411,Z3829⟩,⟨Z492,Z1751,Z2768,Z3958⟩,⟨Z786,(R u37 Z1970 37),(R u57 Z3117 57),Z4071⟩,⟨(R u85 Z1107 85),(R (R Z2217 u105 105) u123 123),Z3522,(R u85 Z1107 85)⟩⟩,⟨⟨(R u65 Z130 65),Z1543,(R (R Z2458 u44 44) u64 64),Z3874⟩,⟨(R u91 (R u75 Z557 75) 91),(R u115 Z1801 115),(R u115 Z2837 115),(R Z3981 u20 20)⟩,⟨Z813,Z2018,Z3246,Z4104⟩,⟨(R u85 Z1171 85),(R (R Z2325 u105 105) u125 125),Z3645,(R u85 Z1171 85)⟩⟩,⟨⟨Z261,Z1589,Z2486,Z3916⟩,⟨(R Z665 u69 69),Z1862,Z2893,(R Z4020 u20 20)⟩,⟨Z923,Z2051,Z3303,Z4125⟩,⟨Z1227,Z2356,Z3713,Z1227⟩⟩,⟨⟨Z403,(R Z1655 u92 92),(R (R (R u115 (R Z2644 u113 113) 115) u116 116) u123 123),(R Z3935 u76 76)⟩,⟨(R Z746 u11 11),(R u101 (R Z1904 u69 69) 101),(R u122 (R u121 Z2974 121) 122),Z4038⟩,⟨(R (R Z1039 u92 92) u116 116),Z2122,Z3331,Z4162⟩,⟨(R (R (R u91 (R Z1389 u89 89) 91) u92 92) u123 123),Z2381,Z3763,(R (R (R u91 (R Z1389 u89 89) 91) u92 92) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u28 (R (R Z1416 u20 20) u27 27) 28),Z2388,Z3776⟩,⟨(R u65 Z437 65),(R u37 (R u1 Z1672 1) 37),Z2664,Z3940⟩,⟨(R u75 Z757 75),(R u101 Z1933 101),(R u122 (R u121 Z2979 121) 122),Z4044⟩,⟨(R u85 Z1062 85),(R (R Z2143 u44 44) u58 58),Z3341,Z4167⟩⟩,⟨⟨(R u65 Z70 65),Z1527,Z2421,Z3854⟩,⟨Z505,Z1761,Z2792,Z3966⟩,⟨Z792,(R u101 Z1985 101),(R (R Z3180 u58 58) u64 64),Z4078⟩,⟨(R u85 Z1112 85),Z2255,Z3582,(R u85 Z1112 85)⟩⟩,⟨⟨Z173,Z1569,Z2465,Z3879⟩,⟨(R (R Z587 u11 11) u44 44),Z1821,(R u115 Z2851 115),Z3995⟩,⟨(R Z824 u76 76),Z2029,Z3291,Z4111⟩,⟨Z1215,Z2336,Z3656,Z1215⟩⟩,⟨⟨Z290,(R u91 Z1598 91),Z2553,(R (R Z3922 u20 20) u76 76)⟩,⟨Z694,(R Z1869 u116 116),(R Z2908 u116 116),(R Z4025 u20 20)⟩,⟨(R Z932 u81 81),Z2057,Z3309,Z4135⟩,⟨Z1288,Z2365,Z3721,Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z1496 u89 89) u125 125),Z2398,Z3810⟩,⟨Z471,(R u101 (R u65 Z1698 65) 101),(R u37 (R u21 Z2720 21) 37),Z3948⟩,⟨Z774,(R u101 Z1941 101),Z3052,Z4049⟩,⟨(R u21 Z1078 21),(R (R (R Z2193 u11 11) u44 44) u59 59),Z3436,(R u21 Z1078 21)⟩⟩,⟨⟨(R u1 Z101 1),Z1533,Z2432,Z3861⟩,⟨(R Z509 u76 76),Z1774,Z2802,Z3971⟩,⟨Z796,(R u101 Z1996 101),(R Z3208 u125 125),Z4086⟩,⟨(R u21 Z1144 21),Z2266,Z3608,(R u21 Z1144 21)⟩⟩,⟨⟨Z183,Z1582,Z2474,Z3883⟩,⟨(R Z643 u5 5),(R Z1842 u44 44),Z2862,Z4006⟩,⟨(R u21 (R u1 Z849 1) 21),Z2043,Z3296,Z4116⟩,⟨Z1219,Z2342,Z3668,Z1219⟩⟩,⟨⟨Z335,Z1640,(R Z2565 u58 58),(R Z3927 u76 76)⟩,⟨Z718,(R u101 Z1889 101),(R u57 Z2923 57),(R Z4030 u20 20)⟩,⟨(R u91 Z970 91),Z2061,Z3317,Z4140⟩,⟨(R u28 Z1300 28),Z2370,Z3752,(R u28 Z1300 28)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1510,Z2402,Z3825⟩,⟨Z478,Z1729,Z2764,Z3952⟩,⟨Z781,(R u37 Z1961 37),(R u57 Z3106 57),Z4068⟩,⟨(R u85 Z1103 85),(R u75 Z2203 75),Z3467,(R u85 Z1103 85)⟩⟩,⟨⟨(R u65 Z118 65),Z1540,Z2450,Z3866⟩,⟨(R u91 (R u75 Z554 75) 91),(R u115 Z1797 115),Z2814,Z3978⟩,⟨Z807,Z2011,(R (R Z3234 u59 59) u64 64),Z4099⟩,⟨(R u85 Z1166 85),Z2299,Z3620,(R u85 Z1166 85)⟩⟩,⟨⟨(R Z191 u76 76),(R u91 Z1586 91),Z2483,(R Z3900 u20 20)⟩,⟨Z650,Z1848,(R Z2883 u64 64),Z4015⟩,⟨Z920,Z2047,Z3300,Z4122⟩,⟨Z1223,Z2347,Z3708,Z1223⟩⟩,⟨⟨Z366,Z1647,(R u115 Z2639 115),(R Z3931 u76 76)⟩,⟨Z722,(R u101 Z1894 101),(R u57 Z2927 57),Z4035⟩,⟨(R u115 (R u91 Z982 91) 115),(R u57 Z2076 57),Z3325,Z4147⟩,⟨(R u122 Z1334 122),Z2374,Z3760,(R u122 Z1334 122)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1518,Z2413,Z3830⟩,⟨Z495,Z1753,Z2770,Z3959⟩,⟨Z787,(R u37 Z1971 37),(R u57 Z3118 57),Z4074⟩,⟨(R u85 Z1108 85),Z2250,Z3524,(R u85 Z1108 85)⟩⟩,⟨⟨Z141,Z1544,(R Z2459 u64 64),Z3875⟩,⟨(R u91 (R u75 Z558 75) 91),(R u115 Z1808 115),(R u115 Z2838 115),Z3983⟩,⟨Z817,Z2019,(R (R Z3258 u123 123) u125 125),Z4105⟩,⟨Z1182,Z2329,Z3651,Z1182⟩⟩,⟨⟨Z262,(R u91 Z1591 91),Z2487,Z3917⟩,⟨(R Z666 u69 69),(R Z1865 u116 116),Z2894,(R Z4021 u20 20)⟩,⟨Z925,Z2052,Z3305,Z4129⟩,⟨Z1228,Z2358,Z3715,Z1228⟩⟩,⟨⟨Z404,Z1656,(R (R (R u115 Z2645 115) u116 116) u123 123),(R Z3936 u76 76)⟩,⟨(R Z749 u11 11),(R u37 Z1908 37),(R u122 (R u121 Z2975 121) 122),Z4039⟩,⟨(R (R Z1040 u92 92) u116 116),Z2124,Z3333,Z4163⟩,⟨(R u28 Z1406 28),Z2382,Z3764,(R u28 Z1406 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u21 Z1449 21),Z2389,Z3778⟩,⟨(R u75 (R u65 Z443 65) 75),(R u37 (R u1 Z1677 1) 37),(R u37 (R u21 Z2710 21) 37),(R Z3943 u20 20)⟩,⟨(R u75 Z761 75),(R u101 Z1934 101),(R u122 (R u121 Z2980 121) 122),Z4046⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R Z2165 u105 105),Z3410,(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩⟩,⟨⟨(R u65 Z71 65),Z1529,Z2425,Z3858⟩,⟨(R Z506 u76 76),Z1763,Z2794,Z3968⟩,⟨Z793,(R u101 Z1986 101),(R (R Z3181 u58 58) u64 64),Z4079⟩,⟨Z1128,Z2257,Z3586,Z1128⟩⟩,⟨⟨Z177,Z1573,Z2468,Z3880⟩,⟨Z619,Z1824,Z2856,Z3997⟩,⟨(R Z825 u76 76),Z2030,Z3292,Z4112⟩,⟨Z1216,Z2339,Z3658,Z1216⟩⟩,⟨⟨(R Z297 u69 69),Z1606,Z2554,(R Z3923 u76 76)⟩,⟨Z697,(R Z1870 u116 116),Z2909,(R Z4026 u20 20)⟩,⟨(R Z934 u81 81),Z2058,Z3310,Z4137⟩,⟨(R u28 Z1290 28),Z2366,Z3722,(R u28 Z1290 28)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1500,Z2399,Z3820⟩,⟨Z472,Z1712,(R u101 (R u85 Z2736 85) 101),Z3949⟩,⟨Z777,Z1957,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z4065⟩,⟨(R u21 Z1080 21),(R (R (R Z2194 u11 11) u44 44) u59 59),Z3439,(R u21 Z1080 21)⟩⟩,⟨⟨(R u65 Z115 65),Z1537,Z2434,Z3862⟩,⟨(R Z511 u76 76),(R Z1788 u51 51),Z2803,Z3972⟩,⟨Z797,(R u101 Z1997 101),Z3211,Z4087⟩,⟨(R u85 Z1156 85),(R Z2271 u76 76),Z3611,(R u85 Z1156 85)⟩⟩,⟨⟨Z186,Z1583,Z2475,Z3885⟩,⟨Z645,(R Z1843 u44 44),Z2871,Z4009⟩,⟨Z883,Z2044,Z3297,Z4118⟩,⟨Z1220,Z2343,Z3670,Z1220⟩⟩,⟨⟨(R Z349 u69 69),Z1641,(R Z2566 u58 58),(R Z3928 u76 76)⟩,⟨Z719,(R u101 Z1890 101),(R u57 Z2924 57),(R Z4031 u20 20)⟩,⟨(R u115 (R u91 Z971 91) 115),(R u57 Z2067 57),Z3318,Z4144⟩,⟨(R u28 Z1302 28),Z2371,Z3756,(R u28 Z1302 28)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1513,Z2408,Z3827⟩,⟨Z479,Z1735,Z2766,Z3953⟩,⟨Z783,(R u37 Z1962 37),(R u57 Z3111 57),Z4069⟩,⟨(R u85 Z1104 85),(R u75 Z2205 75),Z3517,(R u85 Z1104 85)⟩⟩,⟨⟨(R u75 (R u65 Z128 65) 75),Z1541,(R (R Z2456 u44 44) u64 64),Z3868⟩,⟨(R u91 (R u75 Z555 75) 91),(R u115 Z1799 115),Z2815,Z3979⟩,⟨Z811,Z2016,(R (R Z3236 u59 59) u64 64),Z4100⟩,⟨(R u85 Z1168 85),(R u101 Z2304 101),Z3632,(R u85 Z1168 85)⟩⟩,⟨⟨(R Z192 u76 76),Z1587,Z2484,Z3901⟩,⟨Z651,Z1851,(R Z2884 u64 64),(R Z4017 u20 20)⟩,⟨Z921,Z2048,Z3301,Z4123⟩,⟨Z1225,Z2348,Z3710,Z1225⟩⟩,⟨⟨Z400,(R Z1653 u92 92),(R (R (R u115 (R Z2641 u113 113) 115) u116 116) u123 123),(R Z3932 u76 76)⟩,⟨Z723,(R u101 Z1895 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4036⟩,⟨(R Z1036 u92 92),(R u57 Z2080 57),Z3327,Z4156⟩,⟨(R (R Z1335 u89 89) u92 92),Z2376,Z3761,(R (R Z1335 u89 89) u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1519,Z2414,Z3832⟩,⟨Z502,Z1754,Z2771,Z3961⟩,⟨Z788,(R u37 Z1972 37),Z3158,Z4075⟩,⟨(R u85 Z1109 85),Z2251,Z3525,(R u85 Z1109 85)⟩⟩,⟨⟨Z146,Z1548,(R (R Z2460 u44 44) u64 64),Z3876⟩,⟨(R (R u75 Z560 75) u76 76),(R u115 Z1811 115),(R u115 Z2839 115),Z3987⟩,⟨Z818,Z2020,(R (R Z3259 u123 123) u125 125),Z4106⟩,⟨Z1202,Z2330,Z3652,Z1202⟩⟩,⟨⟨Z284,(R u91 Z1592 91),(R Z2511 u51 51),(R Z3918 u76 76)⟩,⟨(R Z670 u69 69),Z1866,Z2901,(R Z4022 u20 20)⟩,⟨Z926,Z2054,Z3306,Z4130⟩,⟨Z1231,Z2359,Z3716,Z1231⟩⟩,⟨⟨Z405,(R Z1657 u92 92),Z2658,(R Z3937 u76 76)⟩,⟨(R u75 Z751 75),(R u37 Z1911 37),(R u122 (R u121 Z2976 121) 122),Z4040⟩,⟨(R (R Z1041 u92 92) u116 116),(R (R Z2138 u44 44) u58 58),Z3335,Z4164⟩,⟨(R u28 Z1407 28),Z2383,Z3773,(R u28 Z1407 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u85 Z1475 85),Z2390,Z3780⟩,⟨Z459,(R u37 (R u1 Z1678 1) 37),(R u37 (R u21 Z2716 21) 37),Z3944⟩,⟨(R u75 Z762 75),(R u101 Z1937 101),(R u122 (R u121 Z2981 121) 122),Z4047⟩,⟨Z1076,Z2170,Z3432,Z1076⟩⟩,⟨⟨Z87,Z1530,Z2426,Z3859⟩,⟨(R Z507 u76 76),Z1765,Z2795,Z3969⟩,⟨Z794,(R u101 Z1987 101),(R Z3183 u58 58),Z4082⟩,⟨(R u21 Z1131 21),Z2260,Z3587,(R u21 Z1131 21)⟩⟩,⟨⟨Z179,(R Z1574 u27 27),Z2472,Z3881⟩,⟨Z621,Z1825,Z2859,Z3999⟩,⟨(R u21 (R u1 Z836 1) 21),Z2031,Z3294,Z4113⟩,⟨Z1217,Z2340,Z3663,Z1217⟩⟩,⟨⟨Z309,(R Z1630 u64 64),(R Z2562 u58 58),(R Z3925 u76 76)⟩,⟨Z698,(R u37 Z1873 37),(R Z2910 u116 116),(R Z4028 u20 20)⟩,⟨(R u91 Z967 91),Z2059,Z3311,Z4138⟩,⟨Z1294,Z2368,Z3724,Z1294⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z1504,Z2400,Z3823⟩,⟨Z473,Z1723,(R u101 (R u85 Z2742 85) 101),Z3950⟩,⟨Z778,(R u37 Z1959 37),(R u122 Z3090 122),Z4066⟩,⟨(R u21 Z1081 21),(R (R (R Z2195 u11 11) u44 44) u59 59),Z3446,(R u21 Z1081 21)⟩⟩,⟨⟨(R u75 (R u65 Z116 65) 75),Z1538,Z2435,Z3863⟩,⟨(R u91 (R u75 Z550 75) 91),(R Z1791 u51 51),Z2804,Z3973⟩,⟨Z805,(R u101 Z2000 101),(R (R Z3232 u59 59) u64 64),Z4097⟩,⟨(R u85 Z1157 85),(R Z2272 u76 76),Z3613,(R u85 Z1157 85)⟩⟩,⟨⟨(R Z188 u76 76),(R u91 Z1584 91),Z2476,Z3886⟩,⟨Z647,(R Z1844 u44 44),(R Z2880 u64 64),Z4011⟩,⟨Z901,Z2045,Z3298,Z4120⟩,⟨Z1221,Z2345,Z3680,Z1221⟩⟩,⟨⟨(R Z352 u69 69),Z1642,(R Z2567 u58 58),(R Z3929 u76 76)⟩,⟨Z720,(R u101 Z1891 101),(R u57 Z2925 57),(R Z4032 u20 20)⟩,⟨(R u115 Z972 115),(R u57 Z2070 57),Z3321,Z4145⟩,⟨Z1305,Z2372,Z3758,Z1305⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1515,Z2409,Z3828⟩,⟨Z491,Z1749,Z2767,Z3957⟩,⟨Z784,(R u37 Z1969 37),(R u57 Z3112 57),Z4070⟩,⟨(R u85 Z1106 85),(R u75 Z2214 75),Z3519,(R u85 Z1106 85)⟩⟩,⟨⟨(R u75 (R u65 Z129 65) 75),Z1542,(R Z2457 u44 44),Z3873⟩,⟨(R u75 Z556 75),Z1800,(R Z2829 u51 51),Z3980⟩,⟨Z812,Z2017,(R Z3237 u59 59),Z4103⟩,⟨(R u85 Z1170 85),(R u101 Z2311 101),Z3635,(R u85 Z1170 85)⟩⟩,⟨⟨(R Z193 u76 76),Z1588,Z2485,Z3915⟩,⟨Z654,Z1853,(R Z2885 u64 64),(R Z4019 u20 20)⟩,⟨Z922,Z2049,Z3302,Z4124⟩,⟨Z1226,Z2349,Z3712,Z1226⟩⟩,⟨⟨Z401,(R Z1654 u92 92),(R (R (R u115 (R Z2642 u113 113) 115) u116 116) u123 123),(R Z3934 u76 76)⟩,⟨Z724,(R u101 Z1898 101),(R u122 (R u121 Z2973 121) 122),Z4037⟩,⟨(R (R Z1037 u92 92) u116 116),Z2117,Z3328,Z4157⟩,⟨(R u91 (R u75 Z1384 75) 91),Z2378,Z3762,(R u91 (R u75 Z1384 75) 91)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1520,Z2415,Z3833⟩,⟨Z503,Z1756,Z2776,(R Z3963 u20 20)⟩,⟨Z789,(R u37 Z1974 37),Z3167,Z4076⟩,⟨(R u85 Z1110 85),Z2252,Z3545,(R u85 Z1110 85)⟩⟩,⟨⟨Z152,Z1553,(R (R Z2461 u44 44) u64 64),Z3877⟩,⟨(R u28 Z577 28),Z1813,Z2841,Z3990⟩,⟨Z819,Z2024,(R (R Z3260 u123 123) u125 125),Z4108⟩,⟨(R Z1203 u20 20),Z2332,Z3653,(R Z1203 u20 20)⟩⟩,⟨⟨Z287,(R u91 Z1596 91),Z2541,(R Z3919 u76 76)⟩,⟨Z671,(R Z1867 u116 116),(R Z2906 u116 116),(R Z4023 u20 20)⟩,⟨Z928,Z2055,Z3307,Z4132⟩,⟨(R u57 Z1242 57),Z2361,Z3718,(R u57 Z1242 57)⟩⟩,⟨⟨(R Z429 u11 11),(R Z1658 u92 92),Z2659,(R Z3938 u76 76)⟩,⟨Z754,(R u37 Z1913 37),(R u122 (R u121 Z2977 121) 122),Z4041⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R Z2140 u44 44) u58 58),Z3337,Z4165⟩,⟨(R u28 Z1410 28),Z2385,Z3774,(R u28 Z1410 28)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
