import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s2728679 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 131956428636256) (lf 155655) (lf 155655)) (lf 4094074931) (lf 1585320401323032608) (lf 3522845)) (node (lf 1187857) (lf 15369609413) (lf 132506789404901) (lf 3359079)) (node (lf 1286173) (lf 6241755205) (lf 69826438291535) (lf 13087473688)) (node (lf 126455112851590) (lf 12470404365078690807826) (lf 8523849851) (lf 125355600674856))) (node (node (node (lf 4764852231) (lf 16107044971) (lf 4764852231) (lf 4764852231)) (lf 171527303921688) (lf 107598678076773038304280644) (lf 3506485)) (node (lf 945853788618653843) (lf 118210990497927) (lf 136905372803273) (lf 3391859)) (node (lf 1288047087694594070) (lf 5436465167) (lf 141303419347153) (lf 10469531676)) (node (lf 792726454291169416) (lf 1540278906820018198) (lf 141304224522429) (lf 15772057652))) (node (node (lf 22541666230281) (lf 16980091037) (lf 108203214782563847118798918) (lf 3539273)) (node (lf 10537345173) (lf 12101424440460528091144) (lf 1958123) (lf 3506557)) (node (lf 15100813469) (lf 62127843434569) (lf 1007699) (lf 548894)) (node (lf 15906250925) (lf 14967070875) (lf 17249050865) (lf 1597547))) (node (node (lf 900803498022609030) (lf 565315) (lf 66528037642343) (lf 3359067)) (node (lf 88520954912905) (lf 12175328519692063703106) (lf 132507057823917) (lf 13087408144)) (node (lf 88253503491431971867082756) (lf 123709085556937) (lf 8389566565) (lf 13422362659)) (node (lf 62125695639569) (lf 139103053766813) (lf 3391749) (lf 131954818023496)))) (node (node (node (node (lf 1597587) (lf 126459138850916) (lf 1597587) (lf 1597587)) (lf 3557072917) (lf 1585320401323032608) (lf 3211559)) (node (lf 114910844690577) (lf 56630151028807) (lf 136905372803303) (lf 3506535)) (node (lf 85837127537679366701088780) (lf 14027432133) (lf 132507192058063) (lf 125354526933016)) (node (lf 3288670247) (lf 14698602707) (lf 8523833403) (lf 131952670539816))) (node (node (node (lf 9597689991) (lf 16913358972) (lf 9597689991) (lf 9597689991)) (lf 68723570860085) (lf 107598678076773038304034852) (lf 3440955)) (node (lf 15944596496389) (lf 127007486173319) (lf 9150666052579048063176) (lf 3424633)) (node (lf 18144022470681) (lf 12322920481182758518798) (lf 9445818464107209818288) (lf 123155772080156)) (node (lf 1044931881915941000) (lf 122060220809414) (lf 1139548160517701820) (lf 12080627764))) (node (node (lf 79791760605864921497911300) (lf 139100905906333) (lf 108203214782563297027211302) (lf 3260747)) (node (lf 47830433718291) (lf 12101532530700077006856) (lf 68727060930661) (lf 3408255)) (node (lf 15100813457) (lf 62128917192781) (lf 679987) (lf 15033171998)) (node (lf 12684992653) (lf 68725987057755) (lf 17249018081) (lf 16643981379))) (node (node (lf 42333143965709) (lf 1614019) (lf 66527500754985) (lf 3408225)) (node (lf 10268868744) (lf 1925325) (lf 139104127590605) (lf 126453501706256)) (node (lf 125906229502117) (lf 123709085556881) (lf 8121147495) (lf 15435874339)) (node (lf 16174686381) (lf 139103322218701) (lf 3227913) (lf 123159664394326)))) (node (node (node (node (lf 4630618117) (lf 138553766936676) (lf 4630618117) (lf 4630618117)) (lf 103366241173652) (lf 1153045214564941984) (lf 3522857)) (node (lf 7674638256168252850316) (lf 56630687948871) (lf 136904835915945) (lf 3211631)) (node (lf 121506840682651) (lf 15906480325) (lf 62129856946281) (lf 131951596797976)) (node (lf 89464347790445215167578120) (lf 14832672917) (lf 68726792364093) (lf 12080144436))) (node (node (node (lf 13355835527) (lf 138554572243056) (lf 13355835527) (lf 13355835527)) (lf 68723570810909) (lf 130307497435301) (lf 3227973)) (node (lf 10182728842672787832836) (lf 8486466157489704943750) (lf 9150666052579047833768) (lf 3539321)) (node (lf 53328528793617) (lf 14027448463) (lf 1007733) (lf 15771861020)) (node (lf 1917100) (lf 122060220809414) (lf 210015244730486) (lf 14362894422))) (node (node (lf 92919001325703) (lf 2105533) (lf 1044962122311188646) (lf 3178833)) (node (lf 47830836371475) (lf 128106595147913) (lf 68727060930605) (lf 3539327)) (node (lf 417827) (lf 62128917192721) (lf 2056371) (lf 16107044894)) (node (lf 3288719399) (lf 53332555702301) (lf 3187075) (lf 1032259))) (node (node (lf 112160656195725) (lf 1613893) (lf 62129454227497) (lf 3514795)) (node (lf 17044376608787) (lf 1794243) (lf 9298240007368015970476) (lf 138548129792016)) (node (lf 125356406571173) (lf 132506252353681) (lf 7986798679) (lf 16912449571)) (node (lf 132503030800529) (lf 16980353181) (lf 3227925) (lf 131955757547606)))) (node (node (node (node (lf 78582687194285503361908741) (lf 131956831289446) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 3557105689) (lf 6913040483) (lf 3326251)) (node (lf 1543675923) (lf 118211393167559) (lf 132506789388457) (lf 3408241)) (node (lf 8117414157133615939724) (lf 15906480269) (lf 13577312605488510992432) (lf 10469228572)) (node (lf 97318121824393) (lf 120960373522580) (lf 14020088513050138345532) (lf 123157382692916))) (node (node (node (lf 40133852209159) (lf 16912466044) (lf 40133852209159) (lf 40133852209159)) (lf 12685058205) (lf 1062975421309026468) (lf 3408201)) (node (lf 10268876947) (lf 57729796874311) (lf 909419) (lf 3391869)) (node (lf 53328528744465) (lf 16040845519) (lf 974947) (lf 10470015004)) (node (lf 7315234853) (lf 14967087323) (lf 141304224751857) (lf 15302418532))) (node (node (lf 110511187435657) (lf 12685025441) (lf 62129454243941) (lf 3424599)) (node (lf 1677910025) (lf 8560226109437932765320) (lf 110016382146554406048989228) (lf 9663963152)) (node (lf 29139809902597) (lf 114912858284177) (lf 137454121795762) (lf 11274616867)) (node (lf 62125695688745) (lf 15101305051) (lf 3260675) (lf 125357748158536))) (node (node (lf 25840603766799) (lf 11953832472922519257092) (lf 66528037642313) (lf 3424613)) (node (lf 120407060603027) (lf 5436448837) (lf 62129856897103) (lf 10200834072)) (node (lf 11342766215) (lf 8855446076609906966672) (lf 2097401) (lf 13087604776)) (node (lf 1482931) (lf 123160269373646) (lf 3473689) (lf 125359358771296))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 136354475212896) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3557187621) (lf 193520556802080) (lf 3440927)) (node (lf 82209907429036952849072136) (lf 1026932878649893058) (lf 136904835916005) (lf 3408231)) (node (lf 51131384569883) (lf 7315497029) (lf 69826438291503) (lf 109961363914776)) (node (lf 1384489) (lf 1761491) (lf 8389615707) (lf 126455112319016))) (node (node (node (lf 2617434119) (lf 16108052592) (lf 2617434119) (lf 2617434119)) (lf 11585104750433446281242) (lf 107598678076773038304280612) (lf 3522869)) (node (lf 1220629) (lf 127007083520135) (lf 136905372803241) (lf 3252619)) (node (lf 1288047087694594062) (lf 7449731143) (lf 9445818464107210014928) (lf 13087506460)) (node (lf 1044931881915957412) (lf 1540295949585891350) (lf 1153060609606910172) (lf 131953475846196))) (node (node (lf 40133852274697) (lf 103915996946589) (lf 108203214782563847118798886) (lf 3162443)) (node (lf 12147957909) (lf 99135754491495030974873608) (lf 1925347) (lf 3539325)) (node (lf 10805780625) (lf 62128917192783) (lf 1007667) (lf 1597470)) (node (lf 12684992677) (lf 16846119067) (lf 17249050849) (lf 1925315))) (node (node (lf 900812294115631238) (lf 581699) (lf 62129454243913) (lf 3277149)) (node (lf 87971199090824) (lf 1695949) (lf 139104396091597) (lf 109960827043856)) (node (lf 99517413531813) (lf 132505178579145) (lf 8389566517) (lf 14362001443)) (node (lf 11879686313) (lf 15101305037) (lf 3416479) (lf 136352864600136)))) (node (node (node (node (lf 13020315782) (lf 15772450916) (lf 13020315782) (lf 13020315782)) (lf 93091568025196665124454420) (lf 123710025113761) (lf 3227943)) (node (lf 6493974569610265067656) (lf 56630687899719) (lf 132506789404873) (lf 3539303)) (node (lf 85837127663781805736280084) (lf 14832771277) (lf 131957436268750) (lf 126454038577176)) (node (lf 2751782921) (lf 14430134419) (lf 16980599003) (lf 136350717116456))) (node (node (node (lf 11208302727) (lf 1032299) (lf 11208302727) (lf 11208302727)) (lf 68723570860061) (lf 130307497681093) (lf 3277117)) (node (lf 29139004497941) (lf 127008023044231) (lf 9150666052579048063144) (lf 3449251)) (node (lf 18144022470673) (lf 14027448519) (lf 9445818464106941382832) (lf 125354795368476)) (node (lf 368675) (lf 14899929298) (lf 1153060608667254972) (lf 13422362691))) (node (node (lf 84122371432583) (lf 1135011022027194524) (lf 128108608413863) (lf 3293515)) (node (lf 17044108140551) (lf 128106595147973) (lf 62129722662989) (lf 3441023)) (node (lf 1008894837687255184) (lf 62128917192777) (lf 111830139851395718072385586) (lf 15301640222)) (node (lf 15906349229) (lf 53332555816989) (lf 17248952545) (lf 16644595832))) (node (node (lf 95118293082253) (lf 1630403) (lf 57731273269289) (lf 3440993)) (node (lf 10738671752) (lf 1695939) (lf 139104127590573) (lf 15771762704)) (node (lf 98967590600869) (lf 132506252353737) (lf 8121147479) (lf 1925155)) (node (lf 132503030833297) (lf 139103322218653) (lf 3375377) (lf 125358687682646)))) (node (node (node (node (lf 2483200005) (lf 15301853284) (lf 2483200005) (lf 2483200005)) (lf 99517749035156) (lf 1153045214564843680) (lf 3244331)) (node (lf 7674638256168252850312) (lf 56630687883271) (lf 128108608430249) (lf 3285391)) (node (lf 121506840682645) (lf 13758931085) (lf 62129856946257) (lf 136349643374616)) (node (lf 97318121824421) (lf 14765670596) (lf 14020088513050675347548) (lf 13087703092))) (node (node (node (lf 13356032135) (lf 16107159664) (lf 13356032135) (lf 13356032135)) (lf 68723570745373) (lf 1062977070778040516) (lf 3342661)) (node (lf 10182836931262867980292) (lf 1646665) (lf 9150666052578913616040) (lf 3187075)) (node (lf 18143888220177) (lf 14966972615) (lf 958563) (lf 131951865233436)) (node (lf 1417261) (lf 1794139) (lf 210015244730478) (lf 15033172035))) (node (node (lf 110511187370119) (lf 1450145) (lf 1071984270166769830) (lf 3277139)) (node (lf 47830836371463) (lf 128106595131529) (lf 62129722466349) (lf 83572547584016)) (node (lf 811043) (lf 101553901283135817486237712) (lf 1859795) (lf 16643981342)) (node (lf 7449485359) (lf 68725987057693) (lf 3195139) (lf 1597566))) (node (node (lf 112161730035853) (lf 55530505183301) (lf 66527500738633) (lf 3539297)) (node (lf 32437673631771) (lf 1925339) (lf 9298226494919463764140) (lf 9664708624)) (node (lf 1368103) (lf 8855446076609906966728) (lf 2039929) (lf 1032227)) (node (lf 16174686353) (lf 9298167940976811278492) (lf 3277077) (lf 136353804124246)))) (node (node (node (node (lf 1105927) (lf 136354877866086) (lf 1105927) (lf 1105927)) (lf 8120606761) (lf 15504023779) (lf 3375413)) (node (lf 10403094675) (lf 127007486189767) (lf 136904835899593) (lf 3457393)) (node (lf 8117414157133615890572) (lf 1695823) (lf 13577312605488242360368) (lf 10469269532)) (node (lf 97318121808009) (lf 14765555860) (lf 114852565098911132447113276) (lf 125356405981236))) (node (node (lf 13745036271621) (lf 16980091061) (lf 1062977070777794724) (lf 3424585)) (node (lf 10537312403) (lf 44535120453641) (lf 876643) (lf 3416479)) (node (lf 88521223381137) (lf 16040714383) (lf 974931) (lf 286750)) (node (lf 7315365933) (lf 16846135515) (lf 141304224751841) (lf 15435874371))) (node (node (lf 110512261177481) (lf 17248526497) (lf 66527500755045) (lf 3473751)) (node (lf 2214797333) (lf 1044945627757707400) (lf 110016824881924623630434348) (lf 92368640737296)) (node (lf 55528894308389) (lf 132506252353743) (lf 8389599349) (lf 12080021539)) (node (lf 62125695688721) (lf 139103322218715) (lf 3293443) (lf 126457259802696))) (node (node (lf 113809185431687) (lf 13758963909) (lf 66528037642281) (lf 3457381)) (node (lf 10470252690) (lf 6241787981) (lf 62129856897071) (lf 92369177608216)) (node (lf 15503532199) (lf 1728595) (lf 2040040) (lf 109962437656616)) (node (lf 12148170899) (lf 122610177982670) (lf 3522841) (lf 126458870415456))))) (node (node (node (node (node (lf 1204359) (lf 138553498501216) (lf 1204359) (lf 1204359)) (lf 4094074917) (lf 1585320401323032608) (lf 3522847)) (node (lf 82209907429036952849055752) (lf 1630279) (lf 128108608659657) (lf 3424615)) (node (lf 51129505521685) (lf 5167947789) (lf 110620845065368920025317422) (lf 117657945423896)) (node (lf 26940786663461) (lf 1794259) (lf 8389615675) (lf 11275165736))) (node (node (node (lf 4764917767) (lf 16643981419) (lf 4764917767) (lf 4764917767)) (lf 1548349) (lf 107598382910851810972958756) (lf 3309881)) (node (lf 29138736029715) (lf 127008023109831) (lf 132506789159081) (lf 3375481)) (node (lf 1288047087694561294) (lf 5302181903) (lf 9445818464107210014896) (lf 109961632350236)) (node (lf 1044928033423917192) (lf 12618104419007622332438) (lf 1153060609606910140) (lf 136351522422836))) (node (node (lf 40134926016521) (lf 139100905971885) (lf 108203214755541699262988326) (lf 3195211)) (node (lf 12147990677) (lf 12101532526851584983048) (lf 2056427) (lf 3359103)) (node (lf 123705863905425) (lf 53331750395977) (lf 811091) (lf 13422362654)) (node (lf 11611185293) (lf 9224371956933029675162) (lf 141303956250849) (lf 16107044931))) (node (node (lf 1155085) (lf 680003) (lf 62129454243881) (lf 3318163)) (node (lf 87971199090824) (lf 1679555) (lf 139104396091565) (lf 117657408552976)) (node (lf 125905692598437) (lf 114912724066449) (lf 7852564533) (lf 15033172003)) (node (lf 132503030833321) (lf 16980386013) (lf 3547567) (lf 138551887888456)))) (node (node (node (node (lf 1409359877) (lf 131956697071716) (lf 1409359877) (lf 1409359877)) (lf 99517816152213) (lf 141302345474209) (lf 3309863)) (node (lf 7674566190327676371080) (lf 47833655336967) (lf 132506789404841) (lf 3178861)) (node (lf 85837127663781805736230924) (lf 15906513101) (lf 131407344877774) (lf 10201423896)) (node (lf 3288670245) (lf 14698569875) (lf 138555311341786) (lf 138549740404776))) (node (node (node (lf 13355786375) (lf 1925246) (lf 13355786375) (lf 13355786375)) (lf 33538661785629) (lf 125909316706469) (lf 3350935)) (node (lf 29138736029701) (lf 7896134315035445444742) (lf 8855486620552901755048) (lf 3473785)) (node (lf 53328528793629) (lf 14966989007) (lf 9445818463007429755056) (lf 126454307012636)) (node (lf 10994736881380318609442) (lf 14430126278) (lf 1720444884832141422) (lf 13423370312))) (node (node (lf 92918464454791) (lf 1548465) (lf 1071984270166999238) (lf 3342667)) (node (lf 47830836387863) (lf 110514274869385) (lf 62129722662957) (lf 3473791)) (node (lf 303139) (lf 53331750363153) (lf 2056419) (lf 15435874334)) (node (lf 15906218125) (lf 68725718605853) (lf 1157563659344281824) (lf 16912449603))) (node (node (lf 112710479126669) (lf 1728707) (lf 66528037642341) (lf 3473761)) (node (lf 87971199090824) (lf 1794255) (lf 139104127393965) (lf 131951059927056)) (node (lf 125355869667493) (lf 123709085524113) (lf 8523800679) (lf 16107044899)) (node (lf 11879653521) (lf 16980353229) (lf 3440913) (lf 126458199326806)))) (node (node (node (node (lf 4630683653) (lf 15435915366) (lf 4630683653) (lf 4630683653)) (lf 103366241058964) (lf 1153045214430625952) (lf 3260715)) (node (lf 7674638256168252833928) (lf 98530627489893313900199942) (lf 136905372803301) (lf 3342703)) (node (lf 121506572181645) (lf 15906611405) (lf 62129722695761) (lf 138548666662936)) (node (lf 92919941079177) (lf 14765670548) (lf 14020088513050675347516) (lf 109963242962996))) (node (node (node (lf 891803995215036551) (lf 138555109113976) (lf 891803995215036551) (lf 891803995215036551)) (lf 11658900734477227884572) (lf 1062977070778040484) (lf 3227975)) (node (lf 86321931657363) (lf 44535120453701) (lf 1925227) (lf 3219847)) (node (lf 53328528777241) (lf 16040714439) (lf 958547) (lf 136349911810076)) (node (lf 4094042157) (lf 6241869907) (lf 210015244697710) (lf 15033983072))) (node (node (lf 110512261111943) (lf 2105521) (lf 1071983720075411622) (lf 3359063)) (node (lf 1253401) (lf 1044949476249747652) (lf 68726792429645) (lf 85771570872336)) (node (lf 1351717) (lf 123709085573321) (lf 1859763) (lf 16912449566)) (node (lf 7449468967) (lf 68725718491165) (lf 3227907) (lf 117661166649416))) (node (node (lf 1171471) (lf 42336097181701) (lf 66527500738601) (lf 3375461)) (node (lf 50029859676187) (lf 1053962173398220994) (lf 1957999) (lf 85772107743256)) (node (lf 56627600613383) (lf 8265082710607389065360) (lf 1693419988264583272) (lf 98967321215016)) (node (lf 1466419) (lf 123710025195735) (lf 3375385) (lf 138552827412566)))) (node (node (node (node (lf 1543577607) (lf 138553901154406) (lf 1543577607) (lf 1543577607)) (lf 8120606745) (lf 1053968771944571074) (lf 3391797)) (node (lf 12013707411) (lf 113812943986823) (lf 136904835899561) (lf 3482023)) (node (lf 17044242358287) (lf 5436465223) (lf 13577312604388730732592) (lf 92369446043676)) (node (lf 128104984289445) (lf 1761367) (lf 14020088509751603462204) (lf 126455917625396))) (node (node (lf 40133852209157) (lf 12684992669) (lf 1892455) (lf 3457353)) (node (lf 12147925139) (lf 57729796874249) (lf 1007723) (lf 3441021)) (node (lf 10805813401) (lf 1712209) (lf 974899) (lf 11274616862)) (node (lf 11879686309) (lf 14832853147) (lf 17249050873) (lf 15436636262))) (node (node (lf 110512261243017) (lf 140750106263712) (lf 57731273498697) (lf 3490135)) (node (lf 1677893641) (lf 1044949476249747592) (lf 139104396091621) (lf 98965710602256)) (node (lf 55528894341157) (lf 123709085573265) (lf 8121131109) (lf 548899)) (node (lf 62125695672361) (lf 16980353243) (lf 3326211) (lf 13422649416))) (node (node (lf 13825605775) (lf 125907840344261) (lf 62129453998121) (lf 3506533)) (node (lf 14631010459) (lf 7315529805) (lf 69826572574799) (lf 98966247473176)) (node (lf 127004935774343) (lf 6107619411) (lf 17181909224) (lf 117659019165736)) (node (lf 1466515) (lf 1843297) (lf 3277083) (lf 15033262176))))) (node (node (node (node (node (lf 1597575) (lf 15033417824) (lf 1597575) (lf 1597575)) (lf 4094074901) (lf 193520556703776) (lf 3227941)) (node (lf 114909770817673) (lf 47834058006599) (lf 128108608659625) (lf 3457383)) (node (lf 51131384602653) (lf 7315628109) (lf 110621361578709332567638062) (lf 123155503644696)) (node (lf 2751782949) (lf 1728659) (lf 8523833435) (lf 15771959336))) (node (node (node (lf 4765048839) (lf 16644923512) (lf 4765048839) (lf 4765048839)) (lf 33539064504349) (lf 107598678058756990325784612) (lf 3326265)) (node (lf 29139004465171) (lf 118211393151111) (lf 136904835670185) (lf 3408249)) (node (lf 1318945) (lf 7449731087) (lf 8892402629997261095088) (lf 117658213859356)) (node (lf 1044931881915957384) (lf 1540295949585793046) (lf 1153060609606779068) (lf 138550545711156))) (node (node (lf 40134926082057) (lf 139100905971869) (lf 108203214782563847118569510) (lf 3244363)) (node (lf 810733705035423890) (lf 12101532530700077023240) (lf 1941613) (lf 3383707)) (node (lf 15100813465) (lf 62127843418185) (lf 811059) (lf 14362001438)) (node (lf 15906218149) (lf 1810525) (lf 17249018097) (lf 16107724912))) (node (node (lf 24740957921293) (lf 811075) (lf 66527500755017) (lf 3375457)) (node (lf 10738671764) (lf 1794253) (lf 132507057627309) (lf 125353990062096)) (node (lf 125906229469349) (lf 132506252353741) (lf 8523817079) (lf 15301640227)) (node (lf 11879686289) (lf 15101304989) (lf 3383707) (lf 13422805064)))) (node (node (node (node (lf 4630585349) (lf 136354743648356) (lf 4630585349) (lf 4630585349)) (lf 103366241173668) (lf 1153045214564942032) (lf 3326247)) (node (lf 7674638247921714299016) (lf 56629748359175) (lf 136904835915977) (lf 3309933)) (node (lf 88521223397525) (lf 14832738501) (lf 1974385) (lf 15771828248)) (node (lf 3288670217) (lf 14832787605) (lf 2072701) (lf 11275321384))) (node (node (node (lf 11208351879) (lf 136355548954736) (lf 11208351879) (lf 11208351879)) (lf 68723570810925) (lf 128108474179749) (lf 3547567)) (node (lf 29139004465157) (lf 8486430125394151096454) (lf 9150634525732254580904) (lf 3506553)) (node (lf 53328528793625) (lf 16040730831) (lf 974965) (lf 10469859356)) (node (lf 1925293) (lf 14899929286) (lf 1720444884832141422) (lf 14362001475))) (node (node (lf 110510650499207) (lf 1548449) (lf 1071984270166999206) (lf 3359055)) (node (lf 47830433718279) (lf 114912455614601) (lf 68727060930637) (lf 3506559)) (node (lf 319523) (lf 62127843385361) (lf 2056403) (lf 1925150)) (node (lf 8707709976289488437388) (lf 68725987057741) (lf 3162371) (lf 16913031292))) (node (node (lf 112711552868493) (lf 1859779) (lf 62129454227529) (lf 3490145)) (node (lf 1269787) (lf 1925327) (lf 8855504637150434525356) (lf 136349106503696)) (node (lf 125356406538405) (lf 132505178546321) (lf 8523800663) (lf 16643981347)) (node (lf 16174686377) (lf 14832738461) (lf 3178773) (lf 15772336214)))) (node (node (node (node (lf 4630814725) (lf 15772467302) (lf 4630814725) (lf 4630814725)) (lf 1458342) (lf 1859683) (lf 3309867)) (node (lf 1204243) (lf 98531217785703672605851654) (lf 132506789388489) (lf 3375473)) (node (lf 8117414157133615939732) (lf 14832738445) (lf 13577312605488510992464) (lf 10201579544)) (node (lf 128104447402149) (lf 14094467220) (lf 14020088513050675216444) (lf 117659824472116))) (node (node (node (lf 1122313) (lf 16644030584) (lf 1122313) (lf 1122313)) (lf 12685058221) (lf 1044961022799544484) (lf 3375433)) (node (lf 99516071190675) (lf 40136939708425) (lf 893035) (lf 3375485)) (node (lf 53328528777233) (lf 13893165199) (lf 1007735) (lf 138548935098396)) (node (lf 7315267629) (lf 12765696388745191374874) (lf 1720444884832141422) (lf 15301640259))) (node (node (lf 92919001391241) (lf 2105505) (lf 1908841) (lf 3408215)) (node (lf 1677910037) (lf 936859236700815496) (lf 68726792429613) (lf 9663922192)) (node (lf 55528357437477) (lf 132505178595529) (lf 1728691) (lf 1032222)) (node (lf 1450033) (lf 12839492372788972978204) (lf 3252619) (lf 123158724870216))) (node (node (lf 17043571204103) (lf 55530236715013) (lf 57731139051561) (lf 3391845)) (node (lf 10404369013426366930962) (lf 1679437) (lf 69826572574823) (lf 10200793112)) (node (lf 10846892702916925472774) (lf 8855378520966094717072) (lf 17181909224) (lf 11274838056)) (node (lf 3959857203) (lf 123710025162959) (lf 3408153) (lf 14362329174)))) (node (node (node (node (lf 2617319431) (lf 15436071014) (lf 2617319431) (lf 2617319431)) (lf 8120508441) (lf 1876069) (lf 3473717)) (node (lf 14161191059) (lf 127008023060679) (lf 128108474212521) (lf 3359091)) (node (lf 10551681742394114621454) (lf 7449747535) (lf 132507192107217) (lf 98966515908636)) (node (lf 128104447385737) (lf 1540295949585891398) (lf 141304224768221) (lf 12080472116))) (node (node (lf 40134925950981) (lf 16980091053) (lf 61029942616135) (lf 3490121)) (node (lf 99516339658901) (lf 12101532530700077023300) (lf 1941739) (lf 3473789)) (node (lf 10805813393) (lf 53331750412361) (lf 1007715) (lf 12080021534)) (node (lf 11879686285) (lf 16846151899) (lf 141304224686305) (lf 1925187))) (node (node (lf 756688309946753158) (lf 1597507) (lf 57731273498665) (lf 3539287)) (node (lf 10330320810210796666888) (lf 1044949476249731208) (lf 132507057823949) (lf 9664225296)) (node (lf 55528894275589) (lf 132505178595473) (lf 8121131061) (lf 1597475)) (node (lf 62125695672337) (lf 14832853149) (lf 3350935) (lf 15772221512))) (node (node (lf 13825597574) (lf 15369576645) (lf 66527500509225) (lf 3539301)) (node (lf 14631002258) (lf 5436448781) (lf 69826572574767) (lf 10201096216)) (node (lf 15503515783) (lf 5839151123) (lf 2056315) (lf 123156577386536)) (node (lf 1482805) (lf 193520556802128) (lf 3391773) (lf 15772418144))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xe7a41dc28b073d 0x12c005483d8522 0x21062c085b0907f 0x210e29d85410b61) (w 0x19da422c0530015 0x211e34c86778d76 0xe861d3853b0741 0x19521d3c2390421)) (q (w 0x212e31b88498d8e 0x19a4426c6bb0d71 0x100c428c593109f 0x215626a83cf10a7) (w 0x16ba42bc555089d 0x1374141485989ee 0xe142c585a30726 0x43c04d80fa90b7))) (q (q (w 0x14f42a483a281f7 0x168c2a78394821f 0x217636386c48a93 0x165c2d8885f8d6e) (w 0x218e2c088618ade 0x21961fb8299075d 0x164c433c84d0d31 0x3341d048698a2e)) (q (w 0x1e9c26e879a90d7 0x1724402486d8f46 0x1064220486f8b7a 0x19a435d85fe90e3) (w 0x1b1436386a48bff 0x21d6061839490e7 0x199a43bc5bd1071 0x21ee36288798d8e)))) (q (q (q (w 0x1a7c2a5487d880e 0x123c2bd45e78bce 0x21fe43b88368d3f 0x2206343869d0cb5) (w 0x1c0c384849b0e25 0x221633384009107 0x1952443c49f0865 0x22261cf887990f2)) (q (w 0xa7c445c17b08a1 0x19be338866e911b 0x16b2447c29f0759 0x224e1cf88918a82) (w 0x6c244ac27b0725 0x225e0b181671016 0x15f244cc45b0ff1 0x30c38f489b8942))) (q (q (w 0x227e0f181b0913b 0x1052450c27b0735 0x17fc20448a386d6 0x30c3ca41098212) (w 0x229636386968bff 0x16aa453c4a70af5 0x15442d248a989ba 0x22b606187a89157)) (q (w 0x192a457c0c30f45 0x6b417086170cca 0x22ce0bc82169163 0x22d605e81fb0421) (w 0x224a45bc0bd0015 0x2a192c325064e 0x8ec2d343278542 0x6b42ef86189127))))) (q (q (q (q (w 0x22e61c183948c33 0x6c245dc2470b4d 0x15bc41b48bd89ca 0x2276060889c917f) (w 0x842460c3f10729 0x6f40d848c383f2 0x187635d861c918b 0x1122463c7cb0015)) (q (w 0x2ec1cd44498ada 0x1c4423687089193 0x23360fe800a9197 0xc9a467c1470f31) (w 0x51c3f4432784d6 0x234e26385aa91a3 0xbd246ac6ab0d51 0x1a0246bc3e307b2))) (q (q (w 0x161c2d846818d8e 0x236e2ab821691b3 0x6b246ec58b0789 0x229436246178c2e) (w 0x124c0be81a6914b 0x238619a850c91bf 0x5ec15188cd042d 0xee418782f4919b)) (q (w 0x238e20984150666 0x239627281e50a59 0x2a473c8430745 0x7bc0d347438e86) (w 0x90412e48e9894a 0x1aac35e48eb827a 0x23be225857a91db 0x2282478c3d30b2d)))) (q (q (q (w 0x4dc20248a187de 0x23d602c80ea91e7 0x165a47bc6990a39 0xe0c1d548f9878e) (w 0x23f642f859491f7 0x10da2cfc59f0ab1 0x1aac32c48ff84fe 0xe7c481c6cb1203)) (q (w 0x241e355863a920b 0x242e16389098cd6 0x1a8c2ea490d880e 0x13c2487c0030c26) (w 0x24462198437038e 0x101a489c2450361 0x21441ff49158cde 0x178c35c859690a3))) (q (q (w 0x1ae642785968bc7 0x14fc21149178812 0x246e2b7839e9233 0x6c248ec4e90865) (w 0x56c21342498492 0x248643d85b0923f 0xffa2eec5df0bb9 0x19c432e45df8cde)) (q (w 0x248e2bf85b08cbb 0x1022492c34b080d 0x22242014927909e 0x24ae1a584089253) (w 0x18fa35cc6b90805 0x17942fd492d8ce2 0x24be1a884068bf7 0x17562eb85d50005)))))) (q (q (q (q (q (w 0x83a2ebc3030b25 0x1794308493183f2 0x13242e387a28c23 0x13243c449338f36) (w 0xb1a49ac7810b8e 0x11c49bc34b08fa 0x17962f286229273 0x6b2311c1ed0129)) (q (w 0x5a4498490f921e 0x24f648484089277 0x6b249fc34b057d 0x11dc40646138c26) (w 0x191e32382e09283 0x1a6a121c2430361 0x250e336869b8d3a 0x84231cc6770c71))) (q (q (w 0x1a7431e49458386 0xd2c1a886e28c7b 0x25262758434928f 0xa4a5c5430b61) (w 0x100a2e7c5d10b9e 0xf1c1ca45d1826a 0x199c201494d8146 0x2424a7c13507a6)) (q (w 0x79c048495180d6 0xe8443c840692a7 0x255e066874492ab 0x15624acc3d31279) (w 0x1ae24adc38703fa 0x25762b18231025a 0x16524afc4c90b25 0xffa4b0c4d1045e)))) (q (q (q (w 0x14dc444496390f2 0x17407648898806 0x259e2a0839e92cb 0x8444b4c2370361) (w 0x16b4452851892d7 0x25be27f81d912db 0x19d24b8c383072d 0x17242bc49738d8e)) (q (w 0x25de0c3844492eb 0x11024bcc28b0741 0x25f61d2897b8a8a 0x16942a881bd041d) (w 0xd3c163497f8382 0x1bbc1b6808e9303 0x11c02080750fc6 0x180c06f8125006e))) (q (q (w 0x196436386ab0bea 0xdb416b40758caa 0xdc02082710dde 0x17d433a80df084e) (w 0x14d442186c50d8e 0x1d44bc83a30fc6 0x117c20c80cd0ae2 0x3cc07a88b080eb)) (q (w 0x19564b986c486db 0x203a32cc8a50a35 0x6f40b481c500ea 0x206c41381b1106e) (w 0x4a4051893102aa 0x7e410880c50e6a 0x1d610f82190f4a 0x85a4b9c6590b59))))) (q (q (q (q (w 0x25d43d2898383f2 0x1b2a4c2c21f0432 0x17142bb49878d56 0x262e035811a9313) (w 0xea24c6c8ed0cf1 0xe2c1d6498f87ee 0x264e1c183ac9323 0x265610f89750fe6)) (q (w 0x1f2c03a817f116d 0x25a40fc87530422 0x87c41382190f4a 0x265e140839280eb) (w 0x1d64ca80751309 0x261611d882912d1 0x6c24cac6710d11 0x126c2bd4999847a))) (q (q (w 0x26564ca863e9337 0x1e9203ac97500e9 0x22dc108499d92ea 0x9ac4c1803312d2) (w 0x267e4ba882703f2 0x142a4d0c033042d 0x87c4cf49a3866a 0x140428188b0933f)) (q (w 0x269e2a28444934b 0x22da03ac99f00e9 0x1d44ce48b784d6 0x236a03ac21f0432) (w 0x26840c0499d8302 0x39a4cfc3ad042e 0x266412e49a98186 0x26b60f481b09357)))) (q (q (q (w 0x14fc22049af9356 0x26ce06182129363 0x26d61f483610829 0x1a1233cc6ab0cf1) (w 0x26de2db8987930e 0x1a1a4b9c58112e5 0xfdc20946878d3a 0x1e448749b986b6)) (q (w 0x49407980f100ee 0x165203cc12b0242 0xa1422a40f38992 0x166a4ddc4f5121f) (w 0x85a2cdc429131a 0x85a225c3ad0896 0xac03149bd82e6 0x19ea4dfc0eb042e))) (q (q (w 0x120c2bd467b8d3a 0x270606182108d3b 0x9724e1c5510421 0x23b435449c5935a) (w 0x1604354c5750b2e 0x212435248ed8ab6 0xa2c2ba83a1138f 0x1bf438789689393)) (q (w 0x15d24e5c7130436 0x271c1d1487390e6 0xf942d549c78aea 0x273e38a85c3139b) (w 0x27462b388731081 0xebc04f89a10015 0x274438b49d38756 0x5a4384855d08ea))))))) (q (q (q (q (q (q (w 0x1c4c38781b11262 0x6c449881c7139e 0x272c10d86fd0e1e 0x1d64ba80750e26) (w 0x39a4e5c1f91381 0x275606189cf828e 0x1f824ebc4dd0b49 0x11424ecc7f10516)) (q (w 0x231410a49db805a 0x30c1cb49dd84ba 0x164c433851c93bf 0x27862aa820e90cf) (w 0x277a4f1c34f0591 0x7ec10949e58706 0x17762ee800293cf 0x42c086806706d9))) (q (q (w 0x160443340678256 0x106c240845093d3 0x27b602282c893d7 0x27be23d84751019) (w 0x209a4f8c17f042d 0x78437949f38af2 0x78437249f59066 0x27e620c844293ef)) (q (w 0x84a4fdc02b042d 0x13dc28c4945928a 0x27fe20c844493fb 0x15fc2d44a018516) (w 0x15c45004a03898e 0x28160e385aa9403 0x1d24e8c55b13a1 0x784371407593aa)))) (q (q (q (w 0x1aac34249d58fc2 0x281e1f283948d0b 0x1e84504c23f0361 0x5aa505c0750436) (w 0x106c47f8a0d8386 0x11d43ca879d0f36 0x60c22b847f08d2 0x2846015800a941f)) (q (w 0x283c509c9d10f51 0x86c03a8a0b0f4e 0xeb4016800a9417 0x1e9a507c55703fa) (w 0x15442d28a1593a2 0x3ac05c8845137e 0x11ec0f381c101ce 0x27143d187a90362))) (q (q (w 0xff4467818304ba 0x1d410d87a10f26 0x284407549bf9416 0x1ea423d89d09417) (w 0x170c2e587a70f46 0x26fe03a821b137e 0x18c037836912a5 0x60417a807f053e)) (q (w 0xfd41fb81b11322 0x85c4e98a0b0056 0x1be07380eb141e 0x6c24a9c4551035) (w 0x283e29489d38396 0x82a508c41b0899 0x180c310807902b2 0x18ec31f86ab0ce2))))) (q (q (q (q (w 0xa2c240881a82b3 0x9c414182c3086a 0x10541c9833d06ce 0x283a301c7e30f96) (w 0x283e1ad84130672 0x1a408e82231349 0x82c0c680850106 0x18a436586210b6e)) (q (w 0x56435586710bda 0x180c40d863b0c7e 0xa0c21a84570902 0xfec19e83670766) (w 0x235c20884150726 0x1f243e58825141e 0x8942b7839d0ede 0x282441a85810ac6))) (q (q (w 0x266439a87530256 0x20e03a87a5104e 0x25cc27a84f712a5 0x11f40f0811d869e) (w 0x70c0e58083105e 0x7d42aa81b10366 0xb437787e3049a 0x20fc422821711b6)) (q (w 0xdc05c8a0b0016 0x1f2c07380eb0146 0x51c50488350ade 0x2732041c9bf104e) (w 0x97441381b10382 0x5664df81470106 0x1f8c2aa847d0239 0x2c4228217005a)))) (q (q (q (w 0x56441a80b91416 0x15bc3e580e701d6 0x1bbc4e2882f03ae 0x97441381b103ce) (w 0x20dc4df81470106 0x13d422a4083937e 0x55403281ce823b 0x16541058085098e)) (q (w 0x4ac0fa81e1069e 0x85c37787e30462 0x282c41f88450e6a 0x17ac30d80b90182) (w 0x16c436286c70d6e 0x94412a87530362 0x39c07580a3006e 0x16042b187cb104e))) (q (q (w 0x20d441788370ade 0x51c04185c30b96 0x20e4df80750f4a 0x51c041806f0fe5) (w 0x26fc0c188270f96 0x20e317860480df 0x1ba042c8fd1081 0x87c3d2406f92ea)) (q (w 0x86438941598dfa 0x5660ac82238436 0x5622f5c2850759 0x1be03a806f12ea) (w 0x271203ac56b117d 0x12fc2d245ed92d2 0x8ec10889dd0aa2 0xbe017807e8c07)))))) (q (q (q (q (q (w 0x14322c6c4c50b19 0x9ac158450d8982 0xabe13582ae8563 0xab220ec26f0839) (w 0x9a414142ad84d6 0x142e260850a8507 0x13c2277c4bf09dd 0x12fc27944f1897e)) (q (w 0x181626088e089e7 0x226a314c4c11345 0x2fc1d345c58b8a 0x136e25b84da874f) (w 0x5da26cc4b709b1 0x9941c04177829e 0xa5613182948703 0x58214bc263052d))) (q (q (w 0x12e42834161829a 0x9e613082788a0f 0x237a282c4b90a09 0x1174500463b80aa) (w 0x19c62b8883a8c7f 0x25e2355c5711079 0x9144bf46c5819a 0x20ee2b388ec8f97)) (q (w 0x238a41ec56f1081 0xbc442d483f84d2 0x21562b08854908b 0x257242dc26b1199) (w 0x15c44e448bf87a6 0x166e2b0859a919b 0xa46bc4b91349 0x174c00145db8bb6)))) (q (q (q (w 0xe2ec80028ba7 0x6b200cc5e10031 0x190c17041ad8c2a 0x178632282e08bb3) (w 0xb8230ac64905c1 0x193417046438c96 0xca6327832885c3 0xeda1c0c6530701)) (q (w 0x1a842a543b78cc2 0xca636383288a97 0x621dbc6c7076d 0x1aec2a540198d76) (w 0x180631786008a97 0x174a2ecc6b30bb1 0x1ad42f045d38d6a 0x17a635185e88bc3))) (q (q (w 0x181a2f8c6a30be1 0x1a8c30546078d46 0x18be35186308c17 0xa318c6a30c69) (w 0x1a4c0d640038d26 0x18563498614835b 0x190a2edc6650bb5 0x18b430746358cca)) (q (w 0x189e31686268c1f 0x2a316c7c30015 0x9b400542eb85d6 0x9a6134800a84db) (w 0x2a321c75f0015 0x97c00546458f82 0x9ae135800a84bf 0x2a137c26f0015))))) (q (q (q (q (w 0xbc400542e585ca 0x19263bc800a85e3 0x2a325c7b90015 0x1f3c005464d8f5a) (w 0x194e3e9800a8c9f 0x2a330c7c70015 0x1ef400546658f62 0x1a86380800a8d27)) (q (w 0x2a351c7b50015 0x1b8400546b38f26 0x2e391800a8d6b 0xbd2004c00905e9) (w 0xb9c4224007800e 0xc962b7832485eb 0xb7a35dc4671199 0x1b1e1b5849704fe))) (q (q (w 0x84c370c94502d9 0x1c00488c68e03 0x15840794723904e 0x13bc0e585a681e7) (w 0xe6c188854f0ebf 0x15261f28549072a 0x1de60d281bd02e1 0xe5a3c9c16713cd)) (q (w 0x2e432447ad84e2 0xdac25282dc8f63 0x1e54145879c8f6b 0xdfc14685d48f73) (w 0x1e723dec3a30742 0x1e6a3e0c7a309ee 0x204a3e1c7a308da 0x1f623e3c7e708e6)))) (q (q (q (w 0x20623e7c46d08f2 0x9b23e9c45b08da 0x168a422c8db02f2 0xd6c207475f8ebe) (w 0x15742af879a919b 0xe4c188875e91bf 0x1e54239879a91c3 0x23b60bd844e91c7)) (q (w 0x9740f3c1e70361 0xe624a9ca0911fb 0x1f2c0d8495d84e2 0x14fc2c947cb84ba) (w 0x158433b884d0846 0x268e1a582c892ff 0x13ba4d2c93d0591 0x7040d849bf838e))) (q (q (w 0x8ec3e549c98b56 0x83c0e3816c8f97 0x27762d585a70aa2 0x279e1a1834905c1) (w 0xeb2500c4cb0a2d 0x79c3774a0b8a9e 0x21ec2014a0f904e 0x11ec238880e942f)) (q (w 0x234e1e388d29433 0x100a001c0030be5 0xa7416b45f38796 0x287606283949437) (w 0x16b250fc3ed1129 0x1c3294a039406 0x13dc2204a21905a 0x108c3b34a238832)))))))) (q (q (q (q (q (q (q (w 0x17d2512c14d02a6 0x20c0904a2790ba 0x13242104a298da2 0x99c3db87cd1457) (w 0x16040794a2d84c2 0x186630c89e6945f 0x16ba518c5cd04b9 0x1a3426d45af83a6)) (q (w 0x194226dc4b70bb2 0xea21a9c3530bb2 0x177431945d9853e 0x18ce130801504f2) (w 0x2ca25dc4bb0845 0x9422240038006 0x74c0e889f88ca3 0x28ce33d86ac8d1b))) (q (q (w 0x194251ac23b1185 0x106421040238046 0x28de11d89308ca3 0x28e63e685c10f89) (w 0x12f625e84b90b59 0x28ee41c85c11065 0x27fa51ec3830731 0x12dc25d49ff8ad2)) (q (w 0x135c0da85948977 0x28761c18a1c947f 0xa520c33f058d 0xd341644a438132) (w 0x24003864a948b 0x29261c1888e948f 0x1aba525c56913f1 0xc3c1f94a4d925a)))) (q (q (q (w 0x1a1c3564a4f872e 0x294e004826a94a3 0x136631a868f09b1 0x1fbc00480070cc9) (w 0x242648482c88d1f 0xa841d64a55880e 0x242e485840894af 0x16ce2da85370b65)) (q (w 0x261c2d945b590ba 0x296e152845494b3 0xb1252ec54f0725 0x3144614a5f84ee) (w 0xfb43914a618472 0x17661c185d894c7 0x29961ab83630e45 0xe541cb830f0505))) (q (q (w 0x2102534c0bd14cf 0x5b44984a17942e 0x29b627285a494d7 0x1ae2537c1b11226) (w 0x1c1344a718b02 0x20b40048a2094e7 0x16d62da86669443 0xdca4a0c47d1281)) (q (w 0xd3452a4a758656 0x29e62e3857894ef 0xffa53dc2ab0759 0x31400549099212) (w 0xa641508a5294fb 0x29fe4a1840494a7 0xb72540c5830b25 0x2f453e4a83809e))))) (q (q (q (q (w 0x1076261841c94fb 0x100a542c0bd072d 0x61428c4a878cde 0x2a2634d842313f2) (w 0x16b2545c38b04d9 0x16b243dc40310f6 0x1b408d4a8d8b02 0x314121821080db)) (q (w 0x29160218a448487 0x108250eca1d0e39 0x13562b0827309aa 0xb02547c3110505) (w 0xc7422042c1850a 0x2a4e2038a91863e 0x1eaa54ac6910a0d 0x2a5e1318261057e))) (q (q (w 0x14ee29d85410d51 0x14dc354c8d50ae9 0x2a6620186b90cd6 0x23be22688ef089d) (w 0x100c54dc66f0d5d 0x2a7e13f8396953b 0x2a8609a83d310a5 0x2a8e25085c70af9)) (q (w 0x2a9609c834d080d 0x39c07580530f61 0x2aa61aa8412954f 0x21a627b858110d1) (w 0x15b427b858112d9 0x2aae2dd857892db 0x1ca556c0b901cd 0x24c0df8317022a)))) (q (q (q (w 0xccc1584073811a 0x45614f8990811b 0x15d218bc147154d 0x13742d14aa788ce) (w 0xeb401687b0955f 0x2ac61c180e701d6 0xfec17382f506ed 0x1054208832d1562)) (q (w 0x28244e24ab387ca 0x170c4a98ab2956b 0x2ace18b8787028e 0x3aa55bc3c710c5) (w 0xb41574ab9828e 0xeac1d683f71577 0x276e01589da957b 0x1a9455fc85d1079))) (q (q (w 0x159c2ad85751583 0x276c3d880e69587 0x11cc3c187810836 0x1df4561845708ce) (w 0x2acc3c683170ef6 0x1e2c3c78ab9028e 0x82a18bc1471562 0x25d418b4ab38bca)) (q (w 0x2b0e145890c862f 0x2b163d889fb01d5 0x21743c1811d0b65 0x101c48686670516) (w 0x1b6c09b834d0f1e 0xac025802d0ef6 0x3ac2aa803700a6 0x1dfc5588ac50efa)))))) (q (q (q (q (q (w 0x30438e87b1062e 0x276a558c457023b 0x11cc3c187810836 0x15ec3c54ac588ce) (w 0x14c3bd811d158a 0x39c3d88ab101d6 0x2ac622b857a823b 0x16041188351122d)) (q (w 0x1b6c3c687890ac6 0x16f42e3878f0e3a 0x2b16093813d0286 0x2b1e10b802b01d1) (w 0x2b1438e83d30f19 0xe8a562c13d0b7a 0x15e243cc40310f2 0x47418b877f158a))) (q (q (w 0x2b262de8578958b 0x131c2104acb8f1a 0x2a4c0ae84da959b 0x1a0433784270842) (w 0x1a9c35286af0cee 0x1e0c2b584190aea 0x9fc245877d0f02 0x115c2af877714ae)) (q (w 0x1df20aec2710a1e 0xafc2b58285075a 0x19ac46a89070aea 0x5743bd834d080e) (w 0xe541c987b104e2 0xf1c1e883d30796 0x57622b855f024e 0x23542ba85670f1d)))) (q (q (q (w 0x157c2018acf8cd6 0x50c36d845702ba 0x576093813d0e3a 0x1e241a88acf080d) (w 0x1b6c22b815d159f 0x576093855f0286 0xf4c3c6824f0b4d 0x2b463378403078e)) (q (w 0x1df42b585750d5e 0x115c0ae854f0706 0x49c2af813d0e3a 0xf4c1188a9882bb) (w 0x2a6c2034ad38abe 0x17045674ad58aea 0x157c22b8ad30f1a 0x4f438e812702ba))) (q (q (w 0x169a0aec1430db6 0x100c1e3824f04ae 0x2b4c357878d0cde 0x15ac2af81270aea) (w 0x2b460938ad0959f 0x2b5e3c0846d0f11 0x1e342d284eb09ca 0x93c0d8878f107a)) (q (w 0x2b44367854f0f0e 0x4f438e8acf04ae 0x2b3e1c1877d0a9e 0x22fa568c0a30415) (w 0x178c3644ad98b02 0xf4c11888410b02 0x1e24272852c95b7 0x43256ec33d06a2))))) (q (q (q (q (w 0x22c41028209060a 0x13fc27e84210846 0x13ac3c4878108da 0x16242d284c709ca) (w 0x16c446c857f0a7e 0x180433b885d0b66 0x101433986690cce 0x6cc3c287770eb2)) (q (w 0x157c2b38adb0f1a 0x1a1427b8a4a8413 0x5fc365846d0f06 0x16c43c4878102e6) (w 0x15fc27284eb042e 0x169c2d587b10aa2 0x2b7410483c7072a 0x1e3c2b38adb0f1a))) (q (q (w 0x1e1c12782530362 0x50c36d8acf02ba 0x1e2c2af813d0e3a 0x1dfc08e8127158a) (w 0x2a6c2ba415d862e 0x47412b815c8413 0x57623c8574823b 0x2b52182c5c11569)) (q (w 0x15ea36dc4790696 0x16e42bc47b18912 0x2b3e46d83ac958b 0x9b256ec3510a39) (w 0x4f40734adf80a6 0xaba05fc0bf15c3 0x2b8e1d683ab0666 0x2b9627c82890881)))) (q (q (q (w 0x146a573c4f70b65 0x8ec3ba4a7f94fe 0x10c40b64ae9823a 0x155c2d289df038e) (w 0x2ba410882150aa2 0x2ba608e87750186 0x2bae08e89cb0ee9 0x155c1c38ac704d1)) (q (w 0x1684576c8750736 0x1dd40618ae915d6 0x10bc0b64ae9823a 0x2bc612d80e695df) (w 0x2bce06185570422 0x25142ac842d02d9 0xfcc1dd81f90426 0x2bcc4ef8875061e))) (q (q (w 0x1dd40618317017e 0x21e2216cae9023a 0x1c72579c6b90a82 0x160435c812d017e) (w 0x156c112878f0e7a 0x15e43c58ae90f1a 0x1dfc08e8775085a 0xf1c57640bf862e)) (q (w 0x47608e87750186 0x2fe08e80bf15d5 0x16a208ec9270b39 0x1624458431789d6) (w 0x16cc2d8832309fe 0xc8e424885d073e 0x15d4216ca9b07fd 0x19c2575c56b15d3))))))) (q (q (q (q (q (q (w 0x119c4e849a7934e 0x2bd6352857495db 0x10ca54eca9d0ae9 0x287257bc4830836) (w 0x1dd250ec3c707a6 0x2fc37d821d14c2 0x100a57cc3d30e3a 0xf1c2bf8afb9242)) (q (w 0x71c2d58afd8b4a 0x1e1c39e81b1025e 0x1dd451b878f0ace 0x2bfe05f86fb043a) (w 0x101c27f85890c31 0x19bc2d988d90b62 0x15d435286af10ba 0x5a43c0855d08da))) (q (q (w 0x1cf40d8812f0366 0x28dc57f85c10f12 0x1e143bb87590f0e 0x8743ba878f0ace) (w 0x2a1a30cc0bf0df6 0x210439e86cf025e 0x159c30c878d15f2 0x2fc37d878b0f1e)) (q (w 0x2be409a86b88c33 0x1e3438e85810ab6 0x1864112823b0472 0x1bec3c5821d0eea) (w 0x23ba30cc78f017e 0x37a57cc4830836 0x1e0a57fc0cd0086 0x171c3c484f70d3a)))) (q (q (q (w 0x21ec4298579126a 0x2c063c786190b02 0x1e0c2bc869d1269 0x18644298b010ada) (w 0x1e22580c78f0b02 0x1e0c27b8b0394f2 0x21ec3c084f515f2 0x1604580852f0ac2)) (q (w 0x15da297c6190f1e 0x14bc5654b018906 0xc1c323452f8c32 0x14d42a283b50842) (w 0x15bc1d187bd050e 0x10a410287749597 0x158426480f3143a 0x15e42de878d0b02))) (q (q (w 0x2b2c3be86190f1e 0x21344248907057e 0x19ac06c803d0cee 0x101c52a86690cce) (w 0x1e143bb87590696 0x14bc3c780bf0df6 0x93c45e85aa81b3 0x28760dc84da917b)) (q (w 0x186422b80d91605 0x2b2e2bc861881b3 0x1ef406480cf0bb9 0xca2581c64705c2) (w 0x13f41438325864a 0x2c0c194c85d1092 0x1df4333856f1092 0xf241a58383080e))))) (q (q (q (q (w 0x171c3c687890726 0xc0413b8acb0b7a 0x1ddc3ac80d904e2 0x1e3c05f86fb0f0a) (w 0x36629783c70c32 0xe84582c8810881 0x186406c857a960f 0x2c262b6885881b3)) (q (w 0x199c241885d0f06 0x16041a584070af6 0x16f42e3878d0f12 0x186406c87810af2) (w 0x4fc47e40d98f1e 0x10642b08a2a9617 0x58430386469457 0x28fc5498017040a))) (q (q (w 0x19bc211842101e6 0x1b3c33b884d0d0a 0x13dc2d686c90d96 0x158420c896d0ada) (w 0x123c3c089350f06 0xf3c2bd84570936 0x1e343c485810792 0x1dec56585bd0b8e)) (q (w 0x1e143bb852f01b2 0x145a00bc6190f1e 0x36627b8b09114a 0xe4a0b0c2710725) (w 0x4bc39e452f8706 0x5e05f86fb002e 0x25a2303c27f0725 0x1a044be46198f0e)))) (q (q (q (w 0x25d43c547859092 0x24d64628930914b 0x25f630c878704ba 0x14b251fc637058d) (w 0x1e243bd8acb86d6 0x2c3622b846d08e6 0x2742587c38314ad 0x1e2c4e6878d161a)) (q (w 0x5a40e3878112ea 0x1e1c12989310362 0x1dfc4be878f0c32 0x40c090497d802e) (w 0x48623689d08207 0x24c40d881690f02 0x172c3c6878b0f12 0x1e3c4be85c30b92))) (q (q (w 0x5c3bf87870c32 0x254e0a489528c33 0x18643ba821d1149 0x5c3bf80bf0df6) (w 0x106422c8422802f 0x18661be8878817f 0x213c2ce48a58792 0x133e1e784cf1256)) (q (w 0x28b4427ca330ae9 0x15624bec7b708da 0x13d457c4b0d8836 0x2c4e098892e9623) (w 0x9841318479127d 0x2c5e14d844c962b 0xb1258cc1670429 0x64c2274a4d949a)))))) (q (q (q (q (q (w 0x2c6e004825e8327 0x5aa519ca33084d 0x9042d54b1d838e 0x2c8602e80e8963f) (w 0x15d2591c2410b4d 0x223c3d54a339466 0xfc42d44b258f76 0x2ca611f85a4964f)) (q (w 0x247e1338261123d 0x2cae1d583330759 0x2cb61d6833307f1 0xe5a597c05701c5) (w 0xe52598c395061e 0x261c2204a4f949e 0x2cd603787769667 0x28b63db85611459))) (q (q (w 0x98c27b8b331611 0xea2599c58104ce 0x211c28b4b378706 0x9fc2194b398842) (w 0x2cf602881a69677 0xe6c2ab85a10421 0x2d060618b3f93be 0x24ba5a1c383143d)) (q (w 0x3044604b458272 0x15d25a4c383168f 0x11e44968b4b8d5e 0xd5c16f4b4d962a) (w 0xf1c0938402969f 0x2d4e097840296a3 0xb6a5aac34d0dbd 0x51c2084b578546)))) (q (q (q (w 0x8c43904b598b86 0x7bc2964b5b8182 0x2d7e13f839a96bb 0xe1c1ca4b618186) (w 0x1efc0038b1a96c7 0x2d961c38a9e9637 0x224a5b3c41b086d 0x29342ba4b698b86)) (q (w 0x2c6a526c26104c6 0x168a5b5c3f507ee 0xc2418683930a9e 0x2dbe1c483aa96db) (w 0x2db25b8c0b904bd 0x28b43e64b738616 0x247e2b2891e945b 0x118c425c84b152d))) (q (q (w 0x9943d5834b0ce2 0x2a5c4ca844096eb 0x99c13184f708c6 0x12442bd4b778f56) (w 0x2dee43e85b296f3 0x14925bec0c11171 0xb525bfc52d065e 0xa641ab849704fe)) (q (w 0x14c19682d69703 0x14c1754b83875e 0x2e1e028825e970b 0x14ba5c4c0c31171) (w 0x2e1416d4b8b84fe 0x1efc5298b1b1322 0x223c02e899e970b 0x7f405c80a0971b))))) (q (q (q (q (w 0xeac52b83c104be 0xfe25c2cb850712 0xeac5c7c2e705c6 0xd84150825f0716) (w 0x2e165c282df05b6 0x97c0fe838b1719 0x264a5c2cb8500a6 0x69a5c6c8fb0666)) (q (w 0x1ddc0bd81a5118a 0x1efc233847f0f76 0xeac1dc83929723 0xe265c68b1b0712) (w 0x1f34118883b0fa1 0xe4c39083c707da 0x27941cb80c10f22 0x154c2194b8d8706))) (q (q (w 0xe265c683889727 0x1eac2bd87c91722 0x93c4eb4b95970a 0xc1426e84330a9a) (w 0x1f343df87c51472 0x86c5c387769473 0x16c42988a4c972f 0x18dc42e87d10ace)) (q (w 0x2e6601b8b1508f2 0x10ec23f81650eed 0x6c43e884e113a2 0x2e643e28a390f7e) (w 0x2e6605b87929473 0x2e1c5cdc1fd042d 0x11fc3dd877702f6 0x5ec55e4b9d88ce)))) (q (q (q (w 0x2e345b583aa973f 0x28e43d98b9d0706 0x1f245c287ab172a 0x2c742194a398af6) (w 0x154c5b5c437163b 0x2e361b582de970b 0xe6c219831507e5 0x30c2a98385146a)) (q (w 0x2e560fc83a713be 0x39c1e381271251 0x15ac13282630736 0x2e5a5d0ca390f5e) (w 0x2e543c88ba10172 0xb7c3d54b958f66 0x1b7c203833d069a 0x2e5407581270286))) (q (q (w 0x1ecc1cf88490cce 0x1ebc2b5826504c6 0x2e5655c8a399472 0x39c05c8b871669) (w 0x28e65ca8a39028e 0x2d925cac0b905d5 0x14c0754b978172 0x2e8e2bd87c89743)) (q (w 0x2dd43d94a399472 0x2b1c4ce4ba59556 0x2ea61cb8ba78aae 0xac5d5c25701d5) (w 0x85a5d7c8db175b 0x24f454b4bad975a 0x10343d9834b1763 0x2ece1e387ab024e))))))))) (q (q (q (q (q (q (q (q (w 0x179434089770415 0xd3c16186410c6e 0x3ac01b804b0dbe 0x98413185711766) (w 0xb0e2b187ab04ce 0x264c320c02d1755 0x1f3411882c292ef 0x7d44bb87af174a)) (q (w 0x1c845d78393175a 0x30c060825f0f22 0x115c5d480a30172 0x1f143dd87770af2) (w 0x125424e869d0936 0x115c1c442c39472 0x51436f43899472 0xe243e4497781d6))) (q (q (w 0x14c4ce43898586 0x1e4406189df01d2 0x1e424cec7770436 0x127c4ce4ba58436) (w 0xb0c3e48a39090a 0xe5c1c38844933b 0x2a5c1a786de9753 0x1abc3d9892d028a)) (q (w 0x3ac2af8575169a 0x2e40618b870f22 0x1eca0a2c7ab1752 0x2d3401b804512ee) (w 0x244c1084977949a 0x1f343c881f90186 0x1ddc4bb855b0abe 0x1f2422b87bf028a)))) (q (q (q (w 0x2e9c4ef41458f56 0x21241cf49778186 0x2e1e2ba86a5169b 0x98c4bb87910abe) (w 0x1264240856b04ca 0x28e422b81450f8a 0xb0c3e4899d0ad6 0x2e420a2c3890f5e)) (q (w 0x16fc45442c3973a 0x141e0ea85068713 0x1ddc5a0891f0f21 0x1a0c45387cd0cee) (w 0x98c5118b751666 0x15bc22b85790f6e 0x247e0a2857b0fa2 0x1eac1a5884b073d))) (q (q (w 0x15bc48f87bb091e 0x98c2bd84570fa2 0x11b45c3484b84ca 0x212c3e4856b0aba) (w 0x5143db826504c6 0x5ec02e88e89097 0x11cc23a87ab0eee 0xe7c42486a50aea)) (q (w 0x1f1413282630f76 0x2d3248fc55d0ad6 0x2bd42b5826504c6 0x15ac2ae891f08b6) (w 0x16e441e87cc923f 0x246c32e86cf0af2 0x25de13282630fa2 0x1f224cec5b90aed))))) (q (q (q (q (w 0x212c3e2891f12ee 0xfe2425c1450f6e 0xccc1c989778772 0xff41c183ab075a) (w 0x2c92425c84b0f5e 0x1dda51cc47308b6 0x116c23a87bb02f6 0x2946528857495eb)) (q (w 0x1eca592c34b16ed 0xb7a599c84b12ea 0x1eac3bb836b00ba 0x11b423984750f8a) (w 0x212c3d981450f6e 0x2cd25a0cb330f92 0x2cd642587b300ba 0x2dde42581470f65))) (q (q (w 0x1f425c3c03701d5 0x2ccc3e48b918ace 0x2cd452687aa973b 0x51c0758037173a) (w 0x157442587b31682 0x5143db8b330f92 0x2ddc5c38a4c9683 0x1edc59987c90aba)) (q (w 0x5165a08457028a 0x212c3d98b351571 0x2cd61f183929097 0x2e4442581450f55) (w 0xe4a0a2cb330f92 0x5ec10b484b87ca 0xac0168ace9667 0x115c23c8ba29683)))) (q (q (q (w 0x29342b587ae96ef 0x3ac5b880371682 0x256458a4a4d81ce 0x4f43d987210696) (w 0x156c5268127028e 0x51413f87ab16ee 0x15b459287b292b3 0x15e43dd85c90fa2)) (q (w 0x51413f87ab0d3a 0x2c544ac87c8962b 0x25f65c8897c92b3 0x2e2445c8b5b0f21) (w 0x1ebc2b787d0962b 0x3cc2c983c7162a 0x2c5626485610a6e 0x97c5b883871661))) (q (q (w 0x1eec247817f0506 0x99c1318173088a 0xe7a592c457028a 0x1f425adc26504c6) (w 0x85c0fa85e70b02 0x1a0435f8b15164a 0x115c51686750cf6 0x9944be87c90af6)) (q (w 0x1edc2b0858f04ce 0x128c2bd426792b2 0x25662aa82168bcf 0x39c075805116e1) (w 0x4b4569497d828e 0x3043c887210e82 0x29dc36f47418186 0x17402b81270f56)))))) (q (q (q (q (q (w 0x1d0407480e7006e 0x247c3d783831472 0x179c3e4897d0f66 0x98613387c504c2) (w 0x2d04166814300c5 0x2e923a0c0e901ce 0x9843bb87410186 0x1ebc1c183ad028a)) (q (w 0x1f1453c87c9123e 0x12542bd426184ce 0xf4c1a68bb0923f 0x50c3d987210dbe) (w 0x29340938147027a 0x156c0a2827f0f56 0x9843db891f0f92 0xb0a36fc2670f8a))) (q (q (w 0x1f2436f82c388ae 0x1eac13387c5123e 0x51413087b704fe 0x99e0618a3484c3) (w 0x2cc419983dd1635 0xe0c1d583ad072a 0x1eca36fc2610f9a 0x1eac54b814316aa)) (q (w 0x2d0415080eb1572 0xe0c1d686df16e2 0x21244968b5b0f5e 0x159c2ba86a50d5e) (w 0x1f3413387910abe 0x1f2236fc7d104c2 0x9843e686df1592 0x155442d845084c3)))) (q (q (q (w 0x11d410b87bb0eee 0x9fc3db8af508b6 0x15ec3e482c30f56 0x5161308457028a) (w 0x3aa130c4891339 0x3e405042c380ba 0xaac54540f9871a 0xac21c6c3af0756)) (q (w 0xb5416f8335005a 0x11140ea81768dbf 0x106c44547218882 0x132442784208eef) (w 0x31410947ab8aba 0x160443d47af83f2 0x1eee2318ae48f6f 0x1f1612085c10b55))) (q (q (w 0x1c3c00380090d41 0xd541b080068f9b 0x119c23c8818909f 0x169c4e985a292fb) (w 0x160411888f0933b 0xd34098840691e3 0x1dde243877693a7 0x28b62a682410b49)) (q (w 0xe8251cc3e31129 0x2206145863f1102 0x29363b581630361 0x242a53bc0bd0c85) (w 0x1dac4b4490b8696 0xf4c0bf8a7c9517 0x1afc58485930ed2 0x289433a867b10ba))))) (q (q (q (q (w 0x1db43b284c908e2 0x29343ac85c70b92 0x1dcc2c08211042e 0x6c40b487670ac2) (w 0x7e4545820f0ed6 0x29362bc8ac90ee2 0x53c2b8828b0889 0x13242114a8b82a6)) (q (w 0x28944c68592952f 0x267a55cc7670992 0x13dc2214ae58896 0x2c56133877095eb) (w 0x29da58dc0b70c85 0x29de0fc821702f2 0x29dc0fc876b12d5 0x85c0bf8b1a92d7))) (q (q (w 0x87c37c89691186 0x7e43b584690ed2 0x25ac3ac8a4d0ede 0x1dcc4e88b1494ef) (w 0x29343b7821f0df2 0x25ae53b896b0eb2 0x1da2526c8910745 0x53c142829f13fe)) (q (w 0x2c565a080ea94ef 0x2a2a58dc3e50b45 0x243214a8b94a2 0xe0c54f4b25800e) (w 0x2dc618182be96ab 0x2dde2d483c707fd 0x110a5c3c1630345 0x29642214b898d0a)))) (q (q (q (w 0x2e7624e857a9723 0x2e8e0a9814f15e9 0x1c6a5d2c0510c85 0x30c4b24ba7826a) (w 0x13245124965828e 0xf4c1ff4ba98ece 0x82c118871a975b 0x5340a880a30182)) (q (w 0x2ebe4b5875b0ac6 0x2ebc42688f90729 0x18744b5875b0ac6 0x1d6c2b1854b06f6) (w 0x23e60a8815312d6 0x190a5d8c05101c5 0x2a2a5d9c21703fa 0x2b8438d4a8b88ce))) (q (q (w 0x18745d788f90462 0x1db247cc96b0eb6 0x128c3b38a250992 0x1d6c2b18457093a) (w 0x1d642bd8bb592d6 0x19dc4b5875b0432 0x1d6c2b18ba8976f 0x9fc1cc4ba992d6)) (q (w 0x2edc10e876e9773 0x23e437c896b0eb6 0x2ede10e86f891f3 0x23e647c85810ee5) (w 0x1c6a5ddc83d0ee5 0x4f43b2873b15b2 0x2ef64b5875b028e 0x2eea5dfc0c101cd))))))) (q (q (q (q (q (q (w 0xb7a47cc8f90d92 0x1744888433061a 0x1d9c3b4827f0836 0x11e423684610ec2) (w 0x2eee3b6876b08ae 0x1d6a5e0cba30ee5 0x69a5e1c96b0432 0x227c4754bc583da)) (q (w 0x1d6c10d87590ed6 0x7342774bc792d6 0x16f42bb43198632 0x23e456487709793) (w 0x2f3619684149797 0xe142c586070ebd 0x2db4196837707f6 0x254c5ac8415156a))) (q (q (w 0x2ad61f2876b028e 0xf5a5acc0b90c85 0x11b45124b6d85f6 0x25ac3ad855f0ece) (w 0x21141ee8392979f 0xb7c19582b1000e 0x9fc5cb849f05b6 0x10f4545876100ba)) (q (w 0x23e43b8839d0ed6 0x1be410d87590abe 0x1d6c5e5876f043a 0xa8c3214bd192d6) (w 0x227c59e4bd3972e 0x113c19a8bd3055a 0x1ddc20d817b090e 0x2e4c50f4bd38ed6)))) (q (q (q (w 0xa042748761093e 0x2f4c3b48bd11516 0x157c47c8771073a 0x87437c821b0eb2) (w 0x25ac3ad8bcb0ede 0x2ad62e18ab49517 0x28242bf851316ed 0x131c3b985b10b66)) (q (w 0x19dc42e866f179e 0x15d435386a50d5e 0x1dac545876708da 0x1be455a87650abe) (w 0x1dc44b5875b043a 0x2f2c3b7839d11f2 0x5ec59e8bb296ef 0x136a5d9c1ef091a))) (q (q (w 0x2a4c20183030796 0x1a043378a25084e 0x1a9c35286af0cee 0x2ecc3b4845b0aea) (w 0x49c38d8a8b0ece 0x1db42e08305178e 0x1be455a876516ee 0x157c10d821d0eb2)) (q (w 0x23e43b88bcb0ede 0x6ac0a9814d0ed6 0xe744b5875b0eba 0x6ac2b787728357) (w 0x1d945d3892a8357 0xe4c42583c707e2 0x2ed4213877104e2 0x1a0c34486770cde))))) (q (q (q (q (w 0x1dcc27b856d0886 0x1d9c3b087690aca 0x15ec24e84a70922 0x53c5e187591562) (w 0x25ac3ad8153029a 0x1d8c1c18a790eda 0x15b457a475d8356 0x19ec5d484830ed2)) (q (w 0x53c30d861f0d02 0x115c53c876d02a6 0x12743a083ac829f 0xe5c1ca83c71572) (w 0x1dcc2c0814f175e 0x115c56487710ac6 0x29e43b6896b0eb6 0x1be40d587630706))) (q (q (w 0x2c920a7c57b0eba 0x89446941538ed6 0x19bc1058a25080a 0x1a0c34485e50cee) (w 0x157c0a681510d16 0x25ac3ad814f0ede 0x1da40bd8ace8c37 0x107c30d8bc114ee)) (q (w 0x28c093814f0ede 0x50c36c835101d2 0x17407581470eca 0x223230dc1ab0ec6) (w 0x13dc52c461f8836 0x1d9c30f87691782 0x1d8c3b985670c36 0x1d6c10d87590356)))) (q (q (q (w 0x186e0a7876f12d6 0x11843b3861f0ed1 0x86c3ac861b08da 0x6ac3b1896b0eb6) (w 0x215a30dc14f0ede 0x2b3c10b82a50a16 0x29445d1461f82f6 0x1dcc2b3861f0ed2)) (q (w 0x1d8423c821b0eb2 0x6ac3b1876d0c36 0x1d6c0a7876f0abe 0xcbc286461b92d6) (w 0x6c427285250a5a 0x1d640f78bb30ed6 0x1dbc4b5875b0436 0x1d6a30dc61b029e))) (q (q (w 0x53c3b7896b043a 0x1dbc30d8bb68c3f 0x186e4b5875b029e 0x16940e38ba50341) (w 0x7f450481b1113e 0x1d640bd82170aa2 0x1dac30f86f90436 0x53c3b7896b0eb6)) (q (w 0x1d062af85748d17 0x115c5e086810d4a 0x53c3b785690c36 0x1da43b6896b0eb6) (w 0xe2c422468b8d16 0x1d760d587630756 0x1d9e0d588fb0ec5 0x1da4246821b0eb1)))))) (q (q (q (q (q (w 0x1d6c0a7876f0ad2 0x1da6345861b12d6 0xf1c446c2090801 0x1dbc2af876b117a) (w 0x115c4b5875b029e 0x49c3b4868b0c36 0x1d840a186d9069a 0x86c3ac84a5060a)) (q (w 0x1dbc4b5875b0ed6 0x1be4345861b029e 0x105230dc7710c3e 0xfa41b386d9828e) (w 0x1d941fb83f502a6 0x1d9c30f86f90c36 0x6ac3b187710d16 0x68c5cf81a88c37))) (q (q (w 0x70c1c187651596 0x1cec1258ad90396 0x2ef44e289ab0e36 0x115c3ac86f903de) (w 0x1dac2ba821b043a 0x1d6c2af81ab0ec6 0x159c30d858f12d6 0x1d92345c14f0ede)) (q (w 0x82c47880a3139e 0x27144d582250e36 0x1d6437c81ef177a 0x1dac0a8821b043a) (w 0x25ac3ad855f029a 0x17940a7876f0c36 0x1a2c353884d0d62 0x2d64074414d8ee6)))) (q (q (q (w 0x86c3ac805d14ae 0x1be40d587630706 0x1d6c0a7876f043a 0x19bc5d6415192d6) (w 0x2ebc06086210e36 0xdc48646218c36 0x188407380e9024e 0xa140a887610696)) (q (w 0x163c1c18bbb075a 0x1d6430d814d0eda 0x1dbc10e86f90436 0x1d8c4b5875b029e) (w 0x2d04172414d8356 0x39c07581530172 0x1d740a383f707ea 0x86c10e87590df2))) (q (q (w 0x6ac3b1896b0eb6 0x5343b2814f0ede 0x3ac5a08b58829b 0x6ac3b18bbd01ce) (w 0x186e4c38b0882a3 0x2cc41ee8b2b02a5 0x6ac3b18383072a 0xeb4320864282a7)) (q (w 0x54c30f86f90172 0x5340d587630706 0x1d6c0a88bb6829b 0x1dc40a7876f12d6) (w 0x1bfa0a6c773029a 0x116c4ff4145828a 0x54622d8a4a829f 0x288a0a9c3dd05e9))))) (q (q (q (q (w 0x158c47841ab88b2 0x14ee29a853a85eb 0x1e1230fc5c312a5 0x11b43d546218ae2) (w 0x190e2b78a4c8c83 0x6aa345c55b1531 0xe1c53441ab8ada 0x1bfe2b78a8c8df3)) (q (w 0xca238dc56315b5 0x16c37743298682 0x154463473b8f16 0x21141d647598f16) (w 0x58c51b475b9322 0x1d862b68b908ebb 0x10640ad8565084d 0x1d960048a728ec7))) (q (q (w 0x31412389c31175 0xc6408d476787e2 0x13940f5852c8633 0x1dae18885aa8ed3) (w 0xa2c1bf80c90749 0x10bc141476d8ae2 0xd2c264811c8edf 0x1c04028826c8ee3)) (q (w 0x15c440d47738aae 0xa2c22047858ad6 0x25723d5c4190883 0x21241cf82bf06f6) (w 0x22ee357892d0d4a 0x22f610f82670e11 0x16aa478c80b148d 0x5da47cc4e5048a)))) (q (q (q (w 0x3241d1401f803e 0x1440bc81a492a7 0x25ae4bf866892bb 0x1e3a4c3c4c91256) (w 0x132c21049c388ea 0x27162a2853504e6 0x26ca05bc0b701cd 0x3b2370c0c30dc2)) (q (w 0xd3444649ff828e 0x9a41f983989447 0x1b6a512c2e505e2 0x15141d14a47825a) (w 0x203423987e09497 0x1dcc51247cf8f9e 0x15843b847738186 0x1b541e986f08ee3))) (q (q (w 0x246648c80f2944b 0x8ec0d38b3d0ee5 0x3b23b9c1670472 0x1be212cc2590336) (w 0x59c0d3877300ba 0x6c212cc0c304b2 0x8e42ab8a4f05e6 0x85410982370476)) (q (w 0x65407442138186 0x3a23b9c0c30426 0x1dcc4e58259033e 0x1c62109c0c30426) (w 0x1b5212cc6d7026e 0x96612c812d0262 0x1dce1a8834d0fc1 0x146a526cbcd0821)))))))) (q (q (q (q (q (q (q (w 0x2c22527c1d103aa 0x1e4c37c487d90fa 0xb41d746f9817a 0x196632c85b28f27) (w 0x108c18184cd1161 0x16b2181c14d084e 0x33432144cd8b0e 0x29a606683a294b3)) (q (w 0x100a539c5530731 0x1e253bc40705f6 0x5341b64079829a 0x19e0a6806686db) (w 0x173a46bc14d11ad 0x5342e945cf829a 0x17760a685dc8ba7 0x176a2eac14d0ba9))) (q (q (w 0x53430b45db829a 0x184e0a686128c2f 0x1ef20d6c14d0359 0x53445847bd829a) (w 0x18ce0a686329163 0x290a001c14d0005 0x5341914a43829a 0x5360a68b028647)) (q (w 0x69a29ec53d1295 0x2a2e028894b82f2 0x2db4331c6150cc5 0x2ac62ed86169533) (w 0xf741c18b2d11f5 0x2ae642b8216956b 0x106c0bd8487089d 0x1f941a686f0959f)))) (q (q (q (w 0x109c15a844495b7 0x19dc2b2845d0832 0x2bd636586850d92 0x6f60e381bd0a4d) (w 0x106427b84590ec1 0x184c30581768ec3 0x2c961a5851a9607 0x1ffc00480070d45)) (q (w 0x2cf62ee82e0965b 0x1daa5acc38b0755 0x18ec350430f861e 0x1dae2a885a28c77) (w 0x207a5b6c159002d 0x113a5bbc5670ad2 0x46a5c8c5550926 0xeba5cfc1cd0396))) (q (q (w 0x16b25d1c38d055e 0x2e96352885d09fa 0x5f60be82ab08a1 0x14125d3c56f11b1) (w 0x9542bc450583a6 0x2eb60bd84549753 0x2ebe41181ef0f0d 0x16925d9c46d08ea)) (q (w 0x208a5dac4bf098a 0x121459d4bb783de 0x20b25ddc4c3097e 0x15d4352885d107a) (w 0x23ea5dec55f0ad6 0x2f0617982ef07f2 0x2ea44138bbd0d1e 0x20a417982e905de))))) (q (q (q (q (w 0x2f0e12a824d176a 0x21342cb82310e61 0x104436483c707ce 0x20b41fd8581107a) (w 0x2f1e3f782f305de 0x2f1a156c02d0559 0x18b25e3c55f073a 0xe0c4ad83ad0556)) (q (w 0xba42628bc70d1e 0x2f0c26182f305de 0x20a45d4882704a6 0x2f0e12a824d176a) (w 0x1f7c0b58479176d 0x2ecc4058bbb086a 0x12fc0d78bc308ae 0x7fc5d488270986))) (q (q (w 0x130c26088ec9767 0x93412a8bb491db 0x13040ce8192976f 0xcc22641938986) (w 0x9a40c98aef089e 0x8442ab81fb072e 0x130c26081af042a 0x5fc4d084548327)) (q (w 0x64c05e862d03f2 0x1e8412684c30982 0x18c414b41939766 0x9344e5419d8c8e) (w 0x272e02880ea852f 0x1e84129821b0f0e 0x94c5564297852e 0x9544f982970c5a)))) (q (q (q (w 0x11842348bae852f 0x2ebe10f878693e7 0xbbc17982970f9a 0x160442c429785d2) (w 0x208c0f7829690b3 0x64c40b856910b2 0x15a42ad8873105a 0x2edc4148193102e)) (q (w 0x130c25f8b3a852f 0x205c4f9829690b3 0x2ea441341938326 0x12742bb41938326) (w 0x1e8411d85a4852f 0x13142ad855f1052 0x21643ef49f3897e 0x131425f8b1a90b3))) (q (q (w 0x20a44c28bb49637 0x208c264896c9677 0x8743d04ba98b8e 0x216642c880a9767) (w 0x15625dac28b057d 0x7e426184c50706 0x25964b28212976f 0x1f7a5e1c5810b25)) (q (w 0xa0c1cd4bbb9776 0xf1c1e987310182 0x1584264858110a2 0xbbc17482f311e2) (w 0x2f2e0b58434978f 0x3b25e6c8ed102d 0x5a5e7c0590286 0x50c0754bd180de)))))) (q (q (q (q (q (w 0x2f5605c80e897a7 0x1b825ebc09b04d5 0x225c21a46e183f2 0x2f6626184bf1016) (w 0x2eb25edc3831095 0x2162261c4c30982 0x269a42cc45b08ce 0xcc1d649a78516)) (q (w 0x212434089a6975b 0x2f7601982ae934f 0x165227dc4fb1161 0x1a042204bdf8b02) (w 0x101c43e86670a7e 0x13dc2b6834b08c6 0x1c842ed860c97c3 0x2f961e488d697c7))) (q (q (w 0xb222efc34b0bbd 0xca4483814d04ee 0x12d435b86bd1092 0x2f1a5f3c56f0f7e) (w 0x2f1e3ef834b083e 0x2fa610885570729 0x18dc49c4beb818a 0x8a44588329050e)) (q (w 0x8945f587a1045e 0xf3c3988be701e6 0x21441e383c907a6 0x1efc25a856f12de) (w 0x13242b0857b08ae 0x12d602385810696 0x1cc23dfc2830725 0x6142214be78472)))) (q (q (q (w 0x1e1c33b8685017e 0x1bfc25386c90d96 0x15ec22b8ba9178e 0x13242b684190ac2) (w 0x20b42e3882309ee 0x1f7c1a580d89753 0x160440b857b08ae 0x19e45444beb8992)) (q (w 0x1adc35e86bf0d02 0x2df43984a898832 0x2a242c983c707a6 0x1fbc5f584a70f0e) (w 0x15ec2b084571752 0x13dc264856d0b02 0x205c41685c71046 0x4d45f3825c9513))) (q (q (w 0x11025bec193024e 0x240434286710a8a 0x2ea62b686ff0d96 0x1ffa5f3c12f10f9) (w 0x123c2488bd1178e 0x15e42de8829105a 0x122441184831016 0x2edc3f74bc78af6)) (q (w 0x86425a87a1176f 0x16f44148bc70e1e 0x208c3ff882d0af2 0x1e1c5e8880b0fbe) (w 0x1244241848f0912 0x29e441144b58af6 0x129c5f5880a978f 0x1ffc416857b093a))))) (q (q (q (q (w 0x2fae2de88290b92 0x172417982ef07f1 0x2ea43f788fb0af2 0x2a24405849b0fbe) (w 0x17243ff857b08ae 0x20b427b85bd1052 0x12d45e38579102e 0x1f7c1a58be685e7)) (q (w 0x944535874f0936 0xbcc38782190f42 0x20a42c08beb0f0e 0x17242de882d0ffe) (w 0x12d440b8bc70af2 0xffa0d7c57b035e 0x18e415f42f38696 0x3041f944b58842))) (q (q (w 0x2c2231cc393072e 0x11023a7c56d120a 0x1d3c36585450d0a 0xa2c27b856d1612) (w 0x29ae02580ea920b 0x2a5a544c031055d 0x2a5e2b1841902b6 0x2f1e0d7821d104d)) (q (w 0x1cc409f823904b9 0xdd45be888d07a6 0x64c17782e90ffe 0x6bc413833d13e6) (w 0x12345d742e99676 0x14940d788270e1e 0x64c25f88230982 0x2cee2528bae85df)))) (q (q (q (w 0x64c25f84c10a4a 0x1e825bec1af104e 0x115c5be82e9178e 0x6bc41385670a4a) (w 0x12fc2608529105a 0x2eda174c8230326 0x1abc49682c70516 0x27cc41685670aea)) (q (w 0x209c19e852508ae 0xdc43758043035e 0x1304294836b0fbe 0x2ecc4118193097e) (w 0x1c3c177881705d2 0x101a174c1af104e 0xcf41b786eb0272 0x209c4768bae85df))) (q (q (w 0x2a6c17746eb835e 0x209c2ad85670aea 0x2f643c342ef835e 0x209c177846908b6) (w 0x13040c98527035e 0x1bac40b8bb3097e 0x205a177c1af104e 0x6bc41386eb15da)) (q (w 0x6bc10f88268dd7 0x1bac3ef49f38f0e 0x1704414882d05de 0xbbe41185cb0ffe) (w 0x205c0d78aed104d 0x20b42e08829091a 0x209c41182ef175e 0x14042d646eb835e))))))) (q (q (q (q (q (q (w 0x1bac59d87de9537 0x6bc41382e905de 0xb22174c8230e1e 0x90459342ef808e) (w 0x131409a87310dd7 0xf244f34b3b897e 0x17725bec403080e 0x1652064c0c9019e)) (q (w 0x22c25d7c5850452 0x1c3a5d9c3c90686 0x11845e649f393e6 0x170c58d4bc788ae) (w 0x209a58dc8290ffe 0x27cc17481af178e 0x2f1e27f861285d3 0x20b25e6c5811611))) (q (q (w 0x209c58d82e913a2 0x6dc28b4b1b835e 0x2cec20141b78a36 0x15742ba86af0cde) (w 0x16a444b8567078e 0x1e8451b8985105a 0x131441482e9043a 0x209c58d89f3097e)) (q (w 0x202a262c70f035e 0xf4c2e8480b9776 0x19bc53087310ba3 0x156c2b585750d5e) (w 0x1e845db81af104e 0x2c6c26282e9043a 0xba638781af104e 0x39c028862d0172)))) (q (q (q (w 0xfac58f44c581d6 0x13145e843eb8b86 0x13163ff82e9028e 0xba2316c3710a51) (w 0x14fc22142e984ce 0x1cc627b8b090e1f 0x14923ffc493034d 0x208c3ef84a50b82)) (q (w 0x130c40b8ae70ce2 0x210c414891b050a 0x274417488288987 0xba641681af104e) (w 0x212442e8bbd0985 0x86c2ba87870d4a 0x130417487a10abe 0x209c2b58193097e))) (q (q (w 0x2c20c9c82d035e 0x2f02058c5cf0bde 0x64c3f784c507fa 0x6ee0dd851c8327) (w 0x202a174c13d177d 0x216440b847508fe 0x64c22b81af104e 0x12fc4768786897f)) (q (w 0x6bc4138859102e 0xe920c9c19308ae 0x32606485dd0526 0x27720d7c4d70b29) (w 0x20821d2c23b0b86 0x28d440844bf8a2e 0x8d40d6862a8983 0x8d60c289f8835b))))) (q (q (q (q (w 0x130e11d85c304b9 0x11420d8c1930361 0x248c2d344c582fe 0x16262c485b08b9f) (w 0x184a2f7c4eb0871 0x10ea315c1dd03b2 0x1ea23c3c4dd092e 0x201a3d0c839146a)) (q (w 0x28dc3cc47df8b86 0x16fc3d147ef900a 0x1534219480b8f32 0x208e2408432902f) (w 0x1c5c40381470c05 0x13ac0b546038fbe 0x180e30187a88fbf 0x20fa411c41b1045))) (q (q (w 0x64c12448278326 0x20a60c989108493 0x2662416c19312d1 0x64c4d5483f8326) (w 0x17b60c985ec90b3 0x282244bc1931189 0x64c48948c58326 0x1f2e0c987ca91db)) (q (w 0x272247ec19311f9 0x64c0f349118326 0x1e0c9800683cf 0x29ba004c1930011) (w 0x64c12149138326 0x25a60c989ac8487 0x26ba182c1930609 0x64c52949858326)))) (q (q (q (w 0x187e0c9861e9333 0x2c2a49ac1931269 0x64c4ce49ab8326 0x227e0c9889e933b) (w 0x1d92427c193109d 0x8e446141938326 0x1ca24d6c7390ecb 0x1ca24d7c13d028e)) (q (w 0x12945c647658eca 0x1c35949c980ba 0x138421a49f38012 0x10ea4fcc49902ca) (w 0x282624c816509c2 0x972261c89f0985 0x29be4628a53913e 0x1c82585c4190845))) (q (q (w 0x121c5b340238046 0x1ed602e87b49637 0x2b2a59dc419084d 0x12940d34b67894a) (w 0x132421441f183e2 0x2c6e0b38b1a971b 0x1ee614287770f71 0x24c20f2c1e50361)) (q (w 0x10643904bb782ce 0x2eee3bb881e8e43 0x2ef60a0824114a5 0x2f0600480070015) (w 0x14aa5ecc30d05b1 0x2cca5f5c36b094a 0x15544454bed83fa 0x2fc62498bef9666)))))) (q (q (q (q (q (w 0x7bc25286df17d5 0x2fd651a873697e7 0x23a25dec5c31779 0x12640b84bf782f2) (w 0x2b3a5fcc1a1034e 0x26125fdc7770c52 0x13fc28c49858b96 0x2fbe2468bee97fb)) (q (w 0x2abc24c84dd102d 0x5ec0a8870a902f 0x216c5f84bff82e6 0x300619e840690b7) (w 0x1432601c60b0c8d 0xbec15f4c0586ae 0x302641f8a52980f 0x18a42274c0b827a))) (q (q (w 0x303e4a1851a981b 0x2fc459986291721 0x25140d84b9182f6 0xab40d3494583f2) (w 0x2fc62488576855b 0x2c242d68b110f39 0x30460b289489623 0x1f8a0f8c05b03e1)) (q (w 0xa1c51f4c138e76 0x24ac3f14a3f8652 0x26c627b89b0982b 0x6c260bc4eb0361) (w 0x51c2614c199292 0x23b44f08c188987 0x3066028865293c3 0xb9c18683fb081d)))) (q (q (q (w 0x306e3af85a305c6 0x12d24f0c16713c1 0x2ff225ac34b0992 0x4bc43c4bfd8b5e) (w 0xc0e29f8302983b 0x1bba60fc2410e3d 0x5046044c2186a2 0x308e24c89e09813)) (q (w 0x309626f827d0875 0xfa61ed83e913e5 0x215c19a81e50559 0xab60bd8b3317de) (w 0xb6c16f832b0561 0x2fbe14581aa90af 0x9aa613c28d1679 0x258c3384c299342))) (q (q (w 0x14fc58249638696 0x13dc482828b0ce2 0x1ed441389c8960b 0xd9c20a47b586d6) (w 0x27261ad850c904f 0x2cf2615c1550415 0x206a616c2930522 0x9545454c2f95ce)) (q (w 0x30c6097875284ab 0x30ce47582411221 0x6c2081c1070205 0x1a5c28b4c3589ca) (w 0x15bc5824c378652 0x145c4a18406960b 0x30e642e8ae69287 0xeda61dc34d13d9))))) (q (q (q (q (w 0x26d427743b781ea 0x30fe10c8016987b 0x14aa220c5710881 0x13f41814c418a12) (w 0x16242d985b109fe 0x10cc3ef84368607 0x203c237882e8fbf 0x64c1ab852c9887)) (q (w 0x10cc2c5896904fa 0x311e10d8016988b 0xab24f7c9ef15ad 0x2b5e0bd81a700ba) (w 0x3112624c89f034d 0x311626e89d70a9a 0x1c224e1c9c31025 0x11d43ba4c4b88ea))) (q (q (w 0x11ec3ba4c4d8f36 0x30440d84c4f8f46 0x21743984c118836 0x1a403347318d02) (w 0x30342284067821a 0x1d763ae81b080d3 0x1932606c4971889 0x2022622c009000e)) (q (w 0x2472628c80d08c2 0xd5c620491d84fa 0x314e61a85aa9883 0x1226244848b0fc5) (w 0x2c2a58bc509162d 0xf842d44b0b88be 0x2be43cd43e18b16 0x4ec0754af989ea)))) (q (q (q (w 0x315e186875e98ab 0x92462ccc170b55 0x315e62b85a298b7 0x13ea62ec13b01c5) (w 0xf0407f44fb89f2 0x309624b8c248783 0x1d8a319c3010c65 0x15bc266476388be)) (q (w 0x271623789c4899b 0x2f0a62fc5671519 0x122c58b4bc38ab6 0x9361268934962f) (w 0x1eaa49ac37d14d1 0x11844fe47ab8ae2 0x5762ad815c93fb 0x2582534c56b073d))) (q (q (w 0x116454b49618ac6 0x2a6e2b68a9a952f 0x2e32630c55d12bd 0x5044c24b8d8ac2) (w 0x257e2b0895e930b 0x6724d3c571134d 0x98c616419d84c6 0x318e2438c10985b)) (q (w 0x13ea398c56d0e61 0x15c458344fb8972 0x271e2b589c6960f 0x2c12482c4631209) (w 0xd0451f4b0588c6 0xab624682ac8683 0x3224c3c46f130d 0x15bc19140c98ae2)))))))))) (q (q (q (w 0x3141f88be88647 0x11743d54247848e 0x1d062b387408f57 0x2cf251fc0cd1839) (w 0x11ac40c4be9807e 0x9246294c1d88fa 0x1e7413087a28493 0x1f9c24d881298cb)) (q (w 0x162c1ed8c1a98cf 0x10e416980ea98d3 0x13ac2d2854d1292 0x252612e81b1112e) (w 0x1d2a615c53d1855 0x1c2a39ec73d08ea 0x1bea635c6fb08d2 0xa8c1354c4b9896))) (q (q (w 0x204c22d881e98db 0x1e6c22d879c98df 0x226644c87fa98e3 0xa1422984f50b65) (w 0x31ce424885d1236 0x1c2a63ac85b0559 0x1f6a63bc70908b6 0x202263cc47308b6)) (q (w 0x31e663c87d908ce 0x31ee003800904dd 0x169a3e9c7d318a1 0x11843ce4c518a9a) (w 0x23b45db4c7d8f46 0x1c4402e87e091db 0x18ff 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,19949194611137382822494212),(3,119860593524871),(4,119860593524883),(5,85771705958428),(11,1376296),(12,126033025614159698469126149),(15,1324083581899038729),(17,7261830582517546880698291272876055),(23,13825794191),(51,3166850113202627106908418604445470220431294481),(52,1080991469421740198),(54,66498484090639526938181777),(55,1843241),(57,66800826099900788803485832),(58,16643973207),(60,5801031609881605718614593148952580),(65,3547423),(66,38388007008286937195577404),(70,1035950524204638342),(88,19948309149407446254534660),(91,99516540985491),(95,107598678099293235598630948),(100,8296352310013454361379438493581316),(108,38387896287284599928447056),(121,14020088513050473963580),(124,986386185466314899),(125,10805797013),(129,10551956478464394240022),(132,240188175866838092727716053004),(135,188022327238678),(138,127008023060627),(142,309520072655047512638869700640),(144,572025880273887333),(162,548888),(166,465525886210939919018184838516080050905092),(167,13208413748962578186278),(168,13208413752811003355174),(169,1153060609002791112),(172,136351522684969),(174,13872514559911377379401),(176,14765670469),(187,1324083581899038726),(190,8560329705974398263431),(201,119860593524933),(206,262474119257666047147497807878),(213,13208440776058035019846),(214,37480611392548597035008028),(215,114852565098911131977089069),(216,172),(219,13577312605488242360365),(221,111225344837124888237309997),(222,8892402627796626940069),(242,16174686377),(243,1450129),(248,1085478022457639057),(260,1589837196835061864),(265,123157450399897),(273,136349642825769),(282,7261394825205866787613916289900581),(289,12148162717),(291,16980025501),(292,1153060609002799261),(294,1482929),(298,1157552658925691015),(300,85771571437601),(303,9798991939),(304,139104932995303),(307,16980025497),(308,13221642374),(309,13355860102),(310,14161166470),(311,15234908294),(316,1459208065542299652),(321,125358017413317),(330,12027664488512367419398),(331,140754200338601),(342,1085494518152233129),(343,1035941177416278150),(344,1035945575865442438),(352,12101960372664677203976),(353,110512261300377),(368,15053020595190753755202),(370,13758513286),(372,1286297),(373,13892731014),(375,99135754491495030840434713),(376,14698037382),(377,1585329197751697481),(378,14020097521897922011165),(385,4259926916113732481060309594765293313008877604),(386,16980517024),(391,1153060606586691772),(395,9335178527112722612397),(396,594282856124500891624589729940),(401,68623971428222434434324402108595978284),(402,8377581055865997461109547511439430),(403,118210990497938),(404,15237582624165011775561),(416,38387564205347329960124424),(425,2271892346101135253292025345753104),(438,2150128559605231334346751075393563),(448,1801489334743490578),(452,9335137994716412084412),(454,15503966423),(464,188022327394326),(466,9335079445721897148584),(467,99517748977817),(475,124826092295145646419337245),(480,14966546578),(496,1139540462795194525),(500,9335065932723052249140),(501,139104060448925),(526,15436906723),(534,207264452149328),(544,108202919607636519910301769),(548,108203546823956623799140390),(549,1049465721200459954),(580,1085495618804056136),(602,20771540473459218784380794667799199812),(605,13134604256868827963428),(606,210015244697707),(607,111230030337156604477898832),(608,1026920230775914596),(609,1139534412930949273),(610,1044962122311188615),(614,1720444884026613847),(615,309520072839514945129158246432),(618,107599010100150317097787465),(620,2271899778577775274351287710793772),(621,307042983687519092713074475052),(631,1080994217999302828),(632,1135039063399170220),(633,1135037413527748780),(637,279808000370424893023302664236),(642,13503521126143398363185),(643,13503584177088541343783),(645,16108085454),(646,16040902862),(663,14765711556),(669,4612231011163079073852),(670,25636626483),(676,9445872508401713160340),(677,126035018231867610875183154),(708,210015244697659),(710,16913490138),(717,2535603290470878943056945564057636),(719,9482765988852080984242),(727,14093884496544902029359),(729,25636626542),(730,23690469486),(738,136905372737737),(743,115461861645694490096164982),(744,1585335794820947993),(745,1769950938648330244),(746,1787965337157812228),(747,114852565098911131373248581),(748,127008492937417),(749,1823994134176776196),(750,1842008532686258180),(751,1932106369059225673),(752,14499618272979467206722),(753,15385147574505182036028),(754,3547445),(755,16712081577),(756,3252489),(757,14430126151),(758,140753663074464),(759,9335083949869669654692),(760,3252501),(761,1585320401255530525),(765,3547417),(767,900804048113434676),(768,3547421),(769,9334719103317559377944),(770,16040902855),(771,125908847050953),(773,3252519),(775,3350823),(776,3547433),(777,1783483730447679532),(778,14794766178158820032578),(779,1819512527466643500),(780,35666890761363059642728470),(781,1616862093402579047),(782,3416373),(783,16980385937),(784,124825649627337670324174870),(785,7674606730970861240456),(787,3350841),(788,16108085447),(789,14610330271413866733609),(790,77380144857966263972266129),(791,3252549),(792,3252551),(793,3431418694817707868166),(794,14942340130748496445506),(796,76170591758966841065111705),(797,69822882466588919430529048),(798,3481929),(799,13208332683068834390054),(800,37783396506509884636545092),(801,14094852773213029195798),(802,9798991979),(803,14610298737421724516418),(804,92368775725096),(805,125354124558436),(806,109960961769544),(807,138548264091772),(808,107598678076773038438522948),(809,9798991998),(810,3137893),(812,4685981961960238481456),(814,3514711),(816,131951194325104),(817,12876304794493026664514),(818,117657543163990),(823,3514721),(824,1540287703248683081),(827,3416421),(828,3449189),(829,3481957),(832,3383655),(834,3449191),(835,3481959),(837,37783396443450693156044832),(838,108203214755541699464142895),(839,981902380337037398),(841,126453636186214),(845,3481969),(846,16711999717),(847,16711999689),(848,83572682702872),(849,123155101302880),(852,1896081971496255592),(853,1540287703248683087),(857,98965845491764),(858,80274013601808),(860,37783433390982036103594016),(861,4464634540025174368278),(866,12618036865012607475737),(867,1085493419378811016),(876,1153045214430625945),(877,36574359997423613681147936),(879,72241878047169870420320452),(880,125356473647257),(885,139105000063133),(892,109963310866579),(895,1720444885033402455),(896,1026920232789541012),(903,108203399286036679835312166),(909,4686036009553343455261),(912,7261830582517546880699940540317702),(913,1117012568181407864),(920,15237582624166152822822),(925,9150490359409638965264),(926,1026913082138239006),(928,1693423287000694837),(929,9798991902),(935,38387896287281850008354886),(940,9150490364358582796328),(941,14430027945),(942,16980025513),(943,77380587633869427754893516),(944,572019281996062758),(945,13134545706772720951337),(946,1008905832266203164),(947,140754468380829),(948,77380587593332631719485585),(949,1153060608667254963),(950,12618036865012607426579),(951,1049450876786745509),(952,309519165702428384634585186336),(953,1080973868241920017),(955,127008962560169),(956,70126110063691354737000584),(962,136354877857879),(963,9335137994714801275044),(969,122060220211335),(976,81372317188148),(981,13208364209366677250121),(982,14094073925),(983,12148048029),(984,16712081639),(986,77380144799400223604736153),(987,38388006990268139364384800),(988,69218382681307851570864180),(989,108203214796074095909396553),(990,983027758703992443763981205508),(991,1026941675414061256),(992,8855473082259450224692),(993,8855464075059792781364),(994,1139543212715376797),(995,1026930674659958889),(997,140754468380832),(998,981897982155882520),(999,1080989268317249641),(1001,1080990369707925609),(1007,76473118411324069168709800),(1015,1008896484806754356),(1023,8523301082347280318600),(1029,9482765963555997745204),(1035,77380587593330983257538729),(1041,1085497268072390852),(1043,9445818456959310471328),(1044,76171182117838041390874820),(1046,1548469),(1053,4686036011203080978492),(1054,210015244755031),(1055,1548445),(1056,210015244755062),(1057,25636626515),(1058,14161354898),(1059,3023205),(1060,3383639),(1061,139103322128580),(1062,3416445),(1063,1013429776953188487),(1064,37783433390988083753353296),(1065,37783433390988083753353248),(1066,4612235513113774497824),(1067,70126184003803232857030790),(1068,140749300826269),(1069,15503794345),(1070,3383679),(1071,3137917),(1072,38388007008285836073164860),(1073,4686036008453496561724),(1074,123709488226505),(1075,2535603292889062655211326757535792),(1076,2576175539736601708340871393149008),(1077,1540278906014392345),(1078,8744567407048492089396),(1079,141303955292256),(1080,108203214782563847118823494),(1081,1724945185656176744),(1082,120960373399705),(1083,141303955308668),(1084,35666890761360860283928598),(1085,38387896309803697107075104),(1086,38387896287281850679427104),(1087,141295700902008),(1088,3800484190580187119638),(1089,8596867351469420511256),(1090,1855536378965262368),(1091,8707894651363880632489),(1092,37178048035879146752622624),(1093,1044962122311188649),(1094,299617157098853710880593018912),(1095,127008023134409),(1096,1720444884563640403),(1097,1153060609606779061),(1098,120960373596361),(1099,1450149),(1100,8486529217774857560160),(1101,140754200436937),(1102,84122639171612),(1103,1450153),(1104,112713432014996),(1105,9445818456959310438560),(1106,37783285731457754636484630),(1107,16711753897),(1108,9445872508951536042172),(1109,1153060608666992819),(1110,84122639777844),(1111,1080948033208582196),(1112,262470492037476332793191841836),(1113,11946762375),(1114,12617949331),(1115,109413554888838),(1116,14765711508),(1117,7647013158928574542913939639443526),(1118,9335079421525996896297),(1119,4612235510911798075421),(1120,139102315061396),(1121,12617949332),(1122,2072765),(1123,136349240836216),(1124,120959433678995),(1125,8855464059666629992472),(1126,9445818456959444811983),(1127,810736453881167924),(1128,963858841211764822),(1129,1153060605445120093),(1130,3449209),(1131,314470321470415540720478142508),(1132,210015244697691),(1133,1728678),(1134,9335052421375286984858),(1135,125356406153333),(1136,633901773896658357116427010258),(1137,8412616116501197168692),(1138,77380587593332631719485609),(1139,14094852773213566066710),(1140,1085478022457639048),(1141,1153060604640207001),(1142,139103590326441),(1143,1121527164670107874),(1144,1026940575633997924),(1145,12986944727638283100177),(1146,110511657263249),(1147,15348200035464847687728),(1148,9445872508950931742893),(1149,1818839),(1150,140750106132625),(1151,1044961022799585444),(1152,3449175),(1153,3137879),(1154,4686022496006085206089),(1155,3449161),(1156,31435650392705809278074888),(1157,279805884528888644087987830792),(1158,31435650338658765257310216),(1159,1071983720075149383),(1160,1153060607593250993),(1161,1153060609606951093),(1162,235851754373152),(1163,309521886338924839761984585760),(1164,63145550647122476797166260155119534116),(1165,1540300897388216390),(1166,9335097462319832735945),(1167,16712081637),(1168,194072326127734),(1169,210023566270582),(1170,1585329197751541792),(1171,1715924790516776992),(1172,35666890761360860284239904),(1173,12987016787981905764384),(1174,3514697),(1175,1585329197751205905),(1176,12617949348),(1177,77682671415708311308050484),(1178,12618104421206980812825),(1179,99136086609449551411879944),(1180,99136086609449551411879961),(1181,125906699329709),(1182,1481737609893511200),(1183,99136086640987943144570948),(1184,1080989261941514281),(1185,34156213174255431157678112),(1186,1482900),(1187,900799097895395409),(1188,77380587539272392418525337),(1189,1044931881915711623),(1190,14093623317),(1191,1855551772463177753),(1192,62870636653085369849487502),(1193,12618104419007621963795),(1194,3579060207452397240342),(1195,900767759061950487),(1196,1859750),(1197,16779067539),(1198,1044928033289609351),(1199,14020088513050473963612),(1200,14020088513050473570349),(1201,34155954870292205582041161),(1202,110513066680473),(1203,1540298700445376582),(1204,1974449),(1205,106692315753455393195130916),(1206,38388006967749042185756720),(1207,314473646569925403548160745513),(1208,14430011540),(1209,314474553264290115619553673264),(1210,2040033),(1211,123160269398222),(1212,1540287703248609302),(1213,108203214782563847118676038),(1214,1080990362527146057),(1215,126035128867289459990429732),(1216,99136086640974748803276808),(1217,1482918),(1218,16175079581),(1219,309519165702428384634584989728),(1220,136905372795105),(1221,66497856833787026402869393),(1222,3121509),(1223,1013428127752904902),(1224,14430027923),(1225,1761478),(1226,2941257),(1227,125908847050957),(1228,981902929958609095),(1229,16711983305),(1230,140754468946140),(1231,1035946125889519784),(1232,13356122247),(1233,99136086640987943144554504),(1234,257520848017045989605989679112),(1235,15237479035876024066086),(1236,12148015257),(1237,140750106108049),(1238,99515735457820),(1239,88520954478620),(1240,886403456061535570322036416582),(1241,99517749035161),(1242,9445872500153832251552),(1243,1616862093402620014),(1244,9445818456958974943392),(1245,1040455769877504071),(1246,1458215),(1247,1080994217999302821),(1248,103366241173657),(1249,1026913082473914473),(1250,13134590742770001485897),(1251,4464634540574930255894),(1252,1085498917272690897),(1253,92919471218823),(1254,1153060608667295932),(1255,15100747924),(1256,69827377963112),(1257,1585320400047562769),(1258,8855337954475728314409),(1259,9445872513900143747260),(1260,8855401035659521876039),(1261,1044962122310688903),(1262,77380587534779238151790760),(1263,115461875736729),(1264,1139538264442970281),(1265,99136086640974748669059080),(1266,118210654806169),(1267,123314603042287727034376258),(1268,2576175539736601708340870654853168),(1269,1085494519158849702),(1270,99135754491495030840434705),(1271,1080989266169765993),(1272,15503605895),(1273,981897982156111924),(1274,1080943083862237225),(1275,7895855044022208176169),(1276,1085493419445690537),(1277,11946500231),(1278,111225861422538290866479152),(1279,123705326993544),(1280,111225344864159682825683021),(1281,945862662689535294307287548013),(1282,9445872497403912102053),(1283,139103322128532),(1284,1085493417432424617),(1285,16846086342),(1286,103915929796773),(1287,136351321096208),(1288,1071984270167023814),(1289,810716660524449844),(1290,9297969730909650092084),(1291,4686036009553343774752),(1292,1117018059497611305),(1293,7674777890300112208007),(1294,307042983687519092713074475045),(1295,139102315454665),(1296,119860593524862),(1297,2454463750953809599533817541165073),(1298,9297861653862831333392),(1299,3137817),(1300,1724896251549532182),(1301,107599010140684363347304516),(1302,1153060608667312285),(1303,14020097521898996146236),(1304,76171477301769266433228960),(1305,299617157098853713080018829348),(1306,16980025492),(1307,16980025508),(1308,123709152665801),(1309,141295700902000),(1310,120960709066900),(1311,35666890761360860283920409),(1312,99135754568059523376398344),(1313,19949194611138482535448580),(1314,99135754568056224505602065),(1315,299617157098894243275963883549),(1316,15503909065),(1317,1540295950391238678),(1318,1153045214430617760),(1319,13577312602188096593959),(1320,1616858794599284840),(1321,140750106206368),(1322,31435650338658765123092488),(1323,118211594494087),(1324,115465033918161135172050969),(1325,8781690634858913194150),(1326,16846127300),(1327,99135754586070623149162501),(1328,1482909),(1329,9335169515515287289976),(1330,9150670547930928717944),(1331,125358420066452),(1332,1540297598853333062),(1333,87971199066247),(1334,9445872513900143411373),(1335,140754468282528),(1336,38388006981253792948256800),(1337,124809335308436),(1338,8855446076609772716231),(1339,193520556679200),(1340,2040049),(1341,127008023134343),(1342,99515802632220),(1343,279807698175895011507852148768),(1344,14020088509751603462235),(1345,8560226109437932347527),(1346,115461875736723),(1347,235851754471456),(1348,1035941177416278159),(1349,1044931881915850887),(1350,1720444885033468014),(1351,130307430351045),(1352,108203214755541699263078479),(1353,7261974183562103984810181383544864),(1354,14462814868921438027822),(1355,107599010140683813456879657),(1356,2515281262251981717995589676318748),(1357,1720444884832018511),(1358,36574359997418665878978592),(1359,125908175888532),(1360,37783433390988083752837145),(1361,16712081609),(1362,1585320400047513617),(1363,13872496543863466156105),(1364,9445746397715132653728),(1365,16980582625),(1366,10738671763),(1367,9445872513900143747292),(1368,262463237744553761983627837444),(1369,130870499888153826834022420),(1370,139103255109847),(1371,8154032906459559944252),(1372,130857454854310),(1373,1035941177416278153),(1374,8486515702034146590857),(1375,227057674985559),(1376,207266465685591),(1377,257522661590274381332865089544),(1378,16980582641),(1379,97866803740807),(1380,2072825),(1381,77380144848956865694474416),(1382,107603142224867673034735684),(1383,130857387729065),(1384,93092785762510957579747364),(1385,37783396443450690538569757),(1386,36574359997418665878880288),(1387,72846340961480782487298201),(1388,4686035998005518393373),(1389,9298059812248247607377),(1390,111225344855152483302244369),(1391,950370032562618505),(1392,10537345172),(1393,1035946125889699974),(1394,1049456924771631272),(1395,210015244656743),(1396,36574359997418665878978640),(1397,36574286156395326886043728),(1398,572025880273805385),(1399,1049447026616762533),(1400,141299928998036),(1401,2535593389368158004291826824249366),(1402,7768455063181427584327969562476580),(1403,1121526065091354820),(1404,9187518979184775692340),(1405,4686022498754461663264),(1406,5192923327529483695839853069213728),(1407,693272718829758339121837932561),(1408,140754200355045),(1409,32038674249289998237229062),(1410,4685981958110806949961),(1411,33249297426094277419122710),(1412,1720444884832100455),(1413,107598678076772488547999780),(1414,1126026915805282482),(1415,14430052487),(1416,7748497031952146794153036250751028),(1417,1585329197751197713),(1418,118208238657671),(1419,1085494518957596873),(1420,1031427680908943508),(1421,1040457421158785193),(1422,70126147164355531113824421),(1423,1153060608667254941),(1424,110512261243028),(1425,1153060609606779037),(1426,111225344864159682557190192),(1427,1139548160517439645),(1428,1153060609606910125),(1429,14430126287),(1430,1008926177124515936),(1431,761196308224704657),(1432,14094540948),(1433,15503605929),(1434,123709152665796),(1435,14899929286),(1436,2353039321721917269672125079879748),(1437,107598678058758090038738980),(1438,262470492037476332790507159556),(1439,9482765972356721746068),(1440,14429528199),(1441,139102650998985),(1442,1585329197751148561),(1443,139102315061401),(1444,139102650605721),(1445,1927607168887849064),(1446,1860051523129196614),(1447,8892375592454497796232),(1448,193528878866529),(1449,1585320401322631193),(1450,125908511432852),(1451,8560329692229227577479),(1452,14899929235),(1453,188024407908419),(1454,9445818463007429755049),(1455,125908846977172),(1456,1031445274437263513),(1457,14765162643),(1458,125907571474579),(1459,77380144848953015792959657),(1460,1139548159779504309),(1461,8560320698773868544168),(1462,136351522816152),(1463,14899962071),(1464,99135939067026007887781958),(1465,140754468610253),(1466,7379206592873072615491),(1467,15436030071),(1468,16711999657),(1469,572017632325795872),(1470,1010265462141191375150966652960),(1471,9445818463007429746864),(1472,1085493418707771593),(1473,64987400661665223802036359),(1474,8560320690527531335848),(1475,8560104498502420471974),(1476,127243796441494256620421158),(1477,125908847091913),(1478,107599010140684363212816420),(1479,15034212557),(1480,131956899127465),(1481,1062977070777917636),(1482,113809722351750),(1483,125907571515539),(1484,1031423831812808851),(1485,1360019),(1486,16711983273),(1487,8744747577974843482260),(1488,110511657263239),(1489,999917328602300550),(1490,13909417055807807037519),(1491,210015244476503),(1492,38388006954236044213149769),(1493,17248231560),(1494,118211594215559),(1495,14020088509751603191861),(1496,761196308224704647),(1497,170159960956085300133604519592278347857964),(1498,99135754595085519656919108),(1499,125906699329705),(1500,1031445275041407124),(1501,1031433177661423718),(1502,139103321792669),(1503,10738704537),(1504,981897982155915292),(1505,14020097521899533074524),(1506,1044928033423761544),(1507,119688342123810798424244268),(1508,16980582632),(1509,71335183677961894102401192),(1510,1720444885033427047),(1511,110511187460241),(1512,1843368),(1513,10268844168),(1514,10268860552),(1515,109411810058374),(1516,71637415024765417651994760),(1517,139103322169540),(1518,1035941177416278183),(1519,14020097521899197530172),(1520,38387564200849228427763744),(1521,487303957653347351237809703411875531767812),(1522,21104030009139818081447655068085469228),(1523,314473646385412920765866827801),(1524,17614096554156082378927494518110494726),(1525,77380144857960215047700649),(1526,15503532179),(1527,108203546837467422882717769),(1528,140754200354985),(1529,5192893615155299808382027507990697),(1530,815237304394154012),(1531,1085478022457393287),(1532,72844422252376046974582920),(1533,131956899356841),(1534,7748791630851748451635522859499567),(1535,886416151406108129200591118360),(1536,193528073035808),(1537,10884056434532395089986),(1538,1085498917272559817),(1539,99135754550044025355288644),(1540,140752589234333),(1541,140748831039641),(1542,9445872508951535886524),(1543,13023910283276955811888),(1544,1139538264577581225),(1545,9150202119684417191952),(1546,871584748436961944105837625376),(1547,16980484325),(1548,761192459464155262),(1549,633901773896658352168423358678),(1550,1080990361453142057),(1551,1139514621653581852),(1552,9150233644884560715857),(1553,1139543212245295273),(1554,1085493418036633764),(1555,17614096576439607659686152916426702852),(1556,13356122258),(1557,945879283390138421721912746004),(1558,262474421489161483201370275844),(1559,14094429491474046320753),(1560,1116958684795379737),(1561,1153060607592997017),(1562,16980517101),(1563,2576145827362085644327847054663753),(1564,227057674887271),(1565,99135754568056224505733137),(1566,5192923328738999991462707684802720),(1567,11274723353),(1568,77380144830941916221218992),(1569,9150666049822886010953),(1570,981897982156275784),(1571,11275280437),(1572,127554691580040),(1573,8412471985919958523928),(1574,8412526037911579992116),(1575,8855247895680609230900),(1576,1153060608063275196),(1577,1153060609002799292),(1578,86321931624584),(1579,77380587633869427754893521),(1580,1153060608197492924),(1581,1153060608197492893),(1582,707149264069992584),(1583,1720444885033492590),(1584,114852565098913881561800796),(1585,139103724937385),(1586,9335173996567811899444),(1587,1121524408776425544),(1588,77380587588826834210087126),(1589,8486258962214796730392),(1590,127007083520146),(1591,1035953267077488745),(1592,8486529193585601749044),(1593,124830151204883445431590994),(1594,132506655047849),(1595,8486529178192438960152),(1596,1035953272043544681),(1597,124809201172684),(1598,8855473082259047522356),(1599,8855198339041673674776)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2728679,get4 s2728679 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2728679 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x32063f084610fb5 0x101a641c58b0ebd 0x2aac3cc4c0f981e 0x1b4c12088fc990b) (w 0x1bdc09681310dea 0xfc458f4c87824e 0x32264628c52963f 0x32362e18c8b87ca)) (q (w 0x23fa647cac916d9 0xe52648c41b090a 0x162c1c2895b018e 0x2446488825c92b7) (w 0x324e0d181c702e1 0x190a531c3dd14c5 0x114c424885d09ea 0x255420382850cce))) (q (q (w 0x162c50f8722992b 0x16f45f84c978a9e 0x326661a852c97e3 0x1cec5e24c9b83de) (w 0xd2c1a887e30dde 0x325419e8c9b105e 0x2fc40bd8183106e 0x304a39dcbf11006)) (q (w 0x32540d3834b06a2 0x170443f889f105e 0x5ec0c1858f0e76 0x53239dcbf11006) (w 0x109c2658539126a 0x7b40d081550852 0x10c01e82b70dde 0x19dc42480df006e)))) (q (q (q (w 0x19a433382870bf6 0x159420389550ce6 0x20bc3f1880f0696 0x115c2468493090e) (w 0x1d4c066812f0e76 0x1f24412817b1006 0x222a15bcbf10f4a 0x5ec628844f0c52)) (q (w 0x170c1f28c8d118a 0x271413b814c889f 0x18f449a83a313c6 0x17d42fc86771092) (w 0x10c06f83410bee 0x121c41787e3101e 0x113c22b848d0926 0x334094883700ea))) (q (q (w 0x187c39a87530dde 0x20943e482b7177a 0x31ca15bcc8f17e2 0x222a265c85d1086) (w 0x1daa29cc26f04d6 0x18a62a8855711c2 0x89e113822d0c2d 0x1ef41be89c50c8d)) (q (w 0x2124194822d8746 0x2716097873e91c3 0x49c57f49e38db6 0x187c537873f0dba) (w 0x278c3cc4aff8b86 0x8743d1879515fe 0x237c2ba86b10bf6 0x115c2468493090e))))) (q (q (q (q (w 0x216c47149e38ad6 0x2bfc46f857495ff 0x1ea426586a51822 0x323c0bd89e3043a) (w 0x239a15bc2b70ad6 0x113a4f1c84910ba 0x243c534444f8926 0x21742d9884309ea)) (q (w 0x11e42ba86a51092 0x18ec38182ad0e22 0x85c2aa81fd113e 0xe742b5855f0e2e) (w 0x323c15b817b0dfa 0xab45bc8712855b 0x31a156cc8f056e 0xe6c2a783871646))) (q (q (w 0x9fc2e183e50c0e 0x243e05d86b2856f 0x16c257fc0bb118d 0x15fc2b78bbd90ba) (w 0x13d44488a68978b 0x15bc3bb8acf050a 0x29a614081929123 0x1234609c17b0995)) (q (w 0xa14539888a98e7 0x222e16482c704e2 0xb241638273184d 0x309e0a0891094e7) (w 0x2302647cb9f0361 0x9041f885a70a9e 0x2ac051821d0e6a 0x24943f14c95855a)))) (q (q (q (w 0x1cec4f184930cce 0x15bc6188753019a 0x8744178c3f1006 0x1cee64a85c30b82) (w 0x15d4445848711bd 0x1e5436e8479069e 0x113e1f2844f0c3e 0x1e540f6805b0ffd)) (q (w 0x101c497834b0dba 0x199c352844f0f32 0x35c06e89e30c6e 0x36c0bd856f0146) (w 0x1e8c3d282ad16da 0x323c1f540db8e76 0x300206ec3f10282 0x324c639852d0cce))) (q (q (w 0x323460881270f32 0x5ec24681ef14de 0x15bc47343eb8b82 0x36c1f58b6c889f) (w 0x170c61340db8e76 0x2fc406d43eb8482 0x16ec58085488e77 0x1cee39d8c3e8b77)) (q (w 0x25043f084710fb1 0x98c132891a8fff 0xa8c1c3826a84c7 0x99624782dd072a) (w 0x154c1c389db04d9 0x9962478265072a 0x113e424885d089d 0x268a2ddc2610b75)))))) (q (q (q (q (q (w 0x54006879b08de 0x15041bf80031622 0x15bc4aa83a3051a 0x199c42e88490f22) (w 0xd2c203866b120e 0x5423e82ee8007 0x33c5bc8a430eea 0x101c33589070006)) (q (w 0x27ca001c7910696 0xe1413d88ef065e 0xe6c24782650aa6 0x9961f887951182) (w 0x49c2de82411221 0x1c7c1f882650006 0xe05185bb0f32 0x15bc4708af90c85))) (q (q (w 0x217442487910f3e 0x19a4333867701ae 0x4d4054834b080e 0x28c2dd87990006) (w 0xc34f87948007 0xab406d843d18ca 0x87441b40038e76 0x2fc461f40a98006)) (q (w 0xfb44f940a98152 0xc05487a881af 0x35e1ee80d68007 0x2c206dc37d0745) (w 0x134c5e340b1828a 0x18ac1a3851d0a36 0x34c3de42658c8e 0x2f143af42ef8baa)))) (q (q (q (w 0x99417b86fb1122 0x11e438681450c8e 0x1c44194885d1092 0x2bc05382ef11b2) (w 0x16242e180dd0dea 0x1ab4424885d0d36 0x28c23c85750d4a 0x157c2b78145055a)) (q (w 0xc38883e50dfa 0x2d7c2e1854881bb 0xab405180dd0e06 0x1bdc646800307ca) (w 0x1c4c38380030e2e 0x3405840dd8006 0x9c44e389a30132 0xe541cd828d06f6))) (q (q (w 0xbcc1e381051176 0x1d04357892d0cde 0x28c23c834b0db6 0x36389855f0ade) (w 0x2db204cc4931825 0x1c4400687031722 0xab437e871701ba 0x31d45b6400d8006)) (q (w 0x173a006c00d073a 0xeda058c3f10482 0x3761be85870796 0x2bc05382ef04ca) (w 0x1bdc05885890dea 0x212442e83290d36 0x321c20386670cda 0x2de437d847d0b7a))))) (q (q (q (q (w 0x15bc38686fd028a 0x16ec383834b0e2e 0x1c4415680a3001a 0x1a7c38140a78006) (w 0x984001800d014e 0x26ec1cf400d801a 0x115419d8034814f 0x29c2d940b18552)) (q (w 0x29e10b85551086 0x306a130c0b90d45 0x2ccc2a88bfb0b86 0xe74154cbd107ca) (w 0x212442e80a6855b 0x1f5c23c85750d4a 0x5ec40088071722 0xab4401855f188e))) (q (q (w 0xaa43cc42ad80ea 0x2442154c39d055a 0x79456b42ad8b86 0x9a442541e5891a) (w 0xd1e003800904da 0x1054526815306ce 0xede2df83e51146 0x231460644d3828e)) (q (w 0x125c5c98a9e8b0f 0xe4a2ddc4dd04fe 0x19822dfc3dd070a 0x87438845cf8172) (w 0x18ae0ff8b6c8bab 0x203c36586850f55 0x129424c85b70fc6 0x1bee29488e509ea)))) (q (q (q (w 0x199c22b89bd134d 0xcbc20087e30a4a 0x6c437d833d06ae 0xf1c53185510afe) (w 0x29bc2d585a5024e 0x92237dc1ef186a 0x269c442424987e2 0x10cc3f18457069a)) (q (w 0xe440e7816f0b0e 0x5cc0c08ac700e2 0xfb42a68551042e 0x13942d585a5078e) (w 0x50c37789690362 0x1cd4096862b060a 0x1d4c46286fb0492 0x206c41b807503fe))) (q (q (w 0x52c04381a68b0f 0xff40bd8a6f1936 0x9240f2848d03de 0x3442e94087873a) (w 0x9dc146869100f2 0x16dc61d82c70a0a 0x20c42e89070322 0x19ac0b9815b0c22)) (q (w 0x115440786730cce 0x115c24080450802 0x14943f1833d0656 0xc6c2848b170a52) (w 0xf1c531854d0afe 0x6cc27285ab0b4a 0x209421e812d0362 0x1bbc4b4850f0f92))))))) (q (q (q (q (q (q (w 0x1e2c31583050286 0x1d4c1248735010e 0x1e6462883700ea 0x21e25283571935) (w 0x1f6a0c8c21d0e2d 0x6c2146c6e9069a 0x58c107450591f2 0x1bbc02187e28c23)) (q (w 0x23c02784ae8d23 0x298c1af807b1932 0x6c447c8169038a 0x2f40a588c703e6) (w 0x10f451a8a370bda 0x1424294407b8ece 0x6c453184e506be 0x17b40a581f30a0a))) (q (q (w 0xff4133807b1036 0x31c1cc407b8ece 0x29a4004800704da 0xfc4591408f89d2) (w 0x205c2c58a6889d3 0x26fc2d246fb955e 0x200a39dc2150aa2 0x14a240bc799188e)) (q (w 0x5b451b48858672 0x238610f87069117 0x8ec4eb85511382 0x239e10e870691cb) (w 0x11cc44c8c410fad 0x18fa477c7f908ae 0xafa47cc681137a 0x23e431b828b0f5a)))) (q (q (q (w 0x13d44db87aa8c6f 0x15ac31b833d0a52 0x18dc45982608c6f 0x15442bf80870fae) (w 0x7942d287fb0a9e 0x7bc403839d186a 0x2cb447787f9118a 0x18de0f783ed07ba)) (q (w 0x1eb61ee83ed1659 0x23be38587ab0e05 0x1c47cc2690725 0x31a42a780b916e6) (w 0x51c60d8549082a 0x51c526491b87ca 0x25064be8c80924b 0x83a4bec75d0f51))) (q (q (w 0x8ec44981670aa2 0x113419c840e841f 0x1d62449c29b06aa 0x1f8c50f82df070e) (w 0x203c50c831108de 0x20bc1f2875f18ae 0x249448d49b788ae 0x13bc4e6491b87ca)) (q (w 0x1d7c2a8823b0c22 0xd8420749bb87ca 0x15344498c96937b 0x26dc2d1489387ca) (w 0x203c22c881b1126 0x224e22b882f07ca 0x9b24dbc4d30e15 0x11943ed49bf800e))))) (q (q (q (q (w 0x1e0a4f1cc1d0fc2 0x278c3c4877b08c6 0x1ed60a387b48f07 0x1f2a4f1c1430609) (w 0x4d43854a4396a2 0x49c3e54ad78e5a 0x99c4704af98806 0xd141e8840891c3)) (q (w 0x3941c38ade9603 0x49c18240e5872a 0x2c8e09a8718962f 0x2c5c20183c71911) (w 0x11d42ba86af0cde 0x2c5e2b5855d002e 0x1e0462388bd0f35 0x99c3cc4781962e))) (q (q (w 0x1dfc10f8c470e0e 0x5423c0c781117b 0x5462ae8b0b030a 0x6c20c2c48b1881) (w 0x2d4651b8b1782d2 0x1ea2454c8c51151 0x49c57d4b9196a2 0x275c2bf8b91060a)) (q (w 0x22a41e3856b118a 0x205a454c781188e 0x1dfc3c0857311ca 0x13dc0a847819152) (w 0x1a04353867713fa 0x546356869b0d4a 0x205e62389dd0f51 0x22a639c812d0ead)))) (q (q (q (w 0x15d4357866f0806 0xfc41e3856b11be 0x1302472c9ef102e 0x87c2ae87170186) (w 0x19bc52149fd8aea 0x205c47289fd0d5e 0x5c4f7856b0b1e 0x15d45de86a4902f)) (q (w 0x15fc2b589ef11be 0x231440b89dd0b4e 0xc8c3d148e58f02 0x108c210815b05f2) (w 0xc8a17cc85d1086 0x6cc17c880d0692 0x14fc2d284c709de 0x16c446c88430afe))) (q (q (w 0x217425e884904c6 0x1abc33b866f07fe 0x237c2ba86a70d4a 0x30c38442638ad6) (w 0x15d410f855d0982 0x1bd409b86d285f3 0x1abc3378af889df 0xf1c1f6826305f2)) (q (w 0x27bc2b5858f11ca 0x1e044628817002e 0x205e11d8c1e84c7 0x1bca3d0c8ad0f41) (w 0x239641989f515ba 0x311c10f87a10e2d 0x1d0a4fec0170b1e 0x1bdc5cb81431742)))))) (q (q (q (q (q (w 0x2c12521c7450dae 0x24ba482c9050a82 0x99c3884af98cde 0x14c44904b058f46) (w 0x15ac1a586db080e 0x121426384329243 0x1a6c3e0851d0836 0xd440f0866d181e)) (q (w 0x25240a186dd125e 0x11ec490879504fe 0x2526133821f160a 0x25245c8cb5116d9) (w 0x1e042b98c47002e 0x98e46289fd04c6 0x244447e83f104b1 0x29742d34781824e))) (q (q (w 0x23143c082629293 0x30c39d89c084c7 0x98e13188bc8e77 0xc64593854f168d) (w 0x9041f880c1027a 0x1ef406882ee917b 0xf5e33183d685df 0x198e09682670e7d)) (q (w 0x268e01f82771345 0x1caa18cc319164d 0x22f439c49fd917a 0xc661f8831894bb) (w 0x2d1e1a483d107fd 0x2e4e27c829110e1 0x1c2c27b8a0302a1 0xfc41208247001a)))) (q (q (q (w 0x1a9442e856b0dea 0xe8c012819c82a3 0xbbc1324025873e 0x58416242658b12) (w 0x586338828b06f6 0xe82072c0c101c9 0x19c414585450046 0x2ef60bf84529407)) (q (w 0x98a5e3c8430ce1 0x1e72131c3fd0b82 0x198c36d4bf184ce 0x2c1445e88df0e3e) (w 0x87c1318c470ad6 0x157436d4c0f802e 0x30c2608bf50cc6 0x311c582858f181e))) (q (q (w 0x15ac45e8017043e 0x50c47a44c184c6 0x23d649786dd0cc7 0x23d45fac12d0e7d) (w 0x1c7c2ba86af0cde 0x311c58288df0f2a 0x15ac45e8017043e 0x130613384c104c6)) (q (w 0x2d1c5d388430645 0x1abc0d9885d0cde 0xbe444581510d4a 0x1c2438b870d0e22) (w 0x15cc2c784c116da 0x5c10f81450ad6 0x24843d1415184c6 0x27c217cc263188e))))) (q (q (q (q (w 0x1ac59380630aa2 0x46c07181b109d6 0x205c38f889d07e2 0x2fc417c812717ea) (w 0x98c3d182b3120a 0xbe62c78c470f42 0xa1420d84850899 0x16b41cf8bf109ea)) (q (w 0x15d429885351612 0x19ac424885d11aa 0x1aca191c56b0cce 0xc8c47a81271742) (w 0x1e8417c8795172e 0x544131858f0f46 0x5445c88267188e 0x11ec58241518ae6))) (q (q (w 0x5c10f826302a2 0xf2c4f34151988e 0x1332131c4070806 0x2f4c37942f989ee) (w 0x50c462825c8647 0x1ba2260c1ed08f7 0x24bc37180991872 0x1336357866f0d4a)) (q (w 0x1d423d0c12714dd 0x1d3247ac733025a 0x4b43a280991872 0x182c54d86468133) (w 0x19c4501854106fa 0x217425e86811092 0x1d140728718897b 0x31fc45780e881cb)))) (q (q (q (w 0x15c62e48af81aa 0x8b2490c6e30e4a 0x17045ae422d850e 0x28ec1f88c3293cf) (w 0x1e82501c58f0e66 0x84c39f47a18b82 0x2c160a883fd1537 0xa2c25e83451175)) (q (w 0x30444888190d4a 0x1cb21a2ca0307e2 0x280e39c89051122 0x1ba45a3c06b0361) (w 0x1d325aec1310eee 0x13744f347778eee 0x127c16f4b918932 0xcf45f8c27f00ba))) (q (q (w 0xf1c1f883ff0e4a 0x16fc1ac8bc0981f 0x1b5413f8bf106ca 0x5940d843658e4a) (w 0x19340bc81a11823 0x50c0f680e30172 0x2e443b986e300ae 0x290a5c8c33d17e2)) (q (w 0x290e096813701aa 0xd940608b5f1241 0x290c60780e50262 0x84c46f40e5824e) (w 0x1bcc25e828c86cb 0x60c1ce89e303ca 0xd3415980d5028a 0x6415d839e851b)))))))) (q (q (q (q (q (q (q (w 0x57c05780651086 0xbbc04a8a3b04ee 0x15c0a181ed0982 0x1e8c41086ed0c8e) (w 0x163c109828d101a 0x212406a814507fa 0xd3419f833d10ba 0x15d435286a70796)) (q (w 0x15ac1fe815106ca 0xa3445e87328033 0x5441b285750d4a 0x1d4215dc56b07fa) (w 0x29dc15d8019051a 0x1abc33784070806 0xd942ba86db0d4a 0x660a883fd0ad6))) (q (q (w 0xa3610988bd0e3d 0xaee00c87a102a1 0x6840aa8ba70605 0x2974482872d02f6) (w 0x1ccc36a805703da 0x3540a288bd0e5e 0x27f4098812d10ba 0x19dc00c812d0576)) (q (w 0xd942ba86a50d4e 0x13062b583fd02a2 0x1d340bd8c2b0341 0x1d5c02b81ed120a) (w 0x23d458286d58dae 0x1a9442e86b10bca 0xff40a883650aea 0x40415d84c10ad6)))) (q (q (q (w 0x640838105026e 0x6408088f505e6 0xd942ba86af0cde 0xaec2b583fd02a2) (w 0x6445e87188033 0x27ca00cc4c10576 0xf741f6888d0abe 0xcf419786fb078e)) (q (w 0x17040f789e70a4a 0x308c15dc4dd0932 0x130600c81510ad6 0x20cc44884bd1031) (w 0x212442e866f14ee 0x157c2ba86a50d5e 0x5140c1856b0f46 0x1ee45a644bd81aa))) (q (q (w 0x14d42af84070cce 0x84c25e86db0696 0xacc0a883fd0ad6 0x2f1a25ec4c10032) (w 0x1b72260c84910ba 0x227440b8b19165e 0x1b5e093812d0262 0x12f2397c3fd1536)) (q (w 0x23d23dcc1510f42 0x3540a28183068a 0x1a9442e8849025a 0x12f436b855f0aea) (w 0x1ee42b581510032 0x9045ae811a868b 0x30445d82850516 0xd141a58a0307e2))))) (q (q (q (q (w 0x15d4352884910ba 0x15ac09686d70abe 0x6425e812702a2 0x1b5e3d08750868b) (w 0x4dc08381050da9 0x4161a583ff10ba 0x22ec142828b0eed 0xf1c0828a030182)) (q (w 0x19bc36b834b07fe 0x1abc2f2884910ba 0x157c2ba86b10d4a 0x6425e81510ad6) (w 0x12f40a8872f068a 0x84c3ca40198032 0xd162e08c88820b 0x2e8412b89231339))) (q (q (w 0x20cc07480b90cc2 0x12f606a87e118fe 0x1f9c61c88430049 0x15ac3ee87250796) (w 0x1332012c85d1092 0x9402e832317a6 0x22f425e834306a2 0x217400c8151068a)) (q (w 0xf1c2038a770d4a 0x15d4357866f0806 0xa32012c56b0abe 0xd143cf88af04c6) (w 0x3540a283fd0426 0x1abc3378403078e 0xff42b583650aea 0x60c11086270032)))) (q (q (q (w 0x287a131c0d502a2 0x278419589f3108a 0x2e5c24f85bf05b6 0x1741318bf104fe) (w 0x640a883fd020a 0x101c5c8802504c7 0x157c2ba86af0cde 0x640a8856b04c6)) (q (w 0x1f9c04c8724804b 0x2663d088bd11ea 0x392131c1270585 0x1a9435780990cde) (w 0x98c082855f0aea 0xff42b58019004a 0x1eac40a401982a2 0x12e425f40258972))) (q (q (w 0x75454a4099896e 0x943d5863f0bc2 0xa141458bba804b 0x4162a9891c81cb) (w 0x29605680a50bb9 0xd140eacc390e21 0x1c2c3378403078e 0x1d0400686a50d5e)) (q (w 0x98e00c871703fe 0x640a8875d0df9 0x1c2c18281d4851b 0x98c00686a5024e) (w 0x1c5c14681ff0e82 0x9fc16c41d58032 0x15742ba4263893e 0xb6610e81d4851b)))))) (q (q (q (q (q (w 0x100c191c3c70689 0x15d4357866f06cb 0x5442b582bb11be 0x1d3c14282628577) (w 0x14c429a88df00b6 0x24bc2ba833d0dba 0x30e433386a5080e 0xaec3d18be10f2a)) (q (w 0x5442b582d90f52 0x3416c879c8577 0x5443ae82bb0032 0xaee24f88fe8033) (w 0x1cfa16ccc390d49 0x75400c812f043a 0x12e412387188973 0x75400c8135025e))) (q (q (w 0x9fc63682da8033 0x1f9a0eac05d172e 0x87463e44b988f2 0x12fe2278666897b) (w 0x133638584610e21 0xac40038105143d 0x2fc42df82db0656 0x20ca082c27f00ba)) (q (w 0x41426644b98972 0x178622b87d31282 0x30d4043850d0a49 0x115c63c81ef0b82) (w 0xdd2043c1510032 0x149419786fb07da 0x7bc2e089e713c6 0x9bc219437589ba)))) (q (q (q (w 0xcbc0048a69000e 0x279c292815316e6 0x115c26e81ef0b82 0x1b5650481b08c4f) (w 0x21c31386d784fe 0xe52043c01902a2 0x32313c387017a 0x21c1ce81e50eba)) (q (w 0x119c3f3408782a2 0x119c3ca41e5903e 0x23b425e46fb8f3a 0x5441ce87d30bc2) (w 0x312225ec0870032 0x5ec22b88cb00ba 0x1d7400147198f9e 0x54438c800381aa))) (q (q (w 0x2fec0438019097a 0x660a88087097a 0x643bf821b0f31 0x21e00c877f11c2) (w 0x10545b9861f06ed 0x5461f28147124a 0x1cfa20acbd1010d 0x1ea43e084bd94b2)) (q (w 0xb7c01682d48c3f 0x1cbe45687168e33 0x642e086371911 0x1a045f788068c6f) (w 0x15ac3eb85750d4a 0x20043fc855d1132 0x28140d047418032 0x6c4129824f04ae))))) (q (q (q (q (w 0x3a413081791742 0xb5a3a7c05d0032 0x5e414e80350662 0x174590839104c2) (w 0x1d043a780190f5a 0x105400c87070c6e 0x246a3a7cc8d0e83 0x1d041ce87778b86)) (q (w 0x294447747a18e9e 0x2ffa3d5c55d0ad6 0x248c10b86cb0d0a 0x31c1c38a1f0ebe) (w 0x1c242b581ff07d6 0xf94314871109ee 0xfae2e187170a92 0x26ec11d827b1291))) (q (q (w 0x1eac1f586fd0f5b 0x1c442e1871709ee 0x1d3c3e987a10e12 0xfae20a874107ca) (w 0x10543ae821d0f31 0x322c3a0c01907d6 0x2fbc3d1474f8b82 0x8744be875d0f2a)) (q (w 0x15742ba86a50d02 0x241440947a18ad6 0x1e863d0880d0fb2 0x1eae2e183e50f59) (w 0x212442e821d0c3d 0x1eac46f85750d4a 0x10542b587a10e82 0xfae3a787d307d6)))) (q (q (q (w 0x297a30fc0b91831 0xa4c1d04741807a 0xdfc4a9474f819e 0xa2c3b68be28f43) (w 0x33c14986208f57 0xf944628388819f 0x51c46282ac8713 0x201c1f28717055b)) (q (w 0x127c08246218032 0xdd624c83748f5b 0x1f5c1ba89051001 0xe7438387ad0032) (w 0x18841f584150032 0x170c0a38a6e86eb 0xb642ba47b9882a 0x1ee438882d98ad6))) (q (q (w 0xdd41c486210abe 0x414383462187d6 0x178423383890fae 0x1cbc30145e188ae) (w 0x130c3d146038032 0x241426187948f73 0x178431086030f72 0x1eb41ba83890032)) (q (w 0x130e1ce841507d6 0xaea301c5c3041d 0x1c5a3dcc6070aa6 0x205e3818815920a) (w 0x1c4437e81670f72 0xdd41f283890986 0x641ce85e10c42 0x1fba1bac3eb082a))))))) (q (q (q (q (q (q (w 0x163c10e879902ce 0x180c3d444c38032 0xdd410e84c307ca 0x1e8a2f0c41507d6) (w 0xe241f28603120a 0x1e52310c21d0986 0x17843108603056e 0x130c1f280d5043a)) (q (w 0xdd620a83eb06ea 0x1ddc2e187ad02a1 0x1fec20a839d136e 0x5461ba870b0032) (w 0x15441f5c6110361 0x1e7411d8b690987 0x1fec1f28415043a 0x5460a883750032))) (q (q (w 0x1c1c31b82130551 0x21c00c81510ae6 0xe0a880870006 0xa00cc22d0741) (w 0x134c3bb408797a2 0xc0a8800d073a 0x542001c0870eba 0xe20a800318c6)) (q (w 0x20ba043c57d0fc5 0x21fc3f1881b120a 0x5462de85c10b1e 0x20da116c0030b0d) (w 0x8b441782a9920a 0x15f4401881b0f4a 0x21e0018151010e 0x12b2116c3c7150d)))) (q (q (q (w 0x21e04384af158a 0xdd642486810f55 0x1ea043cbd1010d 0xc04388030006) (w 0xfb44ee4415958a 0x2432257c23b0e76 0x12bc3898047026a 0x1e2c41787350696)) (q (w 0x1d9c14580031006 0x10543c184ad0aee 0x18f40b04087810e 0x5862fa85f91092) (w 0x21e0018151010d 0x5460018ac51035 0x54420ac4ad0aed 0x54604380031036))) (q (q (w 0x12be2dc84ad0af5 0xc043881b02a2 0xc56287e2810f 0x21c00187e3082a) (w 0xc04387e3095e 0x1e43d2408797a2 0xc03d8003010e 0x199c5e2883680f3)) (q (w 0x49c0e384070b4a 0x8ec3e5888b146e 0x20bc1a58087001a 0xc3f1880300f2) (w 0x268c06e826480f7 0x217419489070d36 0x199c335866d1092 0x1f243c08753080e))))) (q (q (q (q (w 0xc1a58477104a 0x1cd441b8075118a 0x1e2c407807b117a 0x1f8c4018079105e) (w 0x163c43f40798006 0x2e9c0a6407b8006 0x9dc333884910ba 0x29541a0840704e6)) (q (w 0x99c3898047026a 0x1ec2b782470e6a 0x203c23b88250f92 0x200c417834b0f16) (w 0x9943a9407b8006 0x241c34d89a311b2 0x19b4424885d0652 0x20943e486670cd6))) (q (q (w 0x1d4a06ec56f08ee 0xd2c06e8407025a 0x20bc40188bd0e6a 0x21fc001880f001a) (w 0x1e2c043858f00f6 0x1ee03c80030fc6 0x1ea06ec5a10735 0xc0a03cc0790b82)) (q (w 0x2274076407b91b2 0x277c598828282a3 0x91e06182110aae 0xe6c2ab8aef1365) (w 0x91c12285a110ea 0x39a132c57b0186 0x16f403c43038b9e 0x1e65e880790af2)))) (q (q (q (w 0x266410834b0131 0x10562bd8491187d 0x2842257c32b166d 0x8c435c44d38a12) (w 0x15de09a83d30a13 0xb8c1b1850d0379 0x161e5c283928afb 0xe7a2d0c47d1649)) (q (w 0xf122e7ca910a8a 0x162c1c28a0701f6 0x3ee1ed841107b6 0x13941e2c23f0b55) (w 0x3ee1fa80fa8bc3 0xf6c2c585c31339 0x1c1410e87f287b7 0x180e55586908bf3))) (q (q (w 0x188664280030f49 0x168c451823f1879 0x170c1f280870b4e 0x170c53787cb001a) (w 0x168c526808e8c6f 0x18dc5a883e509d2 0x3162047c5c307b6 0x18de2e183e5118a)) (q (w 0x21c5558a4d192d 0x1f2c006800307ca 0x170c537808f0c6e 0x23e482881a810f) (w 0xe24107882f001a 0x2f441f280030b86 0x27342188948841f 0xf942e18a370476)))))) (q (q (q (q (q (w 0xadc10787e28713 0xc5558389106e 0x11740b080de841f 0x203c1f287e30c06) (w 0x2e220b0caab0006 0x13dc10b86cb02e6 0x287c3af88371246 0x20bc2a480c7070e)) (q (w 0x170c64688930c52 0x2aac407841907ca 0x1e1440d80ab02c2 0x50439a800d0c42) (w 0xff43a980cd041e 0x21c09381490e26 0x130a043caab0006 0x21c5b483a50476))) (q (q (w 0xea2043c3e5041e 0x31c50341618532 0x21c2fc420f8706 0x1d7404387971556) (w 0xc3c004408797a2 0x83c5ac83f7049e 0x2f6c3ae8c0914de 0x2f441ed85c3010e)) (q (w 0x83e19a8528810f 0xade21a81c51795 0x582187c5670fed 0xfdc554416187ee) (w 0xf9415680868713 0xcac00382ae810f 0x241348bda855b 0xdda1b4c369000e)))) (q (q (q (w 0xfd41b483b716e6 0xf9436c8411149a 0xd1a1b4c1470b86 0xda41c480fb136a) (w 0x168a1a3c5c3028e 0x14c42ce43699416 0x13f42d943778b32 0x9fc24f843a8713)) (q (w 0xede2318bb4874b 0x7ae1b781eb0129 0x19dc34282350845 0x13dc4b686c90d96) (w 0x13242b08419179a 0x1b7402c8794846b 0x10c65348b3487b7 0x2b4a21ac5571661))) (q (q (w 0x7f405044c3826e 0x9b41d445498716 0xd24500459984d6 0x170e1e989e88b3b) (w 0x24322fcc95913b5 0x75c47b4603869a 0x18a627d85168c43 0x19c231bc4d51161)) (q (w 0x257429c46b986fa 0x94c5d046d997da 0x9fc0ea88571516 0xfaa39dc05d093e) (w 0x1e5a1f5c1f9105a 0x12545b5475f8006 0xa2c1a58954892b 0x1dde53482828ecf))))) (q (q (q (q (w 0x2b8a3c0c301180d 0xa2415f47838706 0x8c400542899522 0xabe19582ae8f5b) (w 0x2f3222fc45f0469 0x14c435447b990ba 0x159c201887b0cd6 0x1f2e1e48a808d53)) (q (w 0x31a3f7c3e70735 0xf64208482187ce 0x874350441187ea 0x9b413583ac9087) (w 0x16661fc8598908b 0x108229cc4910a71 0x142c226488b856a 0x224e10e88c69123))) (q (q (w 0xfcc06082190d41 0x1bc17282f10b1e 0x9a41368393072e 0x228c564864e9147) (w 0x228c10d88c69147 0x22be13688f89147 0xb5416d805b06f1 0xfcc06088429177)) (q (w 0x22ec25388c70006 0x1a3c13582690a1e 0xbac1788c45108a 0x22bc451864905ca) (w 0x132443486529087 0xcf422b849f0c96 0x158c02e82d705b6 0x212c1f3864f018e)))) (q (q (q (w 0x9ac13483971086 0x19240ff8c4504da 0xbac45783c71146 0x2082421c2f105ca) (w 0xb6c45d839700ba 0x22bc42186930926 0x9b413582690a1e 0xb9417582f1188a)) (q (w 0x2086451864903fe 0xf1c1e98a7d0731 0x7e42c685589087 0x9b417888210d66) (w 0x15e2425c58f04de 0x1c8c1c981f90b3e 0x9bc425864f0006 0x2114347826d04d2))) (q (q (w 0x1acc17282eb05e2 0x2414329459f9042 0x167c29c88218d26 0xb9417588450d1e) (w 0x1bc324453985e2 0x90c5e0484b8a72 0x120c448424383f2 0x3343a148a380f2)) (q (w 0x28c33985fb01be 0xfcc42183991256 0x40409a88a30c9e 0x9ac137850f0486) (w 0x14e432480470566 0x9a413689df0d42 0x2cb4422868f0b3e 0xbc417282eb1096))))))))) (q (q (q (q (q (q (q (q (w 0xbac422868f1042 0x90e2cf82f105ca 0x131c2648af711e1 0x2114482868e8e87) (w 0x167c17882e505d6 0xe4c1e388509043 0x159432785810e86 0x2244241864b00f2)) (q (w 0x143c32989050d26 0x9b4135826904de 0x14e412186b30566 0x2cb41a588450d1e) (w 0xbc417282eb1096 0x1a8444982438b3e 0x8cc5fe88b08907 0x8ae1ea83cd0456))) (q (q (w 0x3cc1e3839914fa 0x2c6c3258c610992 0x160419488210d26 0x9b4134825f0c8a) (w 0x2174353884d08f2 0x574356869b0d4a 0x1a3c2b580030c9e 0xbc417282eb108a)) (q (w 0x194c2cf8243118e 0x87c32484830d66 0x8ce3508243118e 0x1154226817b0965) (w 0x193c216815c879b 0x2114347856b0006 0x231c17882e505d6 0xf562cf834b0486)))) (q (q (q (w 0xf4c5e080c10731 0x9b413483d5078e 0x211434780030c9e 0x231c17882e505d6) (w 0x165a1eac2330486 0x22bc1e383e70f5a 0xf5459689df0d66 0x21342ad826d04d2)) (q (w 0xc327815d0d4e 0xbac422868f0ad6 0x90c46382f105ca 0x194a119c2330b3e) (w 0xc32782330b02 0x21143478243118e 0x8ce17882eb05ca 0x2f0c5d2822b01e5))) (q (q (w 0x1a9c42684c90b02 0x1ab434d86a510ba 0x90e02586648457 0x23921eac0510cc9) (w 0xe5a216caa3179e 0x854241cb310ede 0x1f9c07287c68967 0x15044948c471642)) (q (w 0x1d43ab8ad3117e 0x39609383d30ae6 0x91a23ac4750ae9 0x14e60b388a70476) (w 0x10bc13282d301d1 0x14e42bc857b167e 0x2e34423842c84cb 0x20cc40388130992))))) (q (q (q (q (w 0x12842068271085e 0x21d44ef84b308ae 0x26a44e085570af6 0x1e3c132883902aa) (w 0x2bc42bc42658af2 0x15e2132c265081b 0x67c12380ed04b6 0x9940b3857b094e)) (q (w 0x1eaa123c7a9115a 0x2124340892d0e82 0x15c420c86750cfa 0x37441c42658516) (w 0x108c212856104e2 0x374264887681bb 0xe0c10887f704ca 0x15e420c87d10aae))) (q (q (w 0x1be4329801b14ce 0x128c25388330fce 0x207c409818308ae 0x194a00dc57b16f2) (w 0x6c05e820d1166 0xdd200dc16702aa 0x37601e80390ae2 0x91c38b801b0f51)) (q (w 0x1bc403401b906e 0x9964ba8806841b 0x2d4a1bac2a509a5 0x1d5c26483d312d6) (w 0x6c40b4881310fe 0x15ec419873908ae 0x5542bc8a7914c2 0x20dc3d482470e2e)))) (q (q (q (w 0x6e00d878f041a 0x22a106c27f1709 0x1c5a123c0950662 0x2b0c3fb4331987e) (w 0xdc329812d1682 0x39c07580b90eae 0xd2c12b82e90e72 0x29e422b8c671066)) (q (w 0x1a7440f85790af6 0x25d4403816f083e 0x83454f442583fe 0x20dc2128330841b) (w 0x3ac30f80e68663 0x10b65d58578884b 0x67c2bd442f906e 0x67e41b8331085e))) (q (q (w 0x3ca217c33f12a9 0xa5c0b844a18a86 0x163c43f8b1f038e 0xa5e19881ff106e) (w 0x132405f89150cf9 0x2de424e881f1026 0x229c3f3834b0af6 0x171c4038833025e)) (q (w 0x1c5c0aa85790b92 0xa5c41c85630eae 0xa5e0cf8331106e 0x20cc4c38b9d1025) (w 0x4a443b85c707a6 0x229c3f385790e2e 0x1d5c14b873904ca 0x20dc00d8331033e)))))) (q (q (q (q (q (w 0x5f43c7401b82aa 0x115c0f2847f0836 0x29ec5bb419f8fce 0x29a459a8a2084cb) (w 0xa5e1c183f707ea 0x194a0cfc19f0ca5 0xcc61c18b9714ae 0x87c3d481670f1d)) (q (w 0xcc4259c717043a 0x12cc00d43318036 0x169c569883889a7 0x1544093824f0772) (w 0x26845d580eb07f2 0xa5c153802d100e 0x194c39c88fb1326 0x2e445680c1033e))) (q (q (w 0x67e198801b09a6 0x27aa14bc29711f5 0x79425c89070582 0x65420489a50cd6) (w 0x27b2153c0370fce 0x1e3c23f82c1927a 0x1f9c379834d054e 0x39c093814301d2)) (q (w 0xe5c1ca83c704e2 0x6c198819f0706 0x29a20cfc297100e 0xe341d683b90666) (w 0x67c25942978706 0xa944c7419f8036 0x87c3708716854f 0x6c0cf878f02de)))) (q (q (q (w 0xcce14c83ac8663 0x64c1ca83b90755 0x299c1c1827b0666 0x6443d441938706) (w 0xaac32988b70172 0x6460c98383075a 0x2ddc63784191465 0x15740aa8191103e)) (q (w 0x6c0cf82711026 0x1f1c5248c6e8323 0xcce1f188268327 0xe4c1f68b2b1441) (w 0x10921c6c3830b7e 0x49c56944b3828e 0x1ce42598807084a 0xe343d4883905d2))) (q (q (w 0xfac3d4438d93ca 0x64c1c68717043a 0x6c0cf83310322 0x1ea40b181b08323) (w 0x6c10f821d0f1e 0x67e58b89c28327 0x288a198c3871509 0x19ca1c6c55b07a6)) (q (w 0x100c05185431566 0x8c41e980e5117e 0xba42128739024e 0x55400188390ab6) (w 0x1d5c10987a9100e 0x6443fb801b0966 0x1a2a072c1930e2e 0x26b411283d3025a))))) (q (q (q (q (w 0x311c3d488c3033e 0x1d5c3fb80031072 0xe3609b838c833f 0x64c00d821b0e5d) (w 0x201c0cf80e50f1e 0x2f44072801b0322 0xfd45b7401b81ca 0x1afc250820a81cb)) (q (w 0x2fc33f867b0bca 0x68a0c8c4c90ac6 0xf7c1ca419383de 0x109606087ee833f) (w 0x2f42250c09d04d5 0x1445e844b396f2 0x14e6437857889a7 0xe0c51c454387fa))) (q (q (w 0x2e402986b28b3f 0xbb41f9461f96da 0x16fc4cc42ed85c6 0xcb418589f28c8b) (w 0x22741ca46498772 0x27ca33ec3c707a6 0x2cdc3cb467f87b2 0xfdc1f189f28d1f)) (q (w 0x1cbe0a186dc8df3 0x27ca3a1cac90f4d 0x28521adc35b06ce 0x6c23b7c39d0ebe) (w 0x1dba3c7c52d0396 0x9743c7836b0df6 0x2f444ba87a503de 0x1e3e4398bcc8edf)))) (q (q (q (w 0x1e9c2ad879d0ada 0x1e8c63e839d0ebe 0x25d43d2876f0f57 0x165408185928edf) (w 0x1b443648083109a 0x2fac26384f518be 0x1e543d581ef16ce 0x1c7c39f80cd0d76)) (q (w 0x1dbc0a381410dfa 0x156c2c0879d17a2 0x1e941ce875f0f4e 0x172c3d5410392ea) (w 0x40e4ba87a50206 0x1a0433c888b10e1 0x1dbe20c86b70d7a 0x21744af8b110f35))) (q (q (w 0xbcc3348667109a 0x1eae2b787430b02 0x9dc01e846f0591 0x241c588814d0f36) (w 0x19ac424885d0652 0x16043cf87910cce 0xf241e7856f0696 0x3620a6c7430f56)) (q (w 0x12743ce879b0992 0x16042bd84570922 0x179c3d1834b0e86 0x1ea43d289750f32) (w 0x24e44ca84468593 0x2714203449188d6 0xd2c37e814d0bcf 0x1ea42bc85c70f46))))))) (q (q (q (q (q (q (w 0x2b820a6c9750f32 0xf4c38f814d113a 0x25d43cc87430f56 0x15e42e387a30f52) (w 0x2e453d8844829b 0x19e42148271072e 0x257c4f486bd031a 0x24cc2b083830cfa)) (q (w 0x1d0c2c0869d0f36 0x264a214c34b08fa 0x1a14223867d850a 0x2c244b986cb0312) (w 0x10a43ce87c10ada 0xd2c23e87430b02 0x17ac24844298f46 0x1f042b689730312))) (q (q (w 0x1e8c1a5847d0f3a 0x124615589928313 0x22e438f80bb108a 0x158442883c707a6) (w 0x62434e879b1266 0x1e5c21486fd0706 0x1ea42c08775029a 0x171c3d1834b0e86)) (q (w 0xb244ba87990af2 0x15b411a414d8f4a 0x1e7422b87a30eea 0x1a7c2bd8aa3114e) (w 0x1e544cd879b0e86 0x1e720a6c7a5029a 0x626142829f0356 0x29c20a6c14d0f51)))) (q (q (q (w 0x77428e4235844a 0x20fc47e41dd88fa 0x15641e1858c8593 0x10a621889f28787) (w 0x2741d583bf0ab1 0xe5414b83968863 0xa5e20d83830862 0x29a42acc4df1045)) (q (w 0xa5c1ba89f30b1b 0x1dd43d1817d0d66 0x1bec23f84790836 0xb520bec4570f2a) (w 0x17ae2ec829f0c92 0x1eae16a8649075d 0x1eac1508b590d65 0x85a3d6c27f1716))) (q (q (w 0xb7c61281950942 0x1eb41dc864913e6 0x2e043ba87ab0542 0x17ac3ce8c7d08d2) (w 0x5f413f8b551716 0x223c638417d88ae 0x5f61c1817d11c6 0x124614b84910d65)) (q (w 0x1bf22f5ca7b0d65 0x1dd42f580b9043e 0xe4c18a8433090e 0x12444f98a691662) (w 0xe0c595841b0706 0x10dc270816a8923 0x1eae240841b1046 0x1fa3d6c38d0db9))))) (q (q (q (q (w 0x11e43d147c78676 0x12bc3af47ef8f2a 0x1fba257c0d70c92 0xf644f9835b06aa) (w 0x304c33348218616 0x11fc3ba87a907fe 0xf1c19e87950df6 0x1e5c410879908ae)) (q (w 0x106c41446fb82fa 0x209e22b87c304fe 0x199c22b8c130f51 0xdbc36e81370812) (w 0x1c7c37d830b104e 0x12bc19e83c707be 0x5f43cb88210f32 0x313413f87aa9043))) (q (q (w 0x12bc18588271042 0x1b543ba47ab8df6 0x31c463e827f08d2 0x1eae37d87ab0f3a) (w 0x27cc1ab882718f9 0x12bc18586fb0f56 0x1eae57487988df7 0xf1c19e89f306aa)) (q (w 0x12bc3d3855b0616 0x17643cb856b0df6 0xf643d548218c92 0x17643cb856b1042) (w 0x156c32483c7067a 0x176625787a70df6 0x18da33fc30b0cfd 0x160c2c281db03be)))) (q (q (q (w 0x1324630851d0a7e 0x1a6c353884d0cee 0x2b3c3cd41db8d5a 0xcf43cf879103b6) (w 0xd7436e832f0636 0x15d42b387a883b7 0xf1c33f8bd103b6 0x1e9c3d186fb0ab6)) (q (w 0x76e2ec8795095e 0xbca0efc56b0d1d 0x19bc3cc8795078e 0x29d40ef85750d5e) (w 0x192418585d903b6 0x1e9c2ad87a30df6 0xf641ad41db895e 0x23ea0edc1db03bf))) (q (q (w 0x2bac3cb432f8c92 0x156c1e3833d065e 0x1e9c0ed87990df6 0x2c243d141db895e) (w 0x19bc1ff879903be 0x15d435286af10ba 0x1e742b487a90b02 0x1e9c2ad86fb03b6)) (q (w 0x76e1e3833d095e 0x5320efc4e11045 0x16462a41db83b6 0xd6e1a888f2865f) (w 0x108421385131439 0xc7c1e3839304e2 0x4b4203840314ee 0x2d241c1817d0e3e)))))) (q (q (q (q (q (w 0x1d7c46f879b0f22 0x202c07d435d8f4e 0x1d0c3d2875f0f32 0x5f43af44218b1e) (w 0x12be2c787430f4a 0x1e943af81db1715 0x1d7a289c58f0e86 0x163c3a187a51716)) (q (w 0x18de09686a88bb3 0xb522ecc3dd0bb1 0x17645a1827f1332 0x163c3a187a50ebe) (w 0x127c5e845d98a26 0x9fc30f82d68c93 0xa642ec849f16aa 0x163c3a187a50ebe))) (q (q (w 0x35c5c545138a26 0x163c3a187a50ebe 0x4bc20345138a26 0x1e941c1875e8bb3) (w 0x1d7a30fc58f0e86 0x163c3a187a51686 0x295c4c882328cff 0xa3435286810312)) (q (w 0x144c3cd84af0ebe 0x1d0c3d285670c3e 0x103a0c4c7a90b1e 0x1e64405836b07d2) (w 0x2372146c1890f46 0xe0c5a1899917ae 0x1d0c3d2875f0542 0x1e943af88b90b1e)))) (q (q (q (w 0x21c2207c58f0e86 0x103a30fc4f514a2 0x1abc3378403078e 0xd744ad440f8aea) (w 0x10742c787430f4a 0xecc3cd879d0832 0x1dc07b811e86bb 0x11140bb80230002)) (q (w 0x108c26387c48003 0xd74080800102ae 0x185432385fd0c16 0x162453b850311ae) (w 0x217433788711526 0x1abc04186770d02 0xee435886a70d4a 0x4c41fc85750766))) (q (q (w 0x12bc3cf879107fa 0xa140c487a311be 0x1e7420c85690532 0x1b74289879b053e) (w 0x1d0c3d2875f0e7e 0x19fc4cc40018b1e 0x1d7c0c480010842 0x1ea42c787430f4a)) (q (w 0x237c257840e8003 0xa7c3ce85690a26 0xa64000828d0262 0x163c3a187a50ebe) (w 0x1e8a000c6dd0e7e 0x1de000818903e6 0x1e6c257861f0a55 0x15a4142851311be))))) (q (q (q (q (w 0x1e943af829f0f3a 0x41b7858f0e86 0x170403b81890f46 0x1912000c1890f46) (w 0x1e943af80010596 0x1d7c5a1858f0e86 0x62c787430f4a 0x44c88a570d65)) (q (w 0x163c3a187a50ebe 0x1d0c3d2875f0706 0x12041ba40018b1e 0x136c5fa85f280ef) (w 0x194414484270372 0x17ac17b879d0832 0x2e444e82710506 0xe0c06b83950726))) (q (q (w 0x19dc340892d0cde 0x15d435386a50d5e 0x43ca84730f22 0x143c46f875f0f36) (w 0x163c3a187a50ace 0x47e5998bdc81ef 0x1dac5e8821706d2 0xfa407d89f309c6)) (q (w 0x407b87991016 0x163c3a187a50ebe 0x210207bc7a90a1e 0x159c07dc66710ba) (w 0x6263bc81a682af 0x1c7c09e889d1761 0x15ac1c687a68373 0x1e8a146c7970ebe)))) (q (q (q (w 0xf4c474888d06a2 0xa343d387950ab6 0x5341ce856b0ebe 0x21ec28887a2851b) (w 0xf4c2c081ef10a6 0x115c3d381a70ab6 0x159c1ce828d0ebe 0x594254428d829a)) (q (w 0x227c0d08a570362 0x5342b9850f1892 0x1e5c00283830bd6 0x50c36e87a9051a) (w 0x6e44e58127119e 0x822165c05102f2 0x1e540b289d311be 0x7bc4748bf90342))) (q (q (w 0x1e5c0be82cb0f46 0x5343d48567051a 0x49c0dc817900a2 0x1cfc0a186dd119e) (w 0x284c0a641b99396 0x1bf45f3873e8413 0x43ca834b0372 0x6e429886da8373)) (q (w 0x43ca84910f3a 0x6e63d1814d0ebe 0x1e8c0dc88df0db5 0x6e60a680010f2a) (w 0x1c7c1e983650f4d 0x101c19e8093027e 0x1b7439f812f0806 0xb401881ef154a)))))))) (q (q (q (q (q (q (w 0x1e8c1a585e6851b 0x15cc06a8b6d051a 0xa343ad8b6c851b 0x1aca146c57301aa) (w 0xd143d342cb9736 0x285217bc3c707a6 0xbdc38f813f060a 0x2ee4213879a85ef)) (q (w 0x2ec319801306bb 0x30b401d86b301be 0x5e40bd879d0e9e 0x1e541e383a10f3e) (w 0x2cc00a835c8027 0x55435980df0176 0x23a40d1803700aa 0x191c25285f10026))) (q (q (w 0x274c18e83c70f2a 0xe84203840314ee 0x17ec33b88490cde 0x1abc1bd854506fe) (w 0x271c35886a70d4a 0x7bc3cf87910aea 0x1e64080814d0ad6 0x98a009c0cd130a)) (q (w 0x232200ac055053a 0x94c0d340b384fe 0xb2e22b82cb00aa 0x5ec63886d718f9) (w 0x154427442cb8596 0x1ea44e887a71166 0x2be43d1435d84ae 0x22942ba80130d5e)))) (q (q (q (w 0x15ac06687a70ab6 0x18b21b2c7970ebe 0x1e521b4c1f30b96 0xb343bb4375961e) (w 0x22e44b88b310772 0x2cac01686b30172 0xb361c188fb075a 0x233a076c13d01d9)) (q (w 0x2aba1f4c1430f5a 0x103e31b87c10b82 0x62c31a86250441 0x241c2228289058a) (w 0x62e333866b0d02 0x3ac0c589d30e5d 0xb3406a879f0f22 0x9c43ce85330ace))) (q (q (w 0xf4400087950766 0x12442c5873f081e 0xfd43cc817d0f52 0xe0c06b839314d2) (w 0x1e9c5a4871f11be 0x2cac47d867d0ab6 0x265c07b418b8706 0x17040a940f787da)) (q (w 0xe0c00080f713e6 0x9ac1f4837481ef 0x2f5407480eb113a 0xe0c1d6817d059a) (w 0x2cac07b87a702a7 0x3de3d485670706 0x54e3d4856702a5 0x1cfc110c567148d))))) (q (q (q (q (w 0x62c3d483470f32 0x43ca80f70f46 0x54c3d38b490e3e 0x15cc0a640f7829a) (w 0x1e640978a9c829b 0xe0c4f9873f054e 0xee41e3856702fa 0x3dc37e849111be)) (q (w 0x2a720a9c14d0f4a 0x1e6438f818b826a 0x237c0a983e307de 0x5f407b86fd0922) (w 0xf1c0a687a50ace 0x21b424c852682a7 0x156c2ae88df03de 0x19ac46a857516da))) (q (q (w 0x1aa420187c109ee 0x27cc39f8339025e 0x3dc37e83831662 0x5343d2856702fa) (w 0x1e741dc81db078e 0x1be43cc415382a6 0xe0c1ca83b902a6 0x156c0c5415391f6)) (q (w 0xfbc3cc87a70e3e 0x1bf41e383e307da 0x1e942b3817d01ee 0x5f44e8418b829a) (w 0x243a0edc14d0f4a 0x1e9407b86fd051a 0x1e8a144c153029a 0x4d420186db05ee)))) (q (q (q (w 0x291436e82890e3e 0x15d4357892d0cde 0xe4c138828111be 0x76c3d380010f2a) (w 0x3dc37e83830f32 0x5343d2856702fa 0xa144c841db8316 0x188a144c92d058a)) (q (w 0x1dd402186dd0292 0x31c1448037008e 0x40413883090626 0x5f407b83930dfa) (w 0x62c0a9814d0f4a 0x76a021c38303b6 0x2d2a0c5c3831472 0x5f40c587950086))) (q (q (w 0x76c21488df0ace 0x1e94173838305c6 0x172c1994043829a 0x12a455e81888317) (w 0x2db40a0818b02f2 0x1c7c4878a7b161e 0xe0c0ed84290086 0xb8c0a9814d01ee)) (q (w 0x47c10b404385ce 0x27cc06b895b0aaa 0x1e9c0008b2b075a 0x5f41c1810113a2) (w 0x5343d28b6d0086 0x4bc0dc400181ee 0xd7439f87a7060a 0x438f890f0412)))))) (q (q (q (w 0x54c2b3817d16da 0x5343d280f70dfa 0x35e00280c68003 0xeac1fa83f713e5) (w 0xe0c02180010f32 0x10e2ad8bde8003 0x1422080c0010f51 0x47e2c083d30ac6)) (q (w 0x2aea0a9c31d0b9d 0x5f659583ad05a2 0x920c4c075061d 0x11cc2ba4025887a) (w 0x6e62b087ca8317 0x8a0edc00f04f1 0x21241d0839f0a8a 0x8cc33040238d02))) (w 0x9e615584c48413 0x144c21f0e21 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,118209580621876),(1,16979533911),(3,119860593524871),(4,119860593524883),(5,85771705958428),(6,1139537711398584407),(9,22015875709421561452514454038486560451353284648977),(10,8449545648294411444359),(11,1376296),(12,484618917385840316845448538646434415820804),(13,1351806),(15,1324083581899038729),(17,1022627332851365814698406101032),(18,487305287043602413890328299680920874065986),(23,13825794191),(33,14020097521899533074492),(51,3166850113202627106908418604445470220431294481),(52,1080991469421740198),(54,66498484090639526938181777),(55,1843241),(57,66800826099900788803485832),(58,16643973207),(59,1085494519158989007),(60,1139536063473451095),(61,520010609877164609504432323579747718676516),(65,3547423),(66,38388007008286937195577404),(67,2072801),(70,1035950524204638342),(71,74961886890404046183260233),(76,13577884560991651110985),(82,15089733919008555704326),(83,115465034386566285429227607),(84,76473081297118850762317849),(88,8523413689380193239175),(89,1031445274437066899),(91,99516540985491),(95,107598678099293235598630948),(100,8296352310013454361379438493581316),(103,124825649627337670323806215),(107,810733705035423879),(108,38387896287284599928447056),(109,1540295949854367766),(110,68623504908040331697814292929934729225),(114,15101288663),(118,86321931649160),(121,14020088513050473963580),(123,118209580834868),(124,986386185466314899),(125,194072326152310),(128,14429880372),(129,70126184053331279255101492),(130,626467786062473783473385840793),(132,240188175866838092727716053004),(135,188022327238678),(138,127008023060627),(142,309520072655047512638869700640),(143,4686035998005518401565),(144,572025880273887333),(162,548888),(166,16711581748),(167,13208413748962578186278),(168,720660062146035740),(169,886468435639809360009599000655),(171,194072326152313),(172,136351522684969),(174,13872514559911377379401),(176,1013428127752904905),(187,1324083581899038726),(190,1049465171444646025),(194,9445818460256972906672),(196,136353804132471),(197,13872496543863466139721),(200,309519165776233357734404456468),(201,1085495064887869604),(206,262474119257666047147497807878),(207,120410617389204),(213,13208440776058035019846),(214,37480611392548597035008028),(215,114852565098911131977089069),(216,172),(219,13577312605488242360365),(220,14020088505353087230043),(221,111225344837124888237309997),(222,8892402627796626940069),(234,8560329707622726181017),(237,1459208065542299657),(238,111225344855139287552073769),(239,1085494519158833325),(242,1035937873914699881),(243,1450129),(245,72845197002109745213046920),(248,1085478022457639057),(260,16107323526),(262,8560320685028899356820),(263,77380144848943670346965168),(265,123157450399897),(272,314473344264683517546634403869),(273,136349642825769),(275,14905446626656480772125),(277,513166913346809106055698241195081309110301),(278,235860076011552),(281,9798991985),(282,57126431012799682337013792),(289,7895895594564756512854),(291,7637744768020833730696),(292,140754468872349),(294,1482929),(298,1157552658925691015),(300,85771571437601),(303,9798991939),(304,1008890439170834528),(305,8449545644995675234440),(306,968389377666261111),(307,16980025497),(308,13221642374),(309,13355860102),(310,14161166470),(311,15234908294),(316,1044962122311327879),(321,125358017413317),(324,1080947481573720105),(330,12027664488512367419398),(331,1040457422702567571),(340,9150125554644541956169),(342,8486484173537817460935),(343,1035942826683719814),(344,1035945575865442438),(347,71335183677961894102368397),(349,1031448572972048548),(352,2109610786955640746852268055461905),(353,110512261300377),(356,140748227059857),(357,60755164024698507300249652),(364,38387859407310000170524759),(368,15053020595190753755202),(370,13758513286),(372,1286297),(373,13892731014),(374,1135030266232430748),(375,983027758703992443763981279236),(376,14698037382),(377,1585329197751697481),(378,14020097521897922011165),(380,14093884491596093415511),(385,1080951881767895152),(386,16980517024),(395,9335178527112722612397),(396,626473226597592412882832957588),(401,16980516957),(402,8377581055865997461109547511439430),(403,118210990497938),(404,15237582624165011775561),(407,110511455936657),(408,13154820243),(409,1153054010859167904),(416,38387564205347329960124424),(418,16980517084),(425,2271892346101135253292025345753104),(429,12987016787981905403921),(434,2386424767630085800715061769514771379799662609),(436,1085498367919530129),(438,2150128559605231334346751075393563),(443,1711436585126035516),(448,1801489334743490578),(452,210015244656719),(454,309521584181288440345229762577),(464,188022327394326),(466,1062975419631083684),(467,99517748977817),(475,99136086636478846428848196),(480,14966546578),(481,1135031365005623451),(482,1153060608667254957),(486,614090803816416130059610947782),(490,7895967656007152246870),(491,307041169708493860410606764060),(493,6641516992599805034512),(496,1139540462795194525),(501,1482921),(518,136901882486932),(520,1153045214363574432),(522,136904700239897),(526,15436906723),(530,123708212748441),(534,16711360648),(535,29319661214948090383171606),(536,8338914727846705537171),(538,13758783636),(544,108202919607636519910301769),(548,108203546823956623799140390),(549,1049465721200459954),(551,227057674674198),(559,38388006990269789034553385),(570,13872496543863466139689),(573,1153060604640174225),(577,1049454175321366676),(580,1085495618804056136),(586,75264524633102766765932712),(592,109413420671110),(601,16711999713),(602,20771540473459218784380794667799199812),(604,1080973870188404841),(605,13134604256868827963428),(606,945889559813007464984461344793),(607,194072325840918),(608,1860056472005304393),(609,37783396443450690538545169),(613,15238055567002373709911),(614,8855473066865884733464),(615,309520072839514945129158246432),(617,123705326903431),(618,107599010100150317097787465),(620,2271899778577775274351287710793772),(628,140754468946077),(631,5756068777312087449624),(632,1135039063399170220),(633,1135037413527748780),(637,279808000370424893023302664236),(642,1153060609002799285),(643,13503584177088541343783),(645,16108085454),(646,16040902862),(663,14765711556),(668,16711123040),(669,4612231011163079073852),(670,25636626483),(673,16711950460),(676,118207835963539),(677,126035018231867610875183154),(684,1085494519158907076),(699,37783433390982033486094361),(702,72846340956972236735357093),(707,8560320695475333660840),(708,210015244697659),(710,8892371100950639263949),(716,8265123247951971500166),(717,2535603290470878943056945564057636),(718,111225344864159682825822285),(719,123709488210121),(720,111225344864155832655675433),(727,14093884496544902029359),(729,25636626542),(730,23690469486),(733,1139543212245459092),(735,16980336836),(737,21104030021522241194728415153336221725),(738,136905372737737),(744,1585335794820947993),(745,1769950938648330244),(746,1080947481573720117),(747,114852565098911131373248581),(748,1585320400517324825),(749,1823994134176776196),(750,1842008532686258180),(751,1932106369059225673),(752,1153060609002799277),(753,15385147574505182036028),(754,3547445),(756,3252489),(758,140753663074464),(759,9335083949869669654692),(764,1044962118284157063),(765,3547417),(767,900804048113434676),(768,3547421),(769,31435650307131916048015368),(770,16040902855),(771,125908847050953),(773,3252519),(775,3350823),(776,846776247694762153),(777,1783483730447679532),(778,14794766178158820032578),(779,1819512527466643500),(780,35666890761363059642728470),(781,1616862093402579047),(782,3416373),(784,15348488268590047101008),(787,14765432979),(788,500914421643819640010504582637496452988972),(789,136350717378613),(791,3252549),(792,3252551),(794,14942340130748496445506),(796,76170591758966841065111705),(797,69822882466588919430529048),(798,3481929),(799,13208332683068834390054),(800,37783396506509884636545092),(801,14094852773213029195798),(803,14610298737421724516418),(804,128108474409161),(805,125354124558436),(806,109960961769544),(807,138548264091772),(809,9798991998),(810,3137893),(812,4685981961960238481456),(814,3514711),(817,13490135185),(818,117657543163990),(823,3514721),(824,1540287703248683081),(827,3416421),(828,3449189),(829,3481957),(830,1761351),(832,3383655),(834,3449191),(835,3481959),(837,37783396443450693156044832),(838,108203214755541699464142895),(840,9150485859658302169097),(841,126453636186214),(845,3481969),(846,16711999717),(847,16711999689),(848,83572682702872),(849,123155101302880),(853,1540287703248683087),(858,80274013601808),(860,1540287703517159497),(861,4464634540025174368278),(866,12618036865012607475737),(867,1085493419378811016),(874,132506520682665),(875,132506520723625),(876,1044962118485704857),(877,36574359997423613681147936),(879,72241878047169870420320452),(880,125356473647257),(885,139105000063133),(895,1720444885033402455),(896,1026920232789541012),(903,108203399286036679835312166),(908,1044949476249731207),(909,4686036009553343455261),(912,7261830582517546880699940540317702),(913,1117012568181407864),(920,15237582624166152822822),(925,1031441975902281881),(926,1026913082138239006),(928,99135754586070623149301765),(935,1540287703248216071),(940,9150490364358582796328),(942,16980025513),(943,1139528365549494324),(944,572019281996062758),(945,13134545706772720951337),(946,1008905832266203164),(947,34155954870289455863037974),(948,77380587593332631719485585),(950,12618036865012607426579),(951,63306876910825187903366614014541570121),(952,309519165702428384634585186336),(953,1080973868241920017),(960,12101532537847171063878),(961,126458267238534),(962,136354877857879),(963,9335137994714801275044),(967,314474553374993101359086895207),(969,122060220211335),(976,1540295949585424403),(983,12148048029),(984,16712081639),(986,9445818456958035107993),(987,38388006990268139364384800),(988,1860056473481912423),(989,108203214796074095909396553),(990,983027758703992443763981205508),(991,1026941675414061256),(992,8855473082259450224692),(993,8855464075059792781364),(995,16040190086),(998,981897982155882520),(999,1080989268317249641),(1001,1080990369707925609),(1007,76473118411324069168709800),(1015,8855337974270226407476),(1023,1080989268317118505),(1034,5608319161796284456984),(1035,7379382238756500856856),(1044,76171182117838041390874820),(1046,1548469),(1053,4686036011203080978492),(1054,210015244755031),(1055,1548445),(1056,210015244755062),(1058,14429601926),(1060,3383639),(1062,3416445),(1063,1013429776953188487),(1064,37783433390988083753353296),(1065,37783433390988083753353248),(1066,4612235513113774497824),(1067,70126184003803232857030790),(1068,140749300826269),(1069,15503794345),(1070,3383679),(1071,3137917),(1072,38388007008285836073164860),(1073,4686036008453496561724),(1074,123709488226505),(1075,2535603292889062655211326757535792),(1076,2576175539736601708340871393149008),(1077,1540278906014392345),(1080,108203214782563847118823494),(1082,120960373399705),(1083,141303955308668),(1084,35666890761360860283928598),(1086,38387896287281850679427104),(1087,141295700902008),(1088,3800484190580187119638),(1089,8596867351469420511256),(1090,77380144848951916751347888),(1091,8707894651363880632489),(1092,37178048035879146752622624),(1094,299617157098853710880593018912),(1095,127008023134409),(1097,1116972980929732633),(1098,120960373596361),(1099,1450149),(1100,8486529217774857560160),(1101,140754200436937),(1103,1450153),(1104,112713432014996),(1106,37783285731457754636484630),(1107,16711753897),(1108,85770363478049),(1109,1153060608666992819),(1112,262470492037476332793191841836),(1113,11946762375),(1114,12617949331),(1116,14765711508),(1119,4612235510911798075421),(1120,139102315061396),(1121,12617949332),(1122,2072765),(1123,136349240836216),(1125,8855464059666629992472),(1126,9445818456959444811983),(1128,963858841211764822),(1129,1153060605445120093),(1130,3449209),(1131,314470321470415540720478142508),(1132,210015244697691),(1133,1728678),(1137,8412616116501197168692),(1139,1008889887535661109),(1141,1153060604640207001),(1149,1818839),(1150,140750106132625),(1151,1044961022799585444),(1152,3449175),(1153,3137879),(1154,572019281995948105),(1155,3449161),(1156,31435650392705809278074888),(1157,279805884528888644087987830792),(1158,31435650338658765257310216),(1159,810734254589788212),(1160,1153060607593250976),(1161,1153060609606951093),(1163,309521886338924839761984585760),(1164,63145550647122476797166260155119534116),(1167,16712081637),(1169,210023566270582),(1171,1715924790516776992),(1173,12987016787981905764384),(1174,3514697),(1176,12617949348),(1178,12618104421206980812825),(1179,99136086609449551411879944),(1181,125906699329709),(1183,99136086640987943144570948),(1185,34156213174255431157678112),(1186,1482900),(1187,900799097895395409),(1189,1044931881915711623),(1190,14093623317),(1191,1855551772463177753),(1192,62870636653085369849487502),(1194,3579060207452397240342),(1195,900767759061950487),(1199,14020088513050473963612),(1200,14020088513050473570349),(1201,34155954870292205582041161),(1202,110513066680473),(1203,1540298700445376582),(1204,1974449),(1206,38388006967749042185756720),(1207,314473646569925403548160745513),(1209,314474553264290115619553673264),(1210,2040033),(1211,123160269398222),(1212,1540287703248609302),(1213,108203214782563847118676038),(1215,126035128867289459990429732),(1216,99136086640974748803276808),(1217,1482918),(1218,16175079581),(1219,309519165702428384634584989728),(1220,136905372795105),(1221,66497856833787026402869393),(1222,3121509),(1224,14430027923),(1225,1761478),(1228,981902929958609095),(1229,16711983305),(1230,140754468946140),(1231,1035946125889519784),(1232,13356122247),(1233,812122821762991257833175326725),(1235,15237479035876024066086),(1236,12148015257),(1237,140750106108049),(1239,88520954478620),(1240,886403456061535570322036416582),(1244,9445818456958974943392),(1246,9445746397716005101769),(1247,981900731069595794),(1248,103366241173657),(1250,810701262730567705),(1251,4464634540574930255894),(1252,1085498917272690897),(1255,15100747924),(1256,69827377963112),(1257,1585320400047562769),(1258,8855337954475728314409),(1259,9445872513900143747260),(1260,8855401035659521876039),(1263,115461875736729),(1265,139104395403409),(1271,1080989266169765993),(1272,15503605895),(1274,1080943083862237225),(1275,7895855044022208176169),(1276,1085493419445690537),(1277,11946500231),(1279,123705326993544),(1286,103915929796773),(1287,136351321096208),(1291,4686036009553343774752),(1292,1117018059497611305),(1293,7674777890300112208007),(1298,9297861653862831333392),(1299,3137817),(1300,1724896251549532182),(1301,107599010140684363347304516),(1302,1153060608667312285),(1303,14020097521898996146236),(1304,76171477301769266433228960),(1306,16980025492),(1307,16980025508),(1308,123709152665801),(1310,120960709066900),(1311,35666890761360860283920409),(1312,99135754568059523376398344),(1316,15503909065),(1317,1540295950391238678),(1319,13577312602188096593959),(1321,140750106206368),(1322,31435650338658765123092488),(1323,118211594494087),(1325,8781690634858913194150),(1328,1482909),(1329,1139547059999326328),(1330,9150670547930928717944),(1331,125358420066452),(1332,125908712800453),(1333,87971199066247),(1334,9445872513900143411373),(1335,140754468282528),(1336,38388006981253792948256800),(1337,29961965646353279914391515904291907012083186728964),(1339,193520556679200),(1340,2040049),(1341,127008023134343),(1342,99515802632220),(1343,279807698175895011507852148768),(1345,8560226109437932347527),(1348,1035941177416278159),(1350,1720444885033468014),(1351,130307430351045),(1355,107599010140683813456879657),(1356,2515281262251981717995589676318748),(1359,125908175888532),(1360,37783433390988083752837145),(1361,16712081609),(1363,13872496543863466156105),(1366,10738671763),(1368,262463237744553761983627837444),(1370,139103255109847),(1371,8154032906459559944252),(1372,130857454854310),(1374,8486515702034146590857),(1375,227057674985559),(1376,207266465685591),(1379,97866803740807),(1380,2072825),(1381,77380144848956865694474416),(1382,107603142224867673034735684),(1384,93092785762510957579747364),(1386,36574359997418665878880288),(1387,8486204919017993150497),(1388,4686035998005518393373),(1389,9298059812248247607377),(1390,111225344855152483302244369),(1391,950370032562618505),(1394,1049456924771631272),(1395,210015244656743),(1398,572025880273805385),(1401,2535593389368158004291826824249366),(1402,7768455063181427584327969562476580),(1405,4686022498754461663264),(1406,5192923327529483695839853069213728),(1407,1116979029250982008),(1408,12986944719391476154397),(1409,32038674249289998237229062),(1411,33249297426094277419122710),(1412,1720444884832100455),(1413,107598678076772488547999780),(1414,1126026915805282482),(1417,1585329197751197713),(1418,118208238657671),(1422,70126147164355531113824421),(1423,140754468831389),(1425,702614870398582809),(1427,1139548160517439645),(1428,1153060609606910125),(1429,14430126287),(1433,15503605929),(1436,2353039321721917269672125079879748),(1437,107598678058758090038738980),(1438,262470492037476332790507159556),(1440,14429528199),(1441,139102650998985),(1442,1585329197751148561),(1443,10537279629),(1447,8892375592454497796232),(1449,1585320401322631193),(1450,125908511432852),(1451,8560329692229227577479),(1452,14899929235),(1453,188024407908419),(1455,125908846977172),(1456,1031445274437263513),(1457,14765162643),(1458,125907571474579),(1459,77380144848953015792959657),(1462,136351522816152),(1464,99135939067026007887781958),(1466,7379206592873072615491),(1468,16711999657),(1469,572017632325795872),(1470,1010265462141191375150966652960),(1471,9445818463007429746864),(1472,1085493418707771593),(1473,64987400661665223802036359),(1474,8560320690527531335848),(1475,8560104498502420471974),(1477,125908847091913),(1478,107599010140684363212816420),(1479,15034212557),(1481,886400735609443500039659511887),(1482,113809722351750),(1483,125907571515539),(1484,1031423831812808851),(1485,1360019),(1486,16711983273),(1487,8744747577974843482260),(1488,110511657263239),(1489,999917328602300550),(1492,38388006954236044213149769),(1493,17248231560),(1494,118211594215559),(1495,14020088509751603191861),(1497,170159960956085300133604519592278347857964),(1499,125906699329705),(1500,1031445275041407124),(1502,1071984270166769799),(1503,10738704537),(1505,14020097521899533074524),(1508,16980582632),(1510,1720444885033427047),(1512,1843368),(1513,10268844168),(1514,10268860552),(1516,71637415024765417651994760),(1522,21104030009139818081447655068085469228),(1523,314473646385412920765866827801),(1524,17614096554156082378927494518110494726),(1525,77380144857960215047700649),(1526,15503532179),(1527,108203546837467422882717769),(1528,1031438677367398553),(1529,5192893615155299808382027507990697),(1531,1085478022457393287),(1533,131956899356841),(1535,886416151406108129200591118360),(1536,193528073035808),(1537,10884056434532395089986),(1538,1085498917272559817),(1540,140752589234333),(1541,140748831039641),(1542,9445872508951535886524),(1544,15369314469),(1546,871584748436961944105837625376),(1547,16980484325),(1552,9150233644884560715857),(1554,1085493418036633764),(1556,13356122258),(1558,262474421489161483201370275844),(1559,14094429491474046320753),(1560,1116958684795379737),(1563,2576145827362085644327847054663753),(1564,227057674887271),(1567,11274723353),(1569,9150666049822886010953),(1571,11275280437),(1572,127554691580040),(1573,8412471985919958523928),(1574,8412526037911579992116),(1575,8855247895680609230900),(1576,1153060608063275196),(1577,1153060609002799292),(1578,86321931624584),(1581,1153060608197492893),(1583,1720444885033492590),(1589,8486258962214796730392),(1592,8486529193585601749044),(1595,8486529178192438960152),(1597,124809201172684),(1598,8855473082259047522356),(1601,77380587588826833874542796),(1603,9445872460014408704024),(1608,127008962584740),(1609,71637415128336662732808358),(1611,9335183041156771029112),(1613,9445872508951737270441)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2728679 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16a2146c0bd1289 0xa2441742a787da 0x6c4416893a8513 0x5a60b485ee859b) (w 0x35a168ca690865 0xe141cb839307be 0x17444b81a685ef 0x77a184c4930db2)) (q (w 0x5ec18441df84fe 0x1e8c32087a68613 0x13b41e2430f8f36 0x53c28388708627) (w 0xbf45b8414f8ad2 0x1a9c42687811786 0x159c2ba86af125a 0xf8c391431d8ab6))) (q (q (w 0x15cc0c4434787b2 0xd76062890e8313 0x26f211bc2370c21 0x172c3da437587c6) (w 0x75624f81d48767 0x30321e2c563175d 0x15c45c943e98b82 0x6261328188881f)) (q (w 0x412132c55d08e9 0x11dc4d1410583aa 0x54e2b8815283ab 0x1ef2210c287085d) (w 0x170464d442996b6 0xbbe5ad82ee885f 0x15da222c2fb1531 0x11743b744758ac6)))) (q (q (q (w 0x8ae236822a88bb 0x19a06ec04701b9 0x2d6c00c40678256 0x1ee25d807a8033) (w 0x4ae3f284671039 0x12463a6845b0e95 0x12a640e845b1021 0x5ec0d8889f170d)) (q (w 0x7bc649852c895f 0x238c3e1836b0b96 0x2072262cbd108ae 0x156226dc83108c2) (w 0x7f407c44e384fa 0x1c94233872c81f3 0x1f9423f878c89db 0x141e16687948a07))) (q (q (w 0x141c23f82cd0ee9 0x14261e988628a0f 0x2d8a288c58112bd 0xc7c62f45138176) (w 0x15544fc81b0863f 0xd440988ad48a63 0x3343aa45338ad6 0xe141ec86068ab3)) (q (w 0x207448287e48aef 0x179e4e782128b9f 0x17ae073824f0421 0x1f942818adb0581) (w 0x193c13883c700a6 0x155c0fd89df10ea 0x49c0a186f10bd6 0x20143c680e701d2))))) (q (q (q (q (w 0x120a0fdc5e7139e 0x155c2bd89df05a6 0x3a412d89c1042a 0x7ec41a857901ce) (w 0x856025864e83f7 0xb0638a821f0f19 0x106c648827f1639 0x9f45ec843285a7)) (q (w 0x7ee06181fa8907 0x1ea281c17b1891 0x19a4333867710ba 0x1dd22f3cb1300f7) (w 0x12945e845eb84ca 0x17c607b87968bdf 0x1e7463e85690ae9 0x1f041518bbc8be7))) (q (q (w 0xa141e645fd89ea 0x2c2c16384170f3a 0x13d40c6818f0846 0x24b434d85170a3a) (w 0x1a9c35786ad0cee 0x4043cb856b0bd6 0x143c20f87950696 0x2f443cc855d08e2)) (q (w 0x13240a687a50306 0xf4c197871e8c23 0x6340f0897f0dba 0x1a9c5b686110992) (w 0x4043cb856b0bd6 0x5343d28bd10f32 0x2f4a197c4710306 0xcbc56e86dd07b6)))) (q (q (q (w 0x15ac2f586ad0d36 0x2db423881010f2e 0x1e940c18bd10f32 0x184415984c9029a) (w 0x1e9c080875e865f 0xcbe0a687a5065e 0x2902000c0010f2d 0x15042f14287850e)) (q (w 0x12d62b084b48bc7 0x6722f5c0cd0ecd 0x21ac19080210572 0x101c39f80cd024a) (w 0x1b3c04189010cde 0x16c44e886d10d96 0x159c21e83c9079e 0x35400687a70b02))) (q (q (w 0x863cf814d0f4a 0x1e9c01081570805 0x5343d280d5001a 0x1312010c7a9138a) (w 0x159c2ba81931822 0x12340a687a50ab6 0x343d38ac102f6 0x1e645e887a301aa)) (q (w 0x217441e87a8824b 0x1e9c2b3815d0d4a 0x8409280d5001a 0x55e0a687a50f52) (w 0x12144148b851471 0xcbc3cd841b04fe 0x12f20aec50f0eea 0x217442484930bfa)))))) (q (q (q (q (q (w 0x2fec3e185750d4a 0x1e640ab879502ba 0x156c01081250a1e 0x35400687a70ace) (w 0x6760a687a50f52 0x1cfc18780cd1495 0x6741ae839b04e2 0x8ac424871f07ce)) (q (w 0x1e6c3e185750d4a 0x55c3ca815d17f6 0x843cc81250a1e 0x1e7c00687a70ab6) (w 0x1e943d485670f22 0x1ea400080d5029a 0x8607b875e8003 0x1e9c3d4883d0f2d))) (q (q (w 0x437e80f70ebe 0x141a092c14d0f4a 0x5343d28c4f03be 0x1a9442e812482af) (w 0x60c2b381570aea 0x1d7c3d3855b0f52 0x1e9400086fd01ee 0x31344e84125829a)) (q (w 0x1e9c0c181b1024a 0x5343d280f70ebe 0x3de00086fd0f52 0x1a9442e883d0be1) (w 0x1bf42b3855b0aea 0x5343d287a90002 0x49401087a6824b 0x437e814d0f4a)))) (q (q (q (w 0x1fbc29888e28043 0x1dd401083091666 0x1e9400086fd01ee 0xc544144001829a) (w 0xbf42c940218866 0x54207bc3cf07fe 0x49c098812d07b6 0x4965a984030dfa)) (q (w 0x1e9c1e982e90e3d 0x5343d2839d0ebe 0x1e7457687a882a3 0xe743af87a70002) (w 0x544092814d0f4a 0x5e418d807e824b 0x16c0f883530126 0x1fe287833d0102))) (q (q (w 0x1b7400986d718e1 0x1e443cf81ef00fe 0x1bf406686bb0f2a 0x1e9c2ad80010f3a) (w 0x5343d2839d0ebe 0x894079879a8027 0x16c1428a3104c6 0x1504426802303da)) (q (w 0x1a9c352860f0dba 0x17cc5be8533138e 0x1e7c00987a318fa 0x2db40ac83fd0f22) (w 0xcf42b488a514ee 0x1aec3ca812f080e 0x156c000879d019a 0x1bf45a983d30e3e))))) (q (q (q (q (w 0xe743af87a7024a 0xd92009c14d0f4a 0x4c09f86dd0596 0x1aec1e987950e3e) (w 0x2db409780cd16a6 0x43ce81250dfa 0xe743af87a70ab6 0x1cea009c14d0f4a)) (q (w 0x11a43ba8c71073a 0x5343d280010f3a 0x10fc37f87a880ff 0x1e5403f86fd10d6) (w 0x217446a8aa70aea 0x4c333866b1092 0xe743af87a70ab6 0x1e94000879d0ad2))) (q (q (w 0x4043cb4013829a 0x4e39f801300ff 0x156c2b48ac1154d 0x1e7425287950f52) (w 0x1e9404387a70002 0x2060098799029a 0x404081030f51 0x1e645e880130f32)) (q (w 0x1ea203fc07f0026 0x15a42ba86a50f72 0x21c3d3855b0f3a 0x31f43d180130f32) (w 0x5343d2800100fe 0x4e26881dc8003 0x2a2203fc48505a5 0x20b40004081866e)))) (q (q (q (w 0x4061b58bf28127 0x175a081c23b0001 0x2f432741258602 0x5460fd82c0829b) (w 0x1f9455187611061 0xb3440e88111102 0x25140a6817f1072 0x1c5441a855902e6)) (q (w 0x7e40a8821703f6 0xe0c0fc8ae4829b 0x5360a687f50af6 0x1e340a6821f1069) (w 0x1f520a6c1fb0e2a 0x15d20a8c7e30006 0x29ec10441578ad6 0x5764d88b0882b3))) (q (q (w 0x15e20ceca790fc1 0x1a7c0c041dd84ae 0xb0c10481fd042e 0x6740ee8ba11546) (w 0x9c460082d6833b 0x1b3c33b866f1676 0x4bc0aa85b10d92 0x1d44498802b0066)) (q (w 0x7e410b82510302 0x115c4ba88010af2 0x20342b08581094e 0x15b456488310936) (w 0x20cc2bd848f1032 0x29e43f0871114f2 0x25a412e41df833a 0x77c00041f18476))))))) (q (q (q (q (q (q (w 0x98e61f871083bf 0x1d8a15cc0bb0411 0x67413142c184e2 0x6763f088a703be) (w 0x158c042c5810109 0x14b44e4852483bf 0x67653c819c8597 0xb4e2968c050a49)) (q (w 0xbf643c854115f5 0x822184c8a7187d 0xb5205bc0b71742 0x93c4e0430f853a) (w 0x1e22197c00103f2 0x7e445942898512 0x414682090002 0xa260ce832f0512))) (q (q (w 0xa240ce8c47105d 0x115c28187d2851b 0x1cec00188310986 0xcde02e88010fe2) (w 0xe0c5ea8a570411 0x1743768733066e 0x17544178143027a 0x6744178289051a)) (q (w 0x87441742898fc2 0xe2c4cf428d833a 0xb0c10481fd022a 0x302c62341159742) (w 0x20042e68ad90e66 0x4543f880031062 0xa343888833105e 0x45614487e1033a)))) (q (q (q (w 0x28c2146c82d1381 0x1e24416875d113e 0x2dc388882f043e 0x27bc25787d2816f) (w 0x2dc00042c388ae 0x1f840ce8289022a 0x4565d08302816f 0x1d42144c0031061)) (q (w 0xac16b40b7816e 0x51c08a43038066 0xcde05e8208822b 0x2f4410e83eb0001) (w 0x2dc08a871106a7 0x2de0ce882f0fc2 0x10e38b884d0085 0x4562b585690fd9))) (q (q (w 0x4021aec5ed0001 0x8dc25784f304fe 0x2d9c252808703f2 0x1f3211bc5cb03de) (w 0x15dc16a86df0536 0x10c341436584fe 0xd94649870917fe 0x87438a86f50462)) (q (w 0xdac04382370002 0x13d42528c090766 0x7bc5b384c717d6 0x10e05b85cb17a2) (w 0x1c004826905a9 0x8de43280e51332 0x3964c880e51331 0x10c1b585ef046d))))) (q (q (q (q (w 0xfec1ba4043816e 0x10c17182e70b3e 0x1c0a021c0b70b96 0xd4e0a3823786a6) (w 0x5ec0c981c30361 0x8da0c9c48d14a6 0x134c32641c38086 0x70c07580e70172)) (q (w 0x1932021c04306a6 0x64c5f6848d04aa 0x70e62380008327 0x64c32689f103f2) (w 0x86c0004237816e 0x1dec11b8251116a 0x70a11bc0b70326 0x2dc0c982370bda))) (q (q (w 0x1c6c53687e48327 0x6c44f88551049e 0x95c09e87250c9a 0xa320e1c7e70ace) (w 0x18c5ea423783f2 0x40e1800517da 0x2dc0c98143046e 0xd120c9c0430fae)) (q (w 0x1c6c3f28151156a 0x4f439287d70fce 0x54619787db0ad2 0x22c20e1c5ff01cd) (w 0xba43924255878a 0x1f940e187e70e36 0x1f6c2b48151060a 0x1f5c05b819d0326)))) (q (q (q (w 0x298400041518086 0xf4c392821d0327 0x1d14097858115f6 0x20e1c7e70ace) (w 0x2bec10e857f1226 0x139411f85ab078e 0x159c0e187e50b82 0x6c43a287e7025e)) (q (w 0xa362e085048387 0xcbe2a78a8f0731 0x1f5c0a881c30e05 0x2bea0a8c043016e) (w 0x20b45db41c38ace 0x16040978afa86a7 0xd4c24889d086cb 0xd9400084a5095e))) (q (q (w 0xb3439e43538ace 0x159c1b2800113a2 0xd4e0a880b706a6 0x29f41ca862704d9) (w 0x2fda1bac3c707a6 0x87c38e838b80aa 0xd4c1e98a6106ea 0xd4e0008151016e)) (q (w 0xd4c0a6c3eb0299 0x7ec38a43538002 0x312c2578c7683f7 0xb34000437588ae) (w 0xe641ba89d08733 0x7ec00082370002 0x1b820fdc00106a6 0x1dfa11bc965059a)))))) (q (q (q (q (q (w 0x22d4351838b043e 0x7ec11b8707105a 0x40a88043016e 0x20b400d893083f7) (w 0x14320fdc00103f6 0xb5c245804f05d6 0x30a41b785290ed2 0x139413388b50296)) (q (w 0xfa4089839102da 0x28d40f88969051a 0x17043ae823b146e 0x2dc00081f903f6) (w 0x311c0b6c1510086 0x1144516814a83e3 0x140c0bd805d059e 0x29bc21782d306de))) (q (q (w 0x25a427281f1094a 0x17040a880430362 0xc3f64151816e 0x7ee00187e883e3) (w 0x2f9211bc0030fd5 0x30fc000423b879e 0xa362a1880484cf 0x22c2166c88910a5)) (q (w 0x2e442242d392de 0x1a7453d838314ce 0xcda1a9c3830d3e 0xcde0fc894513e2) (w 0x99a1bac69f00f1 0x1cca133cb79066e 0x20cc56c838b85d2 0xcdc00088010ea2)))) (q (q (q (w 0x99c38883751062 0x99e34e8b790966 0x112a1bac0c114cd 0x98a1d9c15903fa) (w 0x2de419b800106a6 0x236a131c2670fe2 0x99e0ac823302fe 0xcde1c183b30af5)) (q (w 0xe1c1d9c9f10465 0x166c13883970aae 0xba4392823107a6 0x1f9c2c084c902b6) (w 0x1c921edcac90fca 0x15bc1ed80c10e36 0x1c0c56487e50fce 0xf6e3ff87d90faa))) (q (q (w 0x4ee060813b01cd 0xf2431a84fd186d 0x25bc4288617079e 0xfa61a5856f0b02) (w 0x8ca03dc56f00f5 0x179c37843eb82fe 0x39c07580b9042a 0x1ec20342158ade)) (q (w 0x15e443f8215024e 0x1ffc2b987150eaa 0x1e4131834b028a 0x22c203dc69d16f2) (w 0x14740ec818f050e 0x6e41e283cf0026 0x25fc483869b0976 0x19ac3368677109a))))) (q (q (q (q (w 0x15940ad834b0cd2 0xfac22a42158992 0x108c04b8285082e 0x7541438a73126e) (w 0xa1e1a5863d0cf6 0xfa439c813b13e9 0x13d414386bf078a 0x4c28e8517031e)) (q (w 0x13242b2815b0132 0x8541ff83c907a6 0xfa439c40138696 0x14fc1cd89610182) (w 0x2e3421183c504e2 0x1a6433b884d0976 0xffc1e383d30026 0x13242b2815b0696))) (q (q (w 0x1ec0a287ff042a 0xcdc1ed815b0aca 0x4e20a869d04c6 0x77c0d9822907d1) (w 0x51438b856f0362 0x1ec26480130e1a 0x15940ad83db0ffe 0x1a741318337082a)) (q (w 0xf4c4fb88668027 0x2e426485810486 0x39c3fa80eb0e4e 0xd2c3828ac905d2) (w 0x170a03dc7f70aca 0x2b243fa40998992 0x1c9c0f08099031f 0x1ec0a1813d0dca)))) (q (q (q (w 0x159400987050fee 0x10541ed834b0ffe 0x4e131869d066e 0x1caa03dc137023d) (w 0x1c2403d809985d2 0x3ac025823283bf 0x1b9c0a180e70172 0x2044409870903be)) (q (w 0x105400987eb00f2 0xcdc1318b790d3a 0x4e5bc80170d3e 0x1c04025c0bd0765) (w 0x1a74009800103f2 0x2462009c26316f2 0x13242b08677109a 0x7e4025894483bf))) (q (q (w 0x1ca44d78bbe8097 0x77c364883c842b 0xa3440382150462 0x11c41a987e900f2) (w 0x12c000877f02b6 0x2de4131869f0ff2 0x85600984b30d3a 0x410a8c3f0e0d)) (q (w 0x4c1318b790096 0x2009c7b10966 0x258412a404b8f5e 0x90e1e08118842b) (w 0x20cfc385033d 0x30c00042118422 0xae01584528187 0xde212ac84f04d9)))))))) (q (q (q (q (q (q (q (w 0xb5416d830b009e 0x240038208809f 0xa1e3b986ec84c7 0xcde1e4858310a1) (w 0x1862062c0c50001 0x16d420143538796 0xf741f682628767 0xd861b082628783)) (q (w 0xf6e5e6885f145d 0x144a1f4c8a70e05 0x8e400043eb87ce 0xb9e1738c828473) (w 0x28aa1fdc9a90001 0x217c288441588b2 0x29a4297442f979a 0xa6614c8b82887f))) (q (q (w 0xaba225c3390a15 0x1ac4a8808b005a 0x9fc2c340818102 0x114e2e085e0855f) (w 0x20b1c1630001 0x7fc06343a7874e 0x2f605e8000818f 0x92a0fcc1f90001)) (q (w 0x59c000424b83fe 0x5ae0ff816a82cf 0x5c20b7c1ff02dd 0x914000417183fe) (w 0x11a64988000848b 0x2238c9df0001 0x2d84000448b9186 0x9361268000891f)))) (q (q (q (w 0x2248c1ff1709 0x84c00044af9732 0x12ce4c180008427 0x225dc9450001) (w 0x7fc3ef44bd8eca 0x2a60ff80a8898b 0xada24ac1ff0929 0x7fc00642b783fe)) (q (w 0x134e3138000801b 0x2281c1ff1419 0x22d400043318662 0xbde0ff82f68a0b) (w 0x206bc1ff01ad 0x7fc03f416982d2 0x5360a6800080ff 0x832000c2c30001))) (q (q (w 0x7fc157420d83fe 0xf7c1f7826283ff 0x2e41ea8bd0855f 0x23443f480e701d6) (w 0xd561aa83608587 0x82207ec3bd01f9 0xcc416a82df005a 0x154460b86ea86c3)) (q (w 0x141e29b870e877b 0x14361e9892705e9 0xe4c2a985030871 0xb5406b826a8a07) (w 0x9fc5af838704aa 0x2252292c5770c0e 0x87438a45318706 0x15a610e86f48ab3))))) (q (q (q (q (w 0x295c15982330085 0x25d446340438706 0x10e1c18a570086 0x10e021853101c9) (w 0x20d45c686551799 0xf8c0724531901e 0x58413140e58086 0x10c1f183d90706)) (q (w 0x9a42f782d482c3 0xdac432800704d6 0xf641f180e502c2 0x15740c540438086) (w 0x137c24b843281cb 0xf544ff416184fa 0x84e06184af0426 0x20ea13ec0c30915))) (q (q (w 0x1f543fb877d08fe 0x30c20687f287ab 0xf4c46880e687b3 0x84c06183d907aa) (w 0x1fd411c8727044a 0x3a2081c27d0206 0x40c5cb8a9f15be 0x25d43f940c38186)) (q (w 0xd440f086588207 0x1fca109c46509ee 0x8e61fd81dd83ba 0x1fdc0098bcd0fd9) (w 0x29e43f843d58fe6 0xbd435b885d07aa 0x1fdc11c81030fd2 0x40e3f9818f0fe6)))) (q (q (q (w 0x7740818bbf0e4d 0x7760608a9e8207 0x2b7c16b829d04d5 0x85a11cc27f172e) (w 0x121411c82b10606 0x155c13f82df05ae 0x8e65cb8adf0706 0xc0e2b18869106d)) (q (w 0x131c21c85090035 0x158c11883d30606 0x200c39a881b105e 0x124424d8497106a) (w 0x95419e855304fe 0x40c5cb83850472 0xc2c1f943038706 0x7fc242830287ab))) (q (q (w 0xe1411c825507aa 0xc3427841ff972e 0x229c443816514ca 0xe142a9827f0576) (w 0x30407642bb8472 0x2e5c56f81ff01db 0x115c24841ff8576 0x7fe13f82bb03fe)) (q (w 0x1bc440285330ea9 0x7fa15dc7f51062 0xcac4df41ff988e 0x127c44382db061a) (w 0x2b7c1c2855304fe 0xa9a181c239172e 0x26fc1e0830d0a06 0x16a2153c3850a9e)))))) (q (q (q (q (q (w 0x2b1c13643d98a06 0x13dc53f43fb8aae 0xf641c783fa881b 0x784206438f8a9e) (w 0x206c3778735026e 0xf663c58803105e 0x147434b8c39106d 0x20bc40d86ef03c2)) (q (w 0xe3c2638c470f16 0x125c24282a706b2 0x7fc24884570936 0x2e5c11c833d04fe) (w 0xf6441b41ff8606 0xe3e1e383f1054f 0xe3c1d3c3a707a9 0xc1d3438f867a))) (q (q (w 0x115c242838f0186 0xd5c1ac832b05b6 0x123c185899b137e 0x8e412a830303fe) (w 0x155c1c2838315be 0x98a061cb9704fe 0x15dc1f1884f1436 0x824029860704fe)) (q (w 0x1ca0ffc0c3172e 0x2d5a039c2d70062 0xee41ea4239890a 0xa641d782d70782) (w 0x69a12ac0530542 0xcc1bc80eb0112 0x2fc416d82ed0616 0x311c019c49f020a)))) (q (q (q (w 0x7fc12a805308e2 0x7743038b970412 0xca044c27f0186 0x8240ff825500a6) (w 0x30c0ee8607172e 0x198c1bc403384fe 0xc2c0ff832b020b 0x41212ac0c30c0e)) (q (w 0xd6415341058616 0xb6c22b849b020a 0x8e41e3833d04aa 0x8240ff808900a6) (w 0x30c0ee8607172e 0x20da019c03304fe 0x4b441a81058a1a 0x95640187530e6a))) (q (q (w 0xd44377814300e5 0x200c41783c104aa 0xb7c16b849b053a 0x14c0ff80890066) (w 0x9fc2388b970412 0x30c3038a9f03ba 0xb54029826a8067 0x17424a407385be)) (q (w 0x9ac463826f05b6 0x30c13f8471172e 0x15ea044c033092e 0x4120ffc033092e) (w 0x1cd440186ef026e 0x1c1ee81ff106a 0xcf40ee84710112 0xdbc1b586070616))))) (q (q (q (q (w 0x30c24b807306ae 0x226019827f172e 0x125c16d82a10e75 0x311c13f80530066) (w 0x9fc06184710112 0xfcc02e84c48113 0x9ac178826f05b6 0x1cc185836b0112)) (q (w 0x7743038033092e 0x9fc5cb80c308e2 0x31ec26e82d08067 0x13bc08e407387e6) (w 0x15642af821d0462 0x1ec37740898ad2 0x226c41b88350e6a 0x85a03dc36f0a42))) (q (q (w 0x1ec061c3a5032a 0x1ec453880280f7 0x131c061407b86d6 0x1ec47380330112) (w 0x2a7c063805f013a 0xd5c039838507ba 0xcf4185836b06de 0xcc13f82db05aa)) (q (w 0x2c3203dc3c7092e 0xe141dd8a9f0942 0x9fc36a862a8113 0x1ca04ec5730066) (w 0x125c13f8b430b7e 0x172c08040c39702 0x104c0a4805e8203 0xcc13f808d0202)))) (q (q (q (w 0x17e2e586c706d6 0x9aa046c19b02d5 0x15f40d8410196b2 0xee41f98c25092e) (w 0xa7c08080430186 0x138c15840c380f6 0x17c176410185c6 0x30c03d805f8562)) (q (w 0xd1c0448072820b 0x40424b81050536 0x226061809d00f6 0x215c0de808d0a4d) (w 0x298c0548a65066a 0x9fc04485bf09ba 0xcc389807b092e 0x226061809d0fe6))) (q (q (w 0x224648878700bd 0x17e061807b04fe 0xbb426e85b90a45 0xac416783350b8a) (w 0x30c02f801310ae 0x17e24b827f00f6 0x1540b086c707e5 0x2a7c2dd820d0aa6)) (q (w 0x9fc02f80d705ee 0x31a02fc4970066 0x17c1c9839b070e 0x1a02fc03304fe) (w 0x9b40b08055169e 0x144c2a983850922 0x17c24b827f0726 0x9b41ab801480f7))))))) (q (q (q (q (q (q (w 0x9fc1c389bf0922 0xd5c1874015892e 0x226c4494089800e 0x9bc16a84330a42) (w 0x2a7c05d826b0d42 0xf7c0448033002a 0x125c02f807b07de 0x224175401584fe)) (q (w 0x228454f819f137e 0x541988497018a 0xdac039405f84fe 0xbac13682d50726) (w 0xcc424b826b05ca 0x1ce02f827f002a 0x1cc04483630e31 0x5a039c49704fe))) (q (q (w 0x156c446407b843e 0x1c1c38a8c6b09de 0xcc42aa8c288113 0x222046c27f002a) (w 0xb6a03dc07b022a 0xbc42aa808d13f6 0x125c00a833100e6 0x3343a9408984fe)) (q (w 0x102433985fb01be 0xb6a020c7130082 0x102046c2a10f26 0x1bbc3c587f3026a) (w 0x10639a87131006 0x1ec151802b0471 0x148444d808d0082 0x23fc21981670a3e)))) (q (q (q (w 0x1c6419e836f0112 0xe4c05183c70772 0xe142df82f1153e 0xcc402f80730aee) (w 0x125c019827f002a 0x231c3ac894a802b 0x1c62015c0b30306 0x9fc1f588c70c92)) (q (w 0x54401857706aa 0x1cd409487528083 0x10601987130082 0x10202fc0bb16c9) (w 0x10601987131862 0x1ce424885d0c85 0x84203dc62b0325 0x14d45798225040e))) (q (q (w 0x155420d8785147e 0x127c03d4089819a 0x17ec06f80891052 0x1fcc0668b530ce6) (w 0xcc389827f16aa 0xfc441a83c70082 0x1ee1f38803002a 0x22606282230eb1)) (q (w 0xdc019805f00f6 0x2cc044405f85c6 0x17c1cd803300be 0x2d7a02fc75304fe) (w 0x22400a805f055e 0x5402f82af0166 0x218c41b405f8066 0xf9441a85630462))))) (q (q (q (q (w 0x127c1b08525078e 0x10c1aa8bd10fe6 0xcc00a827f0aee 0xb5203dc05f0e6a) (w 0x23ec02d82b106f2 0x22600283310c56 0x224463802d009d 0x127c3158398809f)) (q (w 0xbb41dc804f0113 0x154c20d839307e6 0x17c019801504fe 0x224414404f80f6) (w 0xcc00a827f009e 0x18ac0b481b0809f 0x1ee019827f093e 0xcc3ac82230731))) (q (q (w 0x10cc0e381b08113 0x1ee13f807b11fe 0x6540cc84eb039d 0x1c410b81b1118a) (w 0x224198862b00b6 0x9fc027807b0aaa 0x10ea027c05f0066 0x18ac18a849f1822)) (q (w 0x9fc1c383310726 0x13e02780890066 0x206c20d84850041 0x16e27b87b68043) (w 0xd5416f849f0c55 0x5413f88030aee 0x17e1cc804f0066 0x206c02dc56d00b5)))) (q (q (q (w 0x104417807f00f7 0xf1c41a805f0732 0x1ea03fc015106e 0x20bc13f88290836) (w 0xf1c41a805f0082 0x1ee1f78015106e 0x1ee03d849f00fd 0x1adc42e8bcd0041)) (q (w 0x20dc03d873505ea 0xe6400a882f04fe 0xb32010c83500be 0x20d42b188530a82) (w 0x2cc104407b850a 0xa8c03d83d30e6a 0x20a42198483098e 0x10413f841b090a))) (q (q (w 0xe6441a8015009e 0x17c0108b8b0fe6 0x1a044bd839e8083 0x1ee27c82911092) (w 0x199c42e8bcd106d 0x206c00a882f106a 0x7b401540418082 0x2c4c2e886ef0e6a)) (q (w 0x5441788350082 0x127c010805f0ea6 0xcc38983990c56 0x227c60881a88043) (w 0xe64027862b093e 0xfbc036402b8066 0x9e0138b028083 0x141a027ca4f0a0d)))))) (q (q (q (q (q (w 0x17e2b685af03a2 0x15fc29f8acd0b51 0x1f8c4bc87f280db 0x2261fa872280ff) (w 0x1e2046c61b0355 0x1c8202cc05700b2 0x140419240798c1a 0x27642e8849063e)) (q (w 0x2ee42af82210e05 0x1c442de854f0e26 0x23141a285ab0b52 0x1c145aa87028153) (w 0x2ce2af80030442 0x2cc061cac90e25 0x70a059c0870e0e 0x247c4eb87130afe))) (q (q (w 0xf1c05987110b82 0x1c1c462812d0152 0x95c08b40a9810e 0xfc41f08c5b01fe) (w 0x1bdc38b80a90dea 0x6c42758399118a 0x1b6c09886d28167 0x46c2b3855f00d6)) (q (w 0x95c38187110e26 0x2c7c5dc83450b7a 0x2cc37a838707e2 0x21c38388c50152) (w 0x13ac1cc86f70e2e 0x12c415b40a98362 0x22cc4f881191716 0x1a8407f854d0e0a)))) (q (q (q (w 0x2ec59383bd0006 0x170438983e107e2 0xe6446285bd04ae 0x2c7c05481b109d6) (w 0x1c12054c1b109d6 0x2b2438980031656 0x153c2c583ed0f9a 0x2ce27585a50b56)) (q (w 0x2e2c07fcb2b0781 0x88438287030706 0x1c4c388855f0006 0x1bd405985bd0b82) (w 0x1c5c0d883990152 0x21c38388c50dee 0x2ce1c180fe8153 0x1d8207fc0030e0a))) (q (q (w 0x29245cd870b02e6 0xe0c52b839304d2 0xf5c139806c8203 0x23641c485b107fe) (w 0x1abc33b885d0cde 0x88407286a70d4a 0x3fc08087030696 0x1c340a280030e0a)) (q (w 0x15742b387110b1e 0x170438988cb00db 0x21c38388c50b7a 0x2a438486f70e2e) (w 0x1abc116845281ff 0x1574239818b00da 0x1c1c56487130ace 0x1b2080c709010e))))) (q (q (q (q (w 0x1c5c0a8850f08da 0x40406180870e0e 0x21c3838717190e 0x231405480ff0e12) (w 0x10d2036c6f70362 0x18ea054c1fd018e 0x11cc0bd87031736 0x227c4e8870918ee)) (q (w 0x30e38b806d0e2a 0x23540618265002d 0x1c4c2b388410d96 0x1c2403687150e2e) (w 0x216c63b40c38af2 0x1c542b085751896 0x15bc38980e50e06 0x5a07fc7090e2e))) (q (q (w 0x1c4422f8bef07d2 0x3fc00985c70e16 0x20f436588d50d0a 0x1c2438a87170ade) (w 0x5c1a583e881ff 0x15b4264845f01b2 0x1c2c383871108ae 0x4c2e485c70af6)) (q (w 0x31dc4e841018b02 0x1c2406181010e26 0x41638b806d0e2a 0x1c2408bc47313a1) (w 0x223c38141618e2a 0x404389810502c2 0x30c07f87050706 0x1b438a87170e12)))) (q (q (q (w 0x5c23f89d08187 0x106c00a89f90e06 0x18aa07fc0130e26 0x4c07f810197f6) (w 0x126416540ff8e2e 0x172c4b484e117a2 0x1c44266878e820b 0x158c4ba8713020a)) (q (w 0xe6407f870b0ada 0x6c403687150186 0x13344e841058e2e 0x1c4a0b0c7170e2a) (w 0x2eca0b0c161173a 0x164c1e2896f0692 0x15b42b1858101b2 0x266c381416988ca))) (q (q (w 0x2044c9870482d7 0x28c40b582b3120a 0x79c09f87110e16 0x58400b82130da6) (w 0x1c1c38d86f50e22 0x1c5c385856d0e2a 0x1c4c57687028103 0x20fc040891f002a)) (q (w 0x414383871b0dea 0xe6407f870b0ada 0x1c5438b81b10186 0x4dc08e406d80da) (w 0x30e51485b08103 0x1f207fc1a9002d 0x5a01ac0350162 0x251c143407d82ce))))))))) (q (q (q (q (q (q (q (q (w 0x1f8c19383ac8163 0x4de0a18a6a820b 0x5a0b0cba1118d 0xac4074167973a) (w 0x62e049827c82d7 0x201a028c051002d 0xe0c0be41958b92 0x4c0bec57b085a)) (q (w 0x198c10986f08333 0x1f9445380171062 0x20742e38831120a 0x66408188390026) (w 0x2b242bc828d0ae6 0x24145ce87d88337 0x67e0cd84c9114e 0x213417a83750e55))) (q (q (w 0x2e741c18bcd0d92 0x15cc0c5819f0206 0x67e0cd84c9114e 0x66c26489750ff1) (w 0x165c4a6820a8353 0x2e740d441ab8ac6 0xd2c3fc419f833e 0x115c2e487d90a2e)) (q (w 0x10542bd8579173a 0x6a60cd839b04e2 0x26bc39485c904b9 0x145c28c834b03ae) (w 0x6a4060872508c6 0x164c1128231078e 0x1adc33a86970b2a 0x1ee40c5819b0ac6)))) (q (q (q (w 0x66c2c088a7033e 0x2f340cd419f89ee 0x8c40c381aa8353 0x5cc17488db0e52) (w 0xa2c22084470a8e 0x66c3fc80330fae 0x13dc2b68bd10316 0x1a1436885e508ca)) (q (w 0x5c33b8a970d96 0x6a4364884d033e 0x61e0c5819b0b02 0x61c0bec17d0205) (w 0x2620c3c5730026 0x27544b940998066 0x264392813b0162 0x1b2422f884d05ea))) (q (q (w 0x66408186ff120a 0x67c00b8465030e 0x15cc0c5856d09ee 0x1b0204cc50f0336) (w 0x61e17a83d30bbe 0x66c0c582e90e5a 0x4c3ed89750ff6 0x2b4407341998132)) (q (w 0x108c37485470286 0x19a42f2867906b6 0xf4c0ef86c30d7a 0xba4396823105ea) (w 0x202400b84c902b6 0x1fec0cc8033094e 0x4c2bd897508ae 0x2640cd818b0ac6))))) (q (q (q (q (w 0x160445f818a8133 0x66c04c8a790ea2 0x66604c8a790716 0x29e40cfc9751001) (w 0x20ca04cc0990332 0x1d5a0ccc09914f2 0x4ec45441a98132 0x6a458984070de6)) (q (w 0x2642bc81950696 0xcc3f3813b8332 0xdda0d4c66d0132 0x1ce40dec23107a6) (w 0x13242bc819505d2 0x62c35f81a91026 0x6a60cc80990336 0xdf40ba812517d1))) (q (q (w 0x1ec49b854106fe 0xd2c33889a7057e 0x199c0ca884d1092 0x51409d85790cd2) (w 0x15c4415856301aa 0x1f9c14584650c7a 0x66c54b88130066 0x6640d4867b0316)) (q (w 0x5c0098099103e 0x293c601801e80f7 0x9cc14582c7066e 0x132420a863f081e) (w 0x65440987e70696 0x15e45ce88a708ae 0x158c06a81450af6 0x207c415818b0336)))) (q (q (q (w 0x18f40cc80130132 0x6a434d86870cf6 0x15cc0be807b0306 0x114c41c401f8026) (w 0x1b6c1c681b11066 0x2cac3f381e512ee 0x6242af88fb14ae 0x20dc39c86f3100e)) (q (w 0x4dc174801f0316 0x311c0b281a080f7 0x3ac0c581b104a6 0x14344ce88348133) (w 0x1bbc401834d1756 0xa0c04c8735020a 0xfe44bb83bf0726 0x264c5958b8f064e))) (q (q (w 0x7c0c583ab175a 0x51c174813700f6 0x2f5442280eb024e 0x1ee5ea884514f6) (w 0x2662d1825b0b51 0xa0a082c1a5002d 0x7a40e740418082 0x298c64b85a6824b)) (q (w 0x4ee2728b28826f 0x132428b87b90d2d 0x5d623184f70696 0x206a0bec0130fd9) (w 0x1c9a0c4c46308f2 0x105440f41958006 0x66641c88331026 0x16620cdc8a7002d)))))) (q (q (q (q (q (w 0x199404382f105d6 0x1c8a0d2c64f0006 0xbc417581a51592 0x5a0d2c64f05ca) (w 0xb8c2c641a9894a 0x7462b580e48387 0xb220ebc56d08bd 0x4c1e641dd827e)) (q (w 0x27e04f843083bf 0x17a0f3c4b709b1 0x159c115405f83a6 0x53e22d814e83a7) (w 0xbf20f4c46f0969 0x15b40ae41ff8ade 0x276148809c82bb 0x8a103c46105b1))) (q (q (w 0x128c00b40238ae2 0x78e0f18016841b 0x5a0b1c163002d 0x7bc00b41ed83da) (w 0x8ae24e801683df 0x5a116c4a7002d 0x121c00b42398932 0x96e246801684ab)) (q (w 0x5a131c493002d 0x17400b405780ae 0x136026801680bb 0x5a02ac055002d) (w 0x59400b417b82f6 0x65e0cb801682cb 0x5a0bcc179002d 0x68400b41a38346)))) (q (q (q (w 0x5e0d380168343 0x5ba0c0c1830301 0x60c256416f8306 0x9960c184aa834f) (w 0x10da031c18300c5 0x7bc00b407d80fa 0x9ce0bd84508307 0x9f6119821d02d9)) (q (w 0x9fe02e81a905b5 0x742143c239086d 0x199431f86810d4a 0x82413f88450c9a) (w 0x5cc135864b04d2 0xa640bd86928533 0x18e214cc1b102ca 0x82414c88c71312))) (q (q (w 0x9b40d2858f04d2 0x65e0cb82f105ca 0x231c106c20d0af5 0x172c125825c8533) (w 0x202125c425028e 0xe5a040c23107a6 0xd34040800b0182 0x15c35a824b0d46)) (q (w 0x131c13681ef002e 0x1934219819702ca 0x82400a8239050e 0x156c2c7826f04d2) (w 0x13d42d6400b834a 0x1604135826f089a 0x2bb43294081834a 0x2020cbc1a50d26))))) (q (q (q (q (w 0x159c07286a510ba 0x8240cb825b0ca6 0x9fc326800b0c96 0x86c134820904d6) (w 0x8e403e400b8316 0x2c00f88c680fb 0x87410c82988017 0x20600586a10412)) (q (w 0x65e4638a790411 0x96c137826b04e5 0x32434a424b8412 0x1a04012814f06fa) (w 0x2bb4424876d0516 0x1354163874102a6 0x212434080dd125a 0x1a9c35286af0cee))) (q (q (w 0x11cc0d2823304be 0x1a4c145864b0832 0x1a8413e821f0496 0x211433281970016) (w 0x1a84325827d03a2 0x211433281970016 0x9410f807c804b 0x824134826f0102)) (q (w 0x960cb800b0d42 0x2112011c28b0045 0x8e4293407d9736 0x4c00f870a8193) (w 0x1b3c344815c81bb 0x206c0bd8016829f 0x80c211819108ae 0x54e26485630a8e)))) (q (q (q (w 0x64602e81a905b9 0x6963f186c50fe5 0x2bfa044c3f70111 0x80e1c188c114ae) (w 0x1f8c37786911301 0x25401480908467 0x9764ab87028053 0x29a12fc0030e29)) (q (w 0x29e42e884902f6 0x55e2b381570d4a 0x3ac55680510049 0x2d40124269828e) (w 0x9ae09e80e7162a 0x99e0bd8b9b04cd 0x1e0c136c05100f5 0xcc3eb426f8706))) (q (q (w 0x432139c89908ce 0x2d0403d427d8022 0xe0c136407b8706 0x4140f1817084db) (w 0x9fe131817b002e 0x60c0bc826101d1 0x236a130c8010352 0x264a143c88f02f6)) (q (w 0x5ec03e42999852 0x6060c08b9a8537 0x8a14fc897002d 0x1ae418e82e10c1e) (w 0x21243fe87b30516 0x15ac2ba86a5013a 0xe740fd88050ab6 0x98204ec01f1006))))))) (q (q (q (q (q (q (w 0x2743eb805d179a 0x15ac2ba86a510ba 0xe740fd88050ab6 0x3a204ec01f1006) (w 0x94556814300c6 0x62c10d809c84c3 0x200c139801f1006 0x55a04ec43d003e)) (q (w 0x6c40f1801708ae 0x2743fd817b0ab6 0x200c1ce81fb100a 0x2e6c0124157803e) (w 0x1fec0bd815700a2 0x86c0c5409d813a 0x27600f8803013a 0x5a0abc05701c5))) (q (q (w 0x201a0fdc17b04b6 0x5ec55c409d813a 0x15414f810484e7 0xcac107410582f2) (w 0xd7c44283b0841f 0x7bc475420f841e 0xa860aa81a0853f 0x1540d481790305)) (q (w 0x12a400a812a854f 0xabe1fb88cc8257 0x1e00480070049 0x264dc84110666) (w 0x3fa028c0510101 0x11a2040c1c1038e 0x5e425941c182c6 0x70612281c0856f)))) (q (q (q (w 0x6ea122c09d0fd1 0xd0c20341b5836a 0x1d5409787148377 0x73c1868372857f) (w 0x2560358095048e 0xa6a163c2450e0d 0xb2612a841b04f2 0x1c22139c25b04e5)) (q (w 0x2f5419342cb8316 0x1360268208859b 0xe0c02e82cd0759 0x9c405d8a3c859b) (w 0xa14155893f0496 0x1152125c3830762 0x236c2aa83b10672 0xa96152817b042e))) (q (q (w 0x60c167cb9b00a1 0xa7a168c25b02f6 0x235c2d9429f8b82 0x13fc0ec85a085ab) (w 0xb662a885a883b3 0x11643f38b8b1025 0x1f8a16dc81f08c6 0x206c0c4845902d6)) (q (w 0x2e453d819682d7 0x107404f41898706 0x2d0c5c5809f800e 0x35c06387831656) (w 0x70c39142df8706 0x1b24573407780ee 0x4c00281808387 0x2e2c13d809e85c7))))) (q (q (q (q (w 0x35c06387831656 0x4c1c1852f1172 0x106c13c8196813f 0x4bc5bd42e584aa) (w 0x7d40d542eb89ee 0x5a40c685910532 0x1a6c38189610b42 0x1b345c585e5109a)) (q (w 0x2f3438486d10d92 0x1c4427b858103ae 0x514385870d0e2a 0x29e456480130432) (w 0xf1c04f85130706 0x11c33e82c4828b 0x1b2c5c589070fae 0x11940eb8bcd0ff2))) (q (q (w 0x1c1c3fd828d1002 0x9c45648013028a 0x5161e38a790a5e 0xa0a0b4c1750e11) (w 0x5140cd8167171e 0x5161e388fb0a5e 0x13408c809b0235 0x6c40b2809500d6)) (q (w 0x15e204dc13f03da 0x188208cc58f10fe 0x68426486770696 0x6643f38b41175a) (w 0xb6c00d88391026 0x8340b382b91066 0x22e404f819b04e2 0x86400983830a5e)))) (q (q (q (w 0x51408c8717078e 0xb7a04fc145100e 0x88a08cc8b91492 0x27c415c4145813e) (w 0x20bc5f3832f1036 0x314c3a9877318b6 0x15fc4d586ef0406 0xf1c58f84e90aa2)) (q (w 0x5ec5cd418d8482 0xb94617419985ca 0x29520d5c82f000a 0x2e6c138817b02d6) (w 0x6ac15c8025147a 0x4e42ec866710ba 0x26c37786910ea6 0xf1c01587e30696))) (q (q (w 0x6342e0882f0482 0x90c12541399006 0x95c16c881b039a 0x5e410b8ae70362) (w 0x1f8c4178241000a 0x4fc02040058406 0x28f41388a550d22 0x217448380050572)) (q (w 0x176409786670cd6 0x1f8c3a9834b1886 0x170441781390406 0x200c1e38241031a) (w 0x664175881a8083 0xd14417834b0ea6 0x200c1e3802b0fc6 0x1c8c0bd8a5a8273)))))) (q (q (q (q (q (w 0x145c189881b09ea 0x15fc26381b117ce 0xb9c2d385ab18a2 0x1764336869b105e) (w 0x5ec398881a831b 0x2a3c16c41ab82e6 0x4640638217147a 0x199c0d588c51736)) (q (w 0x310c1a587530bb2 0xf1c41781190fc6 0x51409c80411006 0xf1c1a2809f0e26) (w 0x1d62020c09f106e 0x4e613f80c79736 0x13dc5bd414582f6 0x106c13c8024839b))) (q (q (w 0x13d40ef41f584aa 0x108c4a18285082e 0x1a441028c43121a 0x5142648a2f0fc6) (w 0x5ec5cd81f5101e 0x19a440d8677109a 0x4bc1a88b1310fa 0x158c0ee87530dde)) (q (w 0x20bc2c083d30e6a 0x1042e68223106a 0x7d604f88030e26 0x60e0bc802d0305) (w 0xa0430282ad0191 0xf0c21580f902f6 0x7f45cd8549147a 0xe0c0c181970176)))) (q (q (q (w 0x6c2121c23903de 0x5960bc81a302ca 0x10ac19c832d0191 0x3e451e83c30e46) (w 0x65c05d81fd0a92 0x90c1d88b8f02ca 0x7bc1c1802b0472 0x1bbc348860281f3)) (q (w 0x4fc04541658fc6 0x6c422b81c502ca 0xc401681830342 0x941d88179050a) (w 0x7bc3a9812f0706 0xb419383a8805b 0xe0c3df402d8706 0xc415380248063))) (q (q (w 0xb6401802d171e 0x7dc14a88d70891 0x18c40af854b15ea 0x185432385dd0702) (w 0x48c2ec832105c2 0x32c04186850cde 0x1b4436486cb0d9e 0x15b420c88410186)) (q (w 0x5ec07781b31036 0x2e6c2a481b102e6 0x203c01680970176 0xe743a9812f01f2) (w 0x16042b187c9104a 0xf3c1e388351006 0x20d41e987350792 0x1040fa82231006))))) (q (q (q (q (w 0x27c41b809f0e26 0xfd41fb843e805b 0x2e6c0bd8abc8063 0xc601888fa8083) (w 0xad42984083878e 0xf6c04680d9040a 0x20d440784c90b02 0x25c133881a812f)) (q (w 0x25e043882f1886 0x8143648677017d 0x51440d83db1612 0x203c26480970fc6) (w 0x158c41b85810106 0x20bc0168087106a 0x35c5d140838446 0xf1c1578383072a))) (q (q (w 0x25e041802d0b96 0x25c04fc1410011 0xacc041802d0b96 0x264c05489a0812f) (w 0x25c04480a98f06 0x14ba05dc2b3005a 0x2ec12d852d0622 0xd9c0f785cb078e)) (q (w 0xb404180970112 0xb404185cb013e 0xb402187e30446 0x21640f181b08107) (w 0xb44ba8082812f 0x2e403d8196805b 0xb41e38383072a 0x20e2e58008805b)))) (q (q (q (w 0x77a04fcb8b101d 0xec410b85550896 0x310c4178233050a 0xb6410b40bb8fc6) (w 0x82c11281b1038e 0x7b402681a102aa 0x241c1c1853d0176 0x199c33585e510ba)) (q (w 0x15943f1892b0ce6 0x20dc0cc880f028a 0x200c09a882f005a 0x2e6c38987350156) (w 0x19bc60a40bb82f6 0xbd416486c1028a 0x20dc4178135005a 0x200c05d88350187))) (q (q (w 0x57205dc7130e6a 0x2f9c2c48507004e 0x1a6c02f81b70ea6 0x199c336868110ba) (w 0x24ac2b684f714fe 0x5ac3f188370696 0x20bc412802d0232 0x1c4c39a881b026a)) (q (w 0x27a013c0bb1006 0x19bc49587e3085e 0x4d401682f50d82 0x13ec02788b080bf) (w 0x1344340869b0f76 0x14dc29f85830b0a 0x245c08e86670cda 0x1f8c1a5892b099e)))))))) (q (q (q (q (q (q (w 0x20da027c7c9104a 0x20d4417881b00be 0x1cd440180bb004e 0x20da013c0b30e26) (w 0x13c015880f085e 0x4d4016881b02d6 0x20d406182310ac6 0x200c3898735004e)) (q (w 0x293c5814027905e 0x1cc42c481b7051e 0x5ac2b684f7029e 0x21741a588251036) (w 0x1415c88c0809f 0x13c0cc8c43031a 0x19bc42e89070d36 0x2d4c333866b0cda))) (q (q (w 0x80c3f1834b0ea6 0xb41c183f1106e 0x1c4c120882f1006 0x6e43144005804e) (w 0xb402d8836804f 0x206c3a9812f105e 0x203c2648852809f 0x20bc41b82c90b02)) (q (w 0x1dc4102898680bf 0x158c016805e813f 0x20d43a9804f025e 0x164018713000a) (w 0x8e426e8b7f14c5 0x13e2e081ef068a 0x114c272820f14c5 0xe0c2e081ef0362)))) (q (q (q (w 0x6c202fc3050296 0x2ce0d4836f0ed2 0x20d43a98ad9106d 0x1439a880300be) (w 0x2ee2b6871a80bf 0x94061c179042d 0x44c08888ab0a92 0xc140d8845309ca)) (q (w 0x17c00282410b82 0xfbc1ef800680bf 0x13d4139881a800f 0x20dc50b83b30ada) (w 0x20d40168753025e 0x200c389800500be 0x2c2440d40058446 0x165c35b885d0592))) (q (q (w 0x158c01688370b02 0x21c41a8231105e 0x19a02fc735000a 0xd3c28b84ff09fa) (w 0xe0c020804c80cf 0x82c01782a08083 0x1040a9808b048e 0x19c377814903da)) (q (w 0x1f8c2b187c9104a 0x1afc34d86bd0cf2 0x1d4c094810d00ca 0x180438980ab0bca) (w 0x20bc26483770d86 0x1404388350462 0x203c6218837005a 0xbe39a87e300be))))) (q (q (q (q (w 0x2f345cd81591035 0x20bc04388350356 0x144435b885d0706 0xb4018880f1886) (w 0x1f8c4178087106a 0x20dc017800507ce 0xbe00280430446 0x2a4273825b0a59)) (q (w 0xeac0d880890816 0x7bc2e583830012 0x26002802f130a 0xa404887c706d1) (w 0x23f40d881c90396 0xbe2e583710292 0x88c00280430011 0x2614b8196800b))) (q (q (w 0x29ec59583ab07f2 0x1403d87830706 0xe0c0c48a668063 0x14018807b0f06) (w 0x10605c80508063 0x1e0a021c12d0a19 0xc2026c00500f6 0x1a5a02fc005059a)) (q (w 0x1bbc0f0851b1872 0x308427b80050cc6 0x20dc447881b0cc6 0x20bc1c1802b1432) (w 0x200c018805f000a 0x17e3dc86b68063 0xc403782690009 0x1960f7847a8063)))) (q (q (q (w 0xe0c53d800900ed 0x19e53184528013 0x14f410580a304c1 0x1b0c35b85e510ba) (w 0x1ec401883705ea 0x19c41a8231000a 0x2cac407856502b6 0xb4439a83830012)) (q (w 0x1402681b10062 0x1360a380828013 0x2601880050012 0x231a018c005059a) (w 0xc4002807b0302 0x142004c0091492 0xc607580e7016a 0x16002826b0011))) (q (q (w 0x158c2c084c910a1 0x207c40e88090696 0x1d2a004c0131032 0x4bc15f875702ea) (w 0x20e2033c1671592 0x16c4094077839a 0xd2c0338077013e 0x285a033c1671592)) (q (w 0x19c41888330ada 0x4bc3a840779592 0x59c004806700ee 0x26002802d1592) (w 0x1c4438b81690e29 0x2b240b380090e16 0x9a004c0050026 0x19dc426869b09aa)))))) (q (q (q (q (w 0x19a43368229045e 0x10641a5892b0ee2 0x11bc40440278992 0x864036406788c6) (w 0x2b2400240098012 0x10bc0b387d880ef 0xb43f380770fca 0x1f8400280130fb6)) (q (w 0x2438182190012 0x15b422e88688013 0x1fe4264851109ee 0x19c4ba87fb100e) (w 0xa342b181670026 0xb40048077033e 0x25d43eb4067800a 0x19e004800500ce))) (q (q (w 0x1bc38340778432 0x7c033800900ee 0x10bc3844009800a 0x140cd800880cf) (w 0x1ee15980b680ef 0x19a041c21901b9 0x1c5c56487151336 0xacc05b80830432)) (q (w 0x1dc0048005005a 0x12004c005003e 0x2d12002c00914f2 0x77405386ef0cce) (w 0x20d42e683d30e6a 0xff4482881b001a 0x1fcc03a8837105e 0x2638980050fc6)))) (q (q (q (w 0x106c12a817b00d1 0x1f8c3f9808f005b 0x19e4178837000a 0x1bbc348813301bd) (w 0x1974367883c80ef 0x8145c682770032 0x29c35b867501e6 0x1d44128753019a)) (q (w 0x160438980050fe6 0x203c3f18c43106e 0x206c0438835105e 0x244018067120a) (w 0x1f8c3f98837105e 0xf3c1694009800a 0x2200cc5810792 0xc0459c40098446))) (q (q (w 0x19e1eb8445060e 0x53c2a0865d0d55 0x109a041c291011a 0xa4c0ed804902be) (w 0x1d4c0668b0701be 0x4d405585e90c5e 0x20943e480670c8e 0x17d404184190aca)) (w 0x13dc34b859d0cea 0x200c61c8667168a 0x143f98835010e 0x93)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1080989263015518260),(1,16979533911),(2,14429388853),(3,14832746653),(4,74962256154065885828194357),(5,10268852358),(6,1139537709519003701),(9,2040039),(10,16175112393),(11,1044931881714384936),(12,95044101763244071322208034421591421636811335345209385),(13,1351806),(15,2039961),(16,1135043460908785784),(17,124832438029156795439194152),(18,1196166),(19,170159960915535338625214610408742555394080),(20,7674638256168252833927),(21,136354811420792),(22,131956899356712),(23,132506252083345),(24,720662262310150184),(25,15369576601),(26,69823804902870146905866375),(32,689132665798303784),(33,38388006895676051561898013),(36,185587233953784599606220078411912770639798390543941657),(37,11007139892),(38,132506252402841),(39,9335169526511141060648),(40,689131016530862120),(42,110510113611816),(43,84122371432488),(44,9335079406134445023319),(45,38388006967746292936835104),(46,110511187370024),(47,1715941285406056551),(49,900799099506311209),(50,9445872508946435153960),(52,1080991469421740198),(54,1245208),(55,1843241),(57,1860056472475066390),(58,16643973207),(59,5679688767733557450794167292837908),(60,8194979880610552248876701187375110),(61,16107774064),(62,14429765766),(63,103372308125991633848950806),(64,1067480666646577192),(66,4686036009554618974268),(67,2072801),(70,4686022496006085320774),(73,1548340),(74,326708294684930341953505692676495208751240),(75,140748227059752),(76,1139548160517701793),(77,4868345349122356972548200198185000),(78,123155570753623),(82,15089733919008555704326),(83,15238051006224920141864),(88,1080973871396167761),(89,9445872508949656379432),(91,16107044936),(93,4686036001307006246941),(94,10000425012),(95,107598678099293235598630948),(97,11946483752),(98,10537312308),(99,9150490375353699074088),(100,72846562344935913623519272),(103,124825649627337670323806215),(108,38387896287284599928447056),(109,1540295949854367766),(110,16710942744),(114,1693419988264460361),(118,10537345160),(123,114860939934234694537453645),(125,194072326152310),(126,14832337051),(127,1044931881580167208),(128,9150666051479468703797),(129,117658012811350),(130,127556838809640),(132,240188175866838092727716053004),(135,188022327238678),(138,126458199482487),(139,572025880273789001),(143,4686035998005518401565),(144,572025880273887333),(146,8892393596405767504012),(149,9298244507111969988713),(155,77380587624843534990278776),(156,614088083364251973588980506664),(157,1153060609606951085),(166,16912449588),(167,15790984946377439371334),(168,139096342003784),(171,720660062952103976),(176,9150490372056238145656),(177,95118829191208),(179,16711983144),(181,1117019159479066729),(182,66527970263092),(183,125355398963241),(184,125355869642805),(186,38388006967746293205311561),(187,1324083581899038726),(189,15503515688),(190,136903559790678),(193,1085495066900881448),(194,9445818460256972906672),(195,38388006967742992791019549),(197,1253428),(199,136903559970902),(200,8892267502764704342056),(201,1286196),(202,1139528363938881564),(205,16711753768),(206,16711024712),(209,1044931881714614312),(210,846825948168123464490605076505),(211,8855486620552901754921),(212,132506789158952),(214,37480611392548597035008028),(215,114852565098911131977089069),(216,172),(218,13577312602188096708653),(221,1585329197751590944),(222,14020088505352818434077),(224,139099831173160),(225,228706942328935),(232,1693419987123494985),(233,7646782895130054720405976321114141),(234,99136086627477144262221829),(235,4686036006804967432233),(236,111225861386500695405223977),(238,17181155473),(239,72544330867513709645332678),(241,11879686184),(242,1035937873914699881),(243,277331515718263861816842534956),(244,309519165702432890982991708228),(245,72845197002109745213046920),(246,11879456808),(247,16174686248),(248,1139537163924217958),(252,1466420),(253,1085494515601571880),(255,4685909894469454659606),(259,4686017994056396496983),(260,16107323526),(262,16712081448),(264,103366039601204),(265,4685981958111477702673),(266,4237311749177297981555786200275051154778791982),(272,314473344264683517546634403869),(273,136349642825769),(275,14905446626656480772125),(277,136904835899432),(278,136904835670056),(282,57126431012799682337013792),(283,1139536064412590180),(285,2576175538225075449395465035399212),(290,123159664861280),(292,140754468872349),(294,1450036),(300,85771571437601),(301,132506789404712),(302,900803494196871191),(303,684615321202122776),(305,128108608430120),(306,9150666052579048063017),(308,15100747816),(310,118207768748072),(311,1035946125218226216),(316,1044962122311327879),(318,703177750153868048357413519365),(319,8523422693278899150888),(323,127008023060520),(324,1080932088410931287),(332,14429864082),(333,127008022511656),(335,1139543207413227560),(338,127008023109672),(339,132504641134632),(340,9150125554644541956169),(344,1035945575865442438),(347,9060122664),(349,5111761499046819682835964558737512),(352,13134969046239419998249),(353,117658012614742),(355,123159664394264),(356,127008962699304),(357,125351036878872),(358,118210990121000),(359,747681659977375784),(360,1085494514057388072),(362,945824577209237939435730321452),(364,1139540462862303411),(368,15053020595190753755202),(369,16711311401),(372,1286297),(375,119998505701170952607621124),(377,1585329197751697481),(380,14093884491596093415511),(386,16980517024),(388,136902686973977),(395,9335178527112722612397),(396,626473226597592412882832957588),(401,16980516957),(404,15237582624165011775561),(416,38387564205347329960124424),(418,16980517084),(425,35666890756857257301090326),(429,12987016787981905403921),(430,140753662902324),(434,38388006990260992202760217),(438,2150128559605231334346751075393563),(460,1876020),(464,188022327394326),(475,99136086636478846428848196),(493,4686036006804967432252),(528,3579060206902842753046),(532,119998505701170952607547396),(551,227057674674198),(553,139104395952301),(564,12617809972),(570,4612235510911798059033),(580,1085495618804056136),(604,1080973870188404841),(605,1212468),(606,1008887686834323484),(607,194072325840918),(608,1860056472005304393),(609,37783396443450690538545169),(613,15238055567002373709911),(617,14765154356),(621,9298240003512342618217),(630,8486403079601895841820),(633,1135037413527748780),(642,12617670708),(645,16108085454),(648,14020097521898996146268),(668,16711123040),(669,4612231011163079073852),(673,16711950460),(677,126035018231867610875183154),(708,210015244697659),(735,16980336836),(743,76170813038785297185120343),(744,1585335794820947993),(745,1769950938648330244),(748,1585320400517324825),(749,1823994134176776196),(753,15385147571205036466236),(757,279805582297411222430007156761),(764,1044962118284157063),(765,3547417),(768,3547421),(773,3252519),(777,1783483730447679532),(779,1819512527466643500),(782,3416373),(794,14942340130748496445506),(803,14610298737421724516418),(814,3514711),(817,13490135185),(823,3514721),(824,1540287703248683081),(827,3416421),(832,3383655),(834,3449191),(835,3481959),(837,37783396443450693156044832),(838,108203214755541699464142895),(845,3481969),(860,1540287703517159497),(866,12618036865012607475737),(877,36574359997423613681147936),(879,72241878047169870420320452),(895,1720444885033402455),(909,4686036009553343455261),(935,1540287703248216071),(945,13134545706772720951337),(947,34155954870289455863037974),(962,136354877857879),(976,1540295949585424403),(999,1080989268317249641),(1034,5608319161796284456984),(1035,7379382238756500856856),(1054,210015244755031),(1055,1548445),(1056,210015244755062),(1060,3383639),(1062,3416445),(1066,4612235513113774497824),(1068,140749300826269),(1070,3383679),(1072,38388007008285836073164860),(1077,1540278906014392345),(1083,141303955308668),(1086,38387896287281850679427104),(1089,8596867351469420511256),(1106,37783285731457754636484630),(1108,85770363478049),(1122,2072765),(1123,136349240836216),(1129,1153060605445120093),(1131,314470321470415540720478142508),(1152,3449175),(1153,3137879),(1154,572019281995948105),(1155,3449161),(1156,31435650392705809278074888),(1157,279805884528888644087987830792),(1158,31435650338658765257310216),(1160,1153060607593250976),(1169,210023566270582),(1171,1715924790516776992),(1178,12618104421206980812825),(1191,1855551772463177753),(1194,3579060207452397240342),(1201,34155954870292205582041161),(1203,1540298700445376582),(1206,38388006967749042185756720),(1210,2040033),(1218,16175079581),(1221,66497856833787026402869393),(1222,3121509),(1229,16711983305),(1237,140750106108049),(1256,69827377963112),(1257,1585320400047562769),(1260,8855401035659521876039),(1265,139104395403409),(1272,15503605895),(1287,136351321096208),(1291,4686036009553343774752),(1293,7674777890300112208007),(1298,9297861653862831333392),(1299,3137817),(1303,14020097521898996146236),(1304,76171477301769266433228960),(1330,9150670547930928717944),(1331,125358420066452),(1336,38388006981253792948256800),(1339,193520556679200),(1340,2040049),(1345,8560226109437932347527),(1350,1720444885033468014),(1355,107599010140683813456879657),(1360,37783433390988083752837145),(1366,10738671763),(1368,262463237744553761983627837444),(1371,8154032906459559944252),(1375,227057674985559),(1376,207266465685591),(1380,2072825),(1381,77380144848956865694474416),(1387,8486204919017993150497),(1388,4686035998005518393373),(1398,572025880273805385),(1405,4686022498754461663264),(1406,5192923327529483695839853069213728),(1408,12986944719391476154397),(1418,118208238657671),(1425,702614870398582809),(1436,2353039321721917269672125079879748),(1438,262470492037476332790507159556),(1442,1585329197751148561),(1443,10537279629),(1449,1585320401322631193),(1466,7379206592873072615491),(1482,113809722351750),(1485,1360019),(1487,8744747577974843482260),(1492,38388006954236044213149769),(1493,17248231560),(1508,16980582632),(1558,262474421489161483201370275844),(1564,227057674887271),(1578,86321931624584),(1611,9335183041156771029112)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2728679 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1b2c48089350ea5 0xacc03a804905f2 0x143f9802b101e 0x206c0b58223106e) (w 0x1fcc3898835001a 0x5dc2214049800a 0x85435b8681019e 0x82033c6470c16)) (q (w 0xbec59c40838b1e 0xa4404640898602 0x1a14346408b8b02 0x1bfc033896d0d96) (w 0x116426484f70b02 0x1f24033c08b0832 0x1fcc3898075104a 0x116420c8089000a))) (q (q (w 0x158c41b84f70992 0x1b24100854a8113 0x2241da82f907b6 0x1d4041880f0832) (w 0x16042b180050fe6 0x106c0344083906e 0x5ec09c817b04c6 0x2402480831036)) (q (w 0x1d4a004c223105e 0x200c61c866716a6 0x206c0048713010e 0x143f98835001a) (w 0x259a024c837105e 0x1a60a7808d0cba 0x1ada041c101101d 0x22600287f3157e)))) (q (q (q (w 0x2404485110105 0x20dc40d8049105e 0x1fcc48287e28107 0x844074089800a) (w 0x2242c7805f0a22 0x20dc00480490106 0xaf403c4009905e 0x25541a9880f0c6a)) (q (w 0x1f240278b010842 0x2cf2010c28b104a 0x3d407882ff067e 0xf4c085810d0802) (w 0xf401088350462 0x1f2405580df0072 0x4bc0668009104a 0x143f987530e26))) (q (q (w 0xe62e082488043 0x131c26b80c9101d 0x8ec19e822f0b2a 0x25542c0858909ea) (w 0x158c41b8403151a 0x8439a8039106a 0x33400487c903de 0xa2c3a98713025e)) (q (w 0x1b3c11180050fe6 0x180442686870cce 0x196c424865d0bf6 0x1e140d2865f0cae) (w 0x1fcc3a987131036 0x16c2010c0050fc6 0x191c05684291206 0x17d433380f701be))))) (q (q (q (q (w 0x132c21088a50d6e 0x20dc03a80370b02 0x7bc12d817b03f6 0x33400488250f92) (w 0x1f8c3a98713025e 0x8400688350ac6 0x3611180050fe6 0xe418280b30295)) (q (w 0xb52010c8350b82 0x20dc1058589045e 0x30b40af85630f92 0x143f9882514ee) (w 0x1e8453b8c2d015a 0x19cc435810f126a 0x17ec30e884910ba 0x33441285f70bea))) (q (q (w 0x206c3a98713025e 0x3401087f30f0a 0x203c002800907fa 0x1c4c23a87348073) (w 0x2400683fd0042 0x4fc0e281ea807b 0xec07f86ef02e2 0x30b405680df006e)) (q (w 0xe8c2a0803d10aa 0x209443589350f42 0x1d4c389812f019a 0x1e1440d81ef0352) (w 0x141fe80210fe6 0x3400a8039101e 0x8bc0d740398012 0x160437f858911ae)))) (q (q (q (w 0x229453b88370ac6 0x197442686670d9e 0x203c01c86571092 0x4bc06687c9002a) (w 0x1e1440d87530e26 0xff400680210fe6 0x7ea010c0050012 0x7bc010817b018e)) (q (w 0x36111800d0012 0x1dc2fa884900fd 0x261401787350156 0x1fcc3a980cd1036) (w 0x344018713000a 0x182010c00903de 0x5ec0fd802f0bf2 0x240f7802104b6))) (q (q (w 0x86111800d1006 0xdc06f8a270b6d 0x1b7c13d84f30102 0x20d40668581002a) (w 0x143f98785010e 0x6a429584f51596 0x7bc2e5802106d6 0x261439a81290156)) (q (w 0x1d4c00688030012 0xbe11188370e26 0x540d181c702e1 0x12240f78acb02f6) (w 0x172c01082b3005e 0x88c004800d1006 0x199c22788368013 0xd2c00287f3080e)))))) (q (q (q (q (q (w 0x46a006c82f0fc6 0x30412083f1168e 0x4b409887350dde 0x2400681270ea6) (w 0x30c5ca400d906a 0x2640748551192e 0xd6c28b83c7098e 0x50c39a86ef06a2)) (q (w 0x1a5c333805d027a 0x3ac010c4f71872 0x5ac41b802f80ba 0x20bc02e827f1036) (w 0x20d4006802b0012 0x50c10986ee8073 0xe5a01dc81b01d6 0x2e41c386770582))) (q (q (w 0xec02982090386 0x20bc015880f1036 0x155401a403b8012 0x231c4f882a302fe) (w 0x50c01ac0e90172 0x3f41ca403d81d6 0x1260fe83870142 0x14c10482e90172)) (q (w 0xee004803b007a 0x3401c803d906e 0x4b419181fe801b 0x1fcc3a9829f0e6a) (w 0xe641b80050012 0x1d4c37784bf13a5 0x1fcc00487e313c6 0xd5c50d404f800a)))) (q (q (q (w 0x23142d381370722 0x3a449180b9004a 0x4da02fc56f10ba 0x2e401288c5053a) (w 0x16fc53282d701d2 0x17c33a876304e2 0x1400a880f0fe6 0x231a00ac81b0012)) (q (w 0x5402980e10092 0x560048305027a 0xe1c05080fd08a5 0x38446381b103fa) (w 0x4f400a803500a6 0x24027830513c6 0x342e08039106e 0xd44493400d906a))) (q (q (w 0x1cd437783d3037a 0x24093813d0286 0xac40784c901d6 0x199a01ac05d0012) (w 0x1264e98039957e 0x60c1588b9501d1 0xcf4015819104fe 0x2402e87350086)) (q (w 0x3b400288370352 0xba439a40438ea6 0x14e55b811a809f 0x1d4004871b009d) (w 0x3400287f3106e 0x1cd40e38094801b 0x4b42d480510dde 0x7f41e381270262))))) (q (q (q (q (w 0xbcc20387530aa2 0x199c10b823f03c6 0x206c053817b0362 0x1f8c417834b120a) (w 0x1d441b883507fa 0x14600287f30012 0x199c05384c11035 0x1d4c03286ef13a6)) (q (w 0x20dc03a80510b82 0x1fcc3f18009106a 0x178c3344051800a 0x17e1a583ff12c6) (w 0x18600282a90fe5 0x1d440784c90109 0x18440d802d106e 0x143f987e3105e))) (q (q (w 0x130433340618ac6 0x38c02b86ef13a6 0x2b6439a813d0182 0x143f9881b0012) (w 0x5ec1674065906e 0x1840f7806503f6 0x243f180510ea6 0x206c0b5802080a3)) (q (w 0x231c153827f105e 0xac07480eb0172 0x2402e8835106e 0x8401a80088043) (w 0xd4021882e806b 0x24028805d0042 0x1cd4060898a806b 0x274c20386ef025a)))) (q (q (q (w 0x1b3c12b866f0ea6 0x13ac18b85ab1246 0x5bc04a4043847e 0x49c09680590e6a) (w 0x274c20386ef141e 0xd2c3f983fd0012 0x8fc00287e3105e 0x76455840518ea6)) (q (w 0x241c34d858903aa 0x199c335866d10ba 0x1d4c06880d300a2 0x20943e48043101e) (w 0x6cc03a80090696 0x143f988370362 0x2422021c7e3105e 0x176c01f80af04fa))) (q (q (w 0x34c09685890c2e 0x1a6c0ec875301a2 0x199c336860110ba 0xfc417987350ce6) (w 0x6c40d98043078e 0x20943e4883700ea 0x20bc23e834b0fe6 0x3441a80050fc6)) (q (w 0x6fc029400d806a 0x4f4060823d10b2 0x17340c387350362 0x1fcc1fe8009106e) (w 0x163c3f1882f000a 0x2432006c00d0ac6 0x6c2028c28b08d6 0x199c42e89230276))))))) (q (q (q (q (q (q (w 0x278c3a986ef13a6 0x20dc03a88350b82 0x13e1e9804e80a7 0x243f1800d00a6) (w 0x160443080050fe6 0x2441b80530ac6 0x3400287f30fc6 0x3401e8034801b)) (q (w 0x93c2728124807b 0xd141f680710362 0x198c174816f060a 0x16600488350056) (w 0x198c174825914e1 0x20dc2b18009009e 0x3401a803d00b2 0x662c88018801b))) (q (q (w 0x101c31a83290ccd 0x41c11383d10796 0x4f40ab40358696 0xc642a88216807b) (w 0x25a027c17b0182 0x1cd402780598b9a 0xbcc2038127020e 0x206c01680a70cce)) (q (w 0x894417834b120a 0x20dc03a83fd0fc6 0x139457e404f8fe6 0xc1409381b1068a) (w 0x1bba030c8350b82 0x19bc4e980c102ae 0x4f441e87530d9e 0x13c03082310e6a)))) (q (q (q (w 0x1f8c00682250012 0x143f9883700ea 0xd427f8072809f 0x4f420387350cce) (w 0x2441287c9024e 0xd2c00287f3001a 0x1cc33340618fc6 0x41c01a840709fe)) (q (w 0xb644f840358696 0x38c5cf806b00c6 0x1cd4060811b0362 0xf1c0218061006a) (w 0x89400488250f92 0x241440d804f001a 0x20d43f18837105e 0x42201ac0050fe6))) (q (q (w 0x242413a801106da 0x4b4177803f015e 0x6d430981ad0ea6 0xca434d858903b2) (w 0x199c336884910ba 0x20943e4803505e6 0x11f41a58075001a 0x143f9882f009e)) (q (w 0x2bea008c7e3106e 0x11409883410032 0x1cd40ee86ef0ea6 0x8c4114822f0b9a) (w 0x11f4008858f0b02 0x3441287c9105e 0x20dc03a83fd0fc6 0x4602780050fe6))))) (q (q (q (q (w 0x1bba00cc0530fc5 0x46c3a98b470092 0x4f43f183c70182 0xfe0988a16806b) (w 0x30408d8b470dde 0x1cd401a813d0ea6 0x1d400880190462 0x240068225106e)) (q (w 0x206a021c0050fe6 0x107c24081e70d72 0x131c0e7852702de 0x240433780f70b26) (w 0x1b2436586cf109a 0x2440d8833b107a 0x1bbc0f98b4706be 0x1d4c003831b007e))) (q (q (w 0x1cd409e80350086 0x158c2c08231045e 0x13c008850f0032 0x243e4883700ea) (w 0x1fcc3f1800d044a 0x5ac0174007800a 0x20d4015827f1036 0x20bc003800900ba)) (q (w 0xec0034011906e 0x46a008c011106e 0x19bc20283c70182 0x4c441e81bf0d9e) (w 0x77437781b106a2 0xff441b85cd1462 0x143f9882f044a 0x1cd409e858f0ea6)))) (q (q (q (w 0x2400680110462 0x6601080068023 0xc1400a82530309 0x341128137106e) (w 0x442e080070032 0x2ab40b04011906a 0x8c439a813d000e 0x1e004800d0022)) (q (w 0x414005c0b90015 0x9a4401400d81d2 0x200c0378009000e 0x24143924007800e) (w 0x26399872d0e72 0x1fdc39381870fa9 0x17ac3ab40118fe2 0x20cc02f87e6802b))) (q (q (w 0x8c41e9811f103e 0x4c00280110012 0x1a00cc563000e 0x443fa40219592) (w 0x642e788308023 0x1400880070026 0x204c02381668033 0x118c1e980271216)) (q (w 0x20cc3f388390516 0x6438b881f0fa2 0x4c00280110012 0x1c4200cc021000e) (w 0x6409a8ad7102e 0x4c00280110012 0x1fea008c021000e 0x201c3f48013120a)))))) (q (q (q (q (q (w 0x1400888010fae 0x7c0034011800e 0x7c38b40118022 0x8600f87148033) (w 0x1a013c01f0e11 0x2b24010402b8612 0x44003802b0043 0x2a5c4c681bc8057)) (q (w 0x66c4cd80270992 0xc2415980b701ba 0xae0158011000e 0x1caa017cac90e6d) (w 0x1cb44cd873903ae 0x1ccc0cd802f0026 0xae0158011000e 0x440158309058d))) (q (q (w 0x1a008c007000a 0x1a008c01112ea 0x40c382402b8a86 0xd600f8710805f) (w 0x1d3406684bf0bb1 0x1f6c06e834b103e 0xee0c780130ff6 0x21f201fc905031d)) (q (w 0x49c09f857f0162 0xfc42de89110b4e 0xfc3eb87e50482 0x24440938014807f) (w 0x21dc3f3824107e2 0xfc40388390032 0x1c008803b031e 0x864003819b000a)))) (q (q (q (w 0x255200ac0070042 0x1d4409380b1019a 0x16f412089111356 0x20c4159828b07e2) (w 0x206405b8801006a 0x63c0088013002a 0x174a00ac005000e 0x18241db837f001e)) (q (w 0x212401189070ce2 0x101c00e86670cd6 0xd2c231828b121a 0x560158014801f) (w 0x540ba81670fd5 0x1400380130fda 0x66c00287d50fee 0x7600380050fd2))) (q (q (w 0xd2c3a680390bb1 0x1c00987fb0fb6 0x5a011c015003a 0x5cc06f822b006e) (w 0x19c22180a50fb2 0x4bc0dd854505c2 0x9743a283a301b6 0x1a145ba856f01aa)) (q (w 0x1b2442680f70e9e 0x2404367866f0b02 0x1bfc36885fb0d96 0x158c48287dd09ee) (w 0x1654112809a802f 0x11641e385150fb2 0x5c097805b0bb2 0x2d1437181ed0e8a))))) (q (q (q (q (w 0x1b24367884d0cde 0x16042b189050dfe 0x24143eb401789ee 0x440038023002e) (w 0x1c0cd8015003a 0x8e009881e802f 0x1d5a007c00f0ecd 0x8c5ba800f025e)) (q (w 0x1f9c003801d002e 0x201c003819b002e 0x1b3c420400f802e 0x5e2b883a10cba) (w 0x20cc00b80cd0ea1 0x544ec80131032 0x1fc400380131032 0x3c03d800f000a))) (q (q (w 0x2054385400f8432 0xdec4b140178026 0x9c41cd8397078e 0x59c013841903d2) (w 0x37414580170182 0x7400f8702803b 0x540178011000e 0x66c002800f058e)) (q (w 0x5c3814011800e 0x1c002800f005e 0x220a002c007003e 0xacc00c857b03ae) (w 0x54003801f01ba 0xd40028011001e 0x1c4ba8007001e 0x1b410c8007041a)))) (q (q (q (w 0x874002c007003e 0x3e0f8881c800f 0x1fd2008c1950e6d 0x15544f84015810e) (w 0x5ec12d807d04f2 0xc40240178fee 0x5600a87e88033 0x1b200ec12b09b5)) (q (w 0x7e1618007800e 0x1c0a38b150535 0x13440c4023803e 0x8e00f80070046) (w 0x8c3fd82d11001 0xc40034023800e 0xae1348006804f 0x142c0ef82ab0049))) (q (q (w 0xa9410b8b9b0aaa 0x143c017c17b050e 0x8c00f802b0ff6 0x91416487fa803f) (w 0x7e003802b003e 0x7c00382690139 0x8e1688006803f 0x1c073804101d5)) (q (w 0x4f401180588057 0x7c00383fd0ae6 0xc60028003087a 0x8c25c88a90d15) (w 0xc439c83d30462 0xc6002843d003e 0xd6019805d04fd 0xc41c80070062)))))))) (q (q (q (q (q (q (w 0xb240174031800a 0x5e01880170fee 0xb435287cf0ae9 0x159c2af8023014e) (w 0x1c01a8017000a 0x9e09e8026805b 0x7c3a38ad90e4e 0x1c0168017087a)) (q (w 0xc6136829a805f 0x1b92017c007005e 0x4409880c1007a 0x8c3f882210db6) (w 0x7c2af87d50e8e 0x1400b8567087a 0xc40178007005a 0x460038035000e))) (q (q (w 0x32005c00b01d1 0x55c379400d80ba 0x914060875713a6 0x19c200bc00704d2) (w 0x1ce41e982310a76 0x157c2ba86a51092 0x4440f87e7000a 0x7c09e8016803f)) (q (w 0x1abc33782450fce 0x4408a855f0aea 0x794002800704d2 0xc41c8011000a) (w 0x130c3794017800a 0x91401581430e72 0x5c02e80ed04d2 0x3200fc005000e)))) (q (q (q (w 0x1c00b801f08ae 0x340d482ba803f 0x74134802b0286 0x1c0018017003e) (w 0x1fdc00880050abe 0x5e4e88004801b 0x1d3456c802709d9 0x140038011002e)) (q (w 0x2b640138724802f 0x1400b8aed0e8a 0xa9c0054017800e 0x1cb410380b70017) (w 0x3b40158127023e 0x91400b82b300ba 0x14008855f04d2 0x2a00bc007001a))) (q (q (w 0x20c426087e500ba 0x742ba82070d4a 0x1c0018017001e 0x1400881150abe) (w 0x2bb43ea400b801a 0x443f6800d000a 0x2ec393400f8016 0xb0c007805d01da)) (q (w 0x2c3f6800d000e 0x884393400f8022 0x278c02b8c550fe2 0x19bc3a389d30dca) (w 0x119c00a85750d5e 0x3408a855f0faa 0x2c3fa80110fda 0x5e0038005001e))))) (q (q (q (q (w 0xd6c28b8bab11a5 0x30e43338697118a 0x1b941a884f7000e 0x116c00a81510286) (w 0x3b401587eb0e4e 0x5c159803300ba 0x2c3f6800f0fea 0x440028007001a)) (q (w 0x2c16680068017 0x2c008800704de 0x62c002c0050436 0x2e0028398800f) (w 0x12a006c2e30531 0x3ec2e8400f800a 0x140fc800c8023 0x560028210801b))) (q (q (w 0x2f200bc0050189 0x140fc401d800a 0x8e0028468803f 0xd72013c0050125) (w 0x14126402b800a 0xbe00284ba805b 0x134a018c0050979 0x142824033800a)) (q (w 0xde002814c806b 0x5b2000c0050001 0x140c94039800a 0xf600281628077) (w 0xada01fc0050381 0x141654041800a 0x10e02a82dc800b 0x1fca00ac83f0029)))) (q (q (q (w 0x554011404582fa 0xd40124049844a 0x1060208027006b 0x1b200ac0170029) (w 0x12e0208007043e 0x3e007803d0361 0x7c14c801d005d 0x10200ec04b0fe6)) (q (w 0x1d1a006c01d001a 0xf4c022856d06ca 0x40c382803b0e4e 0x340c787e90ae6) (w 0x2b04072400d803a 0x97c389401d8ade 0x116144882e807b 0xf1c3a980cd03fd))) (q (q (w 0xc1828345024e 0x1c01e8045006e 0xf4c50b4045801a 0x1362b780108097) (w 0xe2027c55714cd 0x1c3898005022e 0xacc01c40538016 0xf4c11a803480ab)) (q (w 0x1cd42b082a7026a 0x2dc0078055101e 0x3e00580530566 0x2c00b804f0029) (w 0x2c00e872a802b 0xe4006856f0096 0x740978b22803b 0x740088734803b)))))) (q (q (q (q (q (w 0x15bc029800f002a 0x14c10f8045001a 0x13439a400f808a 0x114029800f0076) (w 0x1c036400f801a 0x7601f81b0802b 0x2f2201fc20d1062 0xfc53c8831034e)) (q (w 0x2c0ce82b30026 0x44395403f801e 0x116005856f0076 0xcf401181c70a51) (w 0x13d4016824f0362 0x49c23b8ba900a2 0x1cb2026c5c70056 0xec093804d0096))) (q (q (w 0x11c2b785c70056 0x67400a8041008a 0x4439940458026 0x542b780450076) (w 0x3e006800f007e 0x2c40782371021 0x66c48287d88023 0x5600580131012)) (q (w 0xfe22c856f00d1 0x2a0a00ec01d006d 0x2d1420386ef067a 0x30e413282850cce) (w 0x2c287843d007e 0x7e00f89f0807f 0x206c482803f0fc5 0xd439a8135003e)))) (q (q (q (w 0xec01b88c50006 0x341ce803d0022 0xe00e8007001e 0x95c01181c50051) (w 0x9401682510362 0x289419e83c70066 0x4d45a284070806 0x30e42bc87370cce)) (q (w 0x84009881d0076 0xe00780031592 0x1c38981210009 0x44e840118016) (w 0x1cd2000c00b101e 0x1324090803b1542 0x143c00880010ac2 0x60018581001e))) (q (q (w 0xcf411680430069 0x3643818225050a 0x75c1ed8459011a 0x1406e84c9120a) (w 0x22002c00b0b02 0x1324550803b0336 0x160428780150ac2 0x2600380050026)) (q (w 0xec61c894f0e55 0x1cb2008c00b1012 0x13240eb8aa10076 0x1400480110ac2) (w 0xc2c080010026 0x6003800f001a 0x3400c85391005 0x33422740038002))))) (q (q (q (w 0x341ce82c70e92 0x74435280058002 0x1fe400688030072 0x1d22003c00b0002) (w 0x416388490d8a 0x1d22004c00d073a 0x3e1ce82c7019a 0x3c06f80a3005d)) (q (w 0x49c02380090bea 0x171c3fd802b041a 0x20040038013033a 0x4006839d058e) (w 0x1ca400b8030800f 0x15bc236857503a6 0x15843fe87b3001a 0x43fc8003000e))) (q (q (w 0x12405f40098016 0x1435b8675145e 0x2440180130ff6 0xc2b080070992) (w 0x600580010ff2 0x6000806f0081 0x400d80270045 0x0)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h47 h64 h66 h75 h81 h91 h95 h96 h106 h108 h122 h123
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u31 := (R u95 Z1553 95)
  have u93 := (R u96 (R u95 (R u91 Z1580 91) 95) 96)
  have u87 := (R u96 (R u95 (R u91 Z1584 91) 95) 96)
  have u79 := (R u96 (R u95 (R u91 Z1585 91) 95) 96)
  have u127 := (R u96 (R u95 (R u91 Z1586 91) 95) 96)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2728679 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4137,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u28 Z1289 28),(R (R Z2457 u44 44) u47 47),Z3458⟩,⟨Z353,(R u106 Z1755 106),Z2674,Z3784⟩,⟨Z671,(R u37 Z1910 37),Z2823,Z3927⟩,⟨(R (R Z985 u81 81) u87 87),(R Z2086 u42 42),(R u57 Z3106 57),Z4026⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4154,(R u1 Z101 1),(R u1 Z101 1)⟩,(R (R u28 (R Z1415 u27 27) 28) u32 32),Z2562,Z3569⟩,⟨(R Z455 u75 75),Z1800,Z2690,Z3835⟩,⟨(R (R Z747 u31 31) u47 47),(R u37 Z1962 37),Z2899,Z3947⟩,⟨(R Z1036 u92 92),(R (R Z2192 u44 44) u47 47),Z3200,Z4045⟩⟩,⟨⟨Z158,(R u96 Z1542 96),Z2615,Z3660⟩,⟨(R u106 Z498 106),(R Z1840 u44 44),(R u101 (R u85 Z2742 85) 101),Z3878⟩,⟨(R u96 Z819 96),Z2017,(R u57 Z2924 57),(R Z3967 u79 79)⟩,⟨(R u85 Z1106 85),(R u101 Z2317 101),(R u96 Z3305 96),Z4093⟩⟩,⟨⟨(R Z189 u66 66),(R u37 (R u1 Z1666 1) 37),Z2652,Z3733⟩,⟨Z602,(R u37 (R Z1888 u5 5) 37),Z2792,Z3905⟩,⟨Z904,Z2048,(R u57 Z2951 57),Z3993⟩,⟨Z1201,Z2365,Z3330,Z4110⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4141,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u28 Z1302 28),(R (R Z2461 u44 44) u64 64),Z3500⟩,⟨Z399,Z1771,Z2678,Z3791⟩,⟨Z693,(R u101 Z1932 101),Z2838,Z3932⟩,⟨(R u28 Z994 28),(R u121 Z2102 121),(R u57 Z3118 57),Z4030⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4159,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1507,Z2567,Z3593⟩,⟨Z470,Z1810,Z2694,Z3860⟩,⟨Z778,(R Z1983 u47 47),Z2909,Z3952⟩,⟨(R Z1041 u92 92),(R (R Z2217 u108 108) u123 123),(R Z3209 u122 122),(R Z4049 u127 127)⟩⟩,⟨⟨Z164,Z1546,Z2620,Z3666⟩,⟨Z516,(R Z1844 u44 44),Z2764,Z3882⟩,⟨(R u96 Z823 96),Z2025,(R u57 Z2928 57),(R Z3972 u79 79)⟩,⟨(R u85 Z1110 85),Z2332,(R u96 Z3309 96),Z4097⟩⟩,⟨⟨Z262,(R u101 (R u65 Z1692 65) 101),Z2656,Z3759⟩,⟨(R (R (R Z615 u75 75) u92 92) u108 108),(R u101 Z1892 101),Z2796,Z3911⟩,⟨Z927,Z2052,(R u57 Z3001 57),Z4003⟩,⟨(R u96 Z1223 96),Z2369,Z3353,Z4124⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4146,(R u1 Z42 1),(R u1 Z42 1)⟩,(R (R Z1337 u92 92) u122 122),(R Z2484 u108 108),Z3515⟩,⟨Z403,Z1782,Z2682,Z3820⟩,⟨Z701,(R u101 Z1937 101),Z2860,Z3936⟩,⟨Z1012,(R u106 Z2161 106),Z3178,Z4036⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4163,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1519,Z2586,Z3635⟩,⟨(R Z481 u42 42),Z1817,Z2698,Z3864⟩,⟨Z786,(R u101 Z1988 101),(R u57 Z2915 57),Z3956⟩,⟨(R (R (R u85 (R (R Z1075 u69 69) u81 81) 85) u87 87) u93 93),(R (R Z2222 u75 75) u123 123),(R (R (R Z3234 u31 31) u47 47) u64 64),Z4084⟩⟩,⟨⟨Z175,(R u96 (R u95 Z1636 95) 96),(R Z2644 u123 123),Z3689⟩,⟨Z525,Z1854,Z2768,Z3886⟩,⟨(R u21 (R u1 Z847 1) 21),Z2031,(R u121 Z2941 121),(R Z3977 u79 79)⟩,⟨(R u21 Z1130 21),Z2344,Z3318,(R Z4101 u127 127)⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),Z1712,Z2660,Z3763⟩,⟨Z619,(R u101 Z1898 101),Z2803,Z3916⟩,⟨(R (R Z934 u66 66) u81 81),Z2057,(R u57 Z3013 57),Z4013⟩,⟨Z1227,(R u106 Z2374 106),Z3415,Z4129⟩⟩⟩,⟨⟨⟨⟨Z61,Z4150,Z61,Z61⟩,(R u28 Z1408 28),(R u57 Z2490 57),Z3525⟩,⟨(R u1 Z408 1),Z1796,Z2686,Z3827⟩,⟨Z721,(R u101 Z1941 101),(R Z2881 u64 64),(R Z3940 u79 79)⟩,⟨Z1021,(R (R u106 Z2168 106) u122 122),(R Z3182 u64 64),Z4041⟩⟩,⟨⟨⟨Z150,(R Z4167 u127 127),Z150,Z150⟩,(R u96 Z1538 96),(R Z2592 u122 122),Z3653⟩,⟨(R u106 Z489 106),Z1824,(R u37 (R u21 Z2716 21) 37),Z3874⟩,⟨Z795,(R u101 Z1998 101),(R u57 Z2920 57),(R Z3960 u127 127)⟩,⟨(R u21 Z1083 21),(R u101 Z2304 101),Z3301,Z4088⟩⟩,⟨⟨Z185,(R u96 Z1646 96),Z2648,Z3719⟩,⟨(R u28 Z573 28),Z1867,Z2776,Z3898⟩,⟨Z897,Z2044,(R (R (R u121 Z2945 121) u122 122) u123 123),Z3981⟩,⟨Z1189,(R u106 Z2356 106),Z3323,Z4106⟩⟩,⟨⟨Z308,(R Z1734 u42 42),Z2664,Z3778⟩,⟨Z651,(R u37 Z1906 37),Z2812,Z3920⟩,⟨(R u91 Z970 91),Z2061,(R (R (R (R Z3101 u92 92) u108 108) u122 122) u123 123),Z4021⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z2432 u79 79) u127 127),Z3436,Z4133⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4138,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u28 Z1290 28),(R (R (R Z2458 u44 44) u47 47) u64 64),Z3463⟩,⟨Z378,(R Z1761 u66 66),Z2675,Z3786⟩,⟨Z681,(R u37 Z1911 37),Z2824,Z3928⟩,⟨Z989,(R u121 (R u106 Z2093 106) 121),(R u57 Z3111 57),Z4027⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4155,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1470 u31 31),Z2563,Z3570⟩,⟨Z459,Z1801,Z2691,Z3854⟩,⟨(R (R Z748 u31 31) u47 47),(R u37 Z1970 37),Z2906,Z3948⟩,⟨(R Z1037 u92 92),(R (R Z2193 u44 44) u47 47),(R Z3205 u122 122),Z4046⟩⟩,⟨⟨Z159,Z1543,Z2616,Z3661⟩,⟨(R u106 Z501 106),Z1841,(R u101 (R u85 Z2745 85) 101),Z3879⟩,⟨(R u96 Z820 96),Z2019,(R u57 Z2925 57),(R Z3968 u79 79)⟩,⟨(R u85 Z1107 85),(R u101 Z2322 101),(R u96 Z3306 96),Z4094⟩⟩,⟨⟨(R Z190 u66 66),(R u37 (R u1 Z1672 1) 37),Z2653,Z3746⟩,⟨(R (R Z612 u75 75) u92 92),(R u101 Z1889 101),Z2793,Z3906⟩,⟨Z920,Z2049,(R u57 Z2953 57),Z3997⟩,⟨(R u96 Z1219 96),(R u106 Z2366 106),Z3331,Z4111⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),Z4143,(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81)⟩,Z1313,Z2470,Z3501⟩,⟨Z400,Z1773,Z2679,Z3792⟩,⟨Z694,(R u101 Z1933 101),(R (R Z2856 u87 87) u127 127),Z3933⟩,⟨(R u28 Z997 28),(R u121 Z2106 121),(R u121 Z3137 121),Z4031⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4160 u127 127),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1510,Z2573,Z3602⟩,⟨Z471,Z1811,Z2695,Z3861⟩,⟨Z779,(R u101 Z1985 101),Z2910,Z3953⟩,⟨(R u21 Z1045 21),(R (R (R Z2219 u75 75) u108 108) u123 123),(R Z3210 u122 122),Z4079⟩⟩,⟨⟨Z172,(R Z1551 u93 93),Z2630,Z3668⟩,⟨Z517,Z1847,Z2765,Z3883⟩,⟨(R Z825 u79 79),Z2028,(R u57 Z2929 57),(R Z3973 u79 79)⟩,⟨(R u85 Z1111 85),Z2333,(R u96 Z3310 96),Z4098⟩⟩,⟨⟨Z287,(R u101 (R u65 Z1698 65) 101),Z2657,Z3760⟩,⟨(R (R (R Z616 u75 75) u92 92) u108 108),(R u101 Z1894 101),Z2797,Z3913⟩,⟨(R (R Z930 u66 66) u81 81),Z2054,(R u57 Z3002 57),Z4006⟩,⟨Z1224,Z2371,Z3392,Z4125⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z4147 u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R Z1338 u92 92) u122 122),(R Z2486 u108 108),Z3521⟩,⟨Z404,Z1785,Z2683,Z3823⟩,⟨Z710,(R u101 Z1938 101),Z2862,Z3937⟩,⟨Z1016,(R (R (R u106 Z2164 106) u108 108) u122 122),(R Z3179 u64 64),Z4037⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4164 u127 127),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1520,(R Z2588 u122 122),Z3641⟩,⟨(R Z484 u42 42),Z1818,Z2699,Z3866⟩,⟨Z788,(R u101 Z1995 101),(R u57 Z2916 57),Z3957⟩,⟨Z1076,Z2276,(R (R (R Z3235 u31 31) u47 47) u64 64),Z4085⟩⟩,⟨⟨Z176,(R u96 (R u95 Z1640 95) 96),(R Z2645 u123 123),Z3703⟩,⟨Z530,Z1860,Z2769,Z3895⟩,⟨(R u21 (R u1 Z849 1) 21),Z2034,(R u121 Z2942 121),(R Z3978 u79 79)⟩,⟨(R u21 Z1133 21),Z2345,Z3319,(R Z4102 u127 127)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z1724,Z2661,Z3764⟩,⟨Z621,(R u101 Z1901 101),Z2804,(R Z3917 u127 127)⟩,⟨Z936,Z2058,Z3052,(R Z4015 u127 127)⟩,⟨(R u96 Z1228 96),Z2379,Z3417,Z4130⟩⟩⟩,⟨⟨⟨⟨Z88,Z4151,Z88,Z88⟩,(R u28 Z1409 28),(R u121 Z2516 121),Z3563⟩,⟨(R u65 Z437 65),Z1797,Z2687,Z3829⟩,⟨Z723,Z1958,(R Z2884 u64 64),Z3941⟩,⟨Z1027,(R (R (R u106 Z2169 106) u108 108) u122 122),Z3183,Z4042⟩⟩,⟨⟨Z152,(R u96 Z1539 96),(R Z2593 u122 122),Z3654⟩,⟨(R u106 Z492 106),Z1825,(R u37 (R u21 Z2719 21) 37),Z3875⟩,⟨Z814,(R u101 Z2000 101),(R u57 Z2921 57),(R Z3961 u79 79)⟩,⟨(R u21 Z1085 21),(R u101 Z2310 101),Z3302,Z4089⟩⟩,⟨⟨Z186,(R u96 Z1648 96),Z2649,Z3721⟩,⟨(R u28 Z577 28),(R Z1868 u108 108),Z2777,Z3900⟩,⟨Z898,Z2045,(R u57 Z2947 57),Z3983⟩,⟨Z1192,Z2358,Z3325,Z4107⟩⟩,⟨⟨Z333,(R u106 Z1749 106),Z2665,Z3780⟩,⟨(R (R (R Z665 u69 69) u79 79) u93 93),(R u37 Z1907 37),Z2813,Z3922⟩,⟨(R u91 Z971 91),Z2064,(R (R (R (R Z3102 u92 92) u108 108) u122 122) u123 123),Z4022⟩,⟨(R u121 Z1271 121),(R (R Z2434 u79 79) u127 127),Z3439,Z4134⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4139,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u28 Z1299 28),(R (R Z2459 u47 47) u64 64),Z3467⟩,⟨Z379,Z1765,Z2676,Z3787⟩,⟨Z684,(R u37 Z1912 37),Z2829,Z3930⟩,⟨Z990,(R u121 (R u106 Z2096 106) 121),(R u57 Z3112 57),Z4028⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4156,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1500,Z2564,Z3586⟩,⟨Z462,Z1808,Z2692,Z3858⟩,⟨(R (R Z749 u31 31) u47 47),(R u37 Z1971 37),Z2907,Z3949⟩,⟨(R Z1039 u92 92),(R Z2194 u44 44),(R Z3206 u122 122),Z4047⟩⟩,⟨⟨Z160,Z1544,Z2618,Z3663⟩,⟨(R u106 Z504 106),(R Z1842 u44 44),(R u101 (R u85 Z2746 85) 101),Z3880⟩,⟨Z821,Z2022,(R u57 Z2926 57),(R Z3969 u79 79)⟩,⟨(R u85 Z1108 85),Z2325,Z3307,Z4095⟩⟩,⟨⟨Z247,(R u37 (R u1 Z1677 1) 37),Z2654,Z3756⟩,⟨(R (R Z613 u75 75) u108 108),(R u101 Z1890 101),Z2794,Z3908⟩,⟨Z922,Z2050,(R u57 Z2955 57),Z3999⟩,⟨Z1221,(R u106 Z2367 106),Z3339,Z4112⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4144,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1322,Z2477,Z3505⟩,⟨Z401,Z1774,Z2680,Z3810⟩,⟨Z697,(R u101 Z1934 101),(R (R Z2858 u87 87) u127 127),Z3934⟩,⟨(R u28 Z1000 28),(R u121 Z2109 121),(R (R Z3155 u93 93) u127 127),Z4032⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4161 u127 127),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1517,Z2577,Z3613⟩,⟨Z473,Z1813,Z2696,Z3862⟩,⟨Z781,(R u101 Z1986 101),Z2911,Z3954⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R (R Z2220 u75 75) u108 108) u123 123),(R (R Z3232 u47 47) u64 64),Z4080⟩⟩,⟨⟨Z173,(R u96 (R u95 Z1634 95) 96),(R Z2641 u123 123),Z3670⟩,⟨Z519,Z1848,Z2766,Z3884⟩,⟨(R u21 (R u1 Z836 1) 21),Z2029,(R u121 Z2939 121),(R Z3974 u79 79)⟩,⟨(R u85 Z1112 85),Z2339,(R Z3311 u127 127),Z4099⟩⟩,⟨⟨Z288,(R u101 (R u65 Z1703 65) 101),Z2658,Z3761⟩,⟨(R (R Z617 u92 92) u108 108),(R u101 Z1895 101),Z2799,Z3914⟩,⟨(R (R Z932 u66 66) u81 81),Z2055,(R u57 Z3010 57),Z4009⟩,⟨(R u96 Z1225 96),(R u106 Z2372 106),Z3394,Z4126⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4148,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R Z1340 u92 92) u122 122),(R Z2487 u108 108),Z3522⟩,⟨Z405,Z1787,Z2684,Z3825⟩,⟨Z715,(R u101 Z1939 101),Z2871,Z3938⟩,⟨Z1018,(R (R (R u106 Z2166 106) u108 108) u122 122),(R Z3180 u64 64),Z4038⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4165,(R Z139 u75 75),(R Z139 u75 75)⟩,(R Z1524 u32 32),(R Z2589 u122 122),Z3645⟩,⟨Z486,Z1819,Z2700,Z3868⟩,⟨Z790,(R u101 Z1996 101),(R u57 Z2917 57),Z3958⟩,⟨(R u21 Z1078 21),(R u37 Z2281 37),(R (R (R Z3236 u31 31) u47 47) u64 64),Z4086⟩⟩,⟨⟨Z177,(R u96 (R u95 Z1641 95) 96),(R Z2646 u123 123),Z3716⟩,⟨Z565,(R Z1865 u108 108),Z2770,Z3896⟩,⟨Z883,Z2042,(R u121 Z2943 121),(R Z3979 u79 79)⟩,⟨(R u21 Z1142 21),Z2349,Z3321,Z4104⟩⟩,⟨⟨Z300,Z1725,Z2662,Z3775⟩,⟨Z622,(R u101 (R Z1904 u69 69) 101),Z2806,Z3918⟩,⟨Z946,Z2059,(R (R Z3073 u44 44) u64 64),Z4017⟩,⟨Z1235,Z2409,Z3432,Z4131⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z4152,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u28 Z1410 28),(R Z2537 u81 81),Z3564⟩,⟨(R u65 Z440 65),Z1798,Z2688,Z3830⟩,⟨Z735,(R u37 Z1959 37),(R Z2885 u64 64),Z3943⟩,⟨Z1028,Z2170,(R Z3184 u64 64),Z4043⟩⟩,⟨⟨Z156,(R u96 Z1540 96),Z2594,Z3656⟩,⟨(R u106 Z495 106),Z1837,(R u37 (R u21 Z2720 21) 37),Z3876⟩,⟨(R u96 Z815 96),Z2011,(R u57 Z2922 57),(R Z3963 u79 79)⟩,⟨(R u85 Z1103 85),(R u101 Z2311 101),(R u96 Z3303 96),Z4090⟩⟩,⟨⟨Z187,(R u96 (R Z1658 u92 92) 96),Z2650,Z3722⟩,⟨(R u28 Z579 28),(R Z1869 u108 108),Z2790,Z3901⟩,⟨Z901,Z2046,(R u57 Z2948 57),Z3989⟩,⟨Z1195,(R u106 Z2361 106),Z3327,Z4108⟩⟩,⟨⟨(R (R (R Z350 u69 69) u79 79) u87 87),Z1750,Z2666,Z3782⟩,⟨(R (R (R Z668 u69 69) u79 79) u93 93),(R u37 Z1908 37),Z2814,Z3923⟩,⟨Z972,(R u57 Z2076 57),(R (R (R Z3104 u92 92) u108 108) u122 122),Z4024⟩,⟨(R u121 (R u91 Z1277 91) 121),Z2435,Z3446,Z4135⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),(R Z4140 u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u28 Z1300 28),(R (R (R Z2460 u44 44) u47 47) u64 64),Z3491⟩,⟨Z397,Z1770,Z2677,Z3789⟩,⟨Z687,(R u37 Z1913 37),Z2830,Z3931⟩,⟨(R u28 Z991 28),(R u121 (R u106 Z2100 106) 121),(R u57 Z3117 57),Z4029⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4157,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1506,Z2565,Z3587⟩,⟨Z465,Z1809,Z2693,Z3859⟩,⟨Z777,(R u37 Z1974 37),Z2908,Z3951⟩,⟨(R Z1040 u92 92),(R (R Z2195 u44 44) u47 47),(R Z3207 u122 122),Z4048⟩⟩,⟨⟨Z161,Z1545,Z2619,Z3665⟩,⟨(R Z506 u66 66),(R Z1843 u44 44),Z2753,Z3881⟩,⟨(R u96 Z822 96),Z2023,(R u57 Z2927 57),(R Z3971 u79 79)⟩,⟨(R u85 Z1109 85),Z2329,(R u96 Z3308 96),Z4096⟩⟩,⟨⟨Z261,(R u37 (R u1 Z1678 1) 37),Z2655,Z3758⟩,⟨(R (R (R Z614 u75 75) u92 92) u108 108),(R u101 Z1891 101),Z2795,Z3910⟩,⟨Z924,Z2051,(R u57 Z3000 57),Z4001⟩,⟨(R u96 Z1222 96),(R u106 Z2368 106),Z3341,(R Z4113 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4145,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z1336 u92 92) u122 122),(R Z2482 u108 108),Z3506⟩,⟨Z402,Z1775,Z2681,Z3816⟩,⟨Z698,(R u101 Z1936 101),Z2859,Z3935⟩,⟨(R u28 Z1006 28),(R u106 Z2150 106),Z3158,(R Z4033 u127 127)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4162,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1518,Z2583,Z3620⟩,⟨Z476,Z1814,Z2697,Z3863⟩,⟨Z784,(R u101 Z1987 101),(R u57 Z2914 57),Z3955⟩,⟨(R u85 Z1064 85),(R (R (R Z2221 u75 75) u108 108) u123 123),(R (R Z3233 u31 31) u64 64),Z4083⟩⟩,⟨⟨Z174,(R u96 (R u95 Z1635 95) 96),(R Z2642 u123 123),Z3680⟩,⟨Z521,Z1851,Z2767,Z3885⟩,⟨(R u21 (R u1 Z842 1) 21),Z2030,(R u121 Z2940 121),(R Z3976 u79 79)⟩,⟨Z1128,Z2343,Z3317,Z4100⟩⟩,⟨⟨Z289,(R u101 (R u65 Z1704 65) 101),Z2659,Z3762⟩,⟨Z618,(R u101 Z1896 101),Z2802,Z3915⟩,⟨(R (R Z933 u66 66) u81 81),Z2056,(R u57 Z3011 57),Z4011⟩,⟨(R u96 Z1226 96),(R u106 Z2373 106),Z3412,Z4128⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4149,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R (R u91 (R Z1391 u75 75) 91) u92 92) u123 123),Z2488,Z3524⟩,⟨Z406,Z1788,Z2685,Z3826⟩,⟨Z720,(R u101 Z1940 101),(R Z2880 u64 64),(R Z3939 u127 127)⟩,⟨Z1019,(R (R (R u106 Z2167 106) u108 108) u122 122),(R Z3181 u64 64),Z4040⟩⟩,⟨⟨⟨Z141,(R Z4166 u127 127),Z141,Z141⟩,(R u96 Z1537 96),(R Z2591 u122 122),Z3652⟩,⟨Z488,Z1822,(R u37 (R u21 Z2710 21) 37),Z3873⟩,⟨Z792,(R u101 Z1997 101),(R u57 Z2919 57),Z3959⟩,⟨(R u21 Z1080 21),(R Z2299 u47 47),(R (R Z3237 u31 31) u47 47),Z4087⟩⟩,⟨⟨Z184,(R u96 (R u95 Z1642 95) 96),Z2647,Z3718⟩,⟨(R u28 Z568 28),(R Z1866 u108 108),Z2771,(R Z3897 u79 79)⟩,⟨Z896,Z2043,(R u121 Z2944 121),(R (R Z3980 u79 79) u127 127)⟩,⟨Z1182,(R Z2354 u42 42),Z3322,Z4105⟩⟩,⟨⟨Z305,Z1728,Z2663,Z3776⟩,⟨(R Z643 u5 5),Z1905,Z2811,(R Z3919 u79 79)⟩,⟨(R Z957 u27 27),Z2060,(R (R (R Z3100 u92 92) u122 122) u123 123),Z4020⟩,⟨(R u57 Z1242 57),Z2413,Z3433,(R Z4132 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z4153 u127 127),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u28 Z1414 28),Z2541,Z3568⟩,⟨(R u65 Z441 65),Z1799,Z2689,Z3833⟩,⟨(R Z746 u47 47),(R u37 Z1961 37),Z2888,Z3944⟩,⟨Z1031,(R (R Z2191 u44 44) u47 47),Z3187,Z4044⟩⟩,⟨⟨Z157,(R u96 Z1541 96),Z2600,Z3658⟩,⟨Z497,(R Z1839 u44 44),(R u101 (R u85 Z2736 85) 101),Z3877⟩,⟨(R u96 Z817 96),Z2016,(R u57 Z2923 57),(R Z3964 u79 79)⟩,⟨(R u85 Z1105 85),(R u101 Z2316 101),Z3304,Z4092⟩⟩,⟨⟨(R Z188 u66 66),Z1659,Z2651,Z3724⟩,⟨(R Z587 u44 44),(R Z1870 u108 108),Z2791,Z3904⟩,⟨Z903,Z2047,(R u57 Z2950 57),Z3990⟩,⟨Z1198,(R u106 Z2362 106),Z3328,Z4109⟩⟩,⟨⟨(R (R (R Z352 u69 69) u79 79) u87 87),(R u106 Z1752 106),Z2667,Z3783⟩,⟨(R (R (R Z670 u69 69) u79 79) u93 93),(R u37 Z1909 37),Z2815,Z3926⟩,⟨(R u91 Z982 91),(R u57 Z2080 57),Z3105,Z4025⟩,⟨Z1288,(R (R (R Z2456 u44 44) u47 47) u64 64),Z3452,Z4136⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
