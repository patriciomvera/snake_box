import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s2695528 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3441023) (lf 57349) (lf 57349)) (lf 123705863938201) (lf 98531217785703672605851654) (lf 57731273269289)) (node (node (lf 110510650499205) (lf 98966650126366) (lf 110510650499205) (lf 110510650499205)) (lf 1417379) (lf 13758931085) (lf 13577312604388730732592)) (node (node (lf 46732801187861) (lf 126455917625396) (lf 46732801187861) (lf 46732801187861)) (lf 1080961229026295952) (lf 5704818709) (lf 3383707)) (node (node (lf 10268893333) (lf 136354475212896) (lf 10268893333) (lf 10268893333)) (lf 12685107357) (lf 53332690001951) (lf 3375433))) (node (node (node (lf 1409392645) (lf 117657408552976) (lf 1409392645) (lf 1409392645)) (lf 29139809902597) (lf 57729796874311) (lf 128108608430249)) (node (node (lf 774704907479523460) (lf 12080021539) (lf 774704907479523460) (lf 774704907479523460)) (lf 15906250925) (lf 14966989007) (lf 991317)) (node (node (lf 117108525670533) (lf 136351656640566) (lf 117108525670533) (lf 117108525670533)) (lf 846776247694688404) (lf 122609976631495) (lf 3522841)) (node (lf 981871590655615122) (lf 4228309039) (lf 1008928926708973726) (lf 3539285))) (node (node (node (lf 2617434119) (lf 13087473688) (lf 2617434119) (lf 2617434119)) (lf 56628540137479) (lf 128106595131529) (lf 1941613)) (node (node (lf 10035389090457605750796) (lf 1335396) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 12819243183) (lf 62128917192777) (lf 15906611389)) (node (node (lf 47832446984211) (lf 16107724912) (lf 47832446984211) (lf 47832446984211)) (lf 12282306713) (lf 14967070875) (lf 3195179)) (node (lf 103914654638229) (lf 565315) (lf 1153045214564941984) (lf 3514795))) (node (node (node (lf 40134925950983) (lf 100066027552796) (lf 40134925950983) (lf 40134925950983)) (lf 26940786663433) (lf 1925339) (lf 7584210991)) (node (node (lf 12013707411) (lf 117659019165736) (lf 12013707411) (lf 12013707411)) (lf 3288702993) (lf 132506252353737) (lf 141303889133792)) (node (node (lf 118209782145171) (lf 14227955796) (lf 118209782145171) (lf 118209782145171)) (lf 1414164371881811994) (lf 14832853149) (lf 3391803)) (node (lf 122606352326807) (lf 117111747322053) (lf 131407143297191) (lf 3441009)))) (node (node (node (node (lf 1204357) (lf 83572547584016) (lf 1204357) (lf 1204357)) (lf 1008894837821505688) (lf 113812943986823) (lf 66527500738633)) (node (node (lf 110511187435657) (lf 109961766567966) (lf 110511187435657) (lf 110511187435657)) (lf 1532079) (lf 1695823) (lf 9445818464107210014928)) (node (node (lf 99516071190675) (lf 136351522422836) (lf 99516071190675) (lf 99516071190675)) (lf 12148170899) (lf 120960574963908) (lf 3293455)) (node (node (lf 10805780629) (lf 16107044964) (lf 10805780629) (lf 10805780629)) (lf 851282596235411612) (lf 6376087639) (lf 3490121))) (node (node (node (lf 10000343173) (lf 9664552976) (lf 10000343173) (lf 10000343173)) (lf 88255274378863047984037892) (lf 57729796874249) (lf 136904835670185)) (node (node (lf 9961593105863934074886) (lf 1597475) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 12684992653) (lf 13893165199) (lf 696373)) (node (node (lf 7822122132367603810436) (lf 14228676692) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 170428463505446) (lf 122060220809366) (lf 3522847)) (node (lf 1286173) (lf 105015844192430) (lf 1843297) (lf 3490135))) (node (node (node (lf 10134560903) (lf 123155503644696) (lf 10134560903) (lf 10134560903)) (lf 127005875314855) (lf 1044949476249747592) (lf 13429734148749316948012)) (node (node (lf 6493974569610265067656) (lf 1335403) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 16040452263) (lf 101553901283135817486237712) (lf 137454792966332)) (node (node (lf 84023517546408279781031942) (lf 117661166649416) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 16711590057) (lf 1810525) (lf 3326251)) (node (lf 8117414157133615939732) (lf 1728707) (lf 1053968771877191842) (lf 3359079))) (node (node (node (lf 40134925950981) (lf 116558702215196) (lf 40134925950981) (lf 40134925950981)) (lf 10920940892388331929636) (lf 6241787981) (lf 132507192058063)) (node (node (lf 14161240211) (lf 11275165736) (lf 14161240211) (lf 14161240211)) (lf 62125695639569) (lf 8855446076609906966728) (lf 3219847)) (node (node (lf 118209782145159) (lf 123159664394326) (lf 118209782145159) (lf 118209782145159)) (lf 12550824091) (lf 15101305037) (lf 3408193)) (node (lf 7010483411371519295630) (lf 918844288368394372) (lf 1071984270166769830) (lf 3252619)))) (node (node (node (node (lf 1335431) (lf 10939924496) (lf 1335431) (lf 1335431)) (lf 319523) (lf 127008023109831) (lf 66528037642281)) (node (node (lf 7379454317793297612932) (lf 10604019742) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 1053944579064430754) (lf 5436465167) (lf 2056419)) (node (node (lf 117110136283283) (lf 116560447045686) (lf 117110136283283) (lf 117110136283283)) (lf 1482805) (lf 120960574849172) (lf 3277077)) (node (node (lf 17044376608787) (lf 131956831289446) (lf 17044376608787) (lf 17044376608787)) (lf 516155) (lf 123710025195735) (lf 3244363))) (node (node (node (lf 11074117765) (lf 85772107743256) (lf 11074117765) (lf 11074117765)) (lf 774711505958748292) (lf 12101532526851584983048) (lf 1117024664621220008)) (node (node (lf 96217938927759) (lf 13423108168) (lf 96217938927759) (lf 96217938927759)) (lf 1433647) (lf 1712209) (lf 17181909224)) (node (node (lf 47830433718291) (lf 15033983072) (lf 47830433718291) (lf 47830433718291)) (lf 1396149973036613654) (lf 6376104027) (lf 3326247)) (node (lf 33537050976269) (lf 4228358193) (lf 193520556818524) (lf 3277149))) (node (node (node (lf 11208417415) (lf 15771828248) (lf 11208417415) (lf 11208417415)) (lf 127005338427527) (lf 1695949) (lf 132507057627309)) (node (node (lf 7674638256168252850312) (lf 16643981347) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 8781505959783715618958) (lf 132506252353743) (lf 25636487230)) (node (node (lf 87421443301511) (lf 13422649416) (lf 87421443301511) (lf 87421443301511)) (lf 136351657132200) (lf 53332555767837) (lf 3506485)) (node (lf 1302559) (lf 55530505183301) (lf 61029808136231) (lf 3539303))) (node (node (node (lf 40134926082057) (lf 126454307012636) (lf 40134926082057) (lf 40134926082057)) (lf 11342766245) (lf 7315628109) (lf 1080995317913600174)) (node (node (lf 29138736029715) (lf 100067638165556) (lf 29138736029715) (lf 29138736029715)) (lf 132503030849705) (lf 14698586323) (lf 3293443)) (node (node (lf 7896026205551489900678) (lf 15772336214) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 4094124085) (lf 121510330736797) (lf 3522881)) (node (lf 8191210140077751713934) (lf 47834058006599) (lf 66527500755045) (lf 3473785)))) (node (node (node (node (lf 873787397950718084) (lf 9664225296) (lf 873787397950718084) (lf 873787397950718084)) (lf 1859747) (lf 7896134315035445444742) (lf 132506789404873)) (node (node (lf 86321394720901) (lf 131951999451166) (lf 86321394720901) (lf 86321394720901)) (lf 4094009381) (lf 7449862223) (lf 1859763)) (node (node (lf 99516071190661) (lf 126456051843126) (lf 99516071190661) (lf 99516071190661)) (lf 12148170901) (lf 188022797295638) (lf 3408153)) (node (node (lf 102815008792731) (lf 16643981419) (lf 102815008792731) (lf 102815008792731)) (lf 516143) (lf 123710025097375) (lf 3490125))) (node (node (node (lf 13221798021) (lf 92369177608216) (lf 13221798021) (lf 13221798021)) (lf 30239321546759) (lf 128106595147973) (lf 1941739)) (node (node (lf 927837190414786694) (lf 14362632278) (lf 927837190414786694) (lf 927837190414786694)) (lf 7449468967) (lf 53331750395977) (lf 17249034429)) (node (node (lf 30238247673863) (lf 15436636262) (lf 30238247673863) (lf 30238247673863)) (lf 855784546461073558) (lf 16846135515) (lf 3457321)) (node (lf 88521223397525) (lf 175926021685296) (lf 141302345490593) (lf 3408225))) (node (node (node (lf 1122313) (lf 10469269532) (lf 1122313) (lf 1122313)) (lf 8486285992611741450374) (lf 1695939) (lf 7584211047)) (node (node (lf 1812111379) (lf 11274838056) (lf 1812111379) (lf 1812111379)) (lf 3288719377) (lf 114912724066449) (lf 17249018097)) (node (node (lf 118207768879239) (lf 117661971955796) (lf 118207768879239) (lf 118207768879239)) (lf 1531963) (lf 15101305051) (lf 3424567)) (node (lf 88521357615255) (lf 55530236715013) (lf 128108608643271) (lf 3285391))) (node (node (node (lf 110510650499207) (lf 136349911810076) (lf 110510650499207) (lf 110510650499207)) (lf 8560081976655523119240) (lf 15906513101) (lf 62129454063665)) (node (node (lf 46731190542357) (lf 116560312827956) (lf 46731190542357) (lf 46731190542357)) (lf 132503030833297) (lf 14698569875) (lf 3449251)) (node (node (lf 153933305790484) (lf 126458870415456) (lf 153933305790484) (lf 153933305790484)) (lf 4094009373) (lf 6510338139) (lf 3211591)) (node (lf 88521357598865) (lf 56629748359175) (lf 62129454243913) (lf 3219847))))) (node (node (node (node (node (lf 155655) (lf 3473791) (lf 155655) (lf 155655)) (lf 123705863938193) (lf 98531217821735768159698950) (lf 66528037642341)) (node (node (lf 110511187370117) (lf 100066161770526) (lf 110511187370117) (lf 110511187370117)) (lf 1532077) (lf 14832738445) (lf 132507192107241)) (node (node (lf 83417800140907063963435012) (lf 12080472116) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1080961228892078224) (lf 1531274456545656852) (lf 3178761)) (node (node (lf 10805780631) (lf 15435874404) (lf 10805780631) (lf 10805780631)) (lf 12685058221) (lf 6510338127) (lf 3408201))) (node (node (node (lf 2483200005) (lf 123154966773776) (lf 2483200005) (lf 2483200005)) (lf 55528894308389) (lf 44535120453641) (lf 136905372803273)) (node (node (lf 918820095555379332) (lf 12080930868) (lf 918820095555379332) (lf 918820095555379332)) (lf 12684992677) (lf 16040730831) (lf 991285)) (node (node (lf 117110136348821) (lf 13422362691) (lf 117110136348821) (lf 117110136348821)) (lf 1499191) (lf 118211661586583) (lf 3391773)) (node (lf 981886983952629915) (lf 4228309023) (lf 1008928926708908190) (lf 3359063))) (node (node (node (lf 4764917767) (lf 109961363914776) (lf 4764917767) (lf 4764917767)) (lf 88859811084653856798556166) (lf 1044949476249747652) (lf 62129722662989)) (node (node (lf 10035389090457605750792) (lf 15435874339) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 16040468655) (lf 53331750363153) (lf 140754267504860)) (node (node (lf 30238650327047) (lf 16643981379) (lf 30238650327047) (lf 30238650327047)) (lf 16711606441) (lf 14698569883) (lf 3244331)) (node (lf 103914654638221) (lf 581699) (lf 9445746397716005126304) (lf 3539297))) (node (node (node (lf 13745036271621) (lf 10469531676) (lf 13745036271621) (lf 13745036271621)) (lf 57727649128487) (lf 1053962173398220994) (lf 7449927759)) (node (node (lf 14161191059) (lf 123156577386536) (lf 14161191059) (lf 14161191059)) (lf 7583703085) (lf 123709085524113) (lf 3162371)) (node (node (lf 100615985488007) (lf 15772319828) (lf 100615985488007) (lf 100615985488007)) (lf 12819341499) (lf 123709890928845) (lf 3277117)) (node (lf 122608365609119) (lf 112713432342661) (lf 1071984270166999238) (lf 3457393)))) (node (node (node (node (lf 1335429) (lf 85771570872336) (lf 1335429) (lf 1335429)) (lf 1008894837687255184) (lf 127008023060679) (lf 66527500738601)) (node (node (lf 110512261177481) (lf 116558836432926) (lf 110512261177481) (lf 110512261177481)) (lf 1925295) (lf 5436465223) (lf 9445818464107209818288)) (node (node (lf 117108257235091) (lf 12214362166) (lf 117108257235091) (lf 117108257235091)) (lf 12550856883) (lf 120960574963860) (lf 3457297)) (node (node (lf 10805780617) (lf 16643981412) (lf 10805780617) (lf 10805780617)) (lf 1564735) (lf 6376087583) (lf 3539273))) (node (node (node (lf 11074084997) (lf 15771762704) (lf 11074084997) (lf 11074084997)) (lf 88255274414894044026257412) (lf 12101532530700077023300) (lf 1117024664621465768)) (node (node (lf 9961593105864873598982) (lf 1335363) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 15906349229) (lf 16040845519) (lf 2039929)) (node (node (lf 1237015) (lf 14362001475) (lf 1237015) (lf 1237015)) (lf 170428463505430) (lf 118211594469526) (lf 3178789)) (node (lf 33537051025429) (lf 105015844192414) (lf 53332690051153) (lf 3539287))) (node (node (node (lf 11208302727) (lf 10201366552) (lf 11208302727) (lf 11208302727)) (lf 127004935774343) (lf 1044949476249731208) (lf 13429720636300764741676)) (node (node (lf 7674566190327676371080) (lf 1925283) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12819226767) (lf 123709085573321) (lf 140753327849660)) (node (node (lf 87421443301523) (lf 123158724870216) (lf 87421443301523) (lf 87421443301523)) (lf 16711590041) (lf 53332555817045) (lf 3178801)) (node (lf 8117414157133615939724) (lf 1859779) (lf 59930162274341) (lf 3424615))) (node (node (node (lf 22541666230281) (lf 117658213859356) (lf 22541666230281) (lf 22541666230281)) (lf 10920940888539839889416) (lf 7315529805) (lf 132507192058031)) (node (node (lf 7748434236364146507923) (lf 15771959336) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 7583703057) (lf 8855378520966094717072) (lf 3227907)) (node (node (lf 6715326495144419672198) (lf 14362116182) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 16845856923) (lf 123709890863261) (lf 3440961)) (node (lf 8191075032088930599054) (lf 954873085387358340) (lf 1071983720075411622) (lf 3375481)))) (node (node (node (node (lf 1597575) (lf 92368640737296) (lf 1597575) (lf 1597575)) (lf 1351843) (lf 118211393151111) (lf 62129453998121)) (node (node (lf 1155085) (lf 126454441230366) (lf 1155085) (lf 1155085)) (lf 1417261) (lf 6375989319) (lf 2056403)) (node (node (lf 86321931657349) (lf 117659958689846) (lf 86321931657349) (lf 86321931657349)) (lf 33538661720085) (lf 1761367) (lf 3211543)) (node (node (lf 32437673631771) (lf 136354877866086) (lf 32437673631771) (lf 32437673631771)) (lf 4228309039) (lf 123710025195679) (lf 3260747))) (node (node (node (lf 13221601413) (lf 86871619387416) (lf 13221601413) (lf 13221601413)) (lf 1368103) (lf 12101532530700077023240) (lf 1925227)) (node (node (lf 113810124972175) (lf 14227767331) (lf 113810124972175) (lf 113810124972175)) (lf 3288719399) (lf 53331750412361) (lf 2056411)) (node (node (lf 17044108140551) (lf 819267) (lf 17044108140551) (lf 17044108140551)) (lf 12282388647) (lf 6241869851) (lf 3375401)) (node (lf 51131384569877) (lf 175926021685296) (lf 1585320401457348688) (lf 3293533))) (node (node (node (lf 13355901063) (lf 131951596797976) (lf 13355901063) (lf 13355901063)) (lf 127005875298439) (lf 1679555) (lf 15906480301)) (node (node (lf 7674638256168252833928) (lf 16644333688) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1450033) (lf 123709085573265) (lf 25636356158)) (node (node (lf 100615985504407) (lf 15772221512) (lf 100615985504407) (lf 100615985504407)) (lf 136351657132184) (lf 53332555702301) (lf 3522869)) (node (lf 10551960982613777399830) (lf 42336097181701) (lf 1612349146718330950) (lf 3309933))) (node (node (node (lf 79791760605864921497911300) (lf 10469859356) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 11879653543) (lf 100344827939109294114897932) (lf 1076488969238724782)) (node (node (lf 46730922074131) (lf 12080144436) (lf 46730922074131) (lf 46730922074131)) (lf 132503030849681) (lf 14295916691) (lf 3326211)) (node (node (lf 1253401) (lf 131955757547606) (lf 1253401) (lf 1253401)) (lf 4094124061) (lf 14832803997) (lf 3547567)) (node (lf 88521357631641) (lf 56630151028807) (lf 57731273498697) (lf 3506553)))) (node (node (node (node (lf 1089541) (lf 13087408144) (lf 1089541) (lf 1089541)) (lf 1351717) (lf 8486430125394151096454) (lf 132506789404841)) (node (node (lf 112709673787525) (lf 136350046027806) (lf 112709673787525) (lf 112709673787525)) (lf 7315365933) (lf 6375989263) (lf 1728691)) (node (node (lf 117108257235077) (lf 12214689846) (lf 117108257235077) (lf 117108257235077)) (lf 12685058213) (lf 188022327394326) (lf 3424537)) (node (node (lf 120407194837147) (lf 16644923512) (lf 120407194837147) (lf 120407194837147)) (lf 516127) (lf 122610245099679) (lf 3359055))) (node (node (node (lf 7231862348606289805445) (lf 98966247473176) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 56628540153895) (lf 110514274869385) (lf 1958123)) (node (node (lf 927837191354310790) (lf 15033172003) (lf 927837191354310790) (lf 927837191354310790)) (lf 4228243471) (lf 62127843418185) (lf 16846266589)) (node (node (lf 47830433718279) (lf 1925187) (lf 47830433718279) (lf 47830433718279)) (lf 12282405033) (lf 14832853147) (lf 3506473)) (node (lf 103914654638235) (lf 21475344432) (lf 141302345375905) (lf 3440993))) (node (node (node (lf 13745036271623) (lf 10940022812) (lf 13745036271623) (lf 13745036271623)) (lf 8486322021408760414342) (lf 1794255) (lf 62129856897103)) (node (node (lf 1812127763) (lf 13087604776) (lf 1812127763) (lf 1812127763)) (lf 7583703087) (lf 132506252353741) (lf 17249018081)) (node (node (lf 118209782161559) (lf 123159530176596) (lf 118209782161559) (lf 118209782161559)) (lf 4228358203) (lf 123709890977949) (lf 3473719)) (node (lf 105014166282395) (lf 55531042021381) (lf 131407277777095) (lf 3309935))) (node (node (node (lf 110511187370119) (lf 10603487262) (lf 110511187370119) (lf 110511187370119)) (lf 385069) (lf 14027432077) (lf 13577312605488510992464)) (node (node (lf 29138736029701) (lf 117659824472116) (lf 29138736029701) (lf 29138736029701)) (lf 132503030800529) (lf 1744981) (lf 3482023)) (node (node (lf 1261021641035644936) (lf 15033262176) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 33538661785629) (lf 53332690034719) (lf 3227975)) (node (lf 123705863954585) (lf 56630687948871) (lf 62129454243881) (lf 3416479))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3506559) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 123705863905425) (lf 118211393167559) (lf 62129454227529)) (node (node (lf 110512261111941) (lf 10603749406) (lf 110512261111941) (lf 110512261111941)) (lf 1925293) (lf 15906480269) (lf 132507057856721)) (node (node (lf 83418980840616371454885892) (lf 15772057652) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 12282405043) (lf 121510330785989) (lf 3178765)) (node (node (lf 10268893321) (lf 876644) (lf 10268893321) (lf 10268893321)) (lf 12685058205) (lf 53332689936415) (lf 3424585))) (node (node (node (lf 4630683653) (lf 9664495632) (lf 4630683653) (lf 4630683653)) (lf 55528088969221) (lf 57729259986953) (lf 136905372803241)) (node (node (lf 918828892453707908) (lf 12214255651) (lf 918828892453707908) (lf 918828892453707908)) (lf 11611185293) (lf 14966972615) (lf 827477)) (node (node (lf 117110136283269) (lf 13423370312) (lf 117110136283269) (lf 117110136283269)) (lf 34638307581975) (lf 122609976533143) (lf 3522845)) (node (lf 981886983818403986) (lf 105015911309471) (lf 1008928926440472734) (lf 3424599))) (node (node (node (lf 4765048839) (lf 116558433779736) (lf 4765048839) (lf 4765048839)) (lf 88859811120685952352403462) (lf 936859236700815496) (lf 62129722662957)) (node (node (lf 10035389090457605734408) (lf 15436374118) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 12819226791) (lf 62127843385361) (lf 140754267504828)) (node (node (lf 47832447049751) (lf 16644595832) (lf 47832447049751) (lf 47832447049751)) (lf 16711606425) (lf 16846119067) (lf 3260715)) (node (lf 121506572181645) (lf 1614019) (lf 1153045214564843680) (lf 3391845))) (node (node (node (lf 22541666164741) (lf 13087506460) (lf 22541666164741) (lf 22541666164741)) (lf 26940786647049) (lf 1679437) (lf 7449927727)) (node (node (lf 10403111059) (lf 11275108392) (lf 10403111059) (lf 10403111059)) (lf 3288670225) (lf 132505178546321) (lf 3187075)) (node (node (lf 118208171532423) (lf 131955623329876) (lf 118208171532423) (lf 118208171532423)) (lf 12685107355) (lf 15101305045) (lf 3350935)) (node (lf 87421577519247) (lf 117111478853765) (lf 1071984270166999206) (lf 3482023)))) (node (node (node (node (lf 1597573) (lf 86871082516496) (lf 1597573) (lf 1597573)) (lf 1335331) (lf 118210990497927) (lf 57731139051561)) (node (node (lf 110512261243017) (lf 117658348077086) (lf 110512261243017) (lf 110512261243017)) (lf 1532067) (lf 6376005711) (lf 9445818464106941382832)) (node (node (lf 99516339626131) (lf 13087719478) (lf 99516339626131) (lf 99516339626131)) (lf 12282388627) (lf 117112082825364) (lf 3522833)) (node (node (lf 720660063086346376) (lf 15435915366) (lf 720660063086346376) (lf 720660063086346376)) (lf 4228341815) (lf 6376054863) (lf 3162443))) (node (node (node (lf 13221568645) (lf 131951059927056) (lf 13221568645) (lf 13221568645)) (lf 99517413499013) (lf 12101424440460528091144) (lf 1080992019110232232)) (node (node (lf 87420906365063) (lf 1597603) (lf 87420906365063) (lf 87420906365063)) (lf 15906218125) (lf 14966972559) (lf 25233924200)) (node (node (lf 17044108140563) (lf 14362894422) (lf 17044108140563) (lf 17044108140563)) (lf 170427993604118) (lf 122060220711062) (lf 3211559)) (node (lf 51129237069845) (lf 105015844126878) (lf 1585320401457348688) (lf 3359067))) (node (node (node (lf 13355786375) (lf 126454038577176) (lf 13355786375) (lf 13355786375)) (lf 100617059360903) (lf 647245) (lf 16175177933)) (node (node (lf 7674638247921714299016) (lf 16107044899) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 16040583343) (lf 132505178595529) (lf 7449862207)) (node (node (lf 100615582834835) (lf 13422592072) (lf 100615582834835) (lf 100615582834835)) (lf 16711491737) (lf 53332555816989) (lf 3211569)) (node (lf 8117414155484147122316) (lf 1613893) (lf 13134568226422339960868) (lf 3457383))) (node (node (node (lf 40133852274697) (lf 123155772080156) (lf 40133852274697) (lf 40133852274697)) (lf 10920940892388331929608) (lf 6241755205) (lf 132507191861423)) (node (node (lf 1220629) (lf 131952670539816) (lf 1220629) (lf 1220629)) (lf 91882494582086001678942224) (lf 8855446076609906966672) (lf 3252619)) (node (node (lf 7895918115861830975622) (lf 126458199326806) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 9224227824150620029082) (lf 15101304989) (lf 3473729)) (node (lf 8191210140627843104918) (lf 954875284410613892) (lf 1908841) (lf 3424633)))) (node (node (node (node (lf 1335443) (lf 98965710602256) (lf 1335443) (lf 1335443)) (lf 1368227) (lf 127007486173319) (lf 66527500509225)) (node (node (lf 42333143965709) (lf 10604077086) (lf 42333143965709) (lf 42333143965709)) (lf 3288703013) (lf 7449731143) (lf 2056371)) (node (node (lf 99516339658901) (lf 123157516910646) (lf 99516339658901) (lf 99516339658901)) (lf 1387141674136010772) (lf 52232641372183) (lf 3277079)) (node (node (lf 50029725442067) (lf 16107044971) (lf 50029725442067) (lf 50029725442067)) (lf 4228309023) (lf 123710025162959) (lf 3293515))) (node (node (node (lf 11074183301) (lf 10200834072) (lf 11074183301) (lf 11074183301)) (lf 30239724216359) (lf 12101532530700077006856) (lf 893035)) (node (node (lf 96217938911367) (lf 14228414548) (lf 96217938911367) (lf 96217938911367)) (lf 4228259887) (lf 62127843434569) (lf 2056379)) (node (node (lf 30238650343447) (lf 1597540) (lf 30238650343447) (lf 30238650343447)) (lf 12819292327) (lf 1558297154291458074) (lf 3408169)) (node (lf 10478020865789331144716) (lf 175926021685296) (lf 193520556818512) (lf 3318163))) (node (node (node (lf 13356032135) (lf 136349643374616) (lf 13356032135) (lf 13356032135)) (lf 6715398561535624495238) (lf 1794253) (lf 1080994218401956012)) (node (node (lf 1204243) (lf 98967321215016) (lf 1204243) (lf 1204243)) (lf 3288719401) (lf 132505178595473) (lf 210014103650366)) (node (node (lf 118208171548823) (lf 131954818023496) (lf 118208171548823) (lf 118208171548823)) (lf 136351657033880) (lf 12839352759550854397980) (lf 3359031)) (node (lf 10551960982613777399822) (lf 55531042054213) (lf 1612349146718330918) (lf 3342701))) (node (node (node (lf 84122371432583) (lf 15771861020) (lf 84122371432583) (lf 84122371432583)) (lf 11342766217) (lf 14027432133) (lf 1974385)) (node (node (lf 15944596496389) (lf 13087703092) (lf 15944596496389) (lf 15944596496389)) (lf 97318390276241) (lf 14698602707) (lf 3350935)) (node (node (lf 13745439023113) (lf 136353804124246) (lf 13745439023113) (lf 13745439023113)) (lf 4094074925) (lf 14832738461) (lf 3178821)) (node (lf 88521357631633) (lf 56630687899719) (lf 57731273498665) (lf 3539321)))) (node (node (node (node (lf 1409359877) (lf 109960827043856) (lf 1409359877) (lf 1409359877)) (lf 29140078370853) (lf 8486466157489704943750) (lf 136904835915977)) (node (node (lf 95118293082253) (lf 11274616867) (lf 95118293082253) (lf 95118293082253)) (lf 12685025453) (lf 100949364644900102929432590) (lf 137454121795762)) (node (node (lf 117110136316053) (lf 15772074038) (lf 117110136316053) (lf 117110136316053)) (lf 12685058197) (lf 1540282755446259734) (lf 3473689)) (node (node (lf 120407060603027) (lf 136355548954736) (lf 120407060603027) (lf 120407060603027)) (lf 4228341815) (lf 122609976598687) (lf 3178833))) (node (node (node (lf 1105927) (lf 100065759117336) (lf 1105927) (lf 1105927)) (lf 56627600613383) (lf 128107132035271) (lf 1925347)) (node (node (lf 1187857) (lf 15033720928) (lf 1187857) (lf 1187857)) (lf 7449600047) (lf 44535388905489) (lf 17248919741)) (node (node (lf 47832447000599) (lf 1597547) (lf 47832447000599) (lf 47832447000599)) (lf 12282405017) (lf 14967070931) (lf 3522857)) (node (lf 86322065875085) (lf 21475328048) (lf 1153045214564942032) (lf 3473761))) (node (node (node (lf 22541666164743) (lf 92369446043676) (lf 22541666164743) (lf 22541666164743)) (lf 1384489) (lf 1925327) (lf 62129856897071)) (node (node (lf 10134659219) (lf 109962437656616) (lf 10134659219) (lf 10134659219)) (lf 3288703017) (lf 123709085556881) (lf 17248952545)) (node (node (lf 100615985488019) (lf 14227898452) (lf 100615985488019) (lf 100615985488019)) (lf 4094124059) (lf 14832853205) (lf 3506487)) (node (lf 88521357582479) (lf 97926090784102505085681668) (lf 128108608413863) (lf 3342703))) (node (node (node (lf 110512261111943) (lf 10940039198) (lf 110512261111943) (lf 110512261111943)) (lf 10994736881380318609442) (lf 14832738501) (lf 13577312605488510992432)) (node (node (lf 46730922074117) (lf 123157382692916) (lf 46730922074117) (lf 46730922074117)) (lf 797232803100295312) (lf 51132995510293) (lf 3514795)) (node (node (lf 153933305790472) (lf 15772418144) (lf 153933305790472) (lf 153933305790472)) (lf 11658617006051033448476) (lf 53332690001999) (lf 3293511)) (node (lf 123705863954577) (lf 56630687883271) (lf 66527500755017) (lf 3359103))))) (node (node (node (node (node (lf 1106053) (lf 3539327) (lf 1106053) (lf 1106053)) (lf 725166411895472272) (lf 127007486189767) (lf 62129454227497)) (node (node (lf 92919001391241) (lf 13087522846) (lf 92919001391241) (lf 92919001391241)) (lf 1433763) (lf 8707854109071898083468) (lf 132507057856689)) (node (node (lf 86321931657363) (lf 131953475846196) (lf 86321931657363) (lf 86321931657363)) (lf 12550840499) (lf 121510330671253) (lf 3211535)) (node (node (lf 88520954912905) (lf 1925220) (lf 88520954912905) (lf 88520954912905)) (lf 12684992669) (lf 6510338079) (lf 3457353))) (node (node (node (lf 9463472261) (lf 126453501706256) (lf 9463472261) (lf 9463472261)) (lf 55528894341157) (lf 57729796874309) (lf 132506789159081)) (node (node (lf 1171471) (lf 12215148598) (lf 1171471) (lf 1171471)) (lf 15906218149) (lf 16040714439) (lf 827445)) (node (node (lf 6641530511650192507012) (lf 14227767363) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1396149973036613654) (lf 122060220809414) (lf 3359007)) (node (lf 981886983952621714) (lf 105015642808479) (lf 1004422578034032798) (lf 3473751))) (node (node (node (lf 9597689991) (lf 117657945423896) (lf 9597689991) (lf 9597689991)) (lf 127005338443943) (lf 1044945627757707400) (lf 62129722466349)) (node (node (lf 97317584773257) (lf 1925155) (lf 97317584773257) (lf 97317584773257)) (lf 11745419407) (lf 62128917192721) (lf 140754267373756)) (node (node (lf 47832446984199) (lf 116561655005256) (lf 47832446984199) (lf 47832446984199)) (lf 12148088985) (lf 9224371956933029675162) (lf 3309867)) (node (lf 8117288054694580748428) (lf 1630403) (lf 1153045214430625952) (lf 3539301))) (node (node (node (lf 40133852209157) (lf 109961632350236) (lf 40133852209157) (lf 40133852209157)) (lf 10920688686960707141640) (lf 5436448837) (lf 110620845065368920025317422)) (node (node (lf 12013723795) (lf 126455112319016) (lf 12013723795) (lf 12013723795)) (lf 7583703081) (lf 132506252353681) (lf 3195139)) (node (node (lf 118209782210711) (lf 136353669906516) (lf 118209782210711) (lf 118209782210711)) (lf 12819325083) (lf 123709890928797) (lf 3375425)) (node (lf 122606218076311) (lf 117111747289221) (lf 1044962122311188646) (lf 3539313)))) (node (node (node (node (lf 1204359) (lf 9663963152) (lf 1204359) (lf 1204359)) (lf 303139) (lf 127007083520135) (lf 66528037642313)) (node (node (lf 6198790635083801870468) (lf 123155906297886) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1925307) (lf 7449747535) (lf 9445818463007429755056)) (node (node (lf 117108525670547) (lf 109963377180726) (lf 117108525670547) (lf 117108525670547)) (lf 6863008549520194945170) (lf 990909030104334484) (lf 3178773)) (node (node (lf 1269787) (lf 15772467302) (lf 1269787) (lf 1269787)) (lf 4228341791) (lf 6376054815) (lf 3195211))) (node (node (node (lf 10000375941) (lf 136349106503696) (lf 10000375941) (lf 10000375941)) (lf 810742502202319010) (lf 99135754491495030974873608) (lf 1117020816129196200)) (node (node (lf 96216999387271) (lf 13422362659) (lf 96216999387271) (lf 96216999387271)) (lf 8707709976289488437388) (lf 16040714383) (lf 17249018089)) (node (node (lf 30238247673875) (lf 15033172035) (lf 30238247673875) (lf 30238247673875)) (lf 1396149973036613654) (lf 999917328870719638) (lf 3309863)) (node (lf 51131384569883) (lf 105015575691422) (lf 1585320401457348688) (lf 3178845))) (node (node (node (lf 13355835527) (lf 10201423896) (lf 13355835527) (lf 13355835527)) (lf 127005875364007) (lf 12175328519692063703106) (lf 16175177901)) (node (node (lf 7674638256168252850316) (lf 16107462768) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 16040452239) (lf 114912858284177) (lf 25636487262)) (node (node (lf 118207768879251) (lf 126457259802696) (lf 118207768879251) (lf 118207768879251)) (lf 100067639099544) (lf 53332555767885) (lf 3391797)) (node (lf 8117414157133615890572) (lf 46734412161093) (lf 1892455) (lf 3506535))) (node (node (node (lf 40134926016521) (lf 10469802012) (lf 40134926016521) (lf 40134926016521)) (lf 10920940892388331913224) (lf 7315497029) (lf 131407143362735)) (node (node (lf 15944596496403) (lf 136350717116456) (lf 15944596496403) (lf 15944596496403)) (lf 97318524493969) (lf 14430150867) (lf 3260675)) (node (node (lf 7896026205551489900690) (lf 14362173526) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 1548349) (lf 14832804045) (lf 3506497)) (node (lf 8191210140627843072142) (lf 1630279) (lf 62129454243941) (lf 3449251)))) (node (node (node (node (lf 1597587) (lf 100065222246416) (lf 1597587) (lf 1597587)) (lf 1466531) (lf 127008023044231) (lf 136905372803303)) (node (node (lf 9887797121270329483268) (lf 15771877406) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 4094042157) (lf 5302181903) (lf 1859795)) (node (node (lf 117108525703317) (lf 12214632502) (lf 117108525703317) (lf 117108525703317)) (lf 12685058227) (lf 188022797295686) (lf 3375385)) (node (node (lf 87421711769747) (lf 16108052592) (lf 87421711769747) (lf 87421711769747)) (lf 516151) (lf 123710025162911) (lf 3342667))) (node (node (node (lf 13221666949) (lf 10939990040) (lf 13221666949) (lf 13221666949)) (lf 56628003282983) (lf 114912455614661) (lf 909419)) (node (node (lf 113811198828687) (lf 14362001443) (lf 113811198828687) (lf 113811198828687)) (lf 7449485359) (lf 62128917192783) (lf 17249034461)) (node (node (lf 47830836387863) (lf 15435874371) (lf 47830836387863) (lf 47830836387863)) (lf 12282290327) (lf 14967087323) (lf 3424553)) (node (lf 10478164998020038606868) (lf 21475344444) (lf 193520556802128) (lf 3375457))) (node (node (node (lf 7305658333200028598407) (lf 86871887822876) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 8486322024707362447522) (lf 1925325) (lf 1957999)) (node (node (lf 1543675923) (lf 100066832859176) (lf 1543675923) (lf 1543675923)) (lf 62125695688745) (lf 123709085556937) (lf 210014103650366)) (node (node (lf 100615582834823) (lf 136352864600136) (lf 100615582834823) (lf 100615582834823)) (lf 136351522816152) (lf 123709890978005) (lf 3408183)) (node (lf 10551960982613777367054) (lf 46734143692805) (lf 1612345848116068390) (lf 3244399))) (node (node (node (lf 92918464454791) (lf 131951865233436) (lf 92918464454791) (lf 92918464454791)) (lf 15637815465) (lf 14832771277) (lf 62129856716849)) (node (node (lf 29139004497941) (lf 109963242962996) (lf 29139004497941) (lf 29139004497941)) (lf 132503030833321) (lf 14430134419) (lf 3416479)) (node (node (lf 1261021641035644936) (lf 15033204832) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 4094074909) (lf 1826911) (lf 3342661)) (node (lf 123705863954589) (lf 47833655336967) (lf 66528037642343) (lf 3187075)))) (node (node (node (node (lf 2483101701) (lf 116557896908816) (lf 2483101701) (lf 2483101701)) (lf 55528357437477) (lf 1646665) (lf 136904835915945)) (node (node (lf 112710479126669) (lf 11275624488) (lf 112710479126669) (lf 112710479126669)) (lf 11879686285) (lf 14027448519) (lf 991333)) (node (node (lf 99516339626117) (lf 131953610063926) (lf 99516339626117) (lf 99516339626117)) (lf 12148056213) (lf 1540282755446259734) (lf 3490073)) (node (lf 837756402579759250) (lf 4228341791) (lf 1008928926708973774) (lf 3391829))) (node (node (node (lf 1543577607) (lf 10201096216) (lf 1543577607) (lf 1543577607)) (lf 56628540203047) (lf 128107132035269) (lf 2056427)) (node (node (lf 10035389073414974177288) (lf 819235) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 11879702695) (lf 62128917192781) (lf 17248788669)) (node (node (lf 30238650327059) (lf 16107044931) (lf 30238650327059) (lf 30238650327059)) (lf 16711606453) (lf 16846151899) (lf 3162411)) (node (lf 103914386186381) (lf 1597507) (lf 1013431976714698912) (lf 3490145))) (node (node (node (lf 40133852209159) (lf 98966515908636) (lf 40133852209159) (lf 40133852209159)) (lf 26940786663461) (lf 1794243) (lf 7584211023)) (node (node (lf 10403094675) (lf 116559507521576) (lf 10403094675) (lf 10403094675)) (lf 62125695672361) (lf 132505178579089) (lf 141303956250849)) (node (node (lf 118208171532435) (lf 126458065109076) (lf 118208171532435) (lf 118208171532435)) (lf 4228341787) (lf 121510733455517) (lf 3522871)) (node (lf 105014166282391) (lf 97926681115943859833552900) (lf 127008828350631) (lf 3375473))) (node (node (node (lf 84122371432581) (lf 92369580261406) (lf 84122371432581) (lf 84122371432581)) (lf 1433773) (lf 15906480325) (lf 13577312605488242360368)) (node (node (lf 46732801155093) (lf 12080414772) (lf 46732801155093) (lf 46732801155093)) (lf 1080961229026328744) (lf 6241820693) (lf 3547567)) (node (node (lf 153933305774088) (lf 131956428636256) (lf 153933305774088) (lf 153933305774088)) (lf 12685107381) (lf 6510338135) (lf 3342663)) (node (lf 88521223381137) (lf 98530627489893313900199942) (lf 66527500754985) (lf 3383707))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x145a4cfc395076d 0x1fbc3dd49a187ea 0x26962d889a38e36 0x624d3c3a30da5) (w 0x1f124d4c07b0106 0x1e8c28e47c58ff6 0x5f44d5c7170e02 0x14724d7c581135b)) (q (w 0x1ffc3d149b18b02 0x175a4dac7811367 0x1bee3d386fb0f9a 0x1c5c4dbc7ff0ea9) (w 0x5e44ddc32b1373 0x269a4dfc0ff137b 0x19400249c18b0e 0x8d419449c380ba))) (q (q (w 0x8a413e89c58742 0x1b94376872b0e86 0x8a600286e30dd6 0x5e24e3c6990bc9) (w 0x196436849c9827a 0x142c01b83e89397 0x67a4e6c4f10a12 0x1c5a4e7c1b901be)) (q (w 0x274e28c89d19366 0x200436949d582fa 0x118a4ebc7a50df2 0x624ecc5990b26) (w 0x14242858037021e 0x2776349850a93b7 0x51419549df8d86 0x278e3ff87fc93c3)))) (q (q (q (w 0x27960a581510031 0x5142c789d70a31 0x1654202852c93cf 0x4941f2850c93d3) (w 0x26c609b89b093d7 0x1da24f6c11d0a15 0x1ffc3db49ef8ff6 0x16d44f9c7fd13e3)) (q (w 0xd1c1a588ee93eb 0x27e62fb867e93ef 0x27ee3e687e50f4d 0x1ee43cfc7fb0f3d) (w 0x27c64f887a293fb 0x9242f349ff8a2e 0x280e3e087be9403 0x281e2da8a058ede))) (q (q (w 0x27bc3a74a098772 0x201450185b293df 0x2836205852a9417 0x2012507c5970a51) (w 0xf842844a118dfa 0x23541a689089427 0x103429649f793ee 0x285e1cb86d2942b)) (q (w 0x25da50cc7ff0ecd 0x26dc3b34a1b8be2 0xeec50fc329143b 0x288e1f085109443) (w 0xca2512c1f303d5 0x13842e34a278eaa 0x152432086c89453 0x28b63ff87de9457))))) (q (q (q (q (w 0x28c633f8a2f8f92 0x28ce484811d12cd 0x1e5251ac7b70b69 0x9f422787470f6a) (w 0x28e60888018946f 0x6251dc4970a2d 0x1bd43a44a3d881a 0x13bc285474984fa)) (q (w 0x29061c286c6947f 0x632521c38b0775 0x15cc2854a4583e6 0x157c2b88462948f) (w 0x23541a088f08abf 0xd1c19e88d68683 0x11d422443418682 0x1fec3a74a49888e))) (q (q (w 0x234c4a280189497 0x293632686ca928b 0xd344ab4a4f8aea 0x27f42db4a5191ba) (w 0x294e206852a93fb 0x1ff252ac30d0031 0x27bc1de4a579432 0x28f61e38a3c93df)) (q (w 0x1fb252cc69b0a55 0x296e3b587ed8fde 0x1f2252ec5970a59 0x1acc2a34a5f8ffe) (w 0x298e2b485bc94c3 0x9f2532c56108c5 0x28b43fe47478e8e 0x28b62b68a408ffb)))) (q (q (q (w 0x299e29b847d08c5 0x29a62e285c7094a 0x67627c819d0a8d 0x6227cca571395) (w 0x53c443c87d110e 0x2232535c15502b2 0x29ac45c892d13ca 0x1044203894893cb)) (q (w 0x29b650e83b694d7 0x11f4537c55d08c5 0x254c538c50b0a1a 0x29d6353894c94e7) (w 0x640928a7791ee 0x8542948a7301ba 0x157c4ed4a7389de 0x28e60928a388abf))) (q (q (w 0x254c29b856f08c5 0xb9c4f7831494f3 0xabc14849ef8446 0x2374123827304e2) (w 0x1ae44aa837713de 0x12044a686d90d6a 0x1a7429f846308fe 0x6408880e111ee)) (q (w 0x142c28480ed006e 0x29cc2af886714f2 0x10644a384ef0d62 0x15410a83c712a6) (w 0x25aa138c5df0bba 0x29ce47d86b98d4e 0x118c1f0856f0a21 0x14e434e4a7989e2)))))) (q (q (q (q (q (w 0xf8400c84630612 0x29e4286850b07ca 0x8545398a799472 0x15c45114a7392e2) (w 0x112c23b85108ae3 0x13cc23189a907c2 0xf8453749a989e2 0xf1c4d4850d0a16)) (q (w 0x46c08580189353 0x26a61e389a91447 0x29be1cb82e71441 0xef253dc6d912e6) (w 0x1642254a7d85a6 0x299c2854a7f8962 0x288e5118a678a1a 0x14a2193ca1d064d))) (q (q (w 0x23e2511c4ef1446 0x20f2540c8450696 0x23c2541c83b067e 0x2a0e54183450696) (w 0x2114542c3451221 0xc3c35b869c950f 0x288c0c0814f0a16 0x1c045134a2389de)) (q (w 0x28861cb8a20944f 0xca2544c9ef1095 0x1d9c1db4a8b872e 0xe5c5368328951b) (w 0x20ec548c377151f 0x9241a48831107a 0x85442888390abe 0x1cd2549c4ef0466)))) (q (q (q (w 0x1daa54ac74f0ff6 0x167a54bc7370fde 0x7a42528a998a82 0x1adc2854a9b83de) (w 0x1bfc3d54a9d8d3a 0x26a254fc75f0a3e 0x177402a8215080e 0x2a8627884629353)) (q (w 0x212a53cc21514f1 0x2a9641d8aa38d4e 0x1541e3840714f2 0x214a553c8510bbe) (w 0xef4554c2e70db2 0x145c3d187010ece 0x2aae1a188390afe 0xfbc5558a8f1079))) (q (q (w 0x2aae1bb86b10466 0x14a401b80dd0031 0x14e429f85090a16 0xccc1a7453989de) (w 0x118c12e85390d3a 0x211c20884ef1526 0x15410a83c71556 0x20ec2ee88510bbe)) (q (w 0x1b6454488528a73 0xddc4288a6701da 0x299e27784510d62 0x299c2948337069d) (w 0x106454984ef04ba 0x1541e3853908a2 0x14e641d85dd154e 0xf1c349857313b5))))) (q (q (q (q (w 0x14e44188055042a 0x1064277855e94cf 0x157e02a8215078e 0x10aa544c25d069d) (w 0x1c042888781079a 0x1e8c09084c10c26 0x15fc28b801910a6 0x1a7427986d90ae6)) (q (w 0xfbc1e38a890666 0x210c2ef8055042a 0x211c53385dd0d62 0x14e4418855f0822) (w 0x145a533c851154e 0xca43ae86fd0f52 0x20f4544c3970afe 0x211c53388390492))) (q (q (w 0x14e4418855f0822 0x2a9c428823307de 0x157e1198a208a73 0x299e40087ef0f49) (w 0x2aa42af4a938a2e 0xc441a48a831072 0x14e62ee86b10a72 0x145a553c39b0775)) (q (w 0x1e12554c7010f46 0x2ab63dd8aab8fde 0x2ac62da8aaf8866 0x20043acc7ef0eb1) (w 0x2ad636983291567 0x1d0c55bc7e90dd5 0xe0c1484ab9800a 0x2af63f787369577)))) (q (q (q (w 0x1e4255dc37f1575 0x2ade2278005156e 0x212a55fc57f0a2d 0x2b0e4228ac18d4a) (w 0x289c3c045398a72 0x66c2b08546958b 0x2b261cb83ba958f 0xa42565c1f503dd)) (q (w 0x29921c0c381070e 0xdc2434a658aea 0x118c14880190ca6 0x72c0cd819901be) (w 0x2b365328381039e 0x118c00c86b30339 0x2994566809f0132 0x27cc369419d83ea))) (q (q (w 0x161c568c5b5159f 0x7ac1b383a895a7 0x26dc3c0436783de 0x1bce37a86f295ab) (w 0x9a237ac7c10f51 0x1a7256bc6070446 0x167c29e8ad98d66 0x2b6e2ee86b08a7b)) (q (w 0x2b762d88a05076d 0x16da4ffc9ff0b61 0x1d741964adf8982 0xeea570c7a90dfa) (w 0x9cc12a4ae385ce 0xb9c1364ae5857e 0x10cc3c486fd0e76 0x1c4573c6130982))))))) (q (q (q (q (q (q (w 0x2bae544891e95d3 0x1a324d7c137135d 0x1f043c44a7d94fa 0x1c82577c73b15db) (w 0x2bc60bf87218dfe 0x16d2579c12b02f9 0x3e442f4af5898e 0x1bb4375800495ef)) (q (w 0x26964d2817e95f3 0x2bee4728ae91311 0x7b257ec60d0861 0xe5c5714aff8332) (w 0x2c0646e890f12aa 0x23fa57ec07115f9 0x1f72581c8f707aa 0xf544874b058e92))) (q (q (w 0x1c44334b07922e 0x1bfc39e4b0990ba 0x1d7e37f875e8e7b 0x10ca585c2470521) (w 0x1c4586c4c10c26 0x1d4e37f8752961f 0xf6e1ed83d71299 0x16da55ccab904f9)) (q (w 0x13042154b11955a 0x1d0e3a1827c9627 0x262258ac0710861 0x2c342188b178c1a) (w 0x1e442274b1980e2 0x130403888ec8f23 0x1f8e3f287e29637 0x16dc3408b1d8f7a)))) (q (q (q (w 0x2c86556842a963f 0x13041ea86050b6e 0x18142154b2391ca 0x66c2a34b2587aa) (w 0x1d3c3fd8718964f 0xc6c151822e9653 0xa8e1738ad6845f 0x23744aa88f7129a)) (q (w 0x2c9458c88ec95af 0x1e1456b8afb07aa 0x16d43dd86f90e6e 0x1e2c39e826a8e6f) (w 0x23da56bcb190c1a 0x29bc4874b2b8d52 0x2372537c8dd12aa 0x1bfc3f34b239646))) (q (q (w 0x2b5a37fc7710d02 0x2b5e0388afb07aa 0x2cb635286a911fd 0x23fa597c6d90d61) (w 0x1d545454b318d4a 0x1c5c59ac7011667 0x1e1e3f28786966f 0x3fc57b4b398e3a)) (q (w 0x2cee352882495ef 0x288259ecb3902fd 0x2cd43db4b3f85d6 0x2d0e2608b418b6a) (w 0x140a5a2c3491659 0x7d440949fd93fa 0x288409582eb03de 0x204a4dfc397137e))))) (q (q (q (q (w 0x2cfe0f781f5167e 0x7d45a3c099039d 0x64175811f1026 0xe1459f815f1442) (w 0x161c43f89bf11aa 0xfbc1e38ae91682 0x2ba446b49bf8982 0xf1c53289be967f)) (q (w 0x21742a88b22937f 0x1dac1dd4b2395d2 0xdb40cc887e9693 0x194c39b82910b0e) (w 0x1a4c27a86c908c6 0xf1c532867507de 0x1cda329c8eb0702 0xccc32985290aee))) (q (q (w 0x93c19f8335066e 0x130433a8411042a 0x8cc574840b1646 0x15dc4df465387de) (w 0x2cfc16382c51682 0x2c8c475865304aa 0x8cc10a83ef15d2 0x1304208840b00aa)) (q (w 0x204a329cb450a72 0x2c3239bc07100da 0x16da4dfc071167a 0x270a532c17f1346) (w 0x29ba591c6ed0dd6 0xcfc5954a6f8cea 0x102c5a2823314de 0x4d419746538ca6)))) (q (q (q (w 0x2cae19f890e94df 0x102c2ee8b2f12a9 0x2bec1118ad6967f 0x1b6419f88ed120e) (w 0x17741f782330d62 0x2cde59b817e95af 0x5f2114c2210451 0x2d361978b4b9372)) (q (w 0xf5458c8b350f01 0x1b6457d891f11da 0x194c59f8ad70d62 0x177411983ef168a) (w 0x1e7c38c46538a72 0x1b94371800495af 0x2cfe1d18a6e8dc7 0x146a114c2230451))) (q (q (w 0x1f9439c4ae195c2 0x146a5a7c71d0e73 0x2d4609e89c913a2 0x5f25a9c5770b61) (w 0x270c0028b558272 0x118a375c6ed0dd6 0x2b340e584d90336 0x1c6a376c38103ea)) (q (w 0x2b363b589c38fde 0x2d661dd8b5782f2 0x67404c8a550a79 0x220442f88150dda) (w 0x154425884c7080e 0x16d447b839b0a92 0x2ba417383bb0b62 0x1c0446a87670f6e)))))) (q (q (q (q (q (w 0x23c43d18249049e 0x241c544857f157e 0xfbc1e388fb120a 0x15411982150b52) (w 0x3b40bc46ed8bbe 0x2a244304a558256 0x2d7602c8af296b7 0x205c0fa80d11536)) (q (w 0x1edc2da84b1098e 0x220c3d187010e2e 0x15fc5448abf123e 0xcba5afc5a907de) (w 0xe6c5714b61872a 0x2d8448f88d715c7 0x1c0437e87670eba 0x26c409b87a30f52))) (q (q (w 0xb1c16282bf16be 0xcfc5ad834904aa 0x154119821507de 0x194c36c86a90dda) (w 0x15fc4ff42c58a72 0xfbc16285510f53 0xd2453d88e0858b 0x1bb4162833f1226)) (q (w 0x194c11986d90d52 0x85457242c58a72 0x177416286b08ca7 0x1bb62a88860858b) (w 0x2c124d8c1371105 0x1b4c15e86670722 0x2b2c4334ae58d9e 0xef41cd83771112)))) (q (q (q (w 0x237440e82e70776 0x2b2e2548407094a 0x1e8a582c06702fd 0x8a250cc3bd1432) (w 0x4bc09c839d05be 0xcb4194826d04d6 0x1c0437e87550e76 0x184c58687810f12)) (q (w 0x244c47d894900e2 0x24ac45b896f11c2 0x67423284e88453 0x161c3d7888b0aaa) (w 0x16dc37285770af2 0x13043db873f1682 0x1c04434827d103e 0xdc417582db04e2))) (q (q (w 0x10443aa837506ee 0xca45478a210816 0x2a241cb824712b2 0xfbc1e38911069e) (w 0x15411982150b52 0x25944b189611166 0xb1447c8adb0db2 0x1c043d18abe8f13)) (q (w 0x16d45afc7b7161b 0x15fc1f784b116c3 0x2d7e1f78b5e96c7 0x21a25b2c3ef157d) (w 0xe6c1bb888b033a 0x1c043b383bb077a 0x131c40f8b650f46 0x15fc5b18b5f0b6a))))) (q (q (q (q (w 0x102c20389590a7a 0x237c57482e7128e 0x1e24124824f0666 0x16a41f783c711f2) (w 0x177c02a8233042a 0x2b6c36c896512c6 0x251a0cec539058a 0x2a2457489590816)) (q (w 0xcfc1a4891111be 0x14e411983ef033a 0xb1456d86d912ca 0x14f60d985b0833b) (w 0x7d41b38b5d01a1 0x1c0443588210e2e 0x1d541bb82d305d6 0xca45478a21048e))) (q (q (w 0x12a424f83970452 0x23ec4898973111a 0x8cc1f783c70832 0x161c2bf857700aa) (w 0xc3c14784628453 0x11f4073855d0f13 0x39e2868a9d0a16 0x15bc2ae87890d39)) (q (w 0x6401b85090d6e 0x13bc29480e701ba 0x15410a83c70822 0x101c53940e78bbe) (w 0x1541e380e70452 0x15fc2bb86d90bbe 0x29ac53989488453 0xf1c4b988e115d2)))) (q (q (q (w 0x177c02a823307de 0x208627785288f13 0x2d7612483370f12 0x25cc4708ae91291) (w 0x15fc5ae822896bf 0x2d82114c6d90aee 0x131c5654b638982 0x1edc1dd85b50716)) (q (w 0x73a565cb0d0ece 0x20b41c0809d03ea 0x3dc261854910ee 0x5fc2da85b101da) (w 0x226458687170f6e 0x2bc43d54b65935e 0x66443b8abf01ee 0x22640f88b650522))) (q (q (w 0x25544838071135e 0x2b2c47b41f191da 0x2b2e1f78ae905ce 0xfbc5658b6311b9) (w 0x7c41e385130832 0x106422e84a9094a 0x7c61f783c70a26 0x2b2e0388b3d1631)) (q (w 0x13043028b210b69 0xf3457d8acb11da 0x2a7435b80ed0a12 0x129429082710d3a) (w 0xfbc0f88b5d16be 0x177c02a8233042a 0x67411486d9058a 0x93c124853915b6)))))))) (q (q (q (q (q (q (q (w 0x7c61998335066e 0x1acc35b8a1308c5 0x12c422542718d3a 0x14443db80290b6a) (w 0x1e8c2a483e10e02 0x2afc3d484630032 0x23ac13884f109e6 0x16d2162c3ef078e)) (q (w 0x1444076817f14fe 0x1ade3db87170ade 0x261a138caa104e1 0x9c448289970546) (w 0x1ccc36c86b704e3 0x1adc1f082708d6f 0xb1458686d90e66 0x7c420584070f12))) (q (q (w 0xfbc1e382490666 0x177402a8233042a 0x67411486d90bbe 0x16d20f8c53915b6) (w 0x1a9c48b42718cee 0x2a2435bc8f1058b 0x102c2038a7307de 0x177c02a8233078e)) (q (w 0x219c5a188768f13 0x130447b4a7390c2 0x1d9c1db8377120e 0xe5c5998b410e02) (w 0x52406d81b494ff 0x11943828713012e 0x1d0423186e50dd2 0x220c13e859b0e7e)))) (q (q (q (w 0xe6c1c8839905c6 0xef400f803f00da 0xc540bc817f076e 0x1c8c3a7871b0ede) (w 0x1efc37b86f90dfa 0x13042da87b90f76 0x1044073837701ee 0x2474478890f123e)) (q (w 0x29fc48988a51236 0x1b641148a73078e 0x2d0c4b9401f8466 0x276c27789491226) (w 0x8541e3801f0ae6 0x8a436c80550466 0x2d8c48f401f8f12 0x1e2400f8a89121e))) (q (q (w 0x8a436c823307de 0x14e456d81f1033a 0x25e3fb872a803f 0x1541e3840714f1) (w 0x13bc53840e78bbe 0x1ea20dac3c70832 0xfbc12e8b5f0a92 0x1e0458c8b0083e3)) (q (w 0x2afc3d187010ece 0xcfc0f88511079a 0xf1c10a80551472 0xfbc119825d16be) (w 0x1b6407381b50822 0xf1c10a80551472 0x14e456d819d003e 0xa2c19f825483e3))))) (q (q (q (q (w 0x15410a825d03e2 0x15fc5b041f1803e 0x6d4260841116be 0x23ac47680e711ba) (w 0x15451c823307de 0x7c41a483c7042a 0x2b6c36c819d003e 0x200450b401f8a72)) (q (w 0x1474073c7a50df2 0x1edc2d8419d8afe 0x8a6566817c83e3 0x3ec0bf4539877a) (w 0x88c306826a8dcb 0x1bde0cb81c88dd3 0x21fa37ccb3902f9 0x238237ec88900e2))) (q (q (w 0xc3434e47018afe 0x65c075470589e6 0x3b457887c28e27 0x1044511471b8b62) (w 0x9541448a8911f6 0x2a0c1a5834d120a 0x85411986b1068a 0x177402a83c707de)) (q (w 0x1c8e00f81730bbe 0x324068809f09d1 0x28142db44e983fe 0x13a442f85510776) (w 0x2b9c02c806f102a 0x102c20888f70982 0xb9c544839711f6 0x95436c82c7120e)))) (q (q (q (w 0xd344fb8a810ca6 0x8cc1a28a830696 0x1541f786ab042a 0x1c8c00f81730b52) (w 0x7a274c5dd0d62 0x1fc0654653868a 0x1d3e353895c8e47 0x1d543c4c7ff0e65)) (q (w 0x259454582a30eab 0x8cc354895d150e 0x1ac451186d902e6 0x15412a82890516) (w 0x8541e38311069a 0x181456a842a8f47 0x23941ea84c11516 0x237c52888d711da))) (q (q (w 0xa241458a230f46 0x1ac41a686d904aa 0x1aac10a82330822 0x177402a83c707de) (w 0x13a4188801f0bbe 0x2a2447045df8ca6 0x2bac4b947a391ae 0x276e1a6801e8f7f)) (q (w 0x220c1bb839b1411 0x3440ff81f916b6 0x130402c806f102e 0x15fc544890f15ce) (w 0x29ec3584a0985ce 0xfbc3df8a091226 0x1a323dfc4a9093e 0xafc3df8a098db2)))))) (q (q (q (q (q (w 0x8cc4ed82550f46 0x17842ee83ef042a 0x127c32984e9003e 0x1541e385df0832) (w 0x177e1d189e68bbb 0x178654486a91221 0x13a43d1c6a912b1 0x95414589a90816)) (q (w 0x15410a8653069a 0x26a41f785e1003e 0x15410a82550516 0x13a432985dd069a) (w 0x1b4a00fc233003e 0xda434e44e98736 0x1e9455f436986d6 0xef22eec8010fde))) (q (q (w 0x1ff433e45e185ca 0xeea3d2c6cf0ca7 0x1aa44ad4327864e 0x26a62cb85be8f7f) (w 0x16fa4edc3cd0a21 0x3e45a849e7893e 0x28e65ab83bc9447 0x13a2528c4ef0a19)) (q (w 0x2d2c53744e98b1e 0x5fa538c397026a 0x1c4309826d169e 0x29e6038826c94e7) (w 0x163c28e4a7b8c26 0x3e44304a7f87ea 0x2b2e05880d09543 0x19fa56ac6590d9d)))) (q (q (q (w 0x1fbc4004adb8ffa 0x1c7c50886d295d3 0x9fc14183ac9423 0x2bae2ca8526875b) (w 0x9f411580970e7d 0x13d42c88526812f 0x2c6627b852a95f7 0x5844a24b3382c2)) (q (w 0x1c4035881c9687 0x2d5e25386709697 0x2d6e3318665146d 0x28be33e8a2f0ba5) (w 0x1f825aec9b50861 0x1f7c33f47e18fde 0xcc63ad833096bf 0x1f2c3f788010dad))) (q (q (w 0xe8c0a283308daf 0x15a426b85c68663 0x254c311899696c7 0x2ba657487ca96cb) (w 0x23d448289d91101 0x1f363f287cc93b3 0x17125b3c4d10b89 0x16542e24b698b2e)) (q (w 0x156c2e04b6b89a2 0x1e243e44b6d8b22 0x1e163f087848f13 0x175a3e4c0b105a1) (w 0x6641b647e187de 0x299e533851886db 0x2dbe30a85ff129d 0x2dc64b2865912bd))))) (q (q (q (q (w 0x14325b9c04d0bcd 0xf3421a4b75823a 0x2de62778b7496ef 0x2925bdc4790b8d) (w 0x1bcc0024b7d890a 0x2dfe11d89928de7 0x26225c0c5910a59 0x7ba5c1c6110c16)) (q (w 0x295c36a4b858162 0x19fc3c28432970f 0x147a3c2c4c50cb2 0x19f25c4c8050dea) (w 0xb944164b8b8cb2 0x1dcc3b84b8d85ce 0xee640383b90ee3 0x175a5c7c031039d))) (q (q (w 0x299c2744b9187ea 0xb944174b938b1e 0x138430c8448972b 0x5c4007816e972f) (w 0x5c63f787ca82df 0x1ca23e5c5650a15 0x103c5cb47298ee6 0x2e6652d83ba8fdf)) (q (w 0x84c01882a50461 0x96e10a825a8063 0xc3a12bc21504ad 0x18ec33942a5842e) (w 0x10761e3841c861f 0x172220dc3c70835 0xf1c20c45c98796 0xfb61e283ec8833)))) (q (q (q (w 0xfaa1f4c3c507d1 0x85412a43eb878a 0x96610a825884ab 0x1952338c63b0ce1) (w 0x84c11846558c72 0x8be109822e8463 0x192a339c63b16ad 0x18d4324464b8c6a)) (q (w 0x91610882448c93 0xf7a121c2110485 0xf0c1ff43df8782 0x100e1e1840287ff) (w 0xf72200c3c30801 0x18dc33343dd8782 0x8ae107822a8ccf 0x29fa5abc5f31721))) (q (q (w 0xf145344a7f826e 0x273622f89cc94d3 0x2d6a51dc58d1475 0x17e43c24b5b8c6e) (w 0x1bc637880048f0b 0x12373c6e70009 0x1cfc13e40058dde 0x1cfe3a0827c8ddf)) (q (w 0xd8213ec74504f9 0x1e3422743618ec2 0x1d163c7844e8e83 0x113a3b0c793089d) (w 0x1e5c227478d8f2a 0x11ce3cc8472889f 0x14d224ec79b0939 0x1ffc39345358f5a))))))) (q (q (q (q (q (q (w 0x12763ff849c8e4f 0xd8229ac7ff0a69 0x1f9438543618ff6 0x1c7e3e0871e8e17) (w 0x1c92239c7c108e5 0x1dcc38647258ee6 0x1bbe3fb86ee8e1b 0x1b9a3a0c7f70e81)) (q (w 0x1fe439f46e78ff2 0x1d163fc87448e7f 0x123b9c7e90ef5 0x1f6413e40058fb2) (w 0x1d863ec876084fb 0x1df2384c7b50e11 0x1ed43d9477b8f6a 0x1bc63da86f08efb))) (q (q (w 0x1cc23c6c7b50f19 0x116400c47318eca 0xf261e4801888b3 0x621e2c3c50031) (w 0x24f400c47659152 0xefe1df80188f1f 0x621e3c3c70031 0x114c00c43cb8796)) (q (w 0x117e22f801888a7 0x623c9c8db0031 0x249400c4795926a 0x1e6649480188f2f) (w 0x623cdc9410031 0x243400c47ad925a 0x1ed649c80188f67 0x623e0c8410031)))) (q (q (q (w 0x23d400c47d99262 0x1fa640d80188fcb 0x118a00cc8650031 0x22b42314017802e) (w 0x3600684628fef 0x1fda009c01308c5 0x8642e444639196 0x83610687648b93)) (q (w 0xefa3b2c8c90f1d 0x8641e543bf9156 0x1e3e44f87928797 0x1e5a3c9c8c10f29) (w 0x22d43cc47959162 0x1e66467879a8f2f 0x1eca3cdc8b90f59 0x23143da47ad914e))) (q (q (w 0x1ed641b87c08f67 0x1f923e0c8bd0fb1 0x20443f447d99146 0x6642d80188fcb) (w 0xeca3f4c4551399 0x1fde1ca89e1143a 0xf223fcc07b0fdd 0x144427987fb87ca)) (q (w 0x25323ffc5650a16 0x2512408c6150c16 0x266c0068013002e 0x21061ca89e09037) (w 0x201c432c75f0655 0x195415586c69153 0x232e23f8693115b 0x236e4ef850b0a22))))) (q (q (q (q (w 0x296c1db48f58aca 0x42c08d878e921b 0x13843138448924b 0x1a8434f895c9253) (w 0x23dc1fa8900925b 0x241c32c89009263 0x241c30188fe926b 0x245c301891e9273)) (q (w 0x180c307894c927b 0x17c430189909283 0x22b645686c2939b 0xf1252dc4d10b79) (w 0x2e4628889ed09e6 0x2e6e4448395121d 0x1a7c5cec6a311fd 0x142423f88ac973f))) (q (q (w 0x1fde1bb87f69743 0x5360ab814d0fb1 0x1b420abc5490b61 0x2e8e34885eb0cae) (w 0xef25d2c12b0a55 0xb2c0644ba786de 0xc40e742c18582 0x2eae07c85029753)) (q (w 0x140a5d6c4c10869 0x3e456bc17f15ae 0x2c4421a4baf8aa2 0x190c25f8b1e9623) (w 0x2ec61538654963f 0x2ae25d9c5770a5d 0x2be25dac237047a 0x8ec2ea4bb7825e)))) (q (q (q (w 0x1d1a5ddc6591773 0xc941ce8269043e 0x15e43694bbd8742 0x12dc25f844e977f) (w 0x160c321844e9783 0x2efc5e085b50d02 0x4bc37986f1177a 0x5fc0bc806500ba)) (q (w 0x2f0e0868796977b 0x19545e2c6950d91 0xc404e809f0642 0x1a4c2954bc7839e) (w 0x2f2e07a817e9793 0x28ae2db8a2b0d01 0x9b22bdc57b0b61 0x16d2192c17d064a))) (q (q (w 0xef25e6c67f0d9a 0x24b44b34bcf85ce 0x18d431b867c97a3 0x844107826897a7) (w 0x166c27a8ac697ab 0x57c0754ac78d66 0x4340cb830909ee 0x1cf4390832497af)) (q (w 0x1f0c3f38bcc864b 0x5240028714979b 0x192a38ac0410293 0x1bca5ecc78d0fa6) (w 0x3f40798bdb8272 0x5e25eec17f02fa 0x1bca5efc12f01e6 0x2f745f0c06500ba)))))) (q (q (q (q (q (w 0x160c2274bdd97be 0x2f042db85b50a9e 0x16c25f1cbdd17bf 0x15e45df8be593e6) (w 0x197c2274be78a96 0x2fa6340867f0c86 0x2f8c5e087bd0fc6 0x4bc1954beb97ba)) (q (w 0x89411c86f317db 0x2fb45f0826f04da 0x1eec5ef873917c3 0x1c5c38e89c3136e) (w 0x181c4c54bdf97d6 0x15e42d84bef8c22 0x9a25f9c54b17e3 0x152c2bd4bf5848a))) (q (q (w 0x3cc09681788af7 0x3b410d832097ef 0x1dac4e18bea97f3 0x1ad43634beb97ce) (w 0xdf413e876297f7 0xdf62a78b1e84fb 0x2fa23b1c6a51315 0x2c7e5f08bbf1782)) (q (w 0x4e4002c0050e21 0x9bc5f68023020a 0x1d7c192817f02fa 0x2fc2388c73d0e42) (w 0x1bcc5e08be98a9a 0x1740328bbd01de 0x2ff624080a497e3 0x9b407780f50e29)))) (q (q (q (w 0x1cf4390817f02fa 0x2ffe091850a8e2b 0x300e2778c018ae6 0x301609780ef02f1) (w 0xe4c1928b230e85 0xef41bc83bb071a 0x301439e8bd50ee2 0x8ec2eb4b238e42)) (q (w 0xe8c2c386d4980f 0x44409283be9813 0x303634f89329817 0x25aa607cbe1089d) (w 0x1cf45f04c118d3e 0x4e457c4c138ebe 0x2ef45f880f502fa 0x2f843ae871f180a))) (q (q (w 0x201c25f84b70f22 0x2fc65f48bc11826 0x305629385770da5 0x21e260bc47d1035) (w 0x15bc5094c199806 0x3076092850a9837 0x307e2ce859b1035 0x1dc45534c218a52)) (q (w 0x308e2c385b50f86 0x2eea612c0ef0de1 0x174a518c6591462 0x102c4c98c278cb2) (w 0x172c3404c2987de 0x130421a85cb84de 0x1dc41de4c2b80e2 0x10d2616c6ad0fea))))) (q (q (q (q (w 0x16da617c07107aa 0xe7c3694c31897e 0x174099817c873f 0x2ede09c8bb69867) (w 0x21c261ac07102f9 0x5f261bc8670816 0x29542944c39974a 0x16d42a485770a16)) (q (w 0xcaa52ac4ef0b6e 0x59450a4c3b826a 0xf940888945142b 0x30f627785090a16) (w 0x30140be80f517b5 0x1ca40e94bdb82fe 0x30fe4f186d2980b 0xfa2620c0ed0a15))) (q (q (w 0x73c28784810066 0x5945294c438246 0x31162ce852c94a7 0x1b425a1c1691685) (w 0x5fa623c2b5056e 0xc141aa4c4981da 0x1041354c4b8642 0x1cf4390805d02fa)) (q (w 0x13243a0879c989b 0x1e7620585268993 0xcb23e4c3a70f91 0x1c843af817d04c2) (w 0xf0c1e08afc989f 0x314e1c6874698a3 0x315615a82b3065d 0x315e108820f04d5)))) (q (q (q (w 0x312a002c0050209 0x3f40bf41058436 0x12642e94c5980ca 0x1c41ee44938926) (w 0x1bcc002877702fe 0x5f406b86f28933 0x996132822502fe 0xf7262dc7210fe9)) (q (w 0x12cc3c843dd88ce 0x5f409686e698bb 0x3bc2aa4c5f9866 0x1d8457c87b101e6) (w 0x1a543634c618f22 0x18dc3674c638642 0x319e1c886d298cb 0x143a62dcc5b0d59))) (q (q (w 0xd740ea4c6989de 0x2be43a1838f076e 0xe3e0a481d59866 0x1b3a635c0710865) (w 0x31b62c185b5091e 0x218c5ffc4ef17fd 0x35c0024c6f924e 0x75424885b498e3)) (q (w 0x1bcc0a4844f0b0a 0x124601c83c483ab 0x10d22c2c07102fd 0x4443c94c738986) (w 0x14ac4f5850b081a 0x3d40ea4c7589de 0x2534038817f01ae 0x22fc4c2812b18ea))))))))) (q (q (q (q (q (q (q (q (w 0x31040bc41d59266 0x1d0263bc4ef1883 0x8ac219872b0966 0x1740218c4d129a) (w 0x4ac0ea8c750002 0x21bc2a6855318ee 0x1ca45768a031806 0x1fd43f987710e42)) (q (w 0xc4416a82dd0d5a 0x7562a48933130a 0x31e663b812b18e9 0x6cc3788c53076d) (w 0x2534038817f01ea 0x4e4601886f18f2 0x1dc43908c77025e 0xb5416e86ad0fea))) (q (q (w 0x152449988bf130a 0x2fe40bf41d583aa 0x2fe6390805d189a 0x24b25aac05d16a9) (w 0x25720eac69f03aa 0x27ac4a64c4d9042 0x5840be879300e2 0x3134277812b02d2)) (q (w 0x3132629c95d0e42 0x314c48b8c4f0256 0x15dc35086ad0fea 0x1ab43f98a030b62) (w 0x5c0098792989b 0x7546264c4f801a 0x19413741d58d3e 0x13bc5064c4d844a)))) (q (q (q (w 0x5fc0208c7098a7 0x31de5ea826d02fa 0x31ee38e873904d9 0x31f60bf8b4f04dd) (w 0x41263fcaed0fe5 0x4160bf826f01da 0x320627781230a1d 0x12425d4cba91895)) (q (w 0x313463b44918426 0x32160b383389907 0x4ac643c5770a59 0x1c8439e81049913) (w 0x1b4a082c25d02e6 0x8cc19c4c8b8b06 0x5c1e34c8d8256 0x9a414c8096991f))) (q (q (w 0x41419c80650466 0x245c448830502ce 0xd6c1cb839b0732 0x1dc439e83bb0716) (w 0x30b4356836f0fea 0x22fc4c281d50622 0x2fdc55b40978d3e 0x75662c857b1866)) (q (w 0x1e4a2bdc7dd0ccd 0x12c42244ab7801a 0x1eec2bb80490b6a 0x142c29380dd078a) (w 0x31d428489c313d6 0x24b446084ef18f2 0x17fc4c1840b0bda 0x2fde04b860b1022))))) (q (q (q (q (w 0x16c463ac9a302f9 0x149c29585770256 0x13944124c7989de 0x31e402c806b0892) (w 0x17b45fb8549125a 0x17fc4c1840b1706 0x25e04b88110c16 0x31c43798be9089d)) (q (w 0xb743a34bf781ae 0x93c2f24c7985aa 0x25c6084c918cd6 0x34009879a812f) (w 0x10d2649c971002e 0x1d9a556c5b5155a 0x1a5c2f14c95987e 0x2a5c1364c978a5e))) (q (q (w 0x1c5463b4c998776 0xf641ea87210e7a 0x1c42db8b110f86 0x8d41c98c9898ef) (w 0x32765f28a169937 0x14a264fc9f3142d 0x15dc1aa8ca19686 0x14aa651c4ef13d6)) (q (w 0x305a652c40d02d2 0x142c2868541080a 0x58408880eb1666 0xc146508ca5128a) (w 0xeda60bc4ef13d6 0xe441b98ca18ee2 0x154c2198a370f16 0x300c297887907de)))) (q (q (q (w 0x250c4cc88d109de 0x32a63528966994f 0x183416a82dd194e 0x329e4ab80711316) (w 0x4163b88ba70209 0xfbc4b384ef0a5d 0x4143c58433185e 0x262c30685ab194e)) (q (w 0x160c2bb895700e2 0x2abc2db4ca78af2 0x1bcc11e85d6955f 0x206c208899301ea) (w 0xf34634856f0aba 0x5fc21880ed01ae 0x297c4e18aab02fa 0xdcc1db87670ed6))) (q (q (w 0x28dc1c88c0310f2 0xfbc55784b9089e 0x266446884ef0a5e 0x1c44c5860d1286) (w 0x1d1a655c2dd05aa 0xef41c8839906f2 0x1045fb4cad8776 0x2af40be817f04da)) (q (w 0x21e4656876b1386 0x1e342188c0307b2 0xfbc25c878b0f86 0x32ac2978c77020a) (w 0x329c65484fb09de 0x15e42c3889b02ce 0x234418885770b06 0x262c30689431332)))))) (q (q (q (q (q (w 0x25d4490895700e2 0x32541db4bf7812e 0xe442aa8c7786e6 0x329e3a08a370f5e) (w 0x329c655c54d1831 0x31a2657c4690966 0x1f0c1e687211892 0x32bc634c5b5155a)) (q (w 0x250c4cc88d109f6 0xb742a4898b0c1a 0x32a44ab807105aa 0x1046304caf9316) (w 0x5f40bf8c4d04da 0x32b43b589c3157a 0x1d043c687af0aaa 0x32ac3a0c0710c1a))) (q (q (w 0x250c4cc88d109f6 0x11a42598ca91316 0x32bc08287c30b6a 0x255c038898b0c1a) (w 0x1c1c24b80a88f5f 0xf6402186e7071e 0x1dc43068b11155e 0x5f40bf80d70e52)) (q (w 0x1c42d887c30e42 0xe3e6338a368153 0xc40e6818f0a69 0x32ae1c285730642) (w 0x2aec12785d71325 0x5241198bf90086 0x234c1c5839b0672 0x18344a1899b11a2)))) (q (q (q (w 0x35c0958921060a 0x1c4390817d02fe 0xedc0d5853497f3 0x297c3b880f517f2) (w 0x2fe6038872102fe 0x2fe443c8cab1951 0x2a425984b9071e 0xb9416a82dd01da)) (q (w 0x1c8408289e302fe 0x1ebc2d887c30f6e 0x974490830517ee 0x25d44a1899911a2) (w 0x255c038898b0c1a 0x1dac1db40a9812e 0x1ebe5ed83731386 0x2f6e2a9844f146e))) (q (q (w 0x2ea461780ed1679 0xe1460181f512ce 0xb744178bdb10f2 0x9740b982e505aa) (w 0x18344a1899911a2 0x2f6e2a480711316 0x30bc21a846d0e81 0x16ac5ed81050f16)) (q (w 0x18344a1899911a2 0x160c1cb80711316 0x2f6e2c3889b0af2 0x1c843c88bed0dd5) (w 0x1f0c1ec83d10ebe 0x1c430685b71622 0x21e46018ca88dd7 0xb5416e8a370f5e))))) (q (q (q (q (w 0x113c038898b11a2 0x2f823d7c9431332 0x1d9c3b589b7157a 0x12e422787af0776) (w 0x160c2bc8bdb0dd6 0x18344a1899911a2 0x259a3d7c3971316 0x2f6e5568c6907aa)) (q (w 0x329c403872117b9 0xb7416a838f089e 0x153460c896697c3 0x26644688be10a96) (w 0x2af46074bf79286 0x1d9c3b58bbf136e 0x2fdc08283bb100e 0x15245ed84690966))) (q (q (w 0x18344a1899911a2 0x1ebc1cb80711316 0x2f6e4f18a16820b 0x2a43d781051939) (w 0x2a604b897512ae 0x1b52082cacd02fd 0x2e1c1dd47af93c6 0x2fe635a86c897ef)) (q (w 0x262c4908c171951 0x303e054809712ea 0x9740b98ca31951 0x306660f8c3c982f) (w 0x1dac0e981af076d 0x5e438b89c30e4e 0x3b460c889b026a 0x327427785490a16)))) (q (q (q (w 0x13bc6008c1b10f2 0x303c60b8ca9072e 0x25c4ba898b0152 0x2a636b8bb8812f) (w 0x2dfa607cc950775 0x1e241364b7f8bd6 0x1c743c38434982f 0x30be0be84c31833)) (q (w 0x2ee43b98b550805 0x1b343c8872114be 0x1bac1e887c30f6e 0x18345578b110b6e) (w 0x1bae2bc858300e2 0xcaa61ec23b04d5 0x26ec0be4c95936e 0x1e7264ec3a3026a))) (q (q (w 0x195c367479d89de 0x178c16482909947 0x193c34886b50bce 0x251a653c6cb0d8e) (w 0x11f41f44cab8d4a 0x444656c50b0a1a 0x1ad43624caf8012 0xbcc34382911576)) (q (w 0x2cc26a80cd05f2 0xcc36c81b50d62 0x5ac3ca81250a1a 0x14a42938053195e) (w 0x32c64a988b109de 0x1d7c1dd8261167d 0x2f9436942618ee2 0x26e64dc8bec97cb))))))) (q (q (q (q (q (q (w 0x1e442278af917ba 0x5cc6588caa97bb 0x25345a58059012e 0x154c2644cb180e2) (w 0x1f8460a4cb38a9a 0x16c43db8a5f13c6 0x2a45a086631966 0x17b430b894f0476)) (q (w 0x13bc60086b11612 0xe5c035867504ba 0x1c44a889230db2 0x243c65885771956) (w 0x1c44a68097067e 0x198e33585e88153 0xa4455d864f0d89 0x149c029816a8fc3))) (q (q (w 0x13bc6578cb18a52 0x100c55584309967 0x317c0ea87790f76 0x28223bccc3318b2) (w 0x1b541dd865705a6 0x1c5c4e189e30ed6 0x12c42e786170ef2 0x161c55684b90966)) (q (w 0x282635289108ef3 0xcfc48b81731966 0xf342184c33812e 0x4943c3850d18bf) (w 0xfbc0be83c70e3a 0x14a4293812b02ca 0x282465ac4ef195e 0x245c453860d1866)))) (q (q (q (w 0x25c0548b2b067e 0x32de1c288749867 0x142428685490e35 0x32e600683e88e37) (w 0x201c25287211871 0x15dc29f86d30b46 0x12b412d82d09873 0x14dc1f48cb9000e)) (q (w 0x143432686870d06 0xc5c18c86c50d8e 0x1a7418383ab0fc2 0x1ac430b85c91872) (w 0x16a4441839b0db2 0x30e627788a7123a 0x142c286847d1971 0x4c2b78a4c9977))) (q (q (w 0x32ec092831d0f5a 0x30e42cd859d0db2 0x282448e84ef195e 0x974619833f122e) (w 0xcaa619c0a9012e 0x1c5c4db8c39872e 0x13bc294812b02fa 0x32fe2c386d2997b)) (q (w 0x1e32660c75f0fa1 0x9aa661c5830af2 0x1cf46098b5504ca 0xb5464d42658e42) (w 0x160c2bc879096ab 0xf445db8ab51827 0x326e1cb8b4d07b2 0x183425c8ac50869))))) (q (q (q (q (w 0x2a3a562cc9b072e 0x1f1c2e686490536 0x1f4c5db8265044a 0x2b146618c13089e) (w 0x2d3430685830af2 0xe5c55a8c9b072e 0x2be44dc817c84cb 0x14f424c4649976e)) (q (w 0x280c1db8bed02fe 0x20143b8875f0e42 0x12cc5584499900e 0x2efc36a8791092a) (w 0xf443248c130932 0x12661cb860d07b2 0x1e0429ec9e30da1 0x1dcc333840315fa))) (q (q (w 0xe5c6618c130fb6 0x97c2e647c78b06 0x1e2c3c187110f8a 0x1bac21a855308e2) (w 0x18345aa87c70972 0x99411c84990476 0x28dc5f4827c84bf 0xa4440283591406)) (q (w 0x193c32b866b0daa 0xa5c169868f0d1a 0x1d021acc3b70776 0x280c5df85b117c2) (w 0xd643b3876f13c6 0x2ab425884b30972 0x257c30b849904be 0x2d54132823b0472)))) (q (q (q (w 0x249c30683970db2 0x2574459896312c2 0xc4465e8947116a 0x32ca375c675012e) (w 0x2a43754711996a 0x152456b46eb9866 0x1f1e51387328f07 0x2f723e9ca970765)) (q (w 0x2b5c25984b901fa 0x17a23edcbe71622 0x9aa4dcc6690822 0x1b8c395822b0f8e) (w 0x4e40978933117e 0x12cc2d58be08457 0x1e1c2a5854f086a 0x316407e871d15ae))) (q (q (w 0x326416e822b07ae 0x26141888397169a 0x2f72115c933117e 0xf6c1e78b410b06) (w 0x2ada213c397084e 0x325a395c9870026 0x293c39586690822 0x2f5c36c8ac7070a)) (q (w 0x4e42138baf10de 0x2f9c5a688910256 0x18044c1839714e2 0x22fc4c2822b0bda) (w 0x1eda115c94d1266 0x16d424a84278f5e 0x2f7460984b31562 0x2f9c1ed83cf0c92)))))) (q (q (q (q (q (w 0x2f5c208872a87b7 0x22445278ca70d66 0x1b643bc83851482 0x2ebc3ed886f0a92) (w 0x26144c388c107b6 0x185c4a68933117e 0x1caa1edc397012e 0xe145638a4f1372)) (q (w 0x22444378bd70db2 0x5f40bf813501f2 0x98c1dd876b1386 0x260c30b839707b6) (w 0x8ac119823b0472 0x2a437580970d4a 0x13bc38d422b9866 0x22cc4b082648c93))) (q (q (w 0x6cc6378a3f128e 0x5fc2d880ed0a92 0x1d9c38b87b7076e 0x15dc33a8397166a) (w 0x1c6e1f78ba48dd7 0x166c65d80ed166d 0x4d42958891094a 0x13bc1cb8b4d0256)) (q (w 0x1bae375898712ba 0x2cba3bcc6170d61 0x1f6e4a787af8c2e 0x1b524dccc3f0f01) (w 0x1c843338a27900e 0x1dcc09587d702fa 0x2ade1f784030a56 0x12cc55b89b915f9)))) (q (q (q (w 0xf344dcc60d155a 0x25c27786490fb6 0x257a3edc5770cea 0x8d411c87db0f5e) (w 0x25c375823b072e 0x3b4508817e8dd7 0x166c2ce84ef1976 0x1bac448898712ba)) (q (w 0x1bae1cb8577193a 0x1f6e3c383ef15f9 0x8ac61980a90dd5 0x281650285b08dd7) (w 0x16be2a784b90b5d 0x1edc0bf84ff0b61 0x13fe2bb8b350e2e 0x16d42d784b317b9))) (q (q (w 0x1dbc4e18a0318b2 0xf6c13183bb0ed6 0x2614499894d1306 0x84411d82390d4a) (w 0x15dc1cb8be709fe 0x1b641c28a4e87b7 0x8ac1ed86ea89ff 0x175a054c0a91866)) (q (w 0x8ae2fa823b182e 0x7521edccab1299 0x1dac3b789c31406 0x7565fb83bb0cbe) (w 0x22622d7c0711655 0x1e1c58788cf196a 0xfbc095817d0e3a 0x1bae27785270a52))))) (q (q (q (q (w 0x5f2508c613162d 0x2b161368ab7969e 0x317a58bc33f1221 0x161c38e86490f0e) (w 0x14a41f7812b02fa 0x2c5c27786eb0a4e 0x326259bcb2b1422 0xcfc48b4b418466)) (q (w 0x2cdc5a7c0970d4a 0x2cde04b80a90b5e 0x130432483cd1559 0x2e9419f891e974b) (w 0x16bc5958a11162e 0x25c59b8577169e 0x1f442eb45af8152 0x2c244a78b230476))) (q (q (w 0x4940da8c030822 0x14a41f780530f2a 0x254c4a8825d0a4e 0x253430382e71246) (w 0x6d62778caf00e2 0x2af43f18a031779 0x1dbc07689e31386 0x32ec3b3876b0eda)) (q (w 0x1bf42cd859d1602 0x2544457832304ba 0x181c173892312a6 0x13bc038894d12aa) (w 0x6b406c80048dfb 0x280c0e981790b62 0x1dac3b787271386 0xe5409a83bb0ece)))) (q (q (q (w 0x251c0da85770dfa 0x22bc02e80650622 0x1c44aa82e71246 0xe5c5f58b0081b3) (w 0x2544457832304ba 0x255430382e71246 0x253435280d8835b 0x2fc463840d980e2)) (q (w 0x2544457894714aa 0x6b43038c4d1246 0x1f8c501817d02fe 0x1dbc11c89c3157a) (w 0x2c0464c876b0eda 0x25541738607072e 0xc8c12e8311129a 0x5cc38841ad81b2))) (q (q (w 0x1bf63528964836b 0xc8c4c488cf036a 0x74437541b59422 0x1bae50881731966) (w 0x2af455587e31855 0x2b24388c76b0eda 0xeea52ac2e712ba 0x13f456f4325864a)) (q (w 0x2aac501817f086a 0x13043b5876f1386 0x6d41738a551592 0x36419186eb1422) (w 0x6d605485af035a 0x1c5c4dc823b1669 0x3b43cc817f007a 0x167465c8cbb07ce)))))))) (q (q (q (q (q (q (q (w 0xe5c64e88990b36 0x28445aa8649079a 0x32bc4cb89890aee 0x2624352896509de) (w 0x2a42d781ad01b2 0x1dc419244fd836a 0xb9c2da87c3064b 0x15dc27e84c10c93)) (q (w 0x3640d68a11036a 0x2f72054c0a90b5e 0x3665f985b10a9e 0x6b60bf89a30b69) (w 0x620dac4170a55 0x323a00cc123024a 0x305227ec405081a 0x2f8c205888b09de))) (q (q (w 0x280c5dd8bbf1126 0x1dbc52f89e31386 0xe5c1dd87670ed6 0x1b6444c860705ce) (w 0x21ec44a88851122 0x245a2d7c33f1106 0x21ee48886eb8d4a 0x1e624dcc6d9012d)) (q (w 0x29564cb80170026 0x19644f18c371829 0xb9c1dd8bf70ece 0x30044308877072a) (w 0x2c0620f84ef0b0e 0x181c173837d03a9 0x242c48d88a50736 0x161c4888917123e)))) (q (q (q (w 0x16d42478c0883ab 0x9843e1880701b2 0x259464e806500ba 0x161c49f8995119a) (w 0xb9c60740d98746 0x3661d1858701b2 0xdf65f3860717bd 0x2c0406cc0d903a9)) (q (w 0x2a42d7833f1372 0x32543b341d5812e 0x74c0d581769373 0xe8c09a872904c2) (w 0x9864038a168357 0x1c5c3b3899f0356 0x4441e341ab987e 0x17410f8ab89603))) (q (q (w 0x326413481930322 0x17a4095823303a6 0x2af42058c4d0a56 0x1d9c3b589190e4e) (w 0xeec32b86590cc2 0x161c30382e717ee 0x242c48d88a50736 0x6aa55cc917123e)) (q (w 0x19fa0d5c3950b0e 0x6ac55c4b099782 0x1abc19f84ef0db2 0x1b6406c4ab98b5e) (w 0x2a42d781d51572 0x27aa06cc097067e 0xf8c22541d589de 0x1bf44c445af89b2))))) (q (q (q (q (w 0x10142ce85268dfb 0x15041f084fc9573 0x3ac28688210a56 0x13bc184811102be) (w 0x294c3d64b1783aa 0x247427781d5162e 0x1e42244b37914e 0x2e962678448969f)) (q (w 0x2f1c2ba800d080a 0x15d61c28081023e 0x2ef652483ed088d 0x245c5e3cb371411) (w 0x36404b833f0152 0x66088801897bb 0xeec17386d90f31 0x57c1cb8c3f0ece))) (q (q (w 0x2f7e293852b0aee 0xf1c10b8ad908c5 0x18f454e4be18796 0x541848111162e) (w 0x294c5ef8c1b17c2 0xc2627781d51572 0x95254ecbdb0e2d 0x2fae2f385e30592)) (q (w 0xdf25a4c9c31691 0x1e641cb8bf185ce 0x1e4c10683bf0eca 0x2b1c2ba47658f2e) (w 0x258c434881f03ea 0x342cd852697e7 0x2b42601c63d0d2e 0x32568c5270aee)))) (q (q (q (w 0x1a6c27a8321196e 0x133c01c803715a2 0x112452484470962 0x2e341be4c158102) (w 0x20b441288191052 0xe5c60a8c17901e 0x16be04085ae982b 0x218c42c8bf110ed)) (q (w 0x265a42cc39710e6 0x18cc463893b17e2 0x21640fa8ac70aea 0x1caa2bac39704ba) (w 0x16bc2ba886f158e 0xe5c60a8405182e 0x15d612e876517e6 0x2f5c437885910d1))) (q (q (w 0xc2435786d90aea 0x4c03c8a488aeb 0x1122319c963103e 0x139659d807909ca) (w 0x20a45c6839706f9 0x20b4412872b9032 0x13945de8079101e 0x14b427a859d0c66)) (q (w 0x1c206816514a6 0x1d9427b8bde89cb 0xb9c3038a308c67 0x1d964ae896512be) (w 0x1d942a880f913f9 0x133c1e68c0317d6 0x16bc22484470962 0x207a2d7c25d0102)))))) (q (q (q (q (q (w 0x203c41688250e56 0x16be2d786328e57 0x181c5dd8b230fa1 0x249c4b2895f05ce) (w 0x2882319c95d12c2 0x260c3b2c2e70476 0x102c35289891053 0x1cac2d7840b0c66)) (q (w 0xc2427285750db2 0xcfc05480d917ba 0x13b2272c0970d5e 0x1122276c4491492) (w 0x1722276c4ed0942 0x23c5de45758c7a 0x11240168442811f 0x18ce1f684428b5f))) (q (q (w 0xeea184c309166d 0xe5c395cbdb0ece 0x8ec2fa8c9890b3 0x25744af8873872e) (w 0x5f464485b493fb 0x1dac3b789c31406 0x16bc25883970776 0x23e12e8173011e)) (q (w 0x1ac30384c70c91 0x28c443989909463 0x1a5c02585770bce 0x5945298bbd0a5a) (w 0x1ac05e808f000e 0x280c5f1408f85ca 0x2f9c3b5876f1386 0x26244ae83970776)))) (q (q (q (w 0x23c4c288bf1266 0x230c1be408f85ca 0x8ac4c88937131a 0x24cc5f18988817b) (w 0x280c05e8985117e 0x2f9c3b5876f1386 0x102c4fe83970776 0x1b64172808f07de)) (q (w 0x1ac06c830917ba 0x2a419f86af09ca 0x161c5fb408f812e 0x36632c80bd8736) (w 0x21620d5c1ab1131 0x444286430985ce 0x21ce11d8c9889cb 0x2eec3e8875f1515))) (q (q (w 0x24dc1be49fd8476 0x1f8c5dd8bd517a6 0x1dac3b68a5f157a 0xb9c1cb83bb0ece) (w 0x10e427283c686fb 0x28c60ea84ef081a 0x1112591c12b065d 0x2cde04083e309b2)) (q (w 0x14c518801502d5 0x28c627788210a4e 0x220a59dc4f90775 0xb9c32c80bd178e) (w 0xcfc48b891f1232 0x23c358861d0c46 0x1e625dec0a9012e 0x21dc0d58b1714a6))))) (q (q (q (q (w 0x7542778997119e 0x2c5e2bb88588357 0x6ac17381731462 0x149c0af8be09463) (w 0x294c55c8c1b1042 0xb9c5188b1709de 0x13bc60081d50356 0x188c5de86fd0357)) (q (w 0x2a404786b1067e 0x2eec4af4a31812e 0xdf44998be2962f 0x2efc5ea8bd3162e) (w 0x270c55e87e31406 0x1db43b78a5f13c6 0xe5c1dd87670ed6 0x6ac2f68a3105ce))) (q (q (w 0xcfc311861d177a 0x25c054808f0d62 0x2a627b83c8811f 0x6ae2d889f30d9d) (w 0x33a1bec09f039d 0x1d024f9c2f30162 0x2efc1c785b105ba 0x1d9c3b789e31406)) (q (w 0x12c425984b906b2 0x8e44b68499155a 0x25c412f82650476 0x25bc49588b71172) (w 0x18340388b550cea 0x244c352839712d6 0x25c18886d9067e 0x97e047896b1292)))) (q (q (q (w 0x23c04b833f1225 0xd6411d826486b3 0x19d412f861712da 0x25bc49588b7012e) (w 0x23c4b5894900e2 0x1cf438a8c8284bf 0xe6c5e686a50e42 0xb9c38883bb072e)) (q (w 0x183412f89730982 0x22dc188894900e2 0x97e047896b1256 0xc82132c6a512b1) (w 0x25a24cc0310d36 0x1f8c58f4711965e 0x1db44db89e3157a 0xe5c1dd87670ed6))) (q (q (w 0x1c444b9860705ce 0x25ac4b7892b116e 0x25b2388c359011e 0x188c30e897313fa) (w 0x97c1ac87110bda 0x223204bc08f012e 0x1dfc201425f826a 0x1c460368c7286b3)) (q (w 0x1c56472833b122d 0x1d0609a83950655 0xfa24b7c3ef0a4d 0xfbc2164a3188fe) (w 0x124e24985b4962f 0xcb21ffc04507fd 0x1d0c3788bb70482 0x122c2e94b1f8e8e))))))) (q (q (q (q (q (w 0x124e249848f891e 0xf0c1e0842b1245 0x34401380ce96ab 0xb8617083bc977b) (w 0x176e2ed84a70835 0x16d25e3ca030fe5 0x9c0524bdd8986 0x17125efc0cf01a2)) (q (w 0x2fc62cc8be38996 0x7b40f582cb0171 0xeac14483ae8173 0x120c0e280a48757) (w 0x32c068829f005e 0x296252841c805f 0x14420e2c6dd0d85 0x201436a429f8aca))) (q (q (w 0x2fce2bb8a16875f 0x1e12601c7e30cfd 0xd940d2478587ea 0x305e0aa8a0e982b) (w 0x2ac25b9c04b16e5 0x27c428c4c2b87ea 0x16d2619c5b113e3 0x180c4764c37978e)) (q (w 0x26cc4d04c3f91ca 0x317e03d83c898b3 0x31be29484a50835 0x174a639c4f70a56) (w 0x1b521f9c65b07e6 0xe6c2c38c838cb2 0x19fc58e85b69913 0x23742fe88e6991f)))) (q (q (q (w 0x326e01c8230992f 0x179264ec3e50461 0xeba00fc5e3003e 0x14621d7c6590dea) (w 0x58c3c74ca79366 0x13bc2954cab82ba 0x327664e85109967 0x32d609281110f1d)) (q (w 0x2eaa65bcae90ba9 0x4ec3794bab87aa 0x32f622785190262 0x197c1f88a3b0939) (w 0x27ec2e9449d9366 0x1ff433d4a3b8a3a 0x331e1e68508998b 0x1e12664c4ef0a11))) (q (q (w 0x26cc28d478580da 0x33363c084329997 0x1a3a667c5650d95 0x6bc0e94cd189c2) (w 0x334e57486d0835f 0x171266ac1691965 0x8441944cd789c2 0x336e09e851a99b3)) (q (w 0x139c216806d1031 0x33761e083c30962 0x249a66fc6a71265 0x3942944ce18d52) (w 0x142a671c5410a86 0x24ca672c509006e 0x1d6c3e685d70bea 0x339e1e1823b065a))))) (q (q (q (q (w 0x24bc674c6db0b81 0x2ebe1e08071175e 0x248c2058ce7126d 0x218c60e8927175e) (w 0x4ac0b581d90336 0x150c48585290a4e 0x338c1df853b0a82 0xd2c41f834911b2)) (q (w 0x21625d7ccdf11e6 0x339e1738ce38b0e 0x1c4479834911b1 0x4f44e4817d01fe) (w 0x248c66d87ab0e42 0x3102675c92b0786 0x1c8409e853b0a86 0x31061e18cdb0f56))) (q (q (w 0xd240be807111b1 0x33ac620892699db 0x332c3b34c419256 0x2064675c2eb0776) (w 0x16fc36f84e3127e 0x4f41e183970b82 0x1ac2677c5410a76 0xeea21fc509087e)) (q (w 0x66c4428cf1872a 0x3e43d588630ee2 0x10fc4938b5119b6 0x16ec270893f05d6) (w 0x10fe29d85430786 0x1b7c49f839719d5 0x4f41e1843f0b7a 0x10fe67785410a76)))) (q (q (w 0x2d462c789d70a3d 0x20640fe8885072a 0x33bc09e83c3087e 0x3e42a88502887f) (w 0x39e2bf80e699d7 0x24bc1e18cef99b6 0x10fe4958c41087e 0xe240cd88411109)) (q (w 0x1eac3af83650696 0x14ec36386c30556 0x20fc1e18abf0a8a 0x242c5d7892b087e) (w 0xa8b 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1703885830509216145507382959587332),(6,1053962173398220933),(9,1053962173398220935),(11,1053962173398220947),(12,959366236432547868),(15,9187550532977523703905),(23,66800826099900788803485832),(24,11275640973),(71,7932915156559746899993),(75,815204864639705113),(82,1035950524204638342),(84,968389929234120836),(92,549707643026093256057979797638),(94,60479649480735),(108,508963389251649567),(115,188572754436151),(130,176473294143496),(164,1744450650320982405170890815881220),(166,6752319063033396625460),(171,193528878342238),(183,963870386419859607),(184,3449191),(206,436896997308817430),(213,60479649857628),(214,3579091732646768836616),(215,708130115659372115451963482134),(218,1040449725516660871),(226,1126032413833306332),(234,968391031363379333),(248,226505905651804),(262,80273342496803),(276,176473294159880),(277,31133566412661804285370376),(279,12684951717),(280,94569275629700),(289,10847144907794660253702),(290,10847144912193109417990),(298,819750800968704134),(299,1035927981531660455),(300,1035923583082487942),(301,1035927981128999046),(303,7895918079571503816727),(304,28991799351),(306,117661972078678),(312,12987016795678822875185),(318,262461726587306266396180365340),(335,123709353918612),(337,10920981453922841731110),(338,837769598330101906),(352,7047444454062500708488),(354,12214255669),(368,175925887344657),(388,62128715653161),(391,131407076245678),(402,130870057143775310284791816),(403,279253416688271382),(408,1909574074452197407),(416,84116263829544),(428,15053002578593220976646),(432,1878035133500973082),(435,67102098387169056237207694),(436,124258908332187),(438,75564874335441879278280861),(446,66498484090639526938181777),(448,1053946228331790493),(455,63472786966907651102848931731830308898),(463,210013029621791),(469,12819284126),(470,12819210398),(471,1544796801508032574),(476,210560637960240),(479,80273342496835),(482,887298196832829572),(483,896305396087570564),(484,950348591616016516),(485,124804368744580),(493,14228717640),(494,11953868506667541897220),(495,11953940565911115702276),(500,112163609419908),(501,116561655931012),(502,116561924366468),(505,13208377720715449327689),(511,12027664488512367419431),(512,12027736546106405347334),(513,12027736550504854511622),(524,963883583378350214),(525,1035941177416278150),(526,1035945575865442438),(531,194071185047614),(543,75263712908770487814250521),(551,15053020595190753755202),(553,923326993851793540),(556,932334193106534532),(559,986377388634980484),(561,119860593524899),(569,129661279064764051601522700),(583,1612345848116158543),(584,108312969494662),(585,13209454081026391023695),(588,7785372775352454250637),(590,124825760262757319745069129),(612,2271892346101135253292025345753104),(626,959382182505652371),(628,25636298783),(630,594281344819665938696702656648),(636,176479200403518),(638,579421832775745762476176982148),(639,1121528812125200541),(666,1860038329325281306),(668,270242367599198216),(670,27716862014),(674,633900563826879356052586635331),(687,11207630896),(696,959379434061930644),(698,1884387),(701,15053047628335000698926),(706,1261048030589820948),(727,1044949476249747589),(740,15705358563),(741,61150491679154695724429164440912732168),(749,1076488417469587590),(750,210562986991686),(751,5838921759),(752,175925887311889),(793,70125519893996631152443524),(804,2292169806060729590862042806558728),(805,1639370194458083372),(809,14130714927699797540912),(810,131957301805228),(817,8892375605648435830950),(819,13503521126143398363182),(824,131957436039342),(825,131957435981998),(859,12215287862),(860,14362001461),(875,197369719930942),(881,14351864145614343290884),(882,1261037034399662085),(883,14499438098204019703812),(884,89464237222577360865640456),(885,12214509622),(886,6715317457704702353462),(887,14352044302795457003554),(888,14942159955973048942596),(889,15089733908562725355524),(890,3514711),(891,66497856775239681491239059),(892,180871340670984),(893,1544791853705510950),(894,16107864176),(895,11843318661460032880688),(896,963862685744357416),(898,1126024165952250003),(900,3318031),(901,3481873),(902,3547409),(904,99135754568056224505602065),(905,63475173286816934754680979),(906,99512513642536),(909,118211593429015),(911,3514649),(912,3547417),(913,62870046267194771252543621),(914,3547421),(915,3383583),(916,3547423),(917,51681207705648),(920,3350823),(923,756683907134595081),(924,3481897),(926,3547433),(927,14499618255385133416482),(928,170427993546777),(929,14610298719827390726178),(930,14499618272979467206722),(931,14905446625006743552034),(932,15089914065743839068194),(935,14227767349),(937,3547445),(938,2548009),(940,3449143),(943,3547447),(944,14794766178158820032578),(945,16643981397),(946,62129319632937),(952,3547457),(953,3252551),(956,140754200436967),(957,3318087),(958,3318109),(961,8153843723933021536264),(962,34155954825245761330159633),(963,3481929),(964,2941225),(966,14942340130748496445506),(967,756685010740740136),(968,14610298737421724516418),(969,80273342496868),(970,900800198816596040),(971,954843394345042004),(972,1080944183911415920),(973,963850593599782998),(974,1040453574143418569),(975,3416405),(977,117661971955765),(978,4169459615997977411632),(980,53332488675398),(982,819735405523927094),(983,16712081639),(985,1035908187637710950),(986,684627416702812184),(991,123159530176565),(992,1008886589873487968),(994,3416421),(995,163281637924902),(996,71937838568131166416920721),(997,123709354033300),(998,3481959),(1001,163281637965872),(1004,810728206269186100),(1005,128455710593099385316646937),(1008,633900866870225203179308826786),(1009,3481969),(1010,657604719426961424),(1012,120960977641672),(1014,3449209),(1015,8892371098750474584199),(1019,3209981195945246973981),(1020,8892371098750474723463),(1021,64383085325809946853523590),(1022,3137905),(1023,8301994210401719582854),(1032,109959283810345),(1037,1117012568181407864),(1040,122060220833942),(1044,1035890043413520425),(1056,170430141227039),(1068,6308683824),(1074,238048428613654),(1081,31435871618512959398289416),(1085,14228570166),(1091,711649014467035166),(1108,210560637919254),(1110,1153058959668248780),(1125,9445813959956752916677),(1133,1153053460767875220),(1146,1153053461103419540),(1158,25300549692),(1170,7859069664260307075112),(1172,8892344063958369771656),(1174,1736825),(1176,8486403092793753395252),(1178,1080990366486618164),(1180,1080962874736451636),(1182,1080963974248079414),(1184,109959283875945),(1186,1116972980930379896),(1207,122060220809287),(1231,175925887426591),(1232,1540287703718486089),(1233,2892057),(1234,3579091739243838603272),(1235,210013029589023),(1236,8302025743298779676831),(1237,1265563178176659478),(1238,3468379737509561810952),(1239,3579060201952221798408),(1240,6715326459403781218327),(1241,3383639),(1242,2810185),(1243,3383607),(1244,176475777458198),(1245,154485544902678),(1246,279253415144636436),(1247,34155733401264832295149588),(1248,210013230915615),(1249,3449113),(1250,170427993677865),(1251,1071984270166614182),(1252,1261055728110739476),(1253,210014305050686),(1254,1080990362527146085),(1255,837758051981418645),(1256,2810137),(1257,154487692648470),(1258,423386195406536712),(1259,23019110462),(1260,8302039248048467902494),(1261,120960574455877),(1262,138003474981012),(1263,1153051261744619668),(1264,1396163717401862175),(1265,3383679),(1266,689133764974657566),(1267,8302034753246746697888),(1268,1013428127551529110),(1269,959382182841196677),(1270,990909030104211609),(1271,4169419057209629024276),(1272,194070111248406),(1273,72845455265533977341075596),(1274,210562987049040),(1275,84120693014568),(1276,111225640025578959729721392),(1277,2941271),(1278,508963939410173993),(1279,436900847076171846),(1280,8560329705973257527465),(1281,3514721),(1282,176478126587996),(1283,176478126587984),(1284,116560447184950),(1285,1724931989905834064),(1286,1040449725517078678),(1287,1013428127752511638),(1288,131948442361897),(1289,990909030104408265),(1290,999917328266420359),(1291,25636356151),(1292,23018831920),(1293,1008872844031746144),(1294,2629943),(1295,176475777458214),(1296,3691380774),(1297,3210116313280386670617),(1298,67101249760377172994998414),(1299,237501894344766),(1300,9445818456959310438560),(1301,7464798319496271834376094674976816),(1302,1153058958661296285),(1303,34156213174255431560249392),(1304,130305551278212),(1305,9150274193224595308596),(1306,226505905651792),(1307,2150158270771006118241827568320546),(1308,270242367599198228),(1309,33249297426092078395867158),(1310,7933005284632488460420),(1311,120960709206164),(1312,1153058958325751965),(1313,21476401200),(1314,5866771764703841648776),(1315,117112082505876),(1316,1044947826982305928),(1317,3416373),(1318,1153054010523623612),(1319,1153054009516851357),(1320,118211795779732),(1321,968389382095757447),(1322,8855419053362740494448),(1323,3137857),(1324,118210789007510),(1325,9445818456959444811983),(1326,1013428126947205270),(1327,3383655),(1328,999920078253867162),(1329,1153045214564843725),(1330,3579082725447514095624),(1331,210562785665046),(1332,77379886544987041975279776),(1333,1040445326731427912),(1334,20871364668),(1335,11437260579115939127321),(1336,247718872306884616),(1337,34154847844943360432480276),(1338,13422362677),(1339,13423247432),(1340,89464347903039054343880729),(1341,89464679944432381115809817),(1342,96723511387634440917876796),(1343,12618036865012607475737),(1344,1121512861085368344),(1345,136892821962776),(1346,1121512865716142134),(1347,1121512861085384728),(1348,436896997308817446),(1349,20804198438),(1350,27649359932),(1351,4026982438),(1352,30240126844957),(1353,210562785665094),(1354,2531625),(1355,2629929),(1356,1008928926440472731),(1357,554661822473859659052858130574),(1358,18858360887),(1359,1400671166997774358),(1360,6715317451105014849557),(1361,10200981528),(1362,12080840728),(1363,21475229727),(1364,227055460081734),(1365,3449161),(1366,31435650401713008532815880),(1367,31435650392705809278091272),(1368,31435650401713008532832264),(1369,3137847),(1370,51681207705638),(1371,163279154626568),(1372,968389382498754719),(1373,1053946228801650850),(1374,3449129),(1375,188022998622278),(1376,10201243672),(1377,14228324376),(1378,31433842382079911780335624),(1379,120410952949917),(1380,21475287088),(1381,62870636662092569238446216),(1382,2629913),(1383,23690199102),(1384,7933045816475016364094),(1385,53331683164191),(1386,210014305050718),(1387,3394583752915957219336),(1388,124259512500402),(1389,14130714927699528908848),(1390,436900847075967036),(1391,1585329197751697481),(1392,391851654179504150),(1393,175929444081695),(1394,945820043848148902110520770594),(1395,34155733401264832295256072),(1396,3137895),(1397,1013428127752904902),(1398,3514697),(1399,2695465),(1400,238045945298952),(1401,153941761531912),(1402,1585329197751713809),(1403,810733700538114069),(1404,14647012050793696116740),(1405,123709756727494),(1406,99135643779503741924089881),(1407,67102393593621030745907350),(1408,64382642513860942950875268),(1409,900818887225417780),(1410,1261048029516038149),(1411,900819986737045558),(1412,67798091991572551582523688412303081520),(1413,70730683680981960566825122),(1414,227055661408326),(1415,99136086609449551411879961),(1416,31435650392705809278074888),(1417,99136086640987943144570948),(1418,99135754459968184181399577),(1419,12101960372664677203976),(1420,118210788769939),(1421,72541747719780215866728457),(1422,3023201),(1423,3456759802610970293228846661400988420552146948),(1424,13023869734385554604100),(1425,1396198901773951014),(1426,99136086627470547662479430),(1427,75566055071195379098968221),(1428,2531609),(1429,1121506270525325366),(1430,1474645),(1431,16712081640),(1432,12080291892),(1433,118210789040275),(1434,27716411430),(1435,923348437818286213),(1436,2695449),(1437,62129319690288),(1438,180871340654600),(1439,1396146123605008409),(1440,6161680929068318793736),(1441,9150553435095270719608),(1442,16711491669),(1443,66497856775238581375606917),(1444,18858098736),(1445,900799093062967305),(1446,2287643984011888607240),(1447,8560226109437932347527),(1448,391851654649208854),(1449,193529012559964),(1450,1477290635920277571),(1451,13208332683068834390054),(1452,279249566853939220),(1453,274853821881965740856030101538),(1454,12654934849062871531528),(1455,15200626083974682902576),(1456,436900846740570182),(1457,1153045213423935648),(1458,1121525515468800072),(1459,9445818456959444705440),(1460,9445746393866908729503),(1461,9445818456958974943392),(1462,9445746396066401747101),(1463,1035937873579024425),(1464,1080990368634101844),(1465,1044962122310688903),(1466,959382182505652377),(1467,12101951378660031799304),(1468,968391031027835033),(1469,9445800442560800989344),(1470,1067447680156934276),(1471,5030626909475928572693020187893799),(1472,1013430327111630998),(1473,131949516365865),(1474,67102393539577835217404049),(1475,176478999003198),(1476,1724930340168450070),(1477,13577312604388730921008),(1478,131951059410985),(1479,66497856797758229383905413),(1480,544757999263912821904232202372),(1481,5838725142),(1482,1116971880478548009),(1483,8892371098750475092104),(1484,25300549680),(1485,900819991636017215),(1486,12080586852),(1487,1474681),(1488,77380476908367339419508946),(1489,14094443002827449352254),(1490,8560221605838304977032),(1491,21476384816),(1492,5030582332149091832394836868268180),(1493,102762421323924269040902169),(1494,99136086640987943144554504),(1495,75263712913288936754823235),(1496,131957301805221),(1497,968389381894357087),(1498,17614360195764927671581866039235985412),(1499,119988322814686348131360772),(1500,13208364209916567019561),(1501,13208377720715449131049),(1502,7674638256168252850309),(1503,210013231210558),(1504,123314603042287727034376258),(1505,64079746868077093224218708),(1506,129757137567923),(1507,3088737),(1508,138003139313814),(1509,1261023840260128773),(1510,130568157950968302156636208),(1511,175929444237353),(1512,16644735060),(1513,1657386792460812336),(1514,1333122667527872547),(1515,968373436358566035),(1516,269902968788186869195566759980),(1517,27716730935),(1518,1585320401457192977),(1519,515044718053547161499015979150),(1520,63476206507170135196876932),(1521,9445746397715132653728),(1522,53332622934078),(1523,53332421550142),(1524,193520556793885),(1525,70126220951332925597876358),(1526,1396149973036507155),(1527,136347026006057),(1528,9445746389468392456351),(1529,25637412919),(1530,49187399129987718660769329979488239622),(1531,60479448268848),(1532,129757137567931),(1533,140752253845691),(1534,887303695062114436),(1535,990910129817165981),(1536,117112082702493),(1537,15680241429891131244592),(1538,15975303740284385574934),(1539,13208337187766832390185),(1540,1720435537305067551),(1541,959366236432547907),(1542,991299),(1543,6308741168),(1544,14362288214),(1545,14610298741271156064322),(1546,981888633085845650),(1547,1013428127752511641),(1548,10367538587771379154952),(1549,117112082899145),(1550,990909030104211589),(1551,9150589481488032718968),(1552,74961333861926786544353400),(1553,53331683049503),(1554,1002751380351690879196421210116),(1555,1612350795985772614),(1556,886440029462153668466274345064),(1557,257522661590305910379017478152),(1558,66527433293872),(1559,257520847316015645218132074504),(1560,1585329197751697485),(1561,436900847076171798),(1562,1261048030589820950),(1563,207264452165712),(1564,20804198422),(1565,1396149973036556313),(1566,89464348038150891455676424),(1567,1080956277666684968),(1569,544758000333995134208894566557),(1570,968387732626989206),(1571,25635987503),(1572,153941627314184),(1573,74960337607122626161082516),(1574,89464348029139843910148101),(1575,1053962173398220900),(1576,12101519016052501323801),(1577,1040449725718405270),(1578,1396146124343336982),(1579,1333122667058061320),(1580,1860043277261791305),(1581,18858582120),(1582,980480551227314684194674253890),(1583,63778253305456582278062212),(1584,144295177675538914102297893818098975293444),(1585,9445723861023552995476),(1586,25636462686),(1587,25636356155),(1588,36558131129543863999969552932295352328),(1589,99135754491495030974652441),(1590,210030344020047),(1591,69521167673658758919274630),(1592,1703885830509216145508482672541700),(1593,8486470657787508711558),(1594,194065480204296),(1595,51681207738397),(1596,14905446625006944854050),(1597,10367538570177045381128),(1598,31433842382078812268691464),(1599,3088713),(1600,8117535783463230546077),(1601,1720437186975481918),(1602,7932955736241568268447),(1603,118210788769887),(1604,1720437186975506463),(1605,210013231112254),(1606,855784546460033047),(1607,34156213156237184021954608),(1608,8892375605650314944687),(1609,981902380337037398),(1610,227053312335894),(1611,8486403086198965608488),(1612,3837202016899514548232),(1613,108313439436965),(1614,66498779297098099254927508),(1615,23690199095),(1616,29058646076),(1617,25637544030),(1618,968389382095954055),(1619,227055460081686),(1620,136353669906533),(1621,6752265023136403062824),(1622,959382182773817476),(1623,959382182774087827),(1624,67103316034419602213765266),(1625,118211795796118),(1626,7859128219301800099880),(1627,1724939137402593318),(1628,8634058124478226432197),(1629,70730204187254127261712532),(1630,465523892125557326400555437714272176775172),(1631,210013230972959),(1632,2941239),(1633,14942340134597927993410),(1634,14130714927699797540944),(1635,120960574963781),(1636,120960709206212),(1637,227054990180374),(1638,15200585535083281694728),(1639,1153051262080164028),(1640,77380144848956865694474416),(1641,24092983358),(1642,968391031162069127),(1643,9445818456959444656288),(1644,170428463505443),(1645,1540278906014588953),(1646,99140809552467940352745497),(1647,548917),(1648,14227628085),(1649,53330005327903),(1650,120960574963845),(1651,508960087898136607),(1652,1121520017173348512),(1653,12544222866020157857817),(1654,84633994666764418811109398),(1655,436896997308817433),(1656,175925551824927)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695528,get4 s2695528 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695528 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fda620c1890b81 0x218c40c87f785ca 0x7ec1008205110a 0xd342e088f311b2) (w 0x15042a2892f0696 0x10fc41f892b0a76 0x2afa21fc90b175e 0x1b6c497854581ce)) (q (w 0x2ebc49583c3087e 0x163c5c4443f9216 0x336a5c4c14509d2 0x21943d54baf8786) (w 0x33d627085bc99e7 0x48467bc3e50a21 0x33ee350892699f3 0x142c60586a311e5))) (q (q (w 0x14ee29d854319f6 0x302e36e84e70b85 0x250a67dc4e11245 0x178a21fc43f0a76) (w 0x15fc4eb453b880e 0x33f61e189d7957e 0x632602cc050f55 0x33fe089807f80fe)) (q (w 0x2d424f3c59513cd 0x147a5a8c1450786 0xefa602c3c3180a 0x1344680c017001a) (w 0xf0c30a84309a07 0xf0c6034d058782 0x340e26d8d029a0f 0x18546828c7f0d59)))) (q (q (q (w 0x102c2234d0580e2 0x342e2b986c89a13 0x34363f589b319b5 0x1934319c5af0c65) (w 0xefa687ccd109c2 0x33ea688c0df0242 0x334c2e94cdd99ba 0x4f46794cfb8cb2)) (q (w 0x149c20885c89a27 0x68400683690b3a 0x33942b9856f034a 0x24ec67e892b09de) (w 0x32e267ec397077e 0x1ffc14f859908f2 0x7dc68885c10b8e 0x1b0c1b281a7034a))) (q (q (w 0x159467286930d8e 0xefc49d88ab0db6 0x344635388f2877f 0xefe1df8cfd125d) (w 0x249c67ec6a51265 0x30344a183bf1a2b 0x2eba1dfc90b087e 0x28b268bc13d19e6)) (q (w 0x134c2e24a2d8db6 0x14a4252852a9a33 0x1aa41a588f29a37 0x288e1e18a23107e) (w 0x288e51187cb124d 0x218c0cb8b511109 0xe5c06f80e91446 0x15a451f8d149447))))) (q (q (q (q (w 0x24ac2948595002e 0x3a406f893b1446 0x12942d14a2381ca 0x2d4449585290a56) (w 0x23c41f4b51910a 0x23cc1a4834b11b2 0x201c3b883b706ee 0x14a449585770da6)) (q (w 0x218c4eb83971256 0x288c4978b51032e 0x39407483c3072e 0x288e2b78a3e93af) (w 0x23ca5a8c61d0d61 0xe5c1db4d1d99be 0x242c4eb83be9a3f 0xefe6068943087e))) (q (q (w 0x10fe285847d0a19 0x275e49b8d0711b1 0xeda690c6011a0d 0xb941dd4d239372) (w 0x102c30e8a489a4b 0x340e49d8d029a4f 0x301267dc3c319f5 0x1b42602c3a30b1e)) (q (w 0x1f344018d29872e 0xf0c09e851e9a57 0x34be36f86b09a5b 0x248a698c3971395) (w 0x7f42e24d3395fa 0x206459f84e7110a 0x18b43e882e50ebe 0x173c683823b0456)))) (q (q (q (w 0x24cc12e85ed0786 0x149c0298528967f 0x6946008d109a6b 0x3c49985c906d2) (w 0xefc2778d350a82 0x11fc32a43699276 0x15cc68585090b93 0x684141836506d6)) (q (w 0x185c29581e7034e 0x34d42a08369082e 0x34541df800f09de 0xf041e18b1283cf) (w 0x594209852c86d3 0x34de1a488f286d7 0x33ea69cc4ef1a69 0x1b5c2e94d3b8bf6))) (q (q (w 0x1b6449f8659072e 0x24fc2f789329a7b 0x33ea69fc6b10db2 0x34fc49f8cfb872e) (w 0x34fe48586b10db2 0x34fa69ec3c31a79 0x12ac3384d3f83ce 0x35062f385e304a2)) (q (w 0x14b425084f50025 0x1442248a490a56 0x5942974d438096 0x17a425585a29a8b) (w 0x34d40b280510a82 0x150634b84170a56 0x15046a3c6db0d61 0x2cbc6a0852c8a83)))))) (q (q (q (q (q (w 0x105c2a085e700a2 0xefc0f38d3f126e 0x1506028852a83cf 0x34fe0fb856d0b81) (w 0x336a2a2c3c30a89 0x1c46a0c431136a 0xd2c46c883f0c26 0x35261e083c30692)) (q (w 0x352e2a286db125d 0x24fa6a6cd491a39 0x2d444918d4d0ef2 0x79c495890b1a96) (w 0x35363af8c389a97 0x1b7c49f85f919f5 0x353e6a4893e99f7 0x30526a8c5770b79))) (q (q (w 0x15944ef8ccf0246 0x16640dc81a09aa7 0x4c2de85c7053e 0x354c326868507d2) (w 0x1594003800f0fd2 0x33f449386b11a9e 0x24bc67d841f1276 0xfa20d0c9371a3a)) (q (w 0x1b40be41b98c9a 0x6860d0892a99f7 0x22140a2818f1809 0xe5c69d418f9256) (w 0x1124534844a980b 0x20fa67ec07b03f6 0x138467e8d179a2e 0x33f648583bf1276)))) (q (q (q (w 0x301446c834d1a2d 0x63c1cb8cfd127e 0x24bc0d089230db6 0x79c4958d4b126e) (w 0x23620c7c90b077e 0x18a449f8cfd980a 0x684491818f0c46 0xefc0f38d4b126e)) (q (w 0x8ec55a418f9216 0x8ec54441a1872e 0x24ac2a2818e877f 0x250a0c7c90b03ce) (w 0x63e0c781e7981a 0x291a68bc4ef1835 0x352e2778d3b822e 0x1ab26a7c6930d8d))) (q (q (w 0x1a4c69a4d538fd6 0x2dee5bd86ca9aab 0x340a6abc5971429 0x13cc2854d038026) (w 0x34060098d009ab3 0x340e268893b1a05 0x16fa49dc93b1a01 0x16445304d018b32)) (q (w 0x16442ca893a94c3 0x51454f88409ab7 0x142434986c2953f 0x16f26aec47508f2) (w 0x169a6afc5690db6 0x288c6704d6183f6 0x171c0fd85a70312 0x15a41a588f30db6))))) (q (q (q (q (w 0x357e22a84511abe 0x24fc3ad87cd184d 0x187c3128c3b126e 0x165c35888850bda) (w 0x358e1cb86db0786 0xd3a689cd131a59 0xe5c689892b1ac6 0x30344a1883f0622)) (q (w 0x15a42de85771216 0x30344a186db1abe 0x185c184893e9a5b 0x1d6c3e68d07126e) (w 0xd242f6874111b2 0x24ac2cb86b1110a 0x20fc2bb83971a26 0x250a689c6db1abe))) (q (q (w 0x344c5318c0d0db6 0x250c4858d2d11e6 0xf042814d13981a 0x14b40958cec8a07) (w 0x140c3d087210822 0x249c07c8baf1256 0x15242ac85651276 0x187449189b30b7a)) (q (w 0x297c2f68d07126e 0x218a281c34b107e 0x356c2de85030ada 0x18744918d491256) (w 0x297c2f68d07126e 0x250c48589331a22 0x3472281cd13181a 0x140c46c88638692)))) (q (q (q (w 0x30e2281cc0d1286 0x140c3584ced827a 0x33f2281cc0d1286 0x250a67ec8f30692) (w 0x33f2683cc0d0d62 0x242c606894319be 0xbac262867e99fb 0xd2c628883e9a23)) (q (w 0x24cc46c86a711e6 0x24dc30e861f1246 0x140c3c08d0719fa 0x2212281cc0d1286) (w 0xf0c2c98a9f953e 0x166454f4c518aee 0x15dc1e18c511276 0x248a54fcd5b1256))) (q (q (w 0x1ac43118b3f00e2 0xd241a588d9107e 0x23cc2b28ce0967f 0x24dc54f85bd167e) (w 0x344c281893f0ef2 0x1b6c4858c0d1286 0x3452281cc0d1286 0x1a444564a9f8aca)) (q (w 0x348411989370bd6 0x1e0439e8a5f04da 0xba4037842f0f16 0x127c49f89231032) (w 0x340c26584d30946 0x12c41e083c31276 0x1a1432a48198db6 0x1acc36386c30556))))))) (q (q (q (q (q (q (w 0x1ac42f68a9f1032 0x250c36d85031216 0x18943584819981a 0x218c4a14a9f8dbe) (w 0x206640c88d9181a 0x206423b8d5d1a29 0x2aac3b545038a06 0x250c36d85029033)) (q (w 0xda44974503981a 0xda63c385ed0a06 0x248c314861d13ad 0x17b448587cd06d2) (w 0x20fc5d7809686d3 0x140c497890b0696 0x24cc35388f310c7 0xda43d3862911b2))) (q (q (w 0xda43d3886293af 0x297c61343699a3a 0x17b41e18b550f02 0x24bc4eb89230982) (w 0x236430f89370a06 0x19fa1b4c6b106d2 0x151449747a785ce 0x24ca2a2c90b0a06)) (q (w 0x23c46c48638c0a 0x24ac281892f0692 0x19dc3af8a26811f 0x2b3c42c832b0b6a) (w 0x1e7450685770256 0x23cc354892709de 0xe5c281892f011e 0x23e2a2892b1216)))) (q (q (q (w 0x102c5f58d430bcd 0xd2c68e49d78c3a 0x23e047883f144f 0x34f456786790b69) (w 0xe5c293857717ee 0x13bc281892f0cb2 0xd2447986a9124e 0x23c49b8c0511b2)) (q (w 0x1514495890b06d2 0x24cc2f78d3c967f 0x1acc2ae85470aee 0x13bc59f84051276) (w 0x23cc35489271a2e 0x24dc60288d90692 0x1514495818f011e 0x34da047c90b06d2))) (q (q (w 0x63e17388d90d4e 0x24cc0c787711591 0x248c2608b550f16 0x242c0478503125e) (w 0xda64fa86d4831f 0x23c4918863031d 0x63e31186b0811f 0x55441048638db2)) (q (w 0x24ae08b8a3e9217 0x24ee26f809f01a5 0x97404b8a27069d 0x20fc2a28503125e) (w 0x18945974503944e 0x24fc28188d90a8b 0x18ba047c1e7011e 0x101c22441e784ba))))) (q (q (q (q (w 0x289e12a85e48a07 0x2a3259fc6a31285 0x47451f4a8d86ee 0x2ebe27a852896ab) (w 0xcf41a28b3f11e5 0x290c19c4b3f811e 0x314625885c2980b 0x168a670c5650a11)) (q (w 0x15243644cfd88aa 0x341e17283b29a07 0x341659f8d05107d 0x1e5a689c0810889) (w 0x258c009800d002e 0x42408c87969a2b 0x14a420b80a88213 0xb0c33840a98a5a))) (q (q (w 0x11c4298844e8587 0xfce2fc83f29a3b 0x2fe6148838117f1 0x1ed2690c60f0d59) (w 0x21440068013002e 0x156427a8a609a5b 0x34de09e832a94c3 0xd8c1484d3d936e)) (q (w 0x21dc2b9896486c7 0x29526a1c0f701fe 0x291252ac997001a 0x158c5094a4582a2) (w 0x356e24584009a93 0x1cca6afc57f0a31 0xb9c5ea8d63966a 0x8442f68623119a)))) (q (q (q (w 0x1bd440284e89acb 0x2d5c4fd851c9acf 0xb9c5ea49fb87ea 0x16d421085169ad3) (w 0x1c41fa89ae8843 0x35ae2608aae935f 0x22fa6b6c5870b61 0xcfc6b7c8d10d3e)) (q (w 0x2e4e09b8b929ae3 0x5e26b9c5770a31 0x1dcc3eb4d7598b6 0x35e630588be9aef) (w 0x35ee273820501a1 0x5fa6bec57f0d9d 0x18446b44d7f80d6 0x36062b28b549ad3))) (q (q (w 0x2a2a6c1c609117d 0x180c45f4d858422 0x23346b18d689b0f 0x358a6c4c2110dba) (w 0x5c1064d8b8422 0x120c29b800d0026 0x34c2e285c7095a 0x203c10284e71af6)) (q (w 0x233402c82d305ca 0x362c6b48c5717aa 0x22746bc8d89118e 0x22941a5834711a2) (w 0x26dc6a944839ae2 0x23346c382111516 0x229436d86dd11a2 0x1f43f7480f9ae2)))))) (q (q (q (q (q (w 0x227446188cd041a 0x182c2f886030222 0x13bc0ea88bf0f96 0x15946b985bc841b) (w 0x13846c388cc9187 0x83445b813d1186 0x203c6c2875d0dea 0x35c44528483106a)) (q (w 0x22ba106c6a11166 0x1fac356820d1b06 0x35c44528d85136e 0x203c2f686b0841b) (w 0x1ac2459c20d11a2 0x203e10688d1101e 0x203c1068d6511a1 0x9aa407cd71114a))) (q (q (w 0x203c45780711ac6 0x20d410782111166 0x120e6b888a50906 0x234424183491139) (w 0x3594457420d841a 0x1d6c39c826b00e2 0x83c108813d065a 0x1ac42f68349113a)) (q (w 0x20d2107cd71114a 0x20d2107c20f0696 0x2274107834b012e 0x83610688bb0692) (w 0x35ba107c25d06a9 0x287466c420d841a 0xd2444e82e70776 0x8346b786d9119a)))) (q (q (q (w 0x8366b888a5072e 0x1b42108c6d70ba9 0x2eca241c3971566 0x15dc56a46d787de) (w 0x20d626185b6901f 0x22762f284a70831 0x2296125840f0bcd 0x22be24282ad0ca9)) (q (w 0x143a459c54f1861 0x1a9c45048b78d26 0x39c6af420d841a 0x22fa45dc13d1143) (w 0xbbc565420d841a 0x15946a787ca917f 0x231e25085c69187 0x16d2466c4690aa9))) (q (q (w 0x2f341dd48d18962 0x193426d868e9767 0x2dee2b48b7a97ab 0x30c610284e70b89) (w 0x2b5262bc4ef0f95 0x2cfc41f4cd995d2 0x42608e8108907f 0x175259fc5f10bad)) (q (w 0x11dc6ae4d538be2 0x337666e883e9abb 0x1fa268ec6351a39 0x17ec5dd47e98aba) (w 0x309e2f78c269777 0x2e42639c00f18e5 0x18d45ec4b91823a 0x12762c6849c97b3))))) (q (q (q (q (w 0xc0a687c6dd1a1d 0x1692180c30104fe 0x2ee2181c5a108b6 0x13cc65745a18bea) (w 0x127625a849c8b4b 0x2ee62ff860b1305 0x32be477808b105d 0x113a58cc0dd1631)) (q (w 0x30922a5c54b0a9e 0x2902612c20d01ea 0x358e2b9812313ba 0x73a64bcb6f192d) (w 0x7dc0d34d65915e 0x8c40e681cf0012 0x158452041a78062 0x11fc3654a418d66))) (q (q (w 0x27464e88cda9ad3 0xfd46b7c1310a35 0x35ce4e981789ae3 0x174a6bcc35b0651) (w 0x4f40bd4d7b87ea 0x313e4c38c4e9b07 0x361632783830d95 0x146a6c3c1310a31)) (q (w 0x494580451b87ea 0x40a6c4c50b1603 0x40e10686e30e1e 0x25044c4860912a9) (w 0x5142c785188e1f 0x363632b82d09b17 0x363e26384c312a9 0x40a463c8c70b81)))) (q (q (q (w 0x40e09e8141028e 0x15ae26d856b0b85 0xed24fac9f515a9 0xd8a6c8c3971372) (w 0x71c0e482cb0552 0x2a2165c1ed144a 0x54004859702be 0x2b6e56d86d486c7)) (q (w 0x1b3a689c3e51a25 0x1dfc2004d938b12 0x16242c68a369b2b 0x134c0064d97841a) (w 0x1a5c2874d9989ba 0x367609b817c9b37 0x367e2da84690b61 0x2d6a572c20d15c9))) (q (q (w 0x8345da4b5b841a 0x1b8e10686e2976b 0x1bca373c20d0dcd 0x83457c46f3841a) (w 0x1bc610686f095f3 0x1d223a3c20d0e8d 0x8343a14749841a 0x1bbe10686ee8e87)) (q (w 0x52239fc20d0e7d 0x8341c74149841a 0x28de1068a36871f 0x9f263cc20d18f1) (w 0x834630427d841a 0x16106800498c3 0x2eda638c20d18e1 0x83458f4bb7841a)))))))) (q (q (q (q (q (q (q (w 0x8361068cbc963f 0x1e3a65ec39b076d 0x1b644b24da1821e 0x32fe1cd8cbe9b47) (w 0x3696378872f0485 0x23343b0c7610f61 0x129429b85a28f63 0x2be43eb48cd8a56)) (q (w 0x2afc24a83f70cce 0x328440347d79342 0x32fe1cd8cbf1943 0x369e32c85ef0421) (w 0x1ce03986e30e05 0x1b52381c4c10cfd 0x4f46b94da98afe 0x3400987c09b57))) (q (q (w 0x113a6d6c97d002e 0xe3463c4daf8de6 0x35a26d8c3b7077a 0x1a543614d6988fa) (w 0x36d607b88689b67 0x8545854db781fe 0x3a42a181a49617 0x150e09b8d7281d3)) (q (w 0x36e613f82890711 0x36ee12584170bcd 0x36ba6dec2b70ccd 0x46c28843cf879e) (w 0x9242f54dbf87ca 0x18e431f86c49b83 0x371602684189b87 0x371e3c887730801)))) (q (q (q (w 0x29ba6a2c4171a89 0xfd42154a6f8476 0x372e1f785e89b93 0x36525bbc07116ed) (w 0x342c43a4d958de6 0x115c34f8c4e9b9b 0x146222bc46108ba 0x139c344445d8282)) (q (w 0x18ec00f897d0dbe 0xd9a230c63d0c72 0x1a226e7c053009e 0x18e431d84e70dba) (w 0xa2c14282fd05fe 0x21662bf88589ba3 0x374e31e863b0bc5 0x37e01b80df078d))) (q (q (w 0x18ec54482330bc9 0xfbc6e8897d0c7a 0x289a544c91d1ba6 0x18ec5448971082e) (w 0x289e6e9863d0516 0xcf44828223130d 0x9b4134807110a2 0x185435687f50e7a)) (q (w 0x23ac169840b12a6 0xbf417f84611336 0x8cc6e9828b050a 0x18ec31e8a270bca) (w 0x18fc68189fe88c3 0x286428b4a278c72 0xfbc1698a2706de 0x25f423089710afe))))) (q (q (q (q (w 0x1ab2230cdd31ba2 0x115c4cd4a199732 0xbfc2308617144f 0x2c92230c28b050a) (w 0x9cc2f24a8987de 0x18ec22b899b0c3e 0x3382139c4610c7a 0x13bc672446189de)) (q (w 0x37325ccc565164b 0x18e431f836f06ee 0xdc41ba87489a07 0xd2435489049b9b) (w 0x25f40ab8a3e9ba3 0x283c2bb82a501c2 0x225c27788210d3a 0x4f409a8a0312e2))) (q (q (w 0xed46c8876f0256 0xa3c31f89051a06 0x24741cb82d30c7a 0xd0c6e889630692) (w 0x21421dac4571336 0x115c4cd83b5069a 0x2260448448876b 0xa2c14286d905fd)) (q (w 0x261a1dac3b50d62 0x326222bc9050d4e 0x15fc615489780e2 0x266e353890492e3) (w 0x283e3af823b1515 0x19943a14c2b8fea 0xed61da8a268ccb 0x340e1c5812b0671)))) (q (q (q (w 0x266a6e8c1371359 0x374e4c3899b867e 0x3fc56b4dd5923a 0xf5404b8071120a) (w 0xd2c4284dd7930e 0xe5c3538897120a 0xb4c6e9891d0476 0x23ac2f68273131e)) (q (w 0xbfc4c3867516ca 0x9ce1da828b050a 0x9ca145c9e31395 0x1b12139c3b504ee) (w 0x9de31c863f06de 0x1ab2139c273144d 0x1542a043b59856 0x150618983bc80ab))) (q (q (w 0x35f244bca6d1a6d 0x299e2bf813d14ce 0x27d2536c34b08ad 0x1b52615c57f0982) (w 0x299c6ea4d379152 0x18ec00f898f0cb2 0x214436c89970c7a 0x1ac436d897d14da)) (q (w 0xd2404b88ea8c7b 0x29b442886db12fa 0x18f622b86b10c7a 0x2ad26bec9b30a35) (w 0x299c2bf819d0ba2 0xef20cec13d072e 0x19640d54a05940a 0x2ece3b68bb29ba7)))))) (q (q (q (q (q (w 0x37563228643146d 0xef252bca5715a9 0x22a450b4dd9820a 0x18fc2b686c29bb7) (w 0x2a4c56a4ddd8c72 0x375c4b14a9387ea 0x1b0c1c485490ae6 0xa3c31f82851b86)) (q (w 0x25c31e86af0c72 0x1a2c25885ed12e2 0x9cc31c86af0c76 0x185c4c7885100e2) (w 0x2d944cb862511d6 0x1e7c5d549718c7a 0x21d41de89630ed2 0x37741b785490aca))) (q (q (w 0x18e431f8dc30d86 0x21ca43ac63d0d5e 0x2a5c1374873872e 0x241413b8223077a) (w 0xb94439891d067e 0x25c44be84e71056 0x23ac4c7898700e2 0x2d9431286170d16)) (q (w 0x9cc31c863b132e 0x214431e86af0bda 0x9de1a4845684e7 0x263c5dd899b1239) (w 0x280c56f89530c3a 0xef43b3876f14be 0x1b0c2a48dc306de 0x18f4357863f0c72)))) (q (q (q (w 0x9cc13b88eb05ce 0x297c5dd898e88af 0x24744a987670c3a 0xe2419f8875077a) (w 0xa1422b897d1bba 0x370c1b78851051e 0x23ac173863d0d5e 0x9ce4c3827304ee)) (q (w 0x106a13bc3b91395 0x29b41394285809e 0xa3e0338bb684e7 0x26a21dccbb70e85) (w 0x1bc463c44578ace 0x87c16e826e8c73 0x8f41fe8b3e8c77 0x9ce1398a26847b))) (q (q (w 0x12e421a846d0b6d 0x17c373874c8c7b 0x1b4231fc2ed00ce 0x122c28b474d8722) (w 0x214632f867e9057 0x5fc439c0650de1 0x23ae038843490eb 0x1bca482c2e70d01)) (q (w 0x1d0a48ec1310276 0x2f042da49538cc2 0x25c616d874692c7 0x1cfe121873f0e59) (w 0x25f61cc83910e8d 0xb428849879986 0x265e119832e931f 0x2be24cdc9e315a9))))) (q (q (q (q (w 0x24343564a27828e 0x29b611c86f0921b 0x5ea2d6c4c10b59 0x1bca59fc05d0276) (w 0x16246334b65828e 0x12543674bbb889e 0x356c28b4dc38a2e 0xe142b68ba89baf)) (q (w 0x198e12786629bbb 0x9ac13782b30489 0x377e035826e84d7 0xcba6f0c67b1329) (w 0x89c18a4de38ba2 0xb9c5e9422786ea 0x379e12985e69bcb 0x8e00e802304dd))) (q (q (w 0x37a610e83750629 0x15a6f5c6610da9 0xd6c3694ded815a 0xb7c16b87429bdf) (w 0x25dc2b6886e85af 0xaee15d80aa85bf 0xdee10e837b0629 0xa426f8c1b3076d)) (q (w 0x9cc534429184e6 0xe06139838094d3 0x3255dc2731575 0x9cc009400d84e6) (w 0x5e13980168027 0x32ea3f0c2730fc1 0x9cc65c4cbb84e6 0x13f613984fc9973)))) (q (q (q (w 0x2fe24ebc27313ad 0x9cc6cc4bf984e6 0xb2e13982ca9b33 0x2fd2139c2731615) (w 0x343ec42998532 0x2fd61c987469617 0x37ce19e81f31105 0x37d600680170f59)) (q (w 0x1e9a6eec1f71bb9 0x4c3d94df78cb2 0x2c2a6fcc00d002e 0x1e3a585c0170026) (w 0x19ea6fdc00d002e 0xdd43a3446f88de 0x2344944dfd86e2 0x20c4080883a811b))) (q (q (w 0x3fc425410195ee 0x27c32a492991fe 0x37fe0e786c9013a 0x7941c082ef0191) (w 0x32604c81c7039e 0x79617882f70521 0x72404e81990521 0xa42700c381039e)) (q (w 0x20f21d2c3a7074a 0x65c1654aa19542 0x37ee0098dfa8597 0x28026fac0131be9) (w 0xb2a500c7b30c42 0xf5c1e742cb8296 0x3cc07e86f2879f 0xf2c500879487af))))))) (q (q (q (q (q (q (w 0xb2e00a82ca9403 0x380e2c985991615 0x381636e84d10b85 0x2bfe1d28aff0521) (w 0x2d761fa8b5d0a2d 0x234a703c4690855 0x2512704c8a3067e 0x179a705c16302ba)) (q (w 0x383630f889d913a 0x2152707c6730bc9 0x19fa708c87901f2 0x4ec3784b1d963a) (w 0x1bd44028ad49c27 0x84632c82109c2b 0x336a70bc66b0bc9 0x139c2e346fb8df6))) (q (q (w 0x386e2cc881a9c33 0x1a2a70ec5991c09 0xfc46664e1f8cda 0x52c3d64ccd893a) (w 0x2d762bb8b5c9c43 0x11e42e38d610b79 0x22b4361845108aa 0x38963b887e69c47)) (q (w 0x1bc2713c8031395 0x25da714c7c1007a 0x8fc2ea4e2b8d4a 0x434430465d8cba) (w 0x52c3ec4e2d8f5a 0x38c671283ba9c5f 0xbac5a4cb4902f9 0xb6c1dd4e3380da)))) (q (q (q (w 0x306660c817c9c6b 0x146a6becd7d0e2d 0x15a4585451b99e6 0x17c0bd4cf38ab2) (w 0x112c24f841c82f7 0xfd46134e37888e 0x36be1fb8dae9c73 0x3762710c1511c41)) (q (w 0xce271dc06d05d6 0x136c2e34e3d874e 0x41608283b69c7f 0x320a3d0caf10f41) (w 0x131c33f4af195d2 0x390e17583ba9c83 0x206a722c4c7140e 0x17aa723c5590ad2))) (q (q (w 0xe345fa4e498832 0x2fd61cd8c82871b 0xa422a1c58f0a85 0xce434c830b1c2e) (w 0x130c219430b874a 0x388408980c89c97 0x2bd2043c087114e 0x32626382eb163a)) (q (w 0x5e2263c3451231 0x328c00f4e21826e 0x393620385e69947 0x178c11983ef15c1) (w 0x12bc1b34ae18bca 0x260a727c66f0956 0x1f8c3814e518c2e 0x2bd44d18d7e9ca7))))) (q (q (q (q (w 0x395e1b783149cab 0x17a21e7c3c1079d 0xdb41484e598cd2 0x396e02885e686db) (w 0x227c72ec60b1181 0x2e0e5c18c3e9cbf 0xdb261fce0f0bcd 0x1e521b6c339049e)) (q (w 0x383e00b800d0026 0x260a594cb290629 0x3962730c9890bee 0xe941b64e59880e) (w 0x398e327829086db 0x1a4435a8c910d96 0x18644ab4e658d8e 0xbcc5654e678c2e))) (q (q (w 0xc2c0b184189597 0x7dc1278e1d0bd2 0x19a429d430b8702 0xb2415f868c8a77) (w 0x39a614883a50672 0x1b22344c66d0d11 0xefa2b0c6b30ac2 0x8cc2f44e6b87ea)) (q (w 0x1b541f78a8b0cae 0x39b64d989e3157e 0x1a4435a8c910521 0xe1c335830a9cdf) (w 0x201c641430b8702 0x1a446514387941e 0x1b2c32087a4941f 0x328e2cc85bc8f4b)))) (q (q (q (w 0x1ac63e4e718996 0x8d43e382a29ce7 0x2acc64147c78726 0x258e3a489629ceb) (w 0x380a73bc05d02f9 0x2fc467985c116c6 0x2fc603881ac96c7 0x22b273cc7531bd1)) (q (w 0x8042e34e7b88f2 0x39ee73d86c29cfb 0x38f273fc4c117e1 0x1c46ec4e81849e) (w 0x178c12984189bb3 0x19fa741c6710bca 0x1ff45e94e858d9a 0x197c5af47fd98ca))) (q (q (w 0x37f25afc4b5093a 0x2bbc5d64bd385b6 0x380a011c01d0046 0x1b6c2e385c50ad2) (w 0x281c1de4e0383f6 0x2d1e0898b469d0f 0x2dc05a82cf1c91 0x2de0198bfc816b)) (q (w 0x2f525fec6191cb1 0x18446f24bd58dba 0x115e0fb84568c23 0x2e2a29dc6190a75) (w 0xf0c6ca4de58bee 0x371e1e18dc69b2b 0x2d26eac6351ba9 0x12d466640b5858e)))))) (q (q (q (q (q (w 0x1236246882a858f 0x2b92043c1f5010d 0x17cc6bd482b98ca 0xb2e08382ca95cb) (w 0x2d42043c153010d 0x1c46c141538db6 0x360e3528982999b 0x2722724c33f1659)) (q (w 0x26ee1cb813d1376 0xd2c5604e598dd6 0x164c2ac85bc9d13 0x3a36352886e9d17) (w 0x2cb47248e591d11 0x396619f89149c93 0x25da747cc2b10a5 0x14f43b34e919cd6))) (q (q (w 0x184c30089909d27 0x1b2c35a8e629d2b 0x5fa731c3810d8e 0x163c5fa4e9780da) (w 0x1acc2ac8e229d33 0x27845598e989d37 0x1a5419c49e1872e 0x386e2c98e1a9d33)) (q (w 0x1122724ce490ec5 0x16144774e9d80f6 0x197c32c8d949d3f 0x3a8e4be83ba9d43) (w 0x2bfa752c29b0cf9 0x301257fc3a5170a 0x35dc3334b858466 0xca466085d69d4f)))) (q (q (q (w 0x1c2c3b64cc18476 0x40c3754ea9818a 0x40e07c80fd011e 0x2d22755c23b151d) (w 0x22843754ead80d6 0xcfc56083110206 0x40e7248b2d1c56 0x2cb2375c9f10b69)) (q (w 0x40e08189f18696 0x1f1c1518a6d1bf9 0x8cc63c82668547 0x5d409d83390de2) (w 0x40c3b147c78256 0x287650e83ba8207 0x318c35a82a7034d 0x28b41c28a410d96))) (q (q (w 0x3a320d3c6db0ada 0xd2c0d38ac101f2 0x2cb40818e4901da 0x69e0fb85c28207) (w 0x28b611d83f50df5 0xe1a536c6db0ef1 0x19845fb4387872e 0x40e08187629583)) (q (w 0x15a47238e1b16cd 0x170426d8e1a9d1b 0x3a360fd8e8d0b8e 0x24a672486a51251) (w 0x15fc1cb83af0a31 0x392630288fe875f 0xd24081834d1251 0x19545fc41038206))))) (q (q (q (q (w 0x40e08187629253 0x2242757c81111b9 0x239a305c87f0c16 0x3ac65dc88e50be2) (w 0x3ace2fb85ff11d9 0x2044757860911c9 0x182430a88e49023 0x3a2e7458c4e9d5f)) (q (w 0x3ad62ac85930b81 0x40a680c4cb1a01 0x286c4bc41038d42 0xce41c586d49437) (w 0x179c2f486990cae 0x2afc28c83ef0256 0x3ade2bf89b313c6 0x213275cc2b91b49))) (q (q (w 0xa4275dc84b0be2 0x253a5fdcabb17f6 0x260a75ec6090be2 0x3af675e894d0bfa) (w 0x1b1a4e6c9cd1cc1 0x5447174e618d22 0x193c1b6888a9c5f 0x3afe73286c50ae6)) (q (w 0xd5e75f86d906ad 0xfbc1ab86630701 0x146455f812b026e 0x16d21abc57f0206) (w 0x340c0bc46639ab6 0x1d9c38b8d03876e 0x324412786991d6e 0x3afe353898a9ab7)))) (q (q (q (w 0x3b0e36c8ec19212 0x1864762c6b11d81 0x3b26035882e9d8f 0x259a763cec31d8d) (w 0x183447f4ecb8d62 0x10a45b04ecd91aa 0x1082212c57f084a 0x1c5c39089b30f86)) (q (w 0x10862bf842502fe 0x3994731836f1ab5 0x278c41544258ae6 0x376438b82dd0853) (w 0x2fc41bb817f0966 0x1a9c472886f00e2 0x1ce431d882a96c3 0x12cc38b871d13c6))) (q (q (w 0x23fc0388bf102fe 0x173c2128b6111aa 0x3b2c210857f0cea 0x1086761810314ee) (w 0x23e2212c6b112ad 0x395a5b0c95d0d4e 0x1c6473282231496 0x3a7c2b288ef1316)) (q (w 0x1a9c4bb4d5b8d62 0x24226adcd5b1caf 0x40c5b08d5b0d62 0x15b41858e649ab7) (w 0xc2e4ad888b10d2 0x26026adcd5b0849 0x10846ad86d90dba 0x108430b8ec08843))))))))) (q (q (q (q (q (q (q (q (w 0x1a9c45144219d8e 0x2a942108d5b9182 0x40c5b04421869e 0x3b1e35389089d87) (w 0x2b064be8ac10e8d 0x1e4a765c1311ae5 0x43c0908eb704a6 0x1b2443781f51aca)) (q (w 0xdbc1bb88910a92 0x283c1de8aa70b62 0x1c844f1876f0f86 0xb9c2bf87170e3e) (w 0xdd45604ecf9312 0x198c55f437186e2 0x1d9c3b789b31406 0x1bcc3bf8371077a))) (q (q (w 0x5fc59f80650de2 0x39544128ecb1d9e 0x24cc4c2898905ce 0x107c2e7857f0d4e) (w 0x43c27987128cc7 0x32ac19c82530f1e 0x1dfe4d581788e27 0xdc24d5c77b1bad)) (q (w 0x4ec28c437197a6 0x1a9c4724dd79356 0x198e75f86631cab 0x2fdc3b38ea11551) (w 0x1732750c57f0776 0x1cf43e28bcd07ba 0x191410f82690e6a 0x3a841cc897d048a)))) (q (q (q (w 0x1bc4371872f0eea 0x240c2e7805d00ca 0x241c173860711e6 0x28ac6eb8ac087bb) (w 0x1f8c3e18a0f1bde 0x1c8410f89b313c6 0x5fc63e87170e3a 0x173c081836f07ba)) (q (w 0x3b2c17386071206 0x145a1eec9070afe 0x31342da84b71b2a 0x4ec4d98abd1406) (w 0x28e43b3876b0ede 0x15fc76583dd077a 0x235447f860705ce 0x3b0c3318909120e))) (q (q (w 0xf76210841f0b9e 0x1a9c4c48e7f1299 0x1a9c4c445cd8afe 0x1cd64be83b68cc7) (w 0x4ec03386f106e2 0x1d4c0bc817f044e 0x16d43e187710e42 0x236428987011d96)) (q (w 0x23b4113c4c111d2 0x1f162e688e511ba 0x17a438e86571805 0x29cc1f7817f0466) (w 0xb9c4df80710982 0x241c46a88f71d9a 0xf7621083dd0f8a 0x1f164b3815312b5))))) (q (q (q (q (w 0x28ae4ce8d4712fd 0x1a9c4c58d4712ed 0x24246a388fc979b 0x17321eec3dd179a) (w 0x23722e6cebf0c3a 0x2394476861d044e 0x2fc2113c5cd11de 0x187447b84c10afe)) (q (w 0x89c484890711aa 0x231c5bd8c4e844f 0x224443781f71d6a 0xef41cd836f06ee) (w 0x5fc38f876f0776 0x253436d856500e2 0xb9c353895d12ee 0x3afc081861d0cc6))) (q (q (w 0x1f622e6ce55044e 0x3a64672816302ba 0xdbc44086c70d26 0xeec1de838b0736) (w 0x5fc119871f0ede 0x23dc03882e714e6 0x23f430e86db0aca 0x242447c890711aa)) (q (w 0x40c1ee82270b9a 0x89e35b8aa50842 0x1b3c4be8e79100d 0x15fc7658bf70de2) (w 0xf76032805d05ce 0x1f0c6f48d9312c5 0x1c5c3908a4b13c6 0x5fc1c883990e32)))) (q (q (q (w 0xb9c2bf83dd17ee 0x108626985be87bb 0x17362ae856f1bf5 0x291a4b1cb1d0b69) (w 0x37b258ec10f09e6 0x103c0b18b7b80f2 0x268c0bc4bcd84a6 0x300e335868c97e3)) (q (w 0x5fa01ac0350a21 0x1c430a8c5b98b6 0x89e5cf82269baf 0x1e4a6f7c423157d) (w 0x198c4834e798d4e 0x94c2078b7a9cff 0xedc5e983ba96f7 0x73a761c97d17a7))) (q (q (w 0x34204cc0990242 0x3b3605981ef0942 0x1c1467281270a15 0x2f02767c6b309e2) (w 0x15fc61945338a66 0x15742b7881a9da3 0x1a9c1a1898a9da7 0xd0c4844ed5844e)) (q (w 0x89e35b82271daa 0x1a4c3598c1b1035 0x3b5e25d867a9dab 0x25f276cc61f1a8d) (w 0x2e7c1134edb85c6 0x15942b68868844f 0xbec2738c029dbb 0x36ca76fc6dd1cc6)))))) (q (q (q (q (q (w 0x1a5634a869b1742 0xeea5d0c4150025 0xe2c1b9837912e2 0x4ac3b883391a06) (w 0x1d1a4b8c72102f2 0xef2770c37306f2 0x11ca76dc3b71db6 0x11ce32183d10976)) (q (w 0x364c22786431dad 0x3b5e4d98d5e8c87 0x712771c47507d1 0x3b963268c1b0d26) (w 0x3b0c76d827b1bf9 0x9ea761c6f104f7 0x37b2773c57f1356 0x43c37b407780ee))) (q (q (w 0x3ba62698d148def 0xef2775c13d194d 0xa561ba8315052a 0x89a776c3e11c35) (w 0x26dc6764eef9392 0x89c77787171de3 0x3bae2bf8eea844f 0x3bce0bc8eef8e2e)) (q (w 0x252a77acb5111b9 0x187c1a74ef796a2 0x89e1138aa49df3 0x127c2758d9907d1) (w 0x19bc2f54efb88ea 0x144446589de9dfb 0x262a465c573148e 0x302a77fc6a70d46)))) (q (q (q (w 0xf242874c0b83fa 0x4c0068cb9002e 0x93c7314cb988c6 0x3ec02e8ec29e03) (w 0x92475b4f0381e2 0x9ec709817c8493 0x3ec3b387171e06 0x8547804e1381e2)) (q (w 0x3ec09d8ec29e03 0xf446d74ec381e2 0x22da21ac4350866 0xf0c28b48b787d2) (w 0x17c1fb89ac8a2f 0x2efc1cc87d69b5f 0x15fc259820d1b26 0x3bfc5cf89088faf))) (q (q (w 0x34842608c369dff 0x39de09d8e76986f 0x2c9a6d7c13b1b5d 0x2c9e2b986b309e2) (w 0x21b2782c13d1abd 0x2452124c8610492 0x3c1e30f8d470686 0x243a784c9b31abe)) (q (w 0x7d470088bf0116 0x16d440b84b10982 0x15fc3b78a0315ea 0x245448f88831d86) (w 0xd0c04788a71236 0x3b41248f09026e 0x22fe30f8d4701ee 0x291c58e87fb0a21))))) (q (q (q (q (w 0x1bc4487803d0ff7 0x247c2da827b0982 0x23c453891b10c2 0x1edc783857f0686) (w 0x3dc07688bf0ece 0x3bfc11380f101f6 0x7c62bf81f0917f 0x15242b9886d0492)) (q (w 0x9243d788be8493 0x187c11380f71a8e 0xd0c48842499dfe 0x92677f81030492) (w 0x9ba45fc6db11e9 0x1ce43b785418a82 0x2bd60be871d0e3e 0x89c07688bf1cad))) (q (q (w 0x3c1e77f87af1dfe 0x2532784c2e715e9 0x3c2e50889550c0e 0x237476184c1140d) (w 0x281e2bf88d911da 0xf043e187711d85 0x15fc2608aad0b6a 0x2af431d4f0d82ea)) (q (w 0x3c363098f0c9e1f 0x1dac7858f0f1299 0x3a8476186f112fa 0x3ec1738f0d1246) (w 0x15fc4f18c6501e2 0x16d2787c1750276 0x2bb4501863d0fae 0x1cd231ec57f18ca)))) (q (q (q (w 0x1cec1358313043a 0x15fc632863d0ede 0x3c4373872d0de2 0x24fc4aa8a1101f6) (w 0x278c4d985cf1e1e 0x319450381750276 0xc4e76b857f13c6 0x21fc389857319ed)) (q (w 0xf0c55f471390ba 0x2af410e87c68e6b 0x3a843b5839112fa 0x3ec37882e71d86) (w 0x1fea3e3c0f10276 0x3dc07688771a86 0x94c38987350f8e 0x3adc1998335042a))) (q (q (w 0x4dc189841f0c3a 0x26cc4f18c651dae 0xc4e2bf80f701da 0x23744a889231e05) (w 0x13c423183c6866b 0x103c1f283e109e6 0x1124225850b080e 0xcd44aa47138c3a)) (q (w 0x2c6c2a484b10e26 0x5f42d885b500b2 0x1edc38b876701da 0x3b0a19ac3130afe) (w 0xf223e3c9511246 0x13cc2f38b73042a 0x1444016843b0d2e 0x10ee30e87130a16))))))) (q (q (q (q (q (q (w 0x291a389c4c10f8d 0x7d47008e810d36 0x233c43b8899105a 0x12c421d8d8f0e26) (w 0x4dc2d885b50a92 0x1d9c3db83350256 0x15fc07b80ed0626 0x92477f8227069e)) (q (w 0x183413543139e0e 0x1ebc189426b8446 0x2bbc21a43139dfe 0x170c11184b104de) (w 0x163c44581f712ba 0x258449385770b12 0x256c76e86db10d2 0x1aac3e289470c26))) (q (q (w 0x146408188df12ca 0x251c038861316be 0x237c17386ab0f8a 0x3ec078810312ca) (w 0x9aa19ac9b301ee 0x1dac4ae872d157a 0x173c09d8ec30dce 0x258449380f101f6)) (q (w 0x1f144a3807112ca 0x9ae08188df0d56 0x1ccc137822312b9 0x1c4309826b066a) (w 0xb9c35587c5128e 0x9ae081896511be 0x99a19acf0d1dad 0x1dac4be8abd043a)))) (q (q (q (w 0x5d476186f11d42 0x3adc1198ed70276 0x384c19a89470c3a 0x3c407d82e704d6) (w 0x237c4b089271222 0x372a133c10312ca 0x4dc2c789ad0cd6 0xc2c0388e631e02)) (q (w 0x256c3e284251dba 0x40c43488b50a26 0x283c199835684d7 0x185c4d989e31d6e) (w 0x29f2185c57f1dfe 0x3994335833386de 0x16c425885491cc6 0xc2c3b387b70b6a))) (q (q (w 0x1b6430b826b0afe 0x22d443488df04ce 0x1aac08183131222 0x92411380f71dfe) (w 0x26437b8e288493 0x7d44bd836f1bfa 0x7d470082b1112e 0x3ec0768e331046)) (q (w 0x22f4191808f01e2 0x223c07b886d0ae6 0x30e43ae86f51b16 0x36b2133c13d072e) (w 0x1a5c1f08ae10946 0x252c21d8a470a22 0x14642bb8b2704ce 0x1d7437a8d8b111e))))) (q (q (q (q (w 0x4f4076861f1872 0xd3c07b886d0ae6 0x22fc124832312fe 0x99e11380ed1dfe) (w 0x15fc533827110b1 0x4f4450826684d7 0x99e77f87af0492 0x364439c82a312b9)) (q (w 0x23c61c82e70eb6 0x3b6446f89610646 0x3c407d8eff12b6 0x25941138249027a) (w 0x4f445082670206 0x1c7c67d42a38492 0x30e476f875d103e 0x251c45a8323069e))) (q (q (w 0x21a44ad87c51dba 0x99c15186171142 0x3dc77f86ab0206 0x926124813d044e) (w 0x1baa133c7af117d 0x23aa151c57f0982 0x31c446a80250c26 0x2aac151813b0686)) (q (w 0x23cc26085b50f76 0x128c58542a38afe 0x1a5c27883e1003e 0x291c288861d0876) (w 0x15cc13388fd11ee 0x23f442f82a311f2 0x3b408188f904ce 0xde41b98ac08547)))) (q (q (q (w 0x2354185cedb05ce 0x3b5c09d8343184a 0x16d43e187b70ee2 0x15fc47989030982) (w 0x23e413388fd0546 0xf22189c0ed0206 0x1a5c27984371bce 0x1444285843b07ca)) (q (w 0x4ec61243358c3a 0xdcc4d98ac10a32 0x16c450287b706f2 0x235417383350a92) (w 0xa8c18988f70686 0x15fc45188f31206 0x40c47c826711fa 0x1edc13542a381da))) (q (q (w 0x23f415188f11dd6 0x3b408188f904ce 0xa8e1c88c7884d7 0x241a189c3bd076e) (w 0x89c77f826b0f5e 0x27c45b42278492 0x15cc0e780991bfe 0x1c43098f088133)) (q (w 0x9ae09e89b08493 0xcd63b8873d0a81 0x1f0c58785150b69 0xb9c12483350f16) (w 0x92630980710982 0xd5e6908bc715bd 0x10962ae856f1615 0x254a21ac3ef1745)))))) (q (q (q (q (q (w 0x12ec340867f0c8e 0x317221bc79105ae 0x14566cf85b517d2 0x18428e804115cd) (w 0x9401143f787ee 0x89c55240238c26 0x15fc4db8e6c804b 0x14761cb8a8d072e)) (q (w 0x3a1a2a0c553146d 0x3382323c4c105ce 0x2dec43f467f87d2 0xb9c17588dd1026) (w 0xb9c17588128dd7 0x1bdc5c688ec8def 0x17ac25780568e27 0x2b406547c5882a))) (q (q (w 0x11d425180128f8f 0xf241e28ce08faf 0x4c006801708c6 0x171c46387e909b6) (w 0x1fee36e85651452 0x19fa2bdc7490af5 0x171c7118d5d0d26 0x1b6c0a9811b0312)) (q (w 0x20b63d782670aca 0xc561378a950629 0x23f244bcd651a15 0x144c77f882d1cae) (w 0x40c5b088b7804a 0x24fe27885089247 0x3b340f48a9903dd 0x26dc42049538162)))) (q (q (q (w 0x20bc03689569083 0x118c278869c9363 0x1a2a503c2170432 0x2182507c64f053a) (w 0x28c42844a1186ee 0x1ba2546c6c319ca 0x5fa374cb570f12 0xddc07b8a959652)) (q (w 0x1be637c84329533 0x341a570c6930a11 0x81444d882f0736 0x3672573c7fb1d1a) (w 0x2d5a577c95700e2 0x1a7c4bb4b298476 0x230262ec98116c3 0x8cc5bf4cf78d3e))) (q (q (w 0x24825bfc145065e 0x12945bf8d07867a 0x134433689b70b7a 0xe6c573881b0ece) (w 0x1a5c278836f0c9a 0x27b446189df1136 0x2fec477811d1d1a 0x12962b28d8511a6)) (q (w 0x163c09b89d315dd 0x15742b78dac93a7 0x277c3268cb895cf 0x159408e8b7f8fd2) (w 0x13c40c4850a9973 0x19fa6a1c1fb0b4e 0x1bea33fc56519ca 0x10542f54d8b8476))))) (q (q (q (q (w 0x2622128c66f04a2 0x37409344158d3e 0x364651689569b1f 0x23f26cec4d70b79) (w 0x2a626e5c34b0d4e 0x1a4c33f4de78446 0x28c43498ce09bff 0x494700cccf0d8e)) (q (w 0x1f341984e13863a 0x2354440823b1652 0x1a9c47b43318d4e 0x1fdc43843318662) (w 0x239c4808893104e 0x7ec10282010662 0x1ebc191834f0ff6 0xf345ae85bc8663))) (q (q (w 0x15945bf829f09a2 0x2d762688ca29653 0x81c01684ad0199 0x1a1c51880b70b7a) (w 0xa7c26888c716ba 0x2dfe2b28b7f13be 0x2dfa651c5651c25 0x1fdc4374b7f9b0a)) (q (w 0x80448b8891104a 0x1fec1a281fb040a 0x16f42bb89a08fef 0x1e1c63584b11c53) (w 0x5fc38b871d1366 0x212c0388b2901da 0x39441fa88ff0fee 0x1fde4a685650d62)))) (q (q (q (w 0x358c1a58ca316fd 0x23942b286b10fee 0x39ec6ae8dfe8fef 0x118c1e44e518aca) (w 0x25542fd894e9cdb 0x17e44734e879d2a 0x3a3674388ed11ba 0x3a8625680cd040d)) (q (w 0x3742761cd8517f5 0x18045164dd18b1e 0x9fc1798bde945b 0x36c41588ee097bf) (w 0x15343c68d8517f6 0x16c46cf84b30a92 0x3b846d84ecd8b6a 0x3b662a985b69b63))) (q (q (w 0xb541dd4edf8972 0x36c66d883931dff 0x30b2780c0f51239 0x3b0c63c82b11dc2) (w 0x2fa425985490f1a 0x319c6cf85b50b62 0x1fac3f989e31406 0x358c2bf886f0d5a)) (q (w 0x253447288ff1d5e 0x25dc4c288c11266 0x317a781c6a30d3e 0x36fc285818d09e6) (w 0x5440a583c498bf 0x317e6df8c5f0a22 0x3a02780cf011afd 0x3a9c2004f078256)))))))) (q (q (q (q (q (q (q (w 0x2afc2e882b9092a 0xe5c0a386d50652 0xb820a3c57f1abe 0xb862648a3706f2) (w 0x15cc62f4ea798da 0x278c0a34f09822e 0x2ad20a3c9b71366 0x51c3f586ad04c6)) (q (w 0x51e2bf8397181e 0x16d46cf8be91d4d 0x1fd43f987711406 0x98e2bf89e318ce) (w 0x17b4758824f1d6d 0x98e15882630d5a 0x1a5c0b18d890bd1 0x3244740866b049e))) (q (q (w 0x1fac35685ed1d62 0x212c5c9889104c6 0x23044c28ec3067a 0xc146b1886f1266) (w 0x107c4728147122e 0x98e35188ff0cea 0x199c0218d770801 0x1b4c3d48c33057a)) (q (w 0x1fb435685ff0356 0x1edc3dd848913c6 0x15742b785b1189e 0x23942bf82630a92) (w 0x3c0c20f86750d3e 0x3094765887484c7 0x10061cc8efe857b 0x2aba131c26316c1)))) (q (q (q (w 0xbcc148448980de 0x19dc6c9878c8f53 0x31b420a83bd1db6 0x1fd43b885b51b3e) (w 0x26cc39a87f31406 0x1fac4f1857f18ca 0x239233bcb830d5a 0x2fa43c648758d3e)) (q (w 0xa62557cd9f0616 0x3b9c4d5827d0e5e 0x2abc55f85190086 0xec420a8c3715aa) (w 0x16d463686d3142e 0x1cf43b886770802 0x21d43f98a030fea 0x319c63289b30e6a))) (q (q (w 0x1ab43f589e30afe 0x1b1a131c2631706 0x944009429995c2 0x2fa4636878c8cef) (w 0x1fcc4f18a031b3e 0x1ab416e897d0fd6 0x1b4e2bf8c2d121a 0xe32131c26316c1)) (q (w 0x26ae1de83b705c6 0x8366f78bcb0419 0x73a570c4bf1db1 0x155224ccc430932) (w 0x3c0426447618ec2 0x31b4106844f1abe 0x15fc5f48d9f0b6a 0x1a41ec8bac841b))))) (q (q (q (q (w 0x225e2b988969867 0x2d9628b845d16c9 0x1b925e5c0651795 0x278c63646e580ca) (w 0x1fcc50187eb18cf 0x184630889949abf 0x377a5efc0b117bd 0xe145d44d7785ca)) (q (w 0xe3a5d4c5730246 0x278c501840117d2 0x1fcc6af83790ee2 0x1ab436987f50fd6) (w 0xcf447f46d38afe 0x51c6afc9170d46 0x285c6af4d899d5e 0x1fac4f1869f0afe))) (q (q (w 0x19d443a8d890d5a 0x270c1064d5f8d3e 0x1d9c3b589b313c6 0x303c1c8839905c2) (w 0x2fa42da84c905ca 0x24743ee420d8afe 0x2f2c36785190cce 0x1c844d989e30802)) (q (w 0x8343e187b70ee2 0x83636985ff0afe 0x16d4636848b0bb9 0x278c6e142e18afe) (w 0x15fc17087b71366 0x1b4c757820c85c3 0x35dc412420d85c2 0x2ea462581f50436)))) (q (q (q (w 0x1a8c47f8123070a 0x1aac35687f50e7a 0x8344378b931122 0x24cc33a8d5f1096) (w 0xb8634f8875130a 0xa44129822d0f25 0x6640cb83391d02 0xc40e681db03b2)) (q (w 0x2ea448b8c4b060a 0x940a38123070a 0x15cc1708eb11d5e 0x2e4c448820d10de) (w 0x21d43558d5f1096 0x19d449988c1130a 0xb741de40318d3e 0x17fc415819986f2))) (q (q (w 0x1dc44f187ed0d5a 0x367c3e187b70f76 0xdb20e6c44d0afe 0xa4c09583051cde) (w 0x20ac28c89171122 0x17fc1c2814709d2 0x23fc2f68eb11d5e 0x278c3f686a30d5a)) (q (w 0x367c3db87bb1366 0xc422681cd10de 0x230443a86750afe 0x1aac37040318d3e) (w 0xc601885a904c6 0x37ea0a3c6e30ee9 0x3c220e6c4d9099e 0xbcc4a941db83e6)))))) (q (q (q (q (q (w 0x16c42a68bc0841b 0x19646c9422d8b6a 0x974351834084c7 0xb861c98e348527) (w 0x1e341a0c9ab1dc2 0xe4e34f894c86db 0x26320a0c141144d 0x3782226c63715ca)) (q (w 0x2242245c6350c6e 0x3b844d544c98d3e 0x17fe5e386ac8bbb 0x140a333c69f122d) (w 0x37f44d54503899e 0x2b841b646cf8f1a 0x19ec23887608da7 0x3ec07886f28dc7))) (q (q (w 0x20ae34f89848eeb 0x1fcc50186e30b6d 0x212a371c7f10fc6 0x1a8c48049538d3e) (w 0x2f1e012884c944f 0x260a636c3471095 0x1a7c6364d5f8d3e 0x199a636cb9f0062)) (q (w 0x21ba636cc6d1176 0xbc46014d778c12 0xcec5cf4c039d86 0x2452018cc6d0062) (w 0xc44bc88e3076a 0x19b419988c2876b 0x1b7465c811d09a2 0x31b61cb890c8667)))) (q (q (q (w 0x1fd43b8833306a9 0x3ac41da86ab0d5a 0x159436e8ec3173e 0xcce7588b9f076a) (w 0x169a1dac03116c1 0x1ffc2788e9d0812 0x138408e89ed03f6 0x1b742b28cf51452)) (q (w 0x1a7c5ae8e8a9973 0xed465c83549b13 0x1aac2898333173e 0x2a3c333433399ee) (w 0x169c25682d10466 0xeac1b786830d0e 0x7ec46189df09e2 0x3b0c289811d13da))) (q (q (w 0x28a41aa85650dba 0x18bc5cf856519ea 0xed436e86ab0666 0xfd458a433399ee) (w 0xef461282a28757 0x1c843b8817f121a 0x5e2151c6ad0fea 0x31e461286f10262)) (q (w 0x1dc448683bd0722 0x1a0e35687f50e42 0x254a461c1f51751 0xccc65ccb9f067a) (w 0x2ed43798bba9b87 0x113431d83d9091e 0x8f6233823d16ae 0x5f41ef813b028d))))) (q (q (q (q (w 0x119c11e886f1796 0x1c46b883ab18d6 0x1cf43908d0507ea 0x278c52f89b30fea) (w 0x1ab43f98aed0fd6 0x370c6af81030726 0x2e7c36e8d6310ea 0x3b920a3cc97076a)) (q (w 0x2e4c264423d8aca 0xcf411e89531b12 0x1b740a384e1173e 0x51e19983b50aca) (w 0xef2199c11d11e9 0x11ac2468bd90536 0x1f8c6c98de50f4e 0x1fc43b889b313c6))) (q (q (w 0xb9c35687f50fd6 0x3094770444d8cb2 0x112c0268442891b 0x10560a38414891f) (w 0x105434f89330899 0x51e43a81471d66 0x105652a8e711131 0x357a226c1630671)) (q (w 0x177c4484147828e 0x262252ac7fb03f6 0xed434f8a551a62 0x254c35687eb13c6) (w 0x33d4052808c94ab 0xa4e1498146814b 0x23405284091a85 0x1fec36e856519ea)))) (q (q (q (w 0x29541498952811b 0x3af40468eba814b 0x144c1da80a5139a 0x378c368408d828e) (w 0x1d7c09e83971a1a 0x2963f589e30fea 0xa4e66e8d510a2d 0x8f42708e711d15)) (q (w 0x2e7228bc6dd0aca 0x29434f89170676 0x295604681470d5a 0x3af428b8b931121) (w 0xc452a8a1b0be2 0x30942ee4517811a 0xff46654a1b82f2 0x1c5447f4a558276))) (q (q (w 0x1ab4052869f0d46 0x9740468517139a 0x2ba46bd408d828e 0x1b9c6128b04814b) (w 0x357a0a3c72d0e5e 0x6c4239408d811a 0x162476d87910366 0x17c28c86f115f2)) (q (w 0x5e40be801d01de 0xba61748dde8363 0xc604680311245 0x11ce34b86211149) (w 0xe4190836f1219 0xe5c4f6869b023a 0x1b241b78c6c8a2f 0x47414f85171462))))))) (q (q (q (q (q (q (w 0x2e7c2b289ed0d26 0x2e7c19e8667076a 0x33d429d8d608a2f 0x14662b286dd0ff6) (w 0x1b2438acbb10641 0x1ffc33b8aba914b 0x14644528cf70cef 0x1a5c278851707c2)) (q (w 0x27b414f86930d36 0x15940468513023a 0x254a28bc3b5173e 0x1ab43f583971a7a) (w 0x4ec0be45198a2e 0x1c41b782a38546 0x273635583549247 0x29f25abc51712a5))) (q (q (w 0x28c4003841909a2 0x17a40e28d9b06de 0x144c7378c911cca 0x93c33586dd0aca) (w 0x4ac67d881294fb 0x237443f8e810f92 0x1c44444b9d849e 0xb4409581dd02fa)) (q (w 0x1c84486838b0672 0xa8a0eec6ad0fea 0x31944a6886f00e2 0x7742e185770d3e) (w 0x1a14343836f173a 0x1fd439081c50d8e 0x1b7435687eb13c6 0x7765c9824f0cd6)))) (q (q (q (w 0x2d41de82d305a1 0x2c541278889074e 0x326c625836f10ea 0x17ac28783ef079a) (w 0x29f40ee86910d26 0x19ac1278b571726 0x1dc435585131d86 0x1ab43f98aed0fea)) (q (w 0x2734182808d1b0a 0x159428b86dd1ac6 0x312a0eecb9f076a 0x20dc458885b1246) (w 0x77410988c9113e 0x1ab43fa87210d56 0xed436e8d630a2e 0x94469641dd973e))) (q (q (w 0x1b2c73086b30c9a 0x1ed4761831d0d8e 0x340a128c6dd106e 0x93c18280ed06de) (w 0x17ac5d083c68b87 0x1b2c73086b30c9a 0x19ac12785c30d8e 0x375c45845c39d86)) (q (w 0x273412885c3113e 0x7740768111024a 0x2e7c2b2808d0dba 0x1ab43fa87210ee2) (w 0x143a0eec3b50a2e 0xa9c34986551ad2 0x309458286f084a3 0x3b841cc8e348b87))))) (q (q (q (q (w 0x4ec09885c31db6 0x12746ee885d0362 0x239446e88ed10fe 0x2e4c4d986ab11d2) (w 0x1fd439082a28363 0x1a7c43742a38d5a 0x184403882a3093b 0xdbc35687f10fc6)) (q (w 0x2f3c4aa42a3870a 0x1fd43b8836f0546 0x94c4b842a38d5a 0x4c446b85c3060a) (w 0x217401e81791392 0x23a465a88dd11da 0x248e09180ed0e42 0x159436e829303b9))) (q (q (w 0x1fcc57687eb1366 0x1b220eec3b50d5a 0xa8c452829388fe 0xa7c0d886930d36) (w 0x1fcc5cf85650f96 0x2d5c3fa87210ee2 0x145c35687eb03ba 0x58c60241b1876a)) (q (w 0x1e5418282e704a6 0x375c487888912aa 0x6c407681251246 0x2345ab8b931de2) (w 0x1ab43fa87710fd6 0x6c60ee8b9f0b4a 0xf0446c8d331265 0x2bb40d8883f0786)))) (q (q (q (w 0x22920d8c6ad0fe6 0x118c55d41dd8cee 0xd546318c910a76 0x1f2c64e869709e2) (w 0x15946c28619047a 0x1a7c3c942a38dba 0x5fc02c87ef0cef 0xa8c0768111024a)) (q (w 0x2d5c35687f50e42 0x145c5cf808d0d56 0x7723f7c3b50362 0x1a6c34b84f107c2) (w 0x15943e5829f0d26 0x1136129844c83bb 0x227c45282e7174d 0x1a4c34d83e1119e))) (q (q (w 0x15943e5829f03ba 0xce43758a4283bb 0x21fc12983051956 0x49465a88ed11ae) (w 0x1a0e77086828dd7 0x218442b8b7b1015 0x4c437886830032 0x5e403580650256)) (q (w 0x48c3b8840102fe 0x1c840768b3f1c42 0x1bac30886ad0fea 0x7740768e211392) (w 0x1fc43b887210fc6 0x1fbc4a986ad0fea 0x107c28b8b9f011a 0x6c660683b50362)))))) (q (q (w 0x77614682891d85 0x188436e84e11805 0x371418d82788a2f 0x79433584d10bd2) (w 0x20dc0f2cec31806 0x9cc30d86c7068e 0x1b742b28d8503ba 0x27b441b8bfa8637)) (w 0xc6c34886931c2e 0x36140ee82730c36 0x18dc6dd0aca 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,207993875794555023565875363844),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,959366236432547868),(15,9187550532977523703905),(17,34155733401252737667211269),(18,127005673848919),(23,66800826099900788803485832),(24,117110068944983),(26,990909029164556421),(42,118211594215559),(57,178283314408939000453610389508),(59,59848063818106017361830023),(63,5903647236803349586053),(67,544744700268217803742154727478),(68,8560226109437932413073),(70,126458132373591),(71,1491011),(75,815204864639705113),(76,594275601536421405140366557329),(82,14130701413602044862537),(84,8523395679379461947524),(90,69823804974946434722029711),(91,108313439338637),(92,549707643026093256057979797638),(94,60479649480735),(100,4169459613798484394001),(108,508963389251649567),(111,7342691439533838475398),(115,188572754436151),(116,116010960257179),(128,810733705034899477),(129,712789),(130,279256163923689480),(132,815235655193903188),(160,14647106643980540108804),(163,730469250679269274514310184966),(164,212945636025492529259076435972),(166,6752319063033396625460),(169,136904701649097),(171,193528878342238),(183,963870386419859607),(184,3449191),(189,10330505457795518857223),(199,140754200436937),(204,175924880678941),(206,463924093772029977),(208,56631157514281),(211,77379554490089513994674333),(213,60479649857628),(214,3579091732646768836616),(215,708130115659372115451963482134),(216,959359087727673431),(218,1040449725516660871),(220,1085497815747567748),(226,1126032413833306332),(230,8043721778971679006760),(234,968391031363379333),(237,7859218287996483903641),(238,1153054010523476149),(242,191583959063849305345586094417317286473162837552578722),(243,1117020816129196073),(248,226505905635415),(262,40047537162667575893057693577821429896),(263,136351656902697),(264,4169432591650762768422),(275,1040430480170344473),(276,176473294159880),(277,31133566412661804285370376),(278,1010265461698437987236542169117),(279,12684951717),(280,94569275629700),(286,1085491219550281929),(289,10847144907794660253702),(290,10847144912193109417990),(292,279803768539683857622758531093),(296,5192918376978842813906213127102612),(298,819750800968704134),(299,1035927981531660455),(300,1035923583082487942),(301,1035927981128999046),(303,7895918079571503816727),(304,28991799351),(305,1720437186975457367),(306,117661972078678),(307,1121523315909501076),(309,819741999438700567),(312,12987016795678822875185),(313,1040433780048076967),(315,508963386902937648),(317,1819630178902294581),(318,32038784983802034472189980),(322,1035941177416278159),(325,227056735281214),(327,119988581118654520838250505),(328,102266259734690),(329,1126020866880610492),(330,1441321209106374676),(332,1153042465181696188),(335,123709353918612),(337,41210956502043180199007498493171531924),(338,837769598330101906),(349,9961593115210722435078),(350,8215069164313893126325308689162246),(352,7047444454062500708488),(353,131957436039345),(354,12214255669),(355,4169432582853663203336),(357,67103500276667713489936531),(363,14610330271413866733609),(367,121502746542108),(368,175929444196399),(372,89464680084040120937947153),(384,131953274978448),(385,123160269340830),(388,62128715653161),(389,122113314206249759076065309),(391,131407076245678),(393,1819630178432155689),(394,257509664014224383754369138696),(397,4888632710788175937021413661417496),(402,130870057143775310284791816),(403,279253416688271382),(408,41377109986657386954527138529447436343),(409,9445813953359213142169),(410,130870057134768111030018056),(416,14906410425567597223965),(427,544997683829112905),(428,15053002578593220976646),(432,1878035133500973082),(433,1040455223410417811),(435,67102098387169056237207694),(436,495449291633590334),(437,999917328669073543),(438,6490650879657268016648745268994077),(440,14905478176595635576885),(445,11363433064927097757716),(446,66498484090639526938181777),(448,103915527094429),(451,508963389050380329),(454,1819512527802261548),(455,7748142940296344128765738736795692),(457,13422764104),(463,210013029621791),(466,860288145685758111),(469,812120101642940573180854870041),(470,12819210398),(471,4169428084752130695190),(474,123159597490263),(476,2150098843603716468584700197396484),(479,3800466176181476450345),(482,887298196832829572),(483,896305396087570564),(484,950348591616016516),(485,124804368744580),(487,262470492295739760873408970758),(491,15089819494548301324294),(493,14228717640),(494,18777576767990946378169917500880527380),(495,11953940565911115702276),(500,112163609419908),(501,116561655931012),(502,116561924366468),(505,1612350795918467145),(507,846785142604695957803467350023),(511,12027664488512367419431),(512,21475221545),(513,12027736550504854511622),(522,5192891137763879513674653631381534),(524,963883583378350214),(525,1035941177416278150),(526,1035945575865442438),(528,8302034753246746378385),(530,995412629463138356),(531,194071185047614),(532,15237515064123757019180),(538,14094443002825301090366),(539,539068415982747392192498287055545553076265),(541,75264155657681749908463764),(543,117112082899092),(550,8523251546600273862791),(551,15053020595190753755202),(553,923326993851793540),(555,8302003224201131188381),(556,932334193106534532),(558,1540282755446136851),(559,986377388634980484),(560,123709488275652),(561,119860593524899),(567,111225344864159681416372293),(569,1040447525889581191),(577,20871757879),(580,257520848017045989606123970577),(581,1657456611449176144),(582,262463237855234218180017823750),(583,1044949476249731207),(584,108312969494662),(585,13209454081026391023695),(588,4462657535713330837012578106056852),(590,10469974044),(594,42540326499454122419221799541813477463),(611,1121522761320939574),(612,10604191774),(626,959382182505652371),(628,25636298783),(630,594281344819665938696702656648),(636,176479200403518),(638,65894390187793823386845316),(639,1121528812125200541),(641,8560329695528098078856),(650,980554900497293909559706402845),(651,596756922703661772936603574434),(652,959333248063430711),(653,3800421132488084480022),(654,70126220370307542247972893),(665,1010193228122421061514877747227),(666,1860038329325281306),(668,270242367599198216),(669,1085494518957596873),(670,27716862014),(672,17614238568165740544017971682778382365),(673,47830836387860),(674,16712081577),(677,123314344747336099095494722),(687,11207630896),(688,129757070459037),(693,77380144799411770892746909),(696,959379434061930644),(698,1884387),(701,277332120402588641210264829996),(706,1261048030589820948),(720,13208364209366676987945),(722,117111411613843),(726,12987016787982040137801),(727,1044949476249747589),(737,1002816059322052934992117514246),(740,131957301747884),(741,61150491679154695724429164440912732168),(742,995412629463040040),(749,1076488417469587590),(750,122113314206249756458860573),(751,5838921759),(752,175925887311889),(767,23690420328),(773,756691606937870366),(793,8560244127685135638726),(796,262463237744567271133242507268),(797,10920940921525658525704),(798,39190772558792643092751925183737716935186389729284),(799,152458630924802334858062705820768063848457),(801,4549872033103682305615650370734579180217376834),(803,4169401061504159547433),(804,2292169806060729590862042806558728),(805,1639370194458083372),(809,14130714927699797540912),(810,131957301805228),(814,13208377720715449131055),(817,16107044917),(818,14610321264217631965228),(819,12214804534),(824,131957436039342),(825,131957435981998),(827,80273342496889),(831,1013427028241252552),(836,77380144848956864553672879),(842,1153053460767875251),(859,12215287862),(860,14362001461),(871,53171412006152339592386521243599675438),(873,58492522465415955934092620724577951773),(875,968389378672681031),(881,4203844295831905861346396612486092349222961180),(882,1261037035473543173),(883,1769950938648330244),(884,255046176679795866753950859272),(886,6715317457704702353462),(887,1751958533056086060),(888,1823994134176776196),(889,1842008532686258180),(890,3514711),(891,92368641335345),(892,31435023117833409453539336),(893,31435871731111196889497625),(894,16107864176),(895,11843318661460032880688),(896,963862685744357416),(897,111225344864159682557190192),(898,1126024165952250003),(900,3318031),(901,3481873),(902,3547409),(903,131954818097257),(904,99135754568056224505602065),(905,131952670801969),(906,72544293852406379034591380),(909,118211593429015),(911,3514649),(912,3547417),(913,62870046267194771252543621),(914,3547421),(915,3383583),(916,3547423),(917,51681207705648),(920,3350823),(922,188022998622275),(923,756683907134595081),(924,3481897),(926,3547433),(927,262474118076930293647676858374),(928,170427993546777),(929,1783483730447679532),(930,14499618272979467206722),(931,1819512527466643500),(932,1842030525603495980),(934,25636487227),(935,14227767349),(937,3547445),(938,2548009),(940,3449143),(943,3547447),(944,262471399174598936929398964252),(945,16643981397),(946,62129319632937),(952,3547457),(953,3252551),(954,15089733919008555704326),(956,140754200436967),(957,3318087),(958,3318109),(959,3468379737509561810964),(961,8153843723933021536264),(962,34155954825245761330159633),(963,3481929),(964,2941225),(966,14942340130748496445506),(967,756685010740740136),(968,14610298737421724516418),(969,80273342496868),(970,900800198816596040),(971,954843394345042004),(972,1080944183911415920),(973,963850593599782998),(974,1040453574143418569),(975,3416405),(976,187468410421256),(977,117661971955765),(978,633891797970678244305764335664),(979,13577312605488242360361),(980,8892168410377017901201),(982,819735405523927094),(983,16712081639),(984,2150165702038314504837535380291612),(985,1035908187637710950),(986,684627416702812184),(991,123159530176565),(992,1008886589873487968),(994,69823804943402543954854023),(995,62870046294216368882516103),(996,71937838568131166416920721),(997,123709354033300),(998,3481959),(1001,163281637965872),(1003,1076480171736342663),(1004,810728206269186100),(1005,128455710593099385316646937),(1008,77380476912842898882805922),(1009,3481969),(1010,657604719426961424),(1012,14698586312),(1014,3449209),(1019,42540346781863726070977791878696304727),(1020,8892371098750474723463),(1021,132506252386464),(1022,508965588745044016),(1023,8301994210401719582854),(1031,210021687107687),(1032,109962438058089),(1036,2695489),(1037,1117012568181407864),(1040,122060220833942),(1044,1035890043413520425),(1045,991339),(1046,9187519003930700456089),(1050,1585320401322975249),(1055,548888),(1056,227054990057503),(1064,13577312602188096856112),(1068,53332152868912),(1073,16712081609),(1074,238048428613654),(1081,122406174390860263425384454),(1082,11275280424),(1085,14228570166),(1091,711649014467035166),(1099,75566719122439789465542804),(1102,70126220951341722898841734),(1104,53332152868886),(1106,619042563309353245322471948436),(1108,210560637919254),(1110,1153058959668248780),(1111,16108069005),(1113,1585329197751640141),(1115,1040448623991324759),(1117,53332152868889),(1119,1121528263711826068),(1121,614082641463921142195486392465),(1123,1153045214430617760),(1125,1153053460297654420),(1126,67708074141689837486588054),(1128,193528073035870),(1133,1153053460767875220),(1141,99135754491495030840434713),(1146,1153053461103419540),(1154,13577312604388730732585),(1157,999917329071726745),(1158,66527433310268),(1166,15089828501747556081668),(1170,7859069664260307075112),(1172,72543666663100175724331165),(1173,990910129816969369),(1174,1736825),(1176,8486403092793753395252),(1178,1080990366486618164),(1180,1080962874736451636),(1181,72845344589573134576918664),(1182,1080963974248079414),(1183,120960977641668),(1184,109959283875945),(1186,1116972980930379896),(1193,10201538584),(1201,34156213156237184156172336),(1207,122060220809287),(1214,222108462866476),(1219,32040113316021723254480940),(1223,990909025943101573),(1227,1396207697866973206),(1229,227056735281246),(1231,175925887426591),(1232,1540287703718486089),(1233,2892057),(1234,3579091739243838603272),(1235,210013029589023),(1236,8302025743298779676831),(1237,14906410425567597264951),(1238,3468379737509561810952),(1239,31133418915280303409061913),(1240,9150485859658302169097),(1241,3383639),(1242,2810185),(1243,3383607),(1244,176475777458198),(1245,47832447000596),(1246,279253415144636436),(1247,34155733401264832295149588),(1248,210013230915615),(1249,3449113),(1250,170427993677865),(1251,1071984270166614182),(1252,1261055728110739476),(1253,210014305050686),(1255,837758051981418645),(1256,1265559328744988697),(1257,74960780054216279444414489),(1258,423386195406536712),(1259,75264155684704446714396840),(1260,8302039248048467902494),(1261,120960574455877),(1262,138003474981012),(1263,1153051261744619668),(1264,508963388580618271),(1265,3383679),(1266,689133764974657566),(1267,8302025743298712887456),(1268,1013428127551529110),(1269,959382182841196677),(1270,990909030104211609),(1271,4169419057209629024276),(1272,16711360597),(1273,72845455265533977341075596),(1274,508963389252026448),(1275,84120693014568),(1276,111225640025578959729721392),(1277,31133566520765789206003734),(1278,508963939410173993),(1279,436900847076171846),(1280,490279570148915054280358805576),(1281,3514721),(1282,436900847075950640),(1283,1126017018657079459),(1284,116560447184950),(1285,1724931989905834064),(1286,1040449725517078678),(1287,9445818464105330614445),(1288,819740898182479925),(1289,990909030104408265),(1290,999917328266420359),(1291,25636356151),(1292,66527433310256),(1293,435607954930828453738943761955108021256198),(1294,20871364656),(1295,176475777458214),(1296,3691380774),(1297,118211795853460),(1298,67101249760377172994998414),(1299,126455917781094),(1300,9445818456959310438560),(1301,1080991461971722336),(1302,3800421132487614603289),(1303,34156213174255431560249392),(1304,130305551278212),(1305,9150274193224595308596),(1306,226505905651792),(1307,262470492037476332793191841836),(1308,270242367599198228),(1309,33249297426092078395867158),(1310,7933005284632488460420),(1311,120960709206164),(1312,140752186679453),(1314,5866771764703707332743),(1315,117112082505876),(1316,1044947826982305928),(1317,3416373),(1318,1153054010523623612),(1319,1153054009516851357),(1320,118211795779732),(1321,968389382095757447),(1322,1860043276791521287),(1323,176479200403550),(1324,118210789007510),(1325,9445818456959444811983),(1326,1013428126947205270),(1327,3383655),(1328,123709756727450),(1329,1153045214564843725),(1330,3579082725447514095624),(1331,495449291163623449),(1332,9445746390018014355616),(1333,1040445326731427912),(1334,136905372786913),(1335,93695551328666361425813529),(1336,247718872306884616),(1337,34154847844943360432480276),(1338,13422362677),(1339,13423247432),(1340,89464347903039054343880729),(1341,89464679944432381115809817),(1343,12618036865012607475737),(1344,1121512861085368344),(1345,136892821962776),(1346,1121512865716142134),(1347,1121512861085384728),(1348,99139259521503217662427209),(1349,20804198438),(1350,9445858986606708015304),(1351,4026982438),(1352,30240126844957),(1353,508963389050642505),(1354,2213847999418284015624),(1355,2629929),(1356,238710573406298120),(1357,554661822473859659052858130574),(1358,18858360887),(1359,136905372737705),(1360,6715317487940734992405),(1361,10200981528),(1362,12080840728),(1363,21475229727),(1364,227055460081734),(1365,3449161),(1366,31435650401713008532815880),(1367,58492522465415955934110635123087319069),(1368,31435650401713008532832264),(1369,3137847),(1370,51681207705638),(1371,163279154626568),(1372,968389382498754719),(1373,103915996954786),(1374,3449129),(1375,188022998622278),(1376,122105677222671446444474412),(1377,14228324376),(1378,31433842382079911780335624),(1379,120410952949917),(1380,21475287088),(1381,72845455265533977341075592),(1382,2629913),(1383,23690199102),(1384,7933045816475016364094),(1385,53331683164191),(1386,210014305050718),(1387,3394583752915957219336),(1388,124259512500402),(1389,34156213156235533949059120),(1390,436900847075967036),(1391,1585329197751697481),(1392,1585329197751574557),(1393,175929444081695),(1394,13208364209366677250121),(1395,1008927826861736032),(1396,3137895),(1397,1013428127752904902),(1398,3514697),(1399,693321382779867170222953979929),(1400,1616854395545960510),(1401,153941761531912),(1402,257507548209541083421793755144),(1403,810733700538114069),(1404,1787965337157812228),(1405,123709756727494),(1406,99135643779503741924089881),(1407,4503148070054836992469201363058833),(1408,7859209291242790887558),(1409,900818887225417780),(1411,900819986737045558),(1412,67798091991572551582523688412303081520),(1413,981897982156111924),(1414,227055661408326),(1415,99136086609449551411879961),(1416,31435650392705809278074888),(1417,99136086640987943144570948),(1419,12101960372664677203976),(1420,118210788761747),(1421,72541747719780215866728457),(1422,14295474323),(1423,421967749342159459622661945971799740268548),(1424,13023869734385554604100),(1425,1396198901773951014),(1426,120960709206149),(1427,999919528094982301),(1428,348489191284483590907279927991328857202696),(1429,1121506270525325366),(1430,1474645),(1431,16712081640),(1432,12080291892),(1433,118210789040275),(1434,27716411430),(1435,923348437818286213),(1436,2695449),(1437,62129319690288),(1438,180871340654600),(1440,6161680929068318793736),(1441,9150553435095270719608),(1442,16711491669),(1443,66497856775238581711151237),(1444,279249566853939208),(1445,900799093062967305),(1446,2287643984011888607240),(1447,8560226109437932347527),(1448,140754200355017),(1449,193529012559964),(1450,990910129817165977),(1452,279249566853939220),(1453,33551491928950896100589612),(1454,9445818456959310487711),(1455,4169432582853663203376),(1456,15033376864),(1457,77379554395491928366112820),(1458,123625283051928447866822660),(1459,9445818456959444705440),(1460,9445746393866908729503),(1461,9445818456958974943392),(1462,9445746396066401747101),(1463,1035937873579024425),(1464,1080990368634101844),(1465,1044962122310688903),(1466,959382182505652377),(1467,99139185693982980500168729),(1468,968391031027835033),(1470,1067447680156934276),(1471,348489191446772584344463747700682373922964),(1472,1013430327111630998),(1473,131952670613609),(1474,11806740463772523429927),(1475,176478999003198),(1476,47833453879327),(1477,13577312604388730921008),(1478,131951059410985),(1479,66497856797758229383905413),(1480,66498779207020608142491780),(1481,5838725145),(1482,1116971880478548009),(1483,8892371098750475092104),(1484,123709488275589),(1485,900819991636017215),(1487,1474681),(1489,14094443002827449352254),(1490,8560221605838304977032),(1492,74961259944326311370268824),(1493,102762421323924269040902169),(1494,99136086640987943144554504),(1495,122060489285782),(1497,130579631866318395575762992),(1498,2150190453584585897409895756611588),(1499,14647012062339038109700),(1500,126451958226985),(1502,7674638256168252850309),(1503,210013231210558),(1504,123314603042287727034376258),(1505,64079746868077093224218708),(1506,129757137567923),(1507,810731502656217112),(1508,138003139313814),(1509,1261030437598470149),(1510,8523301086194899755143),(1511,175929444237353),(1512,16644735060),(1513,14906410425567597281333),(1514,1085495068646285488),(1515,968373436358566035),(1516,32946918338680239438708780),(1517,27716730935),(1518,1585320401457192977),(1519,596749970605233053198351302801),(1520,63476206507170135196876932),(1521,9445746397715132653728),(1522,53332622934078),(1523,53332421550142),(1524,193520556793885),(1525,70126220951332925597876358),(1526,1396149973036507155),(1527,136347026006057),(1528,194065480204308),(1529,25637412919),(1530,1720437186975481887),(1531,60479448268848),(1532,8707854090377985540253),(1534,1085494517682479270),(1535,990910129817165981),(1536,117112082702493),(1539,13208337187766832390185),(1540,1720435537305067551),(1541,8892344075504718176401),(1543,6308741168),(1544,14362288214),(1545,14610298741271156064322),(1546,981888633085845650),(1547,1013428127752511641),(1548,31435023117832309941911560),(1549,117112082899145),(1550,990909030104211589),(1551,9150589481488032718968),(1552,74961333861926786544353400),(1553,53331683049503),(1554,14942159953224739758086),(1555,1612350795918647366),(1556,886440029462153668466274345064),(1557,508963389251969097),(1558,66527433293872),(1559,257520847316015645218132074504),(1560,9445818456959444263057),(1561,812122821762991257833175326725),(1562,1261048030589820950),(1563,544997683829129289),(1564,20804198422),(1565,1396149973036556313),(1566,89464348038150891455676424),(1567,8855482117502895767718),(1568,9445746397716004675733),(1569,544758000333995134208894566557),(1570,968387732626989206),(1571,25635987503),(1572,153941627314184),(1573,74960337607122626161082516),(1574,89464348029139843910148101),(1575,119860593524836),(1576,9445746397716004733009),(1577,1040449725718405270),(1578,1396146124343336982),(1579,123709488275604),(1580,1860043277261791305),(1581,544992731194359816),(1582,16644833376),(1583,544758000001782588701643317396),(1584,17614157431096058850378155918396276740),(1585,9445723861023552995476),(1586,25636462686),(1587,227072774250575),(1588,36558131129543863999969552932295352328),(1589,99135754491495030974652441),(1590,66527433293879),(1591,69521167673658758919274630),(1592,207993875794555024665588318212),(1593,1035946125218201747),(1594,194065480204296),(1595,51681207738397),(1596,1819512527466668073),(1597,10367538570177045381128),(1598,31433842382078812268691464),(1599,3088713),(1600,8117535783463230546077),(1601,1720437186975481918),(1602,7932955736241568268447),(1603,118210788769887),(1604,1720437186975506463),(1605,210013231112254),(1606,855784546460033047),(1607,34156213156237184021954608),(1609,981902380337037398),(1610,227053312335894),(1612,3837202016899514548232),(1615,23690199095),(1616,25703202876),(1617,9445746392766860402837),(1618,968389382095954055),(1619,227055460081686),(1620,136353669906533),(1621,6752265023136403062824),(1622,959382182773817476),(1623,9150490359409638965264),(1624,67103316034419602213765266),(1625,118211795796118),(1626,7859128219301800099880),(1627,1724939137402593318),(1628,12281913368),(1629,8043739798320541401236),(1630,21475328031),(1631,6510051359),(1632,3837386676580274069545),(1633,14942340134597927993410),(1634,14130714927699797540944),(1635,120960574963781),(1636,120960709206212),(1638,84628017435285879810891796),(1639,1153051262080164028),(1640,77380144848956865694474416),(1641,24092983358),(1642,968391031162069127),(1643,9445818456959444656288),(1644,197369921331294),(1645,1540278906014588953),(1647,548917),(1648,123709354033348),(1649,53330005327903),(1650,120960574963845),(1651,508960087898136607),(1652,1121520017173348512),(1653,12544222866020157857817),(1654,170430141227033),(1655,436896997308817433),(1656,175925551824927),(1657,1013431426019131444),(1658,9445818456959444811977),(1659,1335417),(1660,990909029500035205),(1661,1261048029516054545),(1662,1008928925903593630),(1663,5903665252851260727429),(1664,8302025738900263403679),(1667,1116992223658836022),(1668,8560329699926145007752),(1669,1126029663510429853),(1671,72846340934458086889406640),(1672,13577312605488242302993),(1673,7859249834636969386117),(1674,981901280825409620),(1675,118211795853513),(1676,9445746397715132317841),(1677,118211594543254),(1678,15053034108739421585474),(1679,21475328055),(1680,206716307120201),(1681,34088887443478),(1682,175926021529617),(1683,9187518998432538239112),(1684,25636487223),(1685,24092983351),(1686,981897982155882520),(1687,136905372795105),(1690,122060220809351),(1691,495447640218460182),(1692,122060220833927),(1693,117112082505881),(1695,1153045214564442269),(1696,257517825001475639486164705288),(1698,8523395679382683246727),(1699,16712007905),(1700,1013427028241260745),(1701,118211795460249),(1702,29058588694),(1703,140752254034108),(1704,1153045214430625887),(1705,13208413752811003355174),(1706,138003609215111),(1707,1013428127148531847),(1708,120960574455955),(1709,1474723),(1710,140751784255693),(1711,15436030054),(1713,140751784026269),(1714,72544293924463971663061140),(1715,23019053087),(1716,140751247286460),(1717,34155991763780352061521928),(1718,193520556802079),(1719,1540278906014343187),(1721,423386195406536724),(1722,544992731194376212),(1723,702628069370306588),(1724,1396149423549374502),(1726,1265568125979009046),(1727,1261030437329993745),(1728,1013428127954018457),(1729,15435874389),(1730,1153054010523426989),(1731,1540282755445891091),(1733,31435871731111196889522201),(1734,7010555477762455486575),(1735,6641530511650326749316),(1736,5030532793992940392373678862835737),(1737,210014103625815),(1738,30830486416546749686530052),(1739,262472003526792244406432153644),(1740,1013429776952729733),(1742,9445746397716005101769),(1743,193520556818509),(1744,64381498707634834069553192),(1745,1157562007659872340),(1746,252559716987521837668862312452),(1747,4169428086951623770150),(1748,1720435537305329726),(1749,423386197419827220),(1750,1008926177124515936),(1751,423386198627786759),(1752,14906410421715883859997),(1753,140753327849651),(1754,7822122094977765023765),(1755,954848886466486293),(1756,103915929854108),(1757,8560329705974398263431),(1758,13503521126143398363185),(1759,990909029500002437),(1760,8781690634857772146857),(1763,262474119257666047147497807878),(1764,99135754595085519656919108),(1765,1121519462786048096),(1766,1842030525804879918),(1767,67102725612504056029503623),(1768,391851652568784904),(1769,508963389252026460),(1770,279807395833728110513388732462),(1771,544975689837912084),(1772,2693494877130267500564),(1773,51681207705622),(1778,13577348635934797389872),(1779,3726481016211514793992),(1780,1387137825308483604),(1781,1720437186371239983),(1782,59847953106111429574983815),(1784,1441203012210237461),(1785,6678446520544795213854),(1786,981897982156128310),(1787,13577312602189640368169),(1788,1035947774888738918),(1789,981897982156013608),(1790,1819512527668027438),(1791,1130527215823978696),(1792,77379554481078465912602756),(1793,75263934242691524634812468),(1794,8892344075504718569632),(1795,99135754550044025355288644),(1796,100616253669428),(1797,9150409306713055330424),(1798,616563963369094323334083297414),(1799,981897982156275784),(1800,9150287705672744869909),(1801,77379554481078465912545429),(1802,188573828309086),(1804,9445818456959310102673),(1805,9150598493085333971064),(1806,8892344074404334141599),(1807,77380144848943670346776751),(1809,77380476908360742349750425),(1810,3023169),(1811,233104049233982),(1812,846828366425681183741624115273),(1813,15033172053),(1814,55012803184930330922893340),(1815,6641544022998964535348),(1816,24763678768),(1817,4169292957517695074321),(1818,175929444253743),(1819,70126184003803232857030790),(1820,13208377720165559361609),(1821,4169292956418183430161),(1822,6752310067929776644246),(1823,9445818456959310471328),(1824,111225344864159682556985361),(1825,175929444253713),(1826,508960090515554321),(1827,1117016417478754424),(1828,810710062380687412),(1829,99135754568056224639754248),(1830,8560329705973861654694),(1831,72241841050081336164081814),(1832,9445813953359213371592),(1833,128452537793668148296753200),(1834,11274723368),(1835,15033172021),(1836,1121519464665055286),(1837,8560329705973257265287),(1838,89618318696489),(1839,92369916469353),(1840,140752723869884),(1841,9445818454207444041885),(1843,1085495618804056136),(1844,348489191426448074502500003894478792548502),(1845,3800466176181677776937),(1846,65894242622850078675615876),(1847,75868987556423628141985954),(1848,9445746396615621025951),(1849,31433842382078812268691473),(1850,1400681613432176702),(1851,1261055727171215367),(1852,80273342496821),(1853,1153058959668248785),(1854,9445746396615687774361),(1855,16107602032),(1856,8523220018653901873302),(1857,4868352778878434293144628437115054),(1858,111225344837133135849709616),(1859,1080990367828746281),(1860,136901345058840),(1862,1080990367829262441),(1863,72541157451000251958239256),(1864,67703646378106214343434281),(1865,21542846526),(1866,1080990361453142057),(1867,1261048029516038161),(1868,1130507972356915350),(1869,9445813953359616065689),(1870,8560226109437932413063),(1871,84633957714755315162095636),(1872,37056449636262464445415526573215416456),(1873,1819630178432057388),(1874,111225344864159680141066285),(1876,11843170009681141792776),(1877,56628875812905),(1878,2287612460463764455441),(1882,1153045214363123871),(1884,274853518764904977228000968708),(1886,126457259958377),(1887,16643981365),(1888,16644472952),(1889,9445818454207913902242),(1890,140753059086456),(1891,136351522422885),(1892,9150233644879728287753),(1893,423386195406520339),(1894,263426903973894713279405933245585791615690550018383901),(1895,559615396757703960481821327512),(1896,53332488675350),(1897,1117014217918627960),(1898,9261382534821597225080),(1899,227055661408278),(1901,1819630178902294588),(1902,123709889871900),(1903,1585320400316342301),(1904,1819512527667970077),(1905,114912388489348),(1908,68010121088617062100770900),(1909,1860039978256883737),(1910,614086269791109173350273114232),(1911,1265564827443978265),(1913,3579060193705481912340),(1914,9445854489051373568040),(1915,9445854489055131861064),(1916,9187528014426342326424),(1917,72543851193610550935871685),(1918,8523413689382341042342),(1922,1540284404713578521),(1923,8523220018653901873175),(1925,131954817966121)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695528 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x774139861b03c9 0x17920f2c6dd1b0a 0x3b0c0f2866b1cc2 0x146419d866683cb) (w 0x1ed20d8c1b1173e 0x13cc23983e5068e 0x9e228cc7cb053e 0x17a426582c3063e)) (q (w 0x103c125807d0892 0x49441b87b50a2e 0x159428c811d0222 0x393450345198c42) (w 0x11cc1f087ff042a 0x1f2c14f86930d2e 0xc6c01844738c42 0x1c3c1da808d0a26))) (q (q (w 0x22c2018c1b11022 0x9cc0f288c10c12 0x5cc1138d8503ba 0x1c3c36e88110062) (w 0xed42b2808d0a26 0x2e5a018c1b10bda 0x1ffc0858187078e 0x2e0c36e8a290ff2)) (q (w 0x61e2b28dbf1cbe 0xafc2f4840f1601 0x3b0c33582a30d1a 0x2e0c0c386dd09c2) (w 0x17b42b286ab1cbe 0x159467b8516830f 0xc40d88b9f030e 0x26ea0f2c08d076a)))) (q (q (q (w 0x61c28c847301da 0xed45cf80310362 0xcec49e4273811a 0x2e7c0c381e504e6) (w 0x2341da81b10062 0x2363538e908063 0x2340c3c6a71305 0x6c60188ec4811b)) (q (w 0x264a0f2c0311d81 0x26044ab88ef1cd6 0x1c0454988ec84e7 0xa8e28988e311ce) (w 0x2344808e6b11f9 0x15fc1c342bf8546 0x253c4a588dd12aa 0x6c413986d9057e))) (q (q (w 0xc475f41b18062 0x7941a286b684e7 0x23472a41b18362 0x235449883be811b) (w 0x29dc046890111fa 0x6c431783450d6e 0x23dc51688d4811b 0x247a0d8c9011076)) (q (w 0x22ec42642bf9856 0xe1e72a8e6b0637 0x25e44718a2d1091 0x6c40468a77070e) (w 0x9244df41b1811a 0xf7c3c08430870f 0x88448e877718b2 0xed6038860107ea))))) (q (q (q (q (w 0x6fc1268e990d8d 0x2ef44f981e90122 0xe9c05882f31596 0x6fe2b981f51cc6) (w 0x20941da8a9910de 0x12c425c84c30256 0x22442bf8ab1135a 0xb1435389331182)) (q (w 0x18045518071135e 0x39540c3810307ea 0xe1e1c38662876b 0xa8c0c383f51d1e) (w 0x1e2413743b5876a 0x28ac17383df9c72 0xed472b44738c5a 0x3a3a1dac1b1011a))) (q (q (w 0x3afa28bc8550db2 0xa8a28cc0310db2 0xfd428b8519070e 0x61c1da808d0062) (w 0x1c436c8472870f 0x260442482230bea 0xe1c4bc897711c6 0x29d40468031076a)) (q (w 0x113c2a689fe870f 0x1c5a1dac0f5123a 0xed61da817f18b2 0x4ac40a81bf10be) (w 0x12c425984b90986 0x1b642bf8ab1135a 0x228c48180311212 0x220403885f511e6)))) (q (q (q (w 0x20ec47b88d5135e 0x6fc6158906837f 0x23f447b893111e2 0x6c41c3890111fe) (w 0x1a9c3fb408d811a 0xc472a86011d7e 0x11442d341b18dba 0x171c34981fb0cfe)) (q (w 0x394474d8e230b7a 0x1b6c75f41bf8aca 0xe1e0188513037e 0x18b41c38d4710a9) (w 0xe1e04680310362 0x9ca0d8c1b10119 0x1c41ef44738d62 0x23bc4ce82e70446))) (q (q (w 0x18b423986db1316 0xc41c381b11d1a 0x6c653a8187011a 0x2c2c4d984db1c51) (w 0x22040bf8b5d0e2e 0x1c45948dd101da 0x18b419887e91506 0x24c436d85f51a8e)) (q (w 0x240447f88f711aa 0x2342b281b11212 0xd2c41c408d8062 0xefc68341b191de) (w 0x6c41fa898110aa 0x2a0a198c031011a 0xcc41a58849077e 0xfd418880310362)))))) (q (q (q (q (q (w 0xed44d64331811a 0x15fc55884b30972 0x23bc43c85f500e2 0x26044a189991316) (w 0x2346b183f50062 0xcfc46b43878662 0xfd44718cef07bf 0x246c1da886088e7)) (q (w 0x12cc4d68d8b011e 0x18042bf8ab10972 0x358c19f807107ea 0x18046c58e59011a) (w 0xe1c198847307ea 0xed443c4331811a 0x12e4261882f1186 0x226c4d68ab10966))) (q (q (w 0xcf442a89af00e2 0x17d42bf83bf1242 0x250c4cc898b11de 0xfd404686d91302) (w 0xcc21c3c0310662 0x21221dac3870dc2 0xcfc15f43bf8a2e 0x362c72c83f51b16)) (q (w 0xed4151834b077e 0xfd419883871d1a 0xc6a151c08d0062 0xafe01889930696) (w 0x246218dc4b3071d 0x264c4bc82bf067e 0xa8e151808d0062 0x2caa15fc391146d)))) (q (q (q (w 0x255c1a58843033a 0x253c046894b0062 0x129442a42a38546 0xcc601882a3011a) (w 0x39a21c3cc590f01 0x4ac1c38c6b0962 0x36140ee85f5135a 0x374444d830511a6)) (q (w 0xe1e01883f500e2 0x297c1dd86cd15c9 0xed63c587810ee2 0x113c770891d0a71) (w 0xeac1e883d90f1a 0x302c41782e5076a 0xe1c2bb858d0b12 0x36444908dd11136))) (q (q (w 0x3b0c158833100e2 0x26644a182a30aca 0x358c43c862f11a6 0x23bc4c585f5011a) (w 0xc44ab899307ea 0x31ac0fe8c508663 0x15dc1da889b105e 0xb9c5498dd10f0a)) (q (w 0xccc4ce885500e2 0x264c2fa83f50662 0xc44ab898b11de 0xcc604682a30aca) (w 0x328c47a8b7f1a8d 0x2346b183310696 0x1b42046c2a30aca 0x12d4322878d12fa))))) (q (q (q (q (w 0x1e9c33e8d930976 0x297c3e687df1006 0x267417386591c72 0x262c47789931d1a) (w 0x1b744a1899912ae 0xc4151808d0db6 0xe3c211863a811b 0x26cc4f18abd157e)) (q (w 0x367c3b3876b0966 0x327c7668be90b6a 0x15fc3068ec30562 0xcc62a48be48547) (w 0x26644a183970546 0xc46b1887911a6 0x3b4c76142a38afe 0xcce46986690cd6))) (q (q (w 0x1c5a1c3c13713a9 0x2b721dac17d1dae 0xaf431d8ee112fa 0x1dc4390873d0802) (w 0x3b0c2a485b10f86 0xed4095813b1d02 0x215403883871136 0xa8c4908305067a)) (q (w 0x234c4cc89430afe 0x21e4477898b0c1a 0x2340f280311ac6 0x14d20f2c03112ae) (w 0x2be46ea81950a9a 0x1d0c1fb8c33120a 0xdcc4d98aab0fc6 0x1eec3de866106f2)))) (q (q (q (w 0x16d44b186470f6e 0xb9c5af857f0982 0x358c76341958c1a 0x26644a1819510f2) (w 0x794018899d1316 0xc447789571302 0x4dc1da41e58dc2 0x7d442a889b00e2)) (q (w 0x276c55642a383fe 0xa8c41784c300de 0x15cc09183850932 0x255c477898b0c1a) (w 0x10a2151c57f0062 0x16d455887b707e2 0x1eda1c3c57f0c1a 0x3b841db43bf8852))) (q (q (w 0x2d9468343d98802 0xf643b389b3194e 0x2fa43c6844f12fa 0xe1c25984b9077e) (w 0x23bc2bf8225043e 0xfde4a189991316 0x16d45f482d50635 0x280c137863b1dbe)) (q (w 0x1dac3b789e3157a 0xf6218dc60d0ece 0xefc5f4878d12fa 0x15fc1c384b30972) (w 0xfdc18d83878332 0x23bc4c589991286 0xe5c68343bf8afe 0x1bc4073845c87ef))))))) (q (q (q (q (q (q (w 0x1452073c57f07b2 0x1dbc6538a030282 0xcf449080e70ece 0xefc034806107ee) (w 0x23bc4cc89430b9e 0x89431e40618afe 0x1dbc18d89b313c6 0x1c42bf860d0ece)) (q (w 0xed40988069870e 0x21e4030885500e2 0x250c04685cf0546 0x23bc4c589571332) (w 0x19d413989090062 0x186018898103ca 0x245c48d806910c1 0x23c0388131027a))) (q (q (w 0x1b643bc808c80d3 0x172c5d640e780c2 0x1e1c39c84c105ce 0x45c46541418fc6) (w 0x217a0f2cd63004a 0x240c47b8273832a 0xa8e0b9883f0d4e 0xc6e43783770c8d)) (q (w 0x15fc151894d11fe 0x327c2da42a39cfe 0x3bd447688d70982 0x79401283450546) (w 0x15fc046806101ce 0x26cc78283de8547 0x6c426085b50f6e 0x6c62bf8ef511da)))) (q (q (q (w 0xed21c3c859121d 0x20c2034c07100d2 0x214c425884f032a 0x65443043bf9086) (w 0xe1c42c89171236 0x25520cac08f05ce 0x23c1df819500d2 0xd2c19f81b100d3)) (q (w 0x7942e780310546 0x656046806101ce 0x6c61cb813d1691 0x9442480711cb2) (w 0x238c4bf82e71dee 0x1840ca89771b96 0x1d9a0cac0e7011a 0x372c4bb41e59082))) (q (q (w 0x6c21c3c0610547 0x238c038897f05ce 0xe1c01288491cb2 0x184073808d1296) (w 0xf661cb88d6870f 0x1a6c685847f1149 0xe1460085110d26 0xed21efc5730246)) (q (w 0xed603488d7027a 0xefe04783bf1071 0x1c0446b8eeb1469 0xefc1da80711636) (w 0x1a446e43b58a26 0x941ef833f076a 0x2a0a034c08d0b9e 0x195c56d83970d4e))))) (q (q (q (q (w 0x15fc0b986af003e 0xe5c56d43b58982 0xd1400f89170cae 0x1a5c26083b50d5e) (w 0x34ec1ef8e7f0afe 0xed41738e7e876b 0x1a9c18d43b587be 0x147448f431b8afe)) (q (w 0xc6c43b86af068a 0x240c13989068637 0x3c2c1da831b11fe 0x2352139c173107e) (w 0xd2c04682731caa 0x654073838700d2 0x1a41a58a7700c2 0x18603080e7070e))) (q (q (w 0x99c651882d0049 0x18404685130db6 0x39e65188f480d3 0x382c74087c51d05) (w 0x150c1aa889b04a6 0xc644a28e6116e6 0x3b40888125063a 0x215401285650a26)) (q (w 0x35a432a41958062 0x1b1c1288c4a84cf 0x912128c565199e 0x5f453d813b028e) (w 0x3bc3b58abd1386 0x2aec6ec83bd0562 0xb9c191825106de 0x1842e7819506aa)))) (q (q (q (w 0x18c44ce88d31286 0x255c477885500e2 0x2340128d6310f2 0x144c0df80690062) (w 0x1294760414780c2 0x302c5ca41958062 0x27543b78577077a 0x3a04095817d0e3e)) (q (w 0x23bc1aa8071060a 0x21542b288d31d86 0x6fe0ca80250062 0x93c1d2868705a1) (w 0x39841aa8e6f016a 0x6fc1b78ccf0d8e 0x23bc28989d31136 0x3b0c6c2833310aa))) (q (q (w 0x2344ab8195004a 0x1594018806911a6 0x248205ac14700c2 0x51e01888550362) (w 0x274c0be8f071135 0x2aec1de876b1386 0x255c03888d306de 0x4946254195860a)) (q (w 0x9bc44d821b1c16 0x1c744f1873909d2 0x23bc095817d0e2e 0x2e1453d41bf90aa) (w 0x1c7438f87390ede 0x1b34185424585ce 0x1db43f386430776 0x1ccc39c873d13c6)))))) (q (q (q (q (q (w 0x312c612821b04de 0x5f4076813b123a 0x6fc1228e9f1796 0xb1c4cc8943032a) (w 0x1c40a383050c1a 0x23bc173895710aa 0x2bba0cac0250062 0x7dc0df889b048a)) (q (w 0x65443c8ba9070a 0x51c182898b0c1a 0xb9c4ab885500e2 0xc447786dd133a) (w 0x940308069016a 0x2dcc5c84147811a 0x6564f68697005a 0x2fac2bb8efb0b7d))) (q (q (w 0x6540c6815117b6 0x1d9c420889b03f6 0x1a5c27889210776 0x27b419e83f7053e) (w 0x234c2b2808d023a 0x1b744ce82e70c62 0xc403488ef016a 0x16a445b8061028e)) (q (w 0x122a030c08d00c2 0x2612046c9950982 0x51e48180b58d4e 0x30b20cac4ef0a4d) (w 0xcfc0a341bf85ca 0x51e48d882b1332 0x28ba122c2e70179 0x178a127c2e70bf6)))) (q (q (q (w 0x32fc44142518c3a 0x166421042739422 0x14ac2ce841a858f 0x6ec0cf430b8a52) (w 0x1b1c0ec80e506ca 0x67e2708e7a81cb 0x6ee2ac86b30fd2 0x1acc53080e5175d)) (q (w 0x259a072c5590b82 0x3944ba43198376 0x15642de83190206 0x13ac3428b2e8633) (w 0x1b0c22a845b033e 0xc6418dc6b30ab2 0x15642e081fd0b7a 0xcce018892c8633))) (q (q (w 0x2eba1aac7e91259 0xccc4ac8a6103b2 0x7662ac85c10632 0x6ec0ec86a10631) (w 0x22b20ddc5590b7a 0xc6a0ecc6b308aa 0x1b0c155865509ce 0x115407289750d8e)) (q (w 0x40c2ac85bd0d66 0x1acc0cf40e58d42 0x151c1b289ce833f 0x156435984f10f96) (w 0x1ac43428e7a8557 0xaac4b386c30b7a 0x170435983550d8e 0x67c07281bb0ab2))))) (q (q (q (q (w 0x23ea072c5590b7a 0x1e5a0cfc8f90206 0x22e40ddc0310206 0xaae00a800b0022) (w 0x1f2a18cc4050a4d 0xc6e2778b99024e 0x149c34e85d90ae9 0xc662ca831886ab)) (q (w 0x22d21b2c59517c5 0x40c68a43878206 0x1a5c2f543a59926 0x1aa43ec43b58a4e) (w 0x118c1e28460877f 0x366468a8013002e 0x357427543f789ba 0x108e2ca8d188843))) (q (q (w 0x1b0a214c59101c9 0x1c463a445d9792 0x160c32f86d488e7 0x12662fc8dc88917) (w 0x12960b481610789 0x760be801d02f1 0x90612083fd0df5 0xca21fec3971a45)) (q (w 0xf2429342b38566 0x16740f64517878e 0x15741d481a508c6 0xa3414386a10f2e) (w 0xe140aa847d078a 0x1fb472e86ac834b 0xf141ca83b70ed6 0x39740df41ed8f1e)))) (q (q (q (w 0xdbc0d281f90fca 0x1a843cb41a5878a 0x221c0d28b55037f 0x1e3c3cd836f03da) (w 0x40c48841a58f5a 0x1f5432541ed9226 0x974316428d8e92 0x14661bb8cbe8753)) (q (w 0xb9403787d304dd 0x14d62c489a08a3b 0x150e07b8d7d02f1 0x169e081803112b5) (w 0x179a2e5c09711c1 0x102c2ecc2150432 0x19643d945f59172 0x86410a85ea8c23))) (q (q (w 0x18be73c87d88c37 0x5400580110696 0x190e41b863d91a6 0x2272323c2e70f1d) (w 0x192e10c82150022 0x16fa236c46d1c0d 0x440dd466189ba 0x19a6321800b002a)) (q (w 0xd1c190833d0349 0x1a8c451810916ea 0x84c10b879709de 0x4400580150f36) (w 0x69627a84628213 0x190c33486a10211 0x15dc4b74643906e 0x1a0e24f841a8cd3)))))))) (q (q (q (q (q (q (q (w 0xb9c3d383250fcd 0x2ba4245432580e2 0xe5c71343f387e6 0x1b3c1a488a28d6f) (w 0x16d446984710a62 0x1fb45018d2115be 0x201c40088050ee2 0x1adc3f1867b1396)) (q (w 0x227c1cb88c91156 0x190c2608659064a 0x38c438143258bf2 0xb6c1f983248d6f) (w 0x17e41cb86590d6e 0xfce40c83ba864b 0x261a367c2e7161e 0xb8c23888c91156))) (q (q (w 0x130436687030cf6 0x1fc43f18357186e 0x2c4a2860f0d5a 0x5fa366c011002a) (w 0x3b47168179051e 0x3b8445183210676 0x85c3c687911bfa 0x22ac10980110016)) (q (w 0xa3e1b786431192 0xfbc32b861b0c21 0x154c2a7846d0dc6 0xb6c44f8583051e) (w 0x1c8457683bb05ce 0x1fd43f985310ee2 0x24343568c3706ae 0x4400580150c1e)))) (q (q (q (w 0xa3e26088c91156 0x17ac20881a517c1 0x854008800b002a 0x191c35b41a58432) (w 0xc943d6834306af 0x4400580150bf2 0x14c63528792864b 0x234c3d986590649)) (q (w 0x4400a800b051e 0xfbc367878e864b 0x542f285eb0c3e 0x86410a80110016) (w 0x187c1ab454f8c86 0x4400580150bda 0xd5c33985d886af 0x19d4192854f0cae))) (q (q (w 0xa3e14788d3050e 0xe6c3d68c8510f9 0x2c10b8015072e 0xc961c582150022) (w 0x152c0024357851e 0x247406b813b0afa 0x16d40d982490046 0xef40bf817d15be)) (q (w 0x5043b6871d0f7a 0x1e3c3c9807105ce 0x22e43258e0d0bda 0x2c00a88c506ae) (w 0x22ac10c82150022 0x190c260841f1192 0x16615828f0d9a 0x2c00283570f35))))) (q (q (q (q (w 0xe1a002c011002a 0xe74368402380d2 0x2c67b894481af 0x174a0d9c011002a) (w 0x227a124c5d507fe 0xd5e04b828f8692 0x1e3c1c3c2e710b1 0x2c19f83490f5a)) (q (w 0xffe0d98011002a 0x1eb22a5c19d0f59 0x19417381b11c12 0x6cc1ab83110d56) (w 0xa3c008800b002a 0xb9c63e41b18366 0x540d8862e851f 0x17d20d8c0110016))) (q (q (w 0x1f921abc61d004a 0xb4c17582790116 0x84c008800b002a 0x2874195454f842a) (w 0x227c314854e8bb3 0x6cc00288b105ce 0x17d22f2c5d90a9f 0x22c430e835707fe)) (q (w 0xffe0b981b3000a 0x22ac5df86591611 0x278c3f186f31192 0x1d9c3b6812f0272) (w 0x22ac1cb83bb0bca 0xffc3d9854f0362 0x6c6008800b002a 0x278c1ff89cb0f65)))) (q (q (q (w 0x542a783bb0ece 0x281a2f2c0110016 0x291c04f80b30d26 0x1640fa80d301a2) (w 0x2bd43f284b110b6 0x3244b180ed01ee 0x40c2bf83dd0f2e 0xc9432c88b902da)) (q (w 0x4ac3ec878f05fe 0xe2c19c833f0686 0x1ecc0d887ad0bca 0x19d40b9854f07fe) (w 0x2c10b80150502 0x22ac14382150022 0x5b632181b31192 0x1e4c2f783571189))) (q (q (w 0x5b41a4864302e6 0x440d980051162 0x2302002c0150016 0x54002878f0c0e) (w 0x160b680110016 0x86410a8675187d 0xfcc57e416d850e 0x6c6173864307aa)) (q (w 0x49c6b481c10b8d 0x288c23080e71ca2 0x15a419281b10f2e 0xfbc2ed86db034a) (w 0x18743ca864302e6 0x1e4c0b6861f0f1e 0x5433a8005117a 0x22d2073c0110016)))))) (q (q (q (q (q (w 0x19c42ca81950d4a 0x2c00a8793050e 0x85410c85eb0022 0x1445e867501ce) (w 0x54c706802281cf 0x22f410c82150022 0x8e07388b9000a 0x49c2e381c11c01)) (q (w 0x39e2b288f51ca2 0x159466782670531 0x5b418e8d5a82db 0x1b6c140867511ea) (w 0x22d20b6c005117a 0x54005816d077e 0x196432941a58022 0x15b436589cb0c82))) (q (q (w 0x1ac42f687b3070a 0x1b6c19f87ad072e 0xd243c782e70046 0x5400288bd034a) (w 0xeca002c0110016 0x4a4190836f143e 0xe5c11d82e7000a 0xcfc1a487ad0f1e)) (q (w 0x8c3d9816d034a 0x85c00a864302e6 0x1610980110016 0x4400286771289) (w 0x1702002c00b002a 0x5b62c880238aae 0x2ffa0d2c2eb0779 0x155c23141b18ace)))) (q (q (q (w 0x17ac3d941b38ac6 0x297210bc233042b 0x1428b421982aa 0xf241e3852a84cf) (w 0xd0c0b542ff800a 0x180c62743258a56 0x114c22c845f0d5a 0x196410a4357800a)) (q (w 0x1e3c1738bf70cae 0xe6c1e58325066e 0x149c2bb852b110e 0x5cc00283c70792) (w 0x8540b3852a842b 0x85600283c9078e 0x2cd46418657042d 0x141e383cb17ee))) (q (q (w 0xe5c1dd876713c6 0xc962bb8516842f 0x1eb400282e7042e 0xe5c2ec4217842a) (w 0xf763ac832a877f 0x178a192c0050649 0x320c32b87b30c3e 0x141e383cb0daa)) (q (w 0x14ac09583dc87e7 0x1e3c19283f31002 0x8543d68397042e 0x85600283c9078e) (w 0x85e10a83571289 0x165c36a82711b59 0x4d4443852f0aee 0x280c1dd832b0256))))) (q (q (q (q (w 0x1fcc3b8875f13c6 0xe5c10b87f50fd6 0x114c22c83c708be 0x370210bc0050792) (w 0x320c36a87b30cae 0xd5e00283c70796 0x348435685f71401 0x1e3c1ab88010fda)) (q (w 0x141e38c0f05ce 0x221c0b382fe86af 0x251419283570736 0x85610b87ad042a) (w 0xf1435084610f2d 0xd343c74217800a 0x2f6c3b383bb05ce 0x168c3d682171036))) (q (q (w 0xf1c295815502b6 0x114c10a8d2d0792 0x15dc002845f08b2 0xbfe4548c82842f) (w 0x14aa10bc21704cd 0x34b410b839b13ca 0x11641e3845f042a 0x144c00283c908a6)) (q (w 0x178c1648670842b 0x1dcc12442178bce 0x2faa164c79104cf 0x15fc2d843258c3a) (w 0x1eb44e487210f86 0x15243da8dad067e 0x14245ba8ce101da 0x6ec1d2881b0a1a)))) (q (q (q (w 0x85464983c9078a 0x14229845908be 0x920ddce790fb2 0x165469a4357869a) (w 0xfce2c88d34874b 0x286a1ffc10312cd 0xa4a2a7c7710e42 0x1f1a149c69108fa)) (q (w 0x101c319456780f2 0x170c2ee45d98c3a 0x2adc13745dd825e 0xd601c803484df) (w 0x5f22f2c0711879 0x2faa2fac05f0082 0x104457545f79cb6 0x18462b18e3e8c07))) (q (q (w 0xb2a272c4f309c9 0x31cc07342cb83e6 0x1b6c35886250c3e 0xd4e5cc8353069e) (w 0x33419c82750121 0xa741d6800f0176 0xe2418d8db9040e 0x36cc53486b50382)) (q (w 0x1f2c2b286c30d96 0x11d42288b991462 0x14ac230867f0902 0x13bc1a985290b2e) (w 0xa762c88bae8177 0xd4e26886df0b79 0xeb627981110a15 0x1d1a30dc10115ad))))))) (q (q (q (q (q (q (w 0x23e2317c4011986 0x9447d46478d4a 0x101400646538816 0x128c2ec440589fa) (w 0x85e128821708a2 0x1d9c2da86790775 0x149c2bb8bdb159e 0x23c41cb82170d2e)) (q (w 0x23fc30388d50686 0x24242f686750816 0x24042f788fe84a3 0x1ac436d88fd04a2) (w 0x19d40cf89391212 0x11dc58542518bda 0x2fda27ec5370942 0x17a41758657072e))) (q (q (w 0x23c40458275102a 0x258a13ac40b0686 0x11cc2da45d985ce 0x171c26d89d888e7) (w 0x134467946738b82 0x380c0e881fb0ce6 0x13742698b0a8ce7 0x60c24f852c8cf3)) (q (w 0x1b362ca88c70b7a 0x1682367c1130319 0x62401d45a199a6 0x67c6df80608077) (w 0x62c01d46e391f6 0x11fc24284790b8e 0xee36386c3045e 0x15dc40a82e50e55)))) (q (q (q (w 0x27dc2e385bd040a 0xd1447883970d56 0x10d4217418b8db6 0x32644f18aab0466) (w 0x349403787670ed6 0x19e43168b8d102a 0x2c0c0c584b109b6 0x1aac4fb85ed11ee)) (q (w 0xe5c6a38b9911f2 0x1b342148b0b0076 0x23c436d834d0dc6 0x24d42d0418b868a) (w 0x62c4eb86231202 0x2c2c01d8691072e 0x23fc37184290d9a 0xd341a288f11a8e))) (q (q (w 0xee35586db13ee 0x62e1b2818313d1 0xfbc208822b1201 0x205429682e500de) (w 0x8be2ca82050306 0x1bc440839b1681 0x2e3440a8219076a 0x108c24f84a30c5a)) (q (w 0x23dc11785c516d6 0x33cc0cf85950316 0xd344fb803b0aca 0x1aac36d834511e2) (w 0xee6a385ed11fe 0x1bc115834511e1 0x188c480893111ee 0xd3446a88ff0c2e))))) (q (q (q (q (w 0x1594289819e8317 0x23ec2ca8cf2845f 0x81470c422f845e 0x1b2c15480a0840b) (w 0x136c32684871cfa 0x16544318b0b07d6 0x81401d819f0852 0x1ac201dc22f0db6)) (q (w 0x28fc47d80a18316 0xb9401d87fb0312 0x27dc1178205102a 0x2c2a01dc6ab0db6) (w 0x231c73d8d5d0d66 0x8bc47a81890b8e 0x23fc323803b0db6 0x62e32388fe8077))) (q (q (w 0xec2b28c4111e9 0x53c3ec422f8316 0x205417280a08553 0xd3446a803b1862) (w 0x26dc59140a1845e 0xd961f787330a5a 0x8ec037822b04da 0x218c48085ed11ee)) (q (w 0x28447d87af165e 0x205454182e5072a 0x19cc61888d51102 0x23fc0b9822f069a) (w 0x564154403b8076 0xee36d803a8143 0x13cc2fb80530fb1 0x1dc4721422f8d2e)))) (q (q (q (w 0x16cc40a89070f86 0x112425884cf099a 0x15242ae8b0b080e 0x8bc21f8cad0a16) (w 0x23c41a68185072a 0x28447d8581029a 0xec47e8e2f1102 0x53430e8068829b)) (q (w 0x53605088fb069a 0x1c8c40a84c30911 0x8be1f784a9093e 0x2052154c06911f5) (w 0x2f6c39187671a4a 0x15dc27e84ad072a 0xaa40aa85271102 0x23fc47b860d045e))) (q (q (w 0x157401983e51616 0x3394286843f0a92 0xd3446a803b11fa 0x60c0b98a83029a) (w 0x36fc23b844a845f 0x129c585841907ce 0x13bc27885f7003e 0xd140c2822f0d2e)) (q (w 0x1c1a6803b11fa 0x2944154401f829a 0x8be00f861d069a 0x7c30e834d0551) (w 0x10442ae8cba8553 0x108e56785b28833 0x106429385770746 0x56c0aa88f11102)))))) (q (q (q (q (q (w 0x152411785050552 0x23dc30b89070982 0xec47e801f0c3a 0x7c51f86e2803f) (w 0x168200fc34d029a 0x27dc0a6c659072e 0x8be0b98a830d56 0x2202154c6290d61)) (q (w 0x389433e441982aa 0x747218072885f 0x20ec09a8bed02fa 0x23541a1834d11e2) (w 0x309c022824511e6 0x1dc43af872102e2 0x2fd46d388071002 0x218c4838901126a))) (q (q (w 0x761cd858711ee 0x17a45ed833711e1 0x2f41dd86570ece 0x2342022c39b0b0e) (w 0x20540458449159e 0x11417382eb11aa 0x102c10b86970a56 0x218c483801d0c3a)) (q (w 0x161c47b84fb033e 0x14aa00ec8ff0736 0x275c1a7869702aa 0x272c48040738816) (w 0xeec3b389e300e6 0xb9c12e8323072e 0x1ce0cf8863120e 0x9243b98c1315a9)))) (q (q (q (w 0x1f8c3d384bf096e 0x1d9c3b68a5f13c6 0x944081890311e6 0x23dc27d8863120e) (w 0xfbc52c8338848b 0x9262ea85d30466 0x12fc14d862f15a9 0x297c3ef87a70cfa)) (q (w 0xe2c48188f30492 0xef41288b3b0722 0x67c431890705ce 0x20040b882488537) (w 0x2cec1c582450536 0xb9c1288901126a 0x1cc4788167120e 0x7444088f710c6))) (q (q (w 0x85a122c4fb033e 0x18742058a0d0d2e 0x1cc4788167048a 0x23dc27d819f10c6) (w 0xb22039c01d1102 0x1d0a122c8b30926 0x14f43db426784ce 0x34ac1cb8be7048a)) (q (w 0x240c4798901126a 0x218c48382510206 0x1cc46a834311e2 0x2052122c4fb11ee) (w 0x39145858215166e 0x2ae42bb859b02be 0x1a5c293852b14a6 0xe5c122840b042e))))) (q (q (q (q (w 0x23541a1862911e2 0x67c431890700e6 0x7444088f709f6 0x1ce74983ba803b) (w 0x16f210bc2e70736 0x27a42968cf3087a 0x85c440859702ce 0x24d431488d5069e)) (q (w 0xec36d8b510d62 0x218c483801d11fa 0x7647b84fb033e 0x36e419c800704b1) (w 0xa640f181e1024e 0x35241f08d9d09e6 0x1a540fb8ecf1616 0x15945b188f51ce2))) (q (q (w 0x7447c88f70db6 0x295c5e741e18aea 0xb9c2fd87a506de 0x1c8452a82bc83c7) (w 0x9163e187b71dc2 0x167447d85b1140a 0x15242b9842510be 0x15dc5fb839903c6)) (q (w 0x241c173890311e6 0x2814122885e84a3 0xe642a485730b62 0x23ec2bf8bf703c6) (w 0x240c47982511042 0x241c173801d11f2 0x12c4689881483c7 0x28ec2ec80c907de)))) (q (q (q (w 0x57447d81bb0afe 0x23dc095816702c6 0x20471b415d8bf6 0x32da122c00707ca) (w 0x94674c8ad50466 0x109458581f51d9d 0x112c2048a9b07c2 0x1f6403c80ad0892)) (q (w 0x3242588815048a 0x241c2fd89350bb2 0x14aa03cc8fd1202 0x345c410859b080a) (w 0x1c1403c424589de 0x15fc5fb838b04a2 0x78c357824511f6 0x15d40f088fd02ba))) (q (q (w 0x7447c88f71146 0xb9c49a834f1076 0x240446a89070bf6 0x5760b3824480f3) (w 0x228c03c822711f6 0x23e41a788631076 0x314a03cc8f7003a 0x194c47d88fd008a)) (q (w 0x23dc01281530c3a 0x85a022c01d11f2 0x1e44408045126a 0x23dc431890705ce) (w 0x242c47d407991aa 0x2f42bb857f1102 0x24d417385fb0422 0xec47e8397120e))))))))) (q (q (q (q (q (q (q (q (w 0x23dc43189010476 0x2a0c46a801d11f2 0x1d9a0f0c07902e6 0x216454141e397b6) (w 0xb9c01d88fd02e6 0x7a108c7af120e 0x84447d8c530302 0x23e447b807903c2)) (q (w 0x30ea00fc8d5003a 0xe5c60488070ebe 0x1f620c0c65900f3 0x2ae40af842519ca) (w 0x13bc451824514a6 0x1954153827883c3 0x363c22f85610496 0xf9451f85a301ba))) (q (q (w 0xb4c22384fd0942 0x314c02282750892 0x60448086530f3a 0x218c4838d171146) (w 0x2f6c3b383b706de 0xe5c0f088810b0e 0xd3441d834311e2 0x7c3148d4711fa)) (q (w 0x7600e88f911ee 0x7c022c6291a8d 0x67441d418191ee 0xd0c47881e1869a) (w 0x7447d83571202 0x760c088fd003e 0x1841ab81e11201 0x144c0cf801d083e)))) (q (q (q (w 0x107c1a18068803f 0x1a6289819f003a 0x7e034801f11e1 0xb6c02f854f0f85) (w 0xefc37c8adf10be 0x339447885490ae6 0x57c1f783c702ce 0x208429388810256)) (q (w 0xda42bb85871a6a 0x13bc48188f31146 0x74260801f11f6 0x161c20c882080d3) (w 0x339405041818aee 0x16cc1f785490a56 0x20140b88a03184e 0x23fc0c08c831002))) (q (q (w 0x24d427780691076 0x241c26085f90b9e 0x7c47d801d0a8a 0xe5c1a188f083c3) (w 0x23fa0f0c18b03c2 0x23e426085e91512 0x1e7c5818cea8423 0x107c2a88adf0f72)) (q (w 0x5aa122c85f003a 0x17a458c80510b3a 0x10942088d1b0a4e 0x9462778a510a12) (w 0x278c3de8bbf0da5 0x1e2c3c087870ee2 0xf3456883ef0856 0x1a432b865f04a2))))) (q (q (q (q (w 0x39241a188f1072e 0x5cc12288f909de 0x240430f890311e6 0x130400f88fb03c2) (w 0xd3441d885f003a 0x122c6304069920e 0x201c0bc85b71166 0x17c033871f1406)) (q (w 0xcbc5a6875d0ebe 0x9161cb8be70982 0x9462da88b31825 0x35e417182db04f9) (w 0x1dc43af83bb076e 0x100c033842c84b3 0x122c3b98bb7079e 0x1e2c3e1880704a2))) (q (q (w 0x91409c812f04b2 0x2f9c260890311e6 0x26447c4245872e 0x220407680fd03ea) (w 0x36940338c3b02fe 0x17d440a82db06de 0x390c1dd83b717da 0x1dc43af872104b2)) (q (w 0x7420f890311e6 0x241c1a6883b04ba 0x23c41cb80690352 0x85204cc1e10686) (w 0x13bc58e8d3919ca 0x5940af8516842b 0x195c10842518152 0x23e41228d290466)))) (q (q (q (w 0x16dc2bb8549042a 0x1e2c3e188070b6a 0x6a41a188f10132 0xd3441d861f00d2) (w 0x7c47d81e11202 0x1a600e89070982 0x2662a88bab11fd 0x240430f8b2f00d1)) (q (w 0x1e8404c406983c2 0x1a446a801d00e2 0x26642f81730202 0x149c09583ef0df1) (w 0x2ac20f0c4ef1042 0x7842bb84730e36 0x1c448386130982 0x1a446a84ef003a))) (q (q (w 0x49a0f0c01f11f6 0x106c65d8211800e 0x13bc2958d1b18e6 0x59c104802e842b) (w 0x14244788d8f0052 0x8ec254881514a2 0x175c20d84c3079a 0x14c3418c6b0862)) (q (w 0x13bc03885a907de 0x297c4808b2f0bda 0x30d438e87870e2e 0x1ebc3f482150256) (w 0x7420f817303c2 0x1a446a809911f2 0x3392122c01f11f6 0x7c47d84ef02ae)))))) (q (q (q (q (q (w 0x55c6c78cac82af 0x1f0c12285270aee 0x8540958c350e42 0x13bc0f087af0fd2) (w 0x107c0b9809911f2 0x235400f88fb003a 0xe6c198409980d2 0x554050888119ca)) (q (w 0x26441d818109de 0xfa2050c01f11f6 0x16a420f85a308aa 0xdbc7554157803a) (w 0x60636c8d691506 0x23fc0c0822f120d 0x24040ab859b1616 0x339408587d9082e))) (q (q (w 0x346c2128a3f0a12 0x13bc05088210a56 0x26441d806911aa 0x2660c5801f11f6) (w 0x23e40f08d4b1075 0x26400f88fb1662 0x20ec6a586468143 0x5540b3834e82af)) (q (w 0x2f243ed871c8303 0x3b41e684a502fe 0x28fc2848ce5151a 0x2cc447c84ef0ae6) (w 0x228c0b98071069e 0x26403488d5083e 0x28436c88ff003a 0x2640ab801f11f6)))) (q (q (q (w 0x7e00f88fb11fe 0x2dac6798e3f1615 0x136c58540698852 0x4043c1409989a2) (w 0x2862cb81f70b7a 0x55e2a4856d0c35 0x36e41c4830f141d 0x270c5798bc883c3)) (q (w 0xecc003876b0836 0x205424382e507d6 0xdbc0f082030386 0x19340e286cb0d6a) (w 0x55c2de85951616 0x26405088810736 0x10a4358862d00d2 0x107c27d8b03033e))) (q (q (w 0x1c412e85cf0db6 0x23f401d883b003a 0x5843ec4069803e 0x2ec5cc834f02d2) (w 0x1a447c806111f6 0xec00e841f04ba 0x1a600f88fd0db6 0x23d4073810f1b1d)) (q (w 0x26636d8b990176 0xec20f85450c8e 0x235400e801f11fa 0x354454940a180d2) (w 0x351c31289071ca2 0x28447d819f0aca 0x7420f806911aa 0x23fc00f88fd0db6))))) (q (q (q (q (w 0x28610185c680d3 0x23ec3d780990315 0xec0348901004a 0x7420f801f11fa) (w 0x7e0b38820803b 0x1a7201dc0ed02ed 0x38429480698a7e 0x2fc42db40bb81ba)) (q (w 0x39e624850e81c3 0x55e033805f15f1 0x24220c5c5ff0b6d 0x5fa0cfcb9f003a) (w 0x8603180bf0042 0x16d205fc155175d 0x114467e41c38b0e 0x46e08d898e83c3))) (q (q (w 0x14a41f785771561 0x22a469442158a56 0x3741e3422f872e 0x9160ca8d391042) (w 0xfa212cc58717c9 0x3c108427583c2 0x142406f85468423 0x1ab46a687f481bf)) (q (w 0xaf660985148537 0x13bc6728245147d 0xb261668670848b 0xb361f284a518a5) (w 0x309a198c6051a21 0x1ab21abcbf515d2 0x4cc57c43898c2a 0x1a8444d43b3825a)))) (q (q (q (w 0x10260dd8798879f 0x2b62002c005119d 0xb9c6ec441989ea 0x10ae2c78bf6884b) (w 0x211a114c229154d 0x238221ac8450206 0xce223cc8df0206 0x2592164c5eb0592)) (q (w 0x40c4ba44858d52 0x1864223448992ce 0x129e1e383c50812 0x13f622884550b3d) (w 0x143e5e58e7715f1 0x18f228ac56515cd 0x165c00f41098212 0x2fe2cd80be803f))) (q (q (w 0xfca28bc1ff168d 0x134c1fb43f389ea 0xa3631a828c87ef 0x15ea1d5c6010755) (w 0x7d457f44f58c6e 0x151e30085e48a7b 0x3ab22a7c2e51ce5 0x11a43d8457b85ca)) (q (w 0xace1d082b288d3 0x10da0a0c60d0281 0x164c0d343a18c26 0x3420441a78ab6) (w 0x136c2688c4e886f 0x25ac081895c8ab7 0x15b41c281ce8b03 0xd6e1ad832a839f))))))) (q (q (q (q (q (q (w 0x167e26984dd1c1d 0x333a2d0c34b11ed 0x328469445b78dba 0x43c6ac45d3872e) (w 0x40c018895e8bab 0x171c5b683f68baf 0x289a1fbc2030ada 0x1d0a2ecc95f0362)) (q (w 0x16542df45e582ae 0x61c48045eb89a6 0x264c2fbc6db1ac6 0x25b4081895f0bae) (w 0x17dc6c1895e8bff 0x17fc35085d88bef 0x342a2ecc5f71326 0xe6c21545f78702))) (q (q (w 0x761a5801c8857 0x34ba011c5930045 0x11dc2e245ff8c46 0xe5c28d46058b82) (w 0xe5c43287d08a37 0x18661758ac88c2b 0xefa041c0830d9d 0x11f431943bf85ce)) (q (w 0x1d54197461b8886 0x17ec5c5462f94f6 0x1c843e18c668c67 0xb3c066463d8e2e) (w 0x191e1728c98859f 0x1bc4612812f1ae9 0x1c845e587711b62 0x1b4a329c6ad0fea)))) (q (q (q (w 0x316c03182ed0916 0x1bbc3788c250e96 0x2b245df82b31dc2 0x1dc43af89e31406) (w 0xdcc1bc8139025e 0xa6c3fa87eb0fe6 0x194c1cb86ad18da 0xc8c047829b0272)) (q (w 0x5c0098be08917 0x1a4c3598ba314d6 0x62c2a4846d0d8e 0x36f433a8bc10dc2) (w 0x1dec3ee84650806 0x1cb439787310e8a 0x8cc6d282430036 0x9f46bc874d1916))) (q (q (w 0x2bb41b786ab0b52 0x2efc4d98f050fe6 0x1a8c14b87eb13c6 0xc8c047829b0272) (w 0x2fb43b88ac90566 0x1ab43fa83970ebe 0x62e2e7848b18da 0xbac2098077104d)) (q (w 0x1f742328dbd1bf2 0x1cb439887b30e8a 0x8cc6d282430036 0x2b1c6bc874d1916) (w 0x21c44738bd704fa 0x3c144b688931202 0x1fac4f18bbf1366 0x1a8c09a812b052e))))) (q (q (q (q (w 0xc8c047829b0272 0x2fb43b88ac90566 0x1ab43fa83970ebe 0x1de0c5848b18da) (w 0x342a0c5c5731901 0x15c4349869b0e2a 0x48c2b983850a16 0xa6e1eb83588487)) (q (w 0x2d3a1acc0711349 0x15dc1cf43d7881e 0xf9e1f385108807 0x96217cc2f90f51) (w 0x280c63342598736 0x32b2209c7670ede 0xfc4558446d89e6 0x12cc2da43f18966))) (q (q (w 0xab61568b7c8ae3 0xa120bdc13902f5 0x118c20242858952 0x194e34f89748953) (w 0x4a339c6a7033d 0x35ba1d2c3f3074a 0xd82001c0031b8e 0x1a844ae4361873a)) (q (w 0x298a33ec0310cf3 0x166c62746958dba 0x21644b5469d8b3a 0x1b3e2508c4e8d9b) (w 0x19fa369c6a912b9 0x1c343c546e389de 0x1bce0da84088dd7 0x6d21f3c56307cd)))) (q (q (q (w 0x43c204470582b2 0x2edc609470f8242 0x63403d84088e2b 0x161c6ed471b8106) (w 0x1022391c1350746 0x36d2395c16902c2 0x1012396c19f15ee 0x5860b08b33053a)) (q (w 0x118c0d9859119e9 0xf220d9c4ef0632 0xd628583ad006a 0x25b2231cd9f0ec1) (w 0x19f44b545d78bae 0x10046fe83128cfb 0x1cbe1a288448627 0x237a398c6db0851))) (q (q (w 0x40c4b447338d52 0x245c1a486728e8b 0x17540dd47478686 0xc287475599f2) (w 0x154c4d989c30f22 0x1d9c3b584130a9a 0xe2bf83bd140a 0x361c6268e770de1)) (q (w 0x1dac4d98abd1386 0x361c28747598ece 0x1edc39089b30ee7 0x1d0c3a4822d0f86) (w 0xde456087590802 0x21842bf800306e6 0xd3c1738243012e 0x173c20f8153122a)))))) (q (q (q (q (q (w 0x235c303891b011e 0x5cc48b891f0e8e 0x118418e8d688007 0x245436d88bf0dc6) (w 0x1841a78913012e 0x5cc3a388d70006 0xc1628a828007 0x14ac0c284ec8007)) (q (w 0x275c20586970a4e 0xe001887a845b 0x6d2276c311069d 0x165c69f46e382ca) (w 0x1c7c3b78aa71122 0x3fc173807102fe 0x2574437894d12d6 0x67c36d81530ce6))) (q (q (w 0x67c3998345004a 0xd143a3819f1546 0x1d66001833f0006 0x1ccc4f784251299) (w 0x10960cf81a90e5a 0x212c397810113dd 0x67c0d484251072 0x1d6419f819f06ee)) (q (w 0x54c00183450e8e 0x54c1a280988203 0xcfc0cf86b9067e 0xc0a9810100c2) (w 0xcfc73f41018e8e 0x4060018101084b 0x3394379c72b0de5 0x19ca396c573163a)))) (q (q (q (w 0x10940014733867e 0x67c01286b8884b 0x1d66001833f068a 0x14ba3bbc573147d) (w 0x2a92297c4110b3a 0x1de60018345067e 0xa396c4ef0e59 0xcfc0cf86d30e66)) (q (w 0x1a9446f477b8006 0x2eca3c1c8e50f03 0x130403883350282 0x1d3a3c4c60705ce) (w 0x1a9c369479981fe 0x1e7e353886e8da7 0x14ac4a683ef137d 0x1464448818102ba))) (q (q (w 0x13bc0cf837713de 0x10943a380050f3e 0x1d643bd833f033e 0x219a0c0c7790006) (w 0x294443782cd0f12 0x140c080ed01ee 0xc19f819f084a 0x39543bd87790eb2)) (q (w 0x1cb419f819f0e8e 0x60600187590ef6 0x4ac23986690df1 0x130410ac071042a) (w 0x11ce2b7800c884b 0x1092334c097033d 0x25c339442589de 0x1d1e28980968e5b))))) (q (q (q (q (w 0x27ba3acc51910cd 0x28323bcc37701ee 0x1ccc4bb477b8d2e 0x1ebc00181010302) (w 0x40635489468007 0x606434811f1785 0xd3a050c56d0141 0x1e266df8511024a)) (q (w 0x26ac6fe838d1c69 0x1d41e4438d8de2 0x1823d0c18d19fe 0x1f5c22447a584ba) (w 0x111c3d8c5e90f53 0x2c7409081ba8f73 0x2fcc41041bb8eee 0x1d9c3e2c12b13c6))) (q (q (w 0xe5c42383b71a46 0x2acc60447c78006 0x17a4419832b0cae 0x15420b86e30256) (w 0xddc41881bb036a 0x211c27783970f8e 0xc0cf8845004a 0x187c1a687af10a6)) (q (w 0x351c42440258692 0x9630f834d004a 0x4ac69b461f9d12 0xe5c293852b0aee) (w 0x102c2f486570f8f 0x187c59647d38006 0x5642044025804a 0x1d163a2895a8c3f)))) (q (q (q (w 0x159445f8e13069d 0xc19186db02a6 0x2b0c01287d594da 0x40c4ad47d99092) (w 0xd2c33947db80c2 0x1f76352895a8ce7 0x1b4a3f2c2a30fb1 0x171a3f7c189117e)) (q (w 0x1b4c3fbc5651ca2 0x743d781530fde 0x187c05447ef8db6 0x1f643f787e48c3f) (w 0x22fc0c487f68fb3 0x42c38283c48fcb 0x13bc51f8cc919ca 0x187c0a780a88e0b))) (q (q (w 0x1a5c0c2852a8c3f 0xc8c4eb840b1a4e 0x55462241858006 0x1fe6352888a8fdf) (w 0x108a401c59d0329 0x339413a44238a92 0xe8c2118cc9048a 0x1f642d480030b0e)) (q (w 0x108e41984ef106e 0x14ac2f4812b132d 0xc8c3bd89d69017 0x1844ae477b8006) (w 0x308c44848118206 0x20444b584110fde 0x1ebc4c482e70982 0x1f6401288e5129a)))))))) (q (q (q (q (q (q (w 0x27c442548159096 0x25742b787049033 0x313c408896b1032 0x20544258643004a) (w 0x1f6442c80028e0b 0x23943d7898905ce 0x1b3c2934811804a 0x61411686970112)) (q (w 0x20444b589d70816 0xc8c382861d0f5e 0x1f642d480250006 0x338c44840899096) (w 0x2243ec8003017e 0x212c3d7898905ce 0xb9c366802511ca 0x9447287af1312))) (q (q (w 0x19cc044c7d90006 0x8b63528088830b 0x2112366c6a70111 0x2112116c185045a) (w 0x15dc18446cf8d4a 0xc32182450e0b 0x1ebc42988471072 0x614012822d00c2)) (q (w 0x104440184229023 0x20442ae856f1a5a 0x1ebc42984c1108e 0x1f64012822d00c2) (w 0x211a0c2c1851086 0xc242bb857f0f3a 0x943ec883910a6 0x19cc0c288630006)))) (q (q (q (w 0x1c1429340898112 0x214c4eb840b0d2e 0x67c1a58839086a 0x61404487af0d9a) (w 0x960018323004a 0x1e0c04b830912fd 0x102c34b85270aee 0xc191851313ae)) (q (w 0x2d4436d8349004a 0x2b3c13840898f5e 0x15fc53388591b46 0xc1cb80250206) (w 0x22423c8745012e 0x2d441a480250db6 0x4f412f4089833e 0xe5c3898326830b))) (q (q (w 0xc942038472845b 0xd2400183230792 0x1427984f10d2e 0x103c5b9844684bf) (w 0xc9e0068e6c84e3 0x141413887af04bd 0x1e6a12fc61d0d2e 0x1394138c7c119de)) (q (w 0xfbc138434b87de 0x9c42ae801684e3 0x102c207834b07c2 0x27ac0128003080e) (w 0xefc4bf434b84be 0xd24471800310c6 0x4f43bd8968877f 0xc1df84238256))))) (q (q (q (q (w 0x9821dfc349004a 0xe54255880b0ebe 0x15dc29b887f002e 0x23843bd879d02be) (w 0xd240128003012e 0x98627283e10c3a 0x9409e85491da1 0x3bac0f844478006)) (q (w 0x9400183bf04c2 0x7c61a5825f0a92 0x14dc2f487a91a11 0x1dec3ce80550092) (w 0x9404b88e10f1e 0x111c30e89eb0692 0x54c0f8834b04be 0x8b2130c19f0112))) (q (q (w 0x17a44b48233027a 0x133c26684a30f3a 0xc23b80130942 0x393a1dfc61d004a) (w 0x10ac2b9888f0416 0x1dec2f489690cae 0x124025801305ca 0xf5c22483e11046)) (q (w 0xc19183bf0886 0x238c30e802502e6 0x7c413087c10aba 0xd2412f89eb0696) (w 0x7c60a98089033e 0x9fc338855f0bd1 0x25fc36482e70caa 0xc7420788630d66)))) (q (q (q (w 0x24fc4f5850b078a 0xc22d845509e2 0x238c30e88bd075a 0x108c001425f8692) (w 0x1243d84261804a 0x13bc3bd80551992 0x1443dc434b8c3a 0x10ac44743bf8092)) (q (w 0x12bc1058b8d06ce 0xf5c2558bfd0cde 0xf843eb81230026 0x1a5c32b85090a16) (w 0xc19185e70bd2 0x25a4471802502e6 0x97c1df83490696 0x140c116420b8c3a))) (q (q (w 0x11245248013099a 0xc10582330096 0x97c1a482610c3a 0x1f0434b89ea8417) (w 0xc191820b064a 0x1e22105c3ad0692 0x103c105422d87ca 0xd2411683ad0f82)) (q (w 0x3bca105c0030646 0x94001813d01da 0x13c43eb85e284bf 0x98628585110d2e) (w 0x97e012825f012d 0x940018eef1391 0x201c39481ae8697 0x1d9c36a85b3133e)))))) (q (w 0xf645ed8657159e 0x4ac2bb887f0bd2 0x1dec3ce8a5300aa 0x21741a588e109de) (w 0x984076812304be 0xd2400183230962 0x558c3a 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,16711999542),(2,1966243),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,959366236432547868),(14,16711360564),(15,1013428127954034847),(16,84634842762101855451463685),(17,9445746396066267529375),(18,16711999512),(23,66800826099900788803485832),(24,14295179351),(26,66498779207022258014027910),(29,1261089810957910024),(34,136904298799273),(42,41376907150181950377105081724933562465),(48,117111411507287),(52,1017936126030790834),(57,7382482992),(59,299613529878664002022301564953),(60,495449289015943193),(63,5903647236803349586053),(65,7416311779893550694533),(67,544744700268217803742154727478),(68,1121523315036987444),(70,13577884560991651110985),(71,1491011),(75,815204864639705113),(76,616566683415299478850840723608),(80,1153045213624901777),(82,14130701413602044862537),(84,8523395679379461947524),(90,876597),(91,108313439338637),(92,549707643026093256057979797638),(93,8338914727846705537171),(94,60479649480735),(95,120410952949913),(100,4169459613798484394001),(107,210014103363639),(108,508963389251649567),(111,41542878107970445532528149560772698246),(112,3579082725447514112020),(114,140752589668571),(115,84632924899798656936517640),(116,116010960257179),(128,116561654906933),(129,712789),(130,279256163923689480),(132,89620466024532),(141,990909026278645893),(160,128452537753131901748846600),(163,876598),(164,212945636025492529259076435972),(166,508963389520142377),(169,136904701649097),(171,14647043593583743614985),(174,7933059328928937951391),(176,68010010372119423368839315),(182,9445746396066402181280),(183,963870386419859607),(184,3449191),(189,10330505474288394600455),(192,7822234720708013490204),(194,963857185367072791),(195,15435874357),(197,968391031027835037),(199,140754200436937),(202,122060220833990),(204,175924880678941),(206,463924093772029977),(207,1474612),(208,56631157514281),(210,175929444237329),(211,9445746396065931976861),(213,60479649857628),(214,3579091732646768836616),(216,1013428127954018461),(217,633898146196749706356990746787),(218,1040449725516660871),(220,1085497815747567748),(221,968391028410204273),(223,954843394345042041),(225,193520556703775),(226,1126032413833306332),(230,8043721778971679006760),(231,8301850072673319813260),(234,968391031363379333),(236,140753596285147),(237,7859218287996483903641),(238,1153054010523476149),(240,123160269267102),(241,21542715447),(242,176477455179807),(243,1117020816129196073),(246,117661972742198),(248,1121523315640967220),(258,9445818456959310045329),(261,616563963295334375785982500960),(262,40047537162667575893057693577821429896),(263,136351656902697),(264,810733705035423879),(266,532377689335602946719101558809),(267,62129789280287),(268,1013428126947205273),(275,1040430480170344473),(276,216189826221916168),(277,31133566412661804285370376),(278,8117526769665966407813),(279,7382425622),(280,94569275629700),(286,1085491219550281929),(288,3837386685925652897799),(289,1080981022047641757),(290,999920077985456290),(292,886430054901723552358106726503),(295,4169459615997910106153),(296,8523395679379462021252),(298,819750800968704134),(299,1035927981531660455),(300,6510313503),(301,1035927981128999046),(305,1720437186975457367),(306,117661972078678),(307,487302628465918862921066335602695125450796),(309,819741999438700567),(311,31433842382078812268707848),(312,554661822473661486373789949977),(313,6715326497339818295349),(314,8265145757703167262852),(315,508963386902937648),(317,1819630178902294581),(318,32038784983802034472189980),(322,126457260597391),(325,227056735281214),(326,4021840609816753848364),(327,34155991511547983381561352),(328,102266259734690),(329,124808328683708),(330,1441321209106374676),(332,1153042465181696188),(333,2069018730951779147328130038013958),(334,123709756727446),(335,123709353918612),(337,136904231297120),(338,837769598330101906),(340,140754200109225),(341,14362632313),(342,130302598029444),(345,170427993694255),(349,9961593115210722435078),(350,980554900497293899664101752861),(351,262470492037476332793527386156),(352,7047444454062500708488),(353,131957436039345),(354,12214255669),(355,8302025738897511932049),(356,4868350301486460506032603890237590),(357,8191345248066774179987),(358,69823399142073764716929186),(359,72240992360238507778736264),(363,14610330271413866733609),(367,121502746542108),(368,175929444196399),(372,89464680084040120937947153),(380,1085469776657268881),(383,4169428083101185531926),(384,131953274978448),(385,123160269340830),(388,62128715653161),(389,69521167673658756234920070),(391,131407076245678),(393,1819630178432098345),(394,257509664014224383754369138696),(396,1013428127752904905),(397,68010010412640273331060882),(402,616563963369035775440288284806),(403,8043730788922128744582),(408,13577312605488040976401),(409,991319),(410,130870057134768111030018056),(416,14906410425567597223965),(421,1121523307318534164),(425,9187564039927511089359),(426,9224421497628173942962),(427,4169428086951623835679),(428,29319919527911915526496276),(429,1396149423549374486),(432,1878034033922203674),(433,1040455223410417811),(434,89770933429067899971493926),(436,495449291633590334),(437,999917328669073543),(438,6490650879657268016648745268994077),(440,14905478176595635576885),(445,11363433064927097757716),(446,66498484090639526938181777),(448,103915527094429),(451,508960090045734953),(452,206716306792489),(454,53171412006145085188815011189371224068),(455,7748142940296344128765738736795692),(457,13422764104),(463,210013029621791),(464,65804249997893968256935446047940362281),(466,1013428127752880263),(468,1080992019110232105),(469,99135717629532080812924953),(470,120960574726291),(471,4169428084752130695190),(473,14647012049144898576388),(474,8781690632659889864870),(476,2150098843603716468584700197396484),(482,887298196832829572),(483,896305396087570564),(484,950348591616016516),(485,124804368744580),(487,136350045741086),(492,100066832932904),(493,14228717640),(494,231451358846998),(495,131955691004061),(499,1013427027905249413),(500,112163609419908),(501,116561655931012),(502,116561924366468),(504,31435650401716857226207240),(505,123709756727431),(507,9445746393863486054484),(510,4026982422),(511,136353669906519),(512,21475221545),(513,210021686665247),(514,8043748802220925706402),(516,131951194325124),(521,21542740047),(522,5192891137763879513674653631381534),(524,124259512541362),(525,1035941177416278150),(526,1035945575865442438),(528,77380107851873281187053712),(530,532378596362040585560994947097),(531,194071185047614),(532,140752589643991),(533,60478978392095),(535,11843318662559813140528),(538,117661972496408),(539,8855419053362740609158),(541,75264155657681749908463764),(543,117112082899092),(550,8523251546600273862791),(551,15053020595190753755202),(553,923326993851793540),(555,8302003224201131188381),(556,932334193106534532),(558,9445795936212058947734),(559,986377388634980484),(560,123709488275652),(561,58488181990143066294456934038170517532),(564,262471399174598938578800623644),(566,959376681726009476),(567,111225344864159681416372293),(572,117661972627496),(577,20871757879),(578,131955623329845),(580,136353804877944),(581,36573917221513850211508249),(582,262463237855234218180017823750),(583,1044949476249731207),(584,108312969494662),(585,13209454081026391023695),(588,99136086636478846428848196),(590,10469974044),(594,7932987261437885997188),(595,69822882403525879189782660),(596,8043748803320638677191),(611,1121522761320939574),(612,10604191774),(626,117111143178387),(628,25636298783),(630,100066833662005),(634,33854018585804027250196524),(636,176479200403518),(638,123160269340877),(639,1121528812125200541),(641,8560329695528098078856),(647,983009019209995691254937231378),(650,121510330744928),(651,8117414155484079988869),(652,53329870970909),(653,463918595274366998),(654,31434764813871285134458897),(663,8523364151436311257238),(664,80273342496853),(665,1010193228122421061514877747227),(666,1540287703517159497),(668,270242367599198216),(669,1085494518957596873),(670,549700692145365843257385468049),(672,17614238568165740544017971682778382365),(673,31133049917337438513209366),(674,16712081577),(675,89464311009554755215458329),(677,450654305036616297564489834521),(679,3837107434709196111889),(685,1085491219885858916),(688,129757070459037),(691,62871558931741709610090631),(693,77380144799411770892746909),(696,1585320401457242185),(698,1884387),(701,279245718563242001),(704,14363033700),(706,1261048030589820948),(719,8302016732800453058632),(720,1121506268646277172),(722,117111411613843),(723,123153423269975),(726,12987016787982040137801),(727,1044949476249747589),(731,1085497267669606588),(737,1002816059322052934992117514246),(740,131957301747884),(741,7896021707445729148953),(742,995412629463040040),(745,7382466615),(746,120960574529683),(747,126458199482470),(748,126458937974886),(749,1076488417469587590),(750,3568500366793346710363912726053465708610904070),(751,5838921759),(752,175925887311889),(754,2150116177182228783602249391816713),(757,8302025743298712567953),(762,1261048030455603207),(763,9224435003476501872797),(767,136905372737737),(769,1040455223410835663),(770,1153045214564819104),(773,756691606937870366),(776,9445818456958840709280),(778,24092532758),(780,175929444196369),(781,8560284662281073664198),(783,72544072572557129944342660),(791,2292093043198753985496359578574870),(793,13577312604388663361577),(796,262463237744567271133242507268),(797,10920940921525658525704),(798,18858385487),(799,152458630924802334858062705820768063848457),(801,1335320),(803,3837202013051022352392),(804,2292169806060729590862042806558728),(805,1044962121505898659),(809,136353803968598),(810,131957301805228),(814,13208377720715449131055),(816,8302034753246612160657),(817,16107044917),(818,14610321264217631965228),(819,12214804534),(820,436896446344929305),(827,80273342496889),(828,14228070500),(830,14362288228),(831,1013427028241252552),(833,1035942826683719814),(836,77380144848956864553672879),(842,1085491220154286285),(846,1004420928095117412),(859,34156213156237182746738736),(860,14362001461),(871,116558433919000),(873,1736757),(875,968389378672681031),(881,1040449725516734599),(882,1261037035473543173),(883,1769950938648330244),(884,255046176679795866753950859272),(885,2695441),(886,6715317457704702353462),(887,1751958533056086060),(888,1823994134176776196),(889,72544072541029185182908548),(890,3514711),(891,92368641335345),(892,31435023117833409453539336),(893,31435871731111196889497625),(894,16107864176),(895,11843318661460032880688),(896,963862685744357416),(897,111225344864159682557190192),(900,3318031),(901,3481873),(902,3547409),(903,1080981019094589574),(904,99135754568056224505602065),(906,2150175607069490846926199471661060),(909,594271973283083419918869364882),(911,3514649),(912,3547417),(913,53330005188633),(914,3547421),(915,3383583),(916,3547423),(917,1080982120351064196),(918,454916894450065433),(919,1121512867729408024),(920,136904298946775),(921,16711606373),(922,188022998622275),(923,756683907134595081),(924,3481897),(926,3547433),(927,262474118076930293647676858374),(928,170427993546777),(929,1783483730447679532),(930,123159665344608),(931,968373432196866073),(932,1842030525603495980),(934,25636487227),(935,14227767349),(937,3547445),(938,8117526769664288407665),(940,7379400244356836663327),(943,3547447),(944,262471399174598936929398964252),(945,16643981397),(946,62129319632937),(952,3547457),(953,8052963448264860111174443603304473),(954,15089733919008555704326),(955,118211795460244),(956,4169419053360532922393),(957,9187518998432269533334),(958,3318109),(959,3468379737509561810964),(960,116559507660840),(961,14228455464),(962,34155954825245761330159633),(963,3481929),(966,14942340130748496445506),(967,756685010740740136),(968,14610298737421724516418),(969,80273342496868),(970,900800198816596040),(971,954843394345042004),(972,116551789518869),(973,963850593599782998),(974,1040453574143418569),(975,10469416988),(976,4279989567306056674019465418129553),(977,117661971955765),(978,117111410843689),(979,13577312605488242360361),(982,819735405523927094),(983,16712081639),(985,1035908187637710950),(986,684627416702812184),(991,123159530176565),(992,1008886589873487968),(994,1860104857898639383),(995,968389381894029367),(996,71937838568131166416920721),(997,123709354033300),(998,3481959),(1001,75264192600710592874487974),(1002,9187519003930632978584),(1005,1008916278968844375),(1006,123159530217568),(1008,77380476912842898882805922),(1009,3481969),(1010,77380440014872594460770457),(1012,14698586312),(1014,3449209),(1015,968387732626989209),(1019,9445813953359213297824),(1020,116558836572190),(1021,132506252386464),(1022,508965588745044016),(1023,8301994210401719582854),(1031,210021687107687),(1037,1117012568181407864),(1040,122060220833942),(1044,1035890043413520425),(1050,1585320401322975249),(1055,548888),(1056,227054990057503),(1064,13577312602188096856112),(1068,53332152868912),(1073,16712081609),(1081,122406174390860263425384454),(1082,11275280424),(1099,75566719122439789465542804),(1104,53332152868886),(1111,16108069005),(1117,53332152868889),(1119,1121528263711826068),(1123,1153045214430617760),(1126,67708074141689837486588054),(1133,1153053460767875220),(1141,99135754491495030840434713),(1146,1153053461103419540),(1158,66527433310268),(1170,7859069664260307075112),(1172,72543666663100175724331165),(1173,990910129816969369),(1174,1736825),(1181,72845344589573134576918664),(1184,109959283875945),(1186,1116972980930379896),(1193,10201538584),(1201,34156213156237184156172336),(1214,222108462866476),(1219,32040113316021723254480940),(1229,227056735281246),(1231,175925887426591),(1233,2892057),(1235,210013029589023),(1236,8302025743298779676831),(1238,3468379737509561810952),(1240,9150485859658302169097),(1241,3383639),(1242,2810185),(1243,3383607),(1244,176475777458198),(1245,47832447000596),(1246,279253415144636436),(1247,34155733401264832295149588),(1248,210013230915615),(1249,3449113),(1250,170427993677865),(1251,1071984270166614182),(1252,1261055728110739476),(1253,210014305050686),(1256,1265559328744988697),(1262,138003474981012),(1263,1153051261744619668),(1264,508963388580618271),(1265,3383679),(1267,8302025743298712887456),(1268,1013428127551529110),(1270,990909030104211609),(1271,4169419057209629024276),(1273,72845455265533977341075596),(1274,508963389252026448),(1275,84120693014568),(1276,111225640025578959729721392),(1277,31133566520765789206003734),(1278,508963939410173993),(1281,3514721),(1282,436900847075950640),(1284,116560447184950),(1285,1724931989905834064),(1287,9445818464105330614445),(1289,990909030104408265),(1290,999917328266420359),(1291,25636356151),(1292,66527433310256),(1293,435607954930828453738943761955108021256198),(1296,3691380774),(1298,67101249760377172994998414),(1300,9445818456959310438560),(1302,3800421132487614603289),(1304,130305551278212),(1305,9150274193224595308596),(1306,226505905651792),(1307,262470492037476332793191841836),(1308,270242367599198228),(1309,33249297426092078395867158),(1310,7933005284632488460420),(1311,120960709206164),(1312,140752186679453),(1314,5866771764703707332743),(1315,117112082505876),(1316,1044947826982305928),(1317,3416373),(1318,1153054010523623612),(1319,1153054009516851357),(1320,118211795779732),(1321,968389382095757447),(1325,9445818456959444811983),(1327,3383655),(1330,3579082725447514095624),(1331,495449291163623449),(1335,93695551328666361425813529),(1336,247718872306884616),(1337,34154847844943360432480276),(1338,13422362677),(1340,89464347903039054343880729),(1341,89464679944432381115809817),(1343,12618036865012607475737),(1344,1121512861085368344),(1345,136892821962776),(1346,1121512865716142134),(1347,1121512861085384728),(1349,20804198438),(1351,4026982438),(1352,30240126844957),(1353,508963389050642505),(1354,2213847999418284015624),(1355,2629929),(1358,18858360887),(1359,136905372737705),(1360,6715317487940734992405),(1361,10200981528),(1364,227055460081734),(1365,3449161),(1367,58492522465415955934110635123087319069),(1368,31435650401713008532832264),(1370,51681207705638),(1372,968389382498754719),(1373,103915996954786),(1374,3449129),(1376,122105677222671446444474412),(1377,14228324376),(1378,31433842382079911780335624),(1379,120410952949917),(1380,21475287088),(1381,72845455265533977341075592),(1382,2629913),(1383,23690199102),(1385,53331683164191),(1386,210014305050718),(1387,3394583752915957219336),(1390,436900847075967036),(1391,1585329197751697481),(1392,1585329197751574557),(1393,175929444081695),(1398,3514697),(1400,1616854395545960510),(1404,1787965337157812228),(1405,123709756727494),(1406,99135643779503741924089881),(1408,7859209291242790887558),(1411,900819986737045558),(1414,227055661408326),(1416,31435650392705809278074888),(1417,99136086640987943144570948),(1419,12101960372664677203976),(1422,14295474323),(1423,421967749342159459622661945971799740268548),(1424,13023869734385554604100),(1426,120960709206149),(1427,999919528094982301),(1431,16712081640),(1433,118210789040275),(1435,923348437818286213),(1436,2695449),(1438,180871340654600),(1441,9150553435095270719608),(1442,16711491669),(1445,900799093062967305),(1446,2287643984011888607240),(1449,193529012559964),(1450,990910129817165977),(1452,279249566853939220),(1453,33551491928950896100589612),(1454,9445818456959310487711),(1455,4169432582853663203376),(1456,15033376864),(1459,9445818456959444705440),(1460,9445746393866908729503),(1461,9445818456958974943392),(1463,1035937873579024425),(1464,1080990368634101844),(1465,1044962122310688903),(1466,959382182505652377),(1467,99139185693982980500168729),(1468,968391031027835033),(1472,1013430327111630998),(1475,176478999003198),(1476,47833453879327),(1479,66497856797758229383905413),(1481,5838725145),(1484,123709488275589),(1485,900819991636017215),(1490,8560221605838304977032),(1494,99136086640987943144554504),(1495,122060489285782),(1498,2150190453584585897409895756611588),(1499,14647012062339038109700),(1500,126451958226985),(1502,7674638256168252850309),(1503,210013231210558),(1504,123314603042287727034376258),(1506,129757137567923),(1507,810731502656217112),(1509,1261030437598470149),(1510,8523301086194899755143),(1511,175929444237353),(1512,16644735060),(1513,14906410425567597281333),(1514,1085495068646285488),(1515,968373436358566035),(1516,32946918338680239438708780),(1517,27716730935),(1518,1585320401457192977),(1519,596749970605233053198351302801),(1520,63476206507170135196876932),(1524,193520556793885),(1525,70126220951332925597876358),(1526,1396149973036507155),(1527,136347026006057),(1530,1720437186975481887),(1531,60479448268848),(1532,8707854090377985540253),(1534,1085494517682479270),(1536,117112082702493),(1539,13208337187766832390185),(1541,8892344075504718176401),(1544,14362288214),(1546,981888633085845650),(1547,1013428127752511641),(1548,31435023117832309941911560),(1549,117112082899145),(1550,990909030104211589),(1551,9150589481488032718968),(1552,74961333861926786544353400),(1554,14942159953224739758086),(1555,1612350795918647366),(1556,886440029462153668466274345064),(1557,508963389251969097),(1559,257520847316015645218132074504),(1562,1261048030589820950),(1564,20804198422),(1567,8855482117502895767718),(1569,544758000333995134208894566557),(1571,25635987503),(1572,153941627314184),(1574,89464348029139843910148101),(1577,1040449725718405270),(1578,1396146124343336982),(1579,123709488275604),(1580,1860043277261791305),(1581,544992731194359816),(1582,16644833376),(1583,544758000001782588701643317396),(1585,9445723861023552995476),(1586,25636462686),(1588,36558131129543863999969552932295352328),(1591,69521167673658758919274630),(1592,207993875794555024665588318212),(1593,1035946125218201747),(1594,194065480204296),(1595,51681207738397),(1596,1819512527466668073),(1597,10367538570177045381128),(1599,3088713),(1601,1720437186975481918),(1602,7932955736241568268447),(1603,118210788769887),(1604,1720437186975506463),(1605,210013231112254),(1606,855784546460033047),(1607,34156213156237184021954608),(1609,981902380337037398),(1610,227053312335894),(1612,3837202016899514548232),(1616,25703202876),(1618,968389382095954055),(1620,136353669906533),(1621,6752265023136403062824),(1622,959382182773817476),(1623,9150490359409638965264),(1624,67103316034419602213765266),(1625,118211795796118),(1626,7859128219301800099880),(1628,12281913368),(1629,8043739798320541401236),(1630,21475328031),(1631,6510051359),(1632,3837386676580274069545),(1633,14942340134597927993410),(1634,14130714927699797540944),(1635,120960574963781),(1636,120960709206212),(1638,84628017435285879810891796),(1639,1153051262080164028),(1640,77380144848956865694474416),(1642,968391031162069127),(1643,9445818456959444656288),(1644,197369921331294),(1645,1540278906014588953),(1647,548917),(1650,120960574963845),(1651,508960087898136607),(1652,1121520017173348512),(1654,170430141227033),(1655,436896997308817433),(1656,175925551824927),(1658,9445818456959444811977),(1660,990909029500035205),(1661,1261048029516054545),(1663,5903665252851260727429),(1664,8302025738900263403679),(1669,1126029663510429853),(1671,72846340934458086889406640),(1672,13577312605488242302993),(1673,7859249834636969386117),(1674,981901280825409620),(1675,118211795853513),(1677,118211594543254),(1678,15053034108739421585474),(1679,21475328055),(1680,206716307120201),(1681,34088887443478),(1682,175926021529617),(1684,25636487223),(1687,136905372795105),(1690,122060220809351),(1692,122060220833927),(1693,117112082505881),(1695,1153045214564442269),(1696,257517825001475639486164705288),(1698,8523395679382683246727),(1699,16712007905),(1700,1013427028241260745),(1701,118211795460249),(1702,29058588694),(1703,140752254034108),(1705,13208413752811003355174),(1706,138003609215111),(1707,1013428127148531847),(1710,140751784255693),(1711,15436030054),(1713,140751784026269),(1714,72544293924463971663061140),(1715,23019053087),(1716,140751247286460),(1717,34155991763780352061521928),(1718,193520556802079),(1721,423386195406536724),(1722,544992731194376212),(1723,702628069370306588),(1724,1396149423549374502),(1727,1261030437329993745),(1728,1013428127954018457),(1730,1153054010523426989),(1734,7010555477762455486575),(1735,6641530511650326749316),(1738,30830486416546749686530052),(1739,262472003526792244406432153644),(1743,193520556818509),(1744,64381498707634834069553192),(1746,252559716987521837668862312452),(1748,1720435537305329726),(1749,423386197419827220),(1750,1008926177124515936),(1751,423386198627786759),(1752,14906410421715883859997),(1753,140753327849651),(1755,954848886466486293),(1756,103915929854108),(1757,8560329705974398263431),(1759,990909029500002437),(1766,1842030525804879918),(1767,67102725612504056029503623),(1768,391851652568784904),(1769,508963389252026460),(1771,544975689837912084),(1772,2693494877130267500564),(1778,13577348635934797389872),(1779,3726481016211514793992),(1780,1387137825308483604),(1781,1720437186371239983),(1782,59847953106111429574983815),(1784,1441203012210237461),(1785,6678446520544795213854),(1786,981897982156128310),(1787,13577312602189640368169),(1788,1035947774888738918),(1789,981897982156013608),(1791,1130527215823978696),(1794,8892344075504718569632),(1799,981897982156275784),(1800,9150287705672744869909),(1802,188573828309086),(1805,9150598493085333971064),(1806,8892344074404334141599),(1807,77380144848943670346776751),(1810,3023169),(1813,15033172053),(1817,4169292957517695074321),(1820,13208377720165559361609),(1821,4169292956418183430161),(1822,6752310067929776644246),(1823,9445818456959310471328),(1824,111225344864159682556985361),(1825,175929444253713),(1827,1117016417478754424),(1829,99135754568056224639754248),(1832,9445813953359213371592),(1833,128452537793668148296753200),(1834,11274723368),(1835,15033172021),(1841,9445818454207444041885),(1843,1085495618804056136),(1845,3800466176181677776937),(1848,9445746396615621025951),(1850,1400681613432176702),(1851,1261055727171215367),(1852,80273342496821),(1856,8523220018653901873302),(1858,111225344837133135849709616),(1859,1080990367828746281),(1862,1080990367829262441),(1866,1080990361453142057),(1867,1261048029516038161),(1868,1130507972356915350),(1870,8560226109437932413063),(1872,37056449636262464445415526573215416456),(1873,1819630178432057388),(1874,111225344864159680141066285),(1876,11843170009681141792776),(1882,1153045214363123871),(1884,274853518764904977228000968708),(1886,126457259958377),(1887,16643981365),(1889,9445818454207913902242),(1892,9150233644879728287753),(1893,423386195406520339),(1897,1117014217918627960),(1898,9261382534821597225080),(1899,227055661408278),(1901,1819630178902294588),(1902,123709889871900),(1903,1585320400316342301),(1904,1819512527667970077),(1905,114912388489348),(1908,68010121088617062100770900),(1910,614086269791109173350273114232),(1916,9187528014426342326424),(1918,8523413689382341042342)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2695528 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25a0d7c34b11c1 0x9400181af14ce 0x1dec2f486570692 0x10ec024804b01da) (w 0x18741a480550892 0xf2c192404b8416 0xd2411683ad0096 0x9c2025c0030646)) (q (w 0x8b4025840b081e 0x2240a981f1075a 0xd2401280030646 0x1d1c325404b833e) (w 0x1e3c20483c70c2e 0x1561a480250f82 0x25dc038860d1a81 0x226471894b12d2))) (q (q (w 0xf340448cef0b95 0x307409284ef0a22 0x9400183ef00aa 0x236a02ac3ad0692) (w 0x1a5c5f586170d5e 0xc1918c1d024a 0x2faa0a9c0550692 0x54c1e584090c2e)) (q (w 0xd24001832300aa 0x15fc6b94055875a 0x6be3ed896882a7 0x172a0f8cd6907d1) (w 0x9d4664420b80c2 0x1c27781950dc6 0xd241058024845b 0x8b41a481af04bf)))) (q (q (q (w 0x82c04441af80aa 0xd240128003079a 0x1540d7841707de 0x25a44e88ccc8113) (w 0x3b412f88e31296 0x9400180890a22 0x6bc20b83ef0692 0x5cc3ea405580aa)) (q (w 0x12c02a8349004a 0x2a740bb4055833e 0x4c21b40899696 0x82e2e58968835f) (w 0x23b41ec86f716b1 0x32b401780ed0112 0x8240b580070092 0x15dc25084ad0b3a))) (q (q (w 0x104468d81950256 0x15bc10581af09de 0x5cc2d280610aba 0xc8c1a480250aca) (w 0x12c02a87af0006 0x15dc0ca402f833e 0x1542b9802e8113 0x156715895a805f)) (q (w 0x67c3c080970fb9 0x25c47242098a26 0xbc104409792ee 0x67c1a48513012e) (w 0x50438e422d804a 0x40c4b2895d02fa 0x251a0a0c13d00e2 0x5060a0825f8206))))) (q (q (q (q (w 0x8b4105847900aa 0x67c1a480250006 0x318a116c02f0096 0x8d41b7848d1dba) (w 0x2b1429c821b0472 0xc8c04780ed04de 0xa130c961027a 0x1c5c4db802519da)) (q (w 0xb9c36d8261199a 0xbc038810312ca 0x17b4001819f004a 0xbc02583db045a) (w 0x1e9c24a829a84c3 0x270c3f1843302fe 0x1dac3b682391556 0xc8c04783bb1932))) (q (q (w 0x25aa137c2e700e2 0x5c0d7426584ca 0x10c414d817e835f 0x1dac11c8aab1386) (w 0x9bc5648c99096a 0xe5c0388323011e 0x14040bf426f85ce 0x2b24137876b1386)) (q (w 0x173c352898905ce 0xc01283db00e2 0x7f42b4866084df 0xa7444585771a2a) (w 0xcac0958135142e 0x2b243b389b713c6 0xb9c0018397004a 0x10bc564427192ca)))) (q (q (q (w 0x1b6c55d86c50c82 0x8cc1da86570cde 0x1a4c296812b0c5e 0x9c430184110b2a) (w 0xc1cb8005004a 0x2aa138c96505ce 0x285c09a849b0e0e 0x313419580c30dce)) (q (w 0x278c55e870b17da 0x1db411c8235136e 0x186464c87670ed6 0xb9c138881f098a) (w 0xe5c137896512ba 0x23c1ed807104ca 0x17b40018323004a 0x67c017804b04c2))) (q (q (w 0xd240178783045a 0x82c01240ab833e 0xc01287450282 0xd24025802f08f2) (w 0x12e0558d47033e 0x67c2898209012d 0x12c1a48025005e 0x2ac0cf86b10db6)) (q (w 0x4c193402f8f5e 0x2fa42c1836c8097 0x1d9c3db8ae10b6a 0x170a04bc323011e) (w 0x16c2055cee10272 0x1aa401740c3884e 0x826353802e8283 0xc1918ef90d61)))))) (q (q (q (q (q (w 0xbc188802502e6 0x15742b781ae8417 0xe8c56781c2845b 0x130410a887f0b0e) (w 0x85636d89768387 0x1f144de420b8416 0xe5c01780f7012e 0x25e26080250006)) (q (w 0x3b40da812b1379 0x25c43787770376 0x13bc3d78989130a 0xbc188822712d6) (w 0xe5c012820b02e6 0xddc43740978006 0x4ac1258d230376 0x187462987d3069e))) (q (q (w 0x13bc1cb8097129a 0x89c191896b1312 0x940b9802f0622 0x8244ae80030f5e) (w 0x135c0d740038282 0xbe1a4819e804b 0x25e448859712d5 0x33b444485971291)) (q (w 0x1b54403875f0e82 0xd344878843072e 0x253c4aa86590686 0x33b20a0c5770006) (w 0x5020dac3971cea 0x50654f86db0552 0x1862104cb45128d 0x13444db89550ece)))) (q (q (q (w 0x2524707881d19da 0x16f41228d5d0b3e 0x243c36d856501ca 0x82445881410686) (w 0x5041a688428283 0x1b6c0724045808a 0x13dc0af852881cb 0x239c6b38a7e8283)) (q (w 0x33e2104c8dd0006 0x37c285420b8ae6 0x30a06fc6b30aba 0xd743a483690a66) (w 0x1dc43948cbd03a6 0x2f440382db05c6 0x19641cd85871912 0x59c11788d6817b))) (q (q (w 0x23a446c80bd10fe 0x196436d88e30256 0xc47386d911da 0x181424f8dfa844f) (w 0x60c29284290b8a 0x2704471422f844e 0xcac3af8807045e 0x55446b887f072a)) (q (w 0x8be0958839068a 0xb4440981df1779 0x1b142a48687106a 0xc1c18b87e10d8e) (w 0x188c46e889f06aa 0xbe45de42358d62 0x204c39b8e4a8473 0x1aec1688ec284c3))))) (q (q (q (q (w 0xbe411c868b03be 0x176c11a86b504c2 0x188c46e8683050a 0x148c00183ef113e) (w 0x89c358822f0bda 0x1e3c3e1878b0a4a 0x30ba029c05302be 0x1e3a0efc8130e6e)) (q (w 0x14412d423599ca 0x8e62ae81d880a3 0x368212dc15f0a59 0x14dc0e642618242) (w 0x2fda137cce51a26 0x21fc137839b0dee 0x32cc27781670e56 0x196433a81950aee))) (q (q (w 0x21d4477800311ce 0x235c1ec82fe84df 0x32cc2bb812b04de 0x23bc001819511ce) (w 0x67a137c3ef10ea 0x48c0cf41b18362 0x37ec2b48e3e8247 0x16541a9427196d6)) (q (w 0xaa626d869484eb 0x67a168c57d0ae1 0xcfc0cf4115822a 0xc1e1698ac885ff) (w 0x2c8203fc1f900fd 0x16746fd41f98982 0xc9635589f6862f 0x1fd43b88e850775)))) (q (q (q (w 0xa52193c7f10fc6 0x27cc1c0433f81ee 0x69c68a8a4f013e 0x22d427386dd1c3a) (w 0x69e0d48edd03fa 0x2f421a4c4dd1dd1 0x164c1a480a10db6 0x72c45785608143)) (q (w 0x66c0d3819f070a 0x6a476e85bf0692 0x259c35180a103fa 0x3b7405085c10db6) (w 0xa92050c1a903fa 0x4740cf41a78622 0x72e190819e823b 0x67a093c311024d))) (q (q (w 0x4340cf411f823e 0x446088819e821b 0x67a08cc119033d 0x4940cf42a5863a) (w 0xc7618f819e824b 0x67a18fc347033d 0xcf40cf43218676 0xc16182819e8677)) (q (w 0xd4219ec37f033d 0xe140cf43478622 0xd2e1c1819e8693 0x67a1a7c9ed033d) (w 0x2de40cf435196ea 0xd7655d819e86ab 0x67a1b3cc01033d 0x310c0cf436d97ae))))))) (q (q (q (q (q (q (w 0xe0627f819e86ff 0x67a1c1c5a5033d 0x640cf4385996a 0xe8e6c0819e8033) (w 0x67a0eac1d5033d 0x36140cf43b596aa 0xf2e520819e877f 0x67a1ebcd63033d)) (q (w 0xc446dc43db9602 0x109e6f9819e8847 0x67a217c311178d 0x3b0c0cf41dd83ba) (w 0x10de1888d8e8867 0x67a18dc3110635 0xeb40cf43df87be 0x10ee272819e875b))) (q (q (w 0x84204cc3110131 0x73c0cf42118622 0x62e0c5819e839f 0x67a121c243033d) (w 0xd40cf41818302 0x14e029819e806b 0x67e4b3800312bd 0xee2188cb3d1759)) (q (w 0xca41ce832d138a 0x288210ec221043a 0xc42196c23f05b6 0x28dc07d806707a6) (w 0x278c5f680d7163e 0x15e42c185f9136e 0xc4632c84c106d2 0x2b7c33d8dcd1a39)))) (q (q (q (w 0x1d9c3db87df076e 0xda417185830622 0x19642fc832d0d6e 0x222a188c4c1072e) (w 0x1602196c0310206 0x40c4b643698d4e 0x132c012439d833e 0xee62c28956804b)) (q (w 0x5f402f82e11435 0x2b7c3e187710e42 0x26cc4e1877285c3 0x25f21e9c7670ed6) (w 0x1e441e983b70332 0x154c2a6857f0f1a 0x2be46128eca888f 0xe444be87431cee))) (q (q (w 0xedc0cc84011796 0x15fc22384130c7a 0x2fa46cf838e888f 0x1c8431e89e30f86) (w 0xe3e20081990e2e 0x143a22ac0ef1d95 0x250c4cc83d3071e 0x35240b0438f88aa)) (q (w 0x284a0b0c4ef002a 0x13bc6a443d389de 0x11840d983c488e7 0x329459284090dba) (w 0x5861e9816109de 0x14aa0d9cd5f1325 0xe940b5829d0952 0x2e0400943d38632))))) (q (q (q (q (w 0xf4a23bc40d13d2 0x11e6239816109de 0x3744f4829d002d 0x7545f040dd88e6) (w 0x13bc18c8d5708e6 0x49a18cc597032a 0x37423c831919ca 0x56423b40dd89de)) (q (w 0x42c3218509078a 0x11cc27781731b7e 0xc664a988548217 0xf4c20484e108ad) (w 0x37467c810f074a 0x11cc0b084ef0216 0x3762b284ef0a16 0x42e2ac85690809))) (q (q (w 0x720b0c1f70ad5 0x1ab21d2c9670e9e 0x6e423043d38bfa 0x6e606e85b71732) (w 0x171a164c6970591 0x63222bcb6b1c8e 0x114a03dc07b02b2 0xdfa083c113020e)) (q (w 0x15cc12188970d26 0x348a089c3490246 0x1ae400e447386ee 0x66415f447792ea) (w 0x150215fc3b70802 0x61448944798a9a 0x1c846bf418584d6 0x13cc278804a84d7)))) (q (q (q (w 0x12565c9889a8097 0x126e35f868906b9 0x2aa224fcbd90d01 0xa3a1fdc57d07f6) (w 0x16fa147c0650442 0x166c18b44a983fa 0xe7e2c3839e862f 0x12ae3568c7f0e21)) (q (w 0xc5c0d780df0a4d 0x218c60d8ab914a6 0x21d447784ef113e 0x57c2e68234895f) (w 0x654295859d02ca 0xb4c066419589de 0x1f7c68887031026 0x17cc32c8c2714be))) (q (q (w 0xa9211ac00311ce 0x1b6436584cb8d4e 0x11fc472823511da 0x1424026848108ea) (w 0x238c2e6841b087e 0x13bc2cb859d062e 0x65414283ef11ba 0x12bc43a88ef0006)) (q (w 0x1dc418380cc846b 0xcc016805303be 0xb8452888ed079a 0x238c42e85ed024a) (w 0x1ac43c788d709da 0x1442a485650ae6 0x89c117815f02ce 0x914341812b02aa)))))) (q (q (q (q (q (w 0xa1411a8d350a52 0x23a425788dd032a 0x13bc00188d9113e 0x5aa019c87511de) (w 0x2428c82ff003a 0x32ec656885d1a36 0xcc43f84ef0eee 0x2643a88ef0fd2)) (q (w 0x9841c2851910b9 0x14e5058bf480a3 0xcc43f80510011 0x1e3c21b8c728013) (w 0x2e641308385124a 0x23bc27780030f96 0x24471405190ea 0xd5c472400980a2))) (q (q (w 0x238c137858700a3 0x2443180dd11da 0x21d4477800311ce 0x142004c03310fe) (w 0x239c43188ed04de 0x15dc019887f0006 0x21d447780091a6a 0x70c41c405189de)) (q (w 0x14ac66a815911ae 0xd5c6a383ef11c6 0x23b474688e50c5a 0xcc43f800311ce) (w 0x23bc0048d350aee 0x14446e84ef10ea 0x15245678d6c82bf 0x16a40f083e90a12)))) (q (q (q (w 0x2469a8577000e 0xcc43f839b09de 0x70418d403380a2 0x6e413882a50312) (w 0x1fa4656803311c6 0x23bc277815f0db2 0x24003800f10ea 0x32844e5400980a2)) (q (w 0x10b459c8e968067 0x142428583cd01da 0x204c39b804b07ea 0x12c426d88dd1072) (w 0x16f467a81fb03fa 0xc47383530b82 0x23bc36f800911c2 0x1e1446e405190ea))) (q (q (w 0x9437b88391026 0x16f447681fb03fa 0x159407280510b82 0x238400188e70db6) (w 0x14643a88ef0012 0x134c1fa87370df1 0x946fd88dd1d1a 0x3942de84b11aba)) (q (w 0x23bc00188e70db6 0x24470813710ea 0x822072c05110fe 0x238407286df19ea) (w 0x21fc43a88ef0012 0x51423940e580a2 0xd1446b4145872a 0xc94100885d028a))))) (q (q (q (q (w 0x2447080e51072 0x14443f887511de 0x159443a88ef19d2 0x396431806080a3) (w 0xdcc77082db1581 0x12dc3c68edb06f2 0x266c3b387b70b6a 0x23b46e985530a9a)) (q (w 0x239c46c88e901ca 0x23bc00488e10006 0x238c004870110ea 0x76c43f415f80a2) (w 0x227c61589e111ba 0x23b446b800311ce 0x238c0af885d01ca 0x23bc00488e100a2))) (q (q (w 0x67441c416b90ea 0xc47388d702d6 0x144471800911c2 0x7aa0b5c87511de) (w 0x32ac0568567037a 0x4dc05e40ad83ea 0x204c0e680ad10fe 0x76446d85ed0192)) (q (w 0x2374358820b0eaa 0x23a433a8c2b0cb2 0x1c0400188e711b2 0x20e40af885d0ae6) (w 0x21d4477816b068a 0x144471800911c2 0x2f607288ec815b 0x23bc00488e1015a)))) (q (q (q (w 0x1a9c12140ad90ea 0x23b461588dd11ca 0xc47380ad0db2 0x57c42e800911c2) (w 0x21d4477805111c6 0x1bdc22080cc80a3 0x19645fb8d47095a 0x172445782a11bf6)) (q (w 0x1b2c14c8d6907b2 0x171c0c484ed054a 0x159445f8239004a 0x15dc00188e70db6) (w 0x21d4477867500a2 0xedc1bb801c815b 0x201c0ed877110ba 0x6741818c831072))) (q (q (w 0xc473889f072e 0x1442bb800911c2 0x238c46b887511de 0x395417f4051815a) (w 0x18443a88ef00a2 0x238405e800911c2 0x2643a88ef0012 0x106a028c3991bd5)) (q (w 0x33d2056cafb07e6 0x121c20240bd8dba 0x116c05640c9887a 0x10419540ad8006) (w 0x243c1415f8652 0x5ae2b48a4c8013 0x65640d80031bf1 0x67c1d28a2d0869)))))))) (q (q (q (q (q (q (q (w 0x206a0e1c103128e 0x12341db41cd8b22 0x207c05088691392 0x32543b3871719f6) (w 0x258409e8323011e 0x90411f83970206 0x1222050c3f50df6 0xbc0ecc5810d3e)) (q (w 0x211c018885483bf 0x15943638693069e 0x12320efc02f03be 0xedc5648c4700be) (w 0x1d9c40389c902fa 0x1d744db875f0e3e 0xe5c09e8323011e 0x21e41cb805f8656))) (q (q (w 0xf5c018813d1332 0x826329896a83d7 0x7640ef802f03d6 0x1b6c0ec41df805e) (w 0x17c43c41d983be 0x226c41781fd0226 0x4f41cb85df1c66 0xc442a8999133a)) (q (w 0x1b6c0ec831f0412 0x215202fc1df0dba 0xdbc1fe4113805e 0x17c1998113027a) (w 0x25ac017865280bf 0x19f202fc31f00be 0x2a4c42941138d3e 0x4f43bf41d98aee)))) (q (q (q (w 0x7662bb83f503b2 0x15dc0ec8dab085d 0x23d472880ed0b7a 0x1b6c1a686b10c4a) (w 0x1fea0ecc565083e 0x76475f41df83f6 0x222a0ecc05f0d72 0x40c1fa80a11712)) (q (w 0x17cc1a684350f46 0x16042448003073a 0x17c351805f03b2 0x1b1c6b48dfe80bf) (w 0x3a82050c5650532 0xb42e385bd16ba 0x28c434386851926 0xa7c4ef80b708fe))) (q (q (w 0xf5c1a582a50fd2 0x1ac405084ed0c5a 0x1844ba80030db6 0x28b41ce41d98aca) (w 0x122421a82650006 0x2420f832303b2 0x1840e141d980be 0x2420f81d908ee)) (q (w 0x44e089805f80be 0x28ca0e1c13d0a35 0x336461341d99d7e 0x18346dd800883d7) (w 0x1bc4189420b8bda 0xc421a42278dca 0x93471e422f8a26 0x1bc323423582d2))))) (q (q (q (q (w 0x996376891084c3 0xc4b6876512e5 0x188c02f894884df 0x25aa138cb2f0d56) (w 0x9c4489829f8e66 0x10e021814884e3 0x25a4150c6b90cd1 0x1aac23b884704e2)) (q (w 0x3ec0328a9484e3 0x19c5db82bc85c3 0x280c0bf81791dbe 0x151400443038e3e) (w 0x1c72138c271060f 0x29cc0bf85d11ca6 0xb9c2fd8071137e 0x24138826e862f))) (q (q (w 0x211a137c29f1226 0xbc13742718542 0xa7e66286d084df 0x9ba019c3970065) (w 0x35dc433426f8d72 0x251c2a888668543 0x53c0ac8944864b 0x15bc2ae80128697)) (q (w 0xe161ed81ca86a7 0xe562ce859b1b59 0x13bc68b80df0809 0xb743a440df881a) (w 0x37341db83bd0722 0x3b5436343d98802 0x18244b543db9da6 0x27e4235828c87e7)))) (q (q (q (w 0x354c1cc83b11bca 0xec632c8a5f0516 0x1faa20dc6a11115 0x7c496442f8516) (w 0x65c08681c8886b 0x222c17f83ce8393 0x37444543cf8362 0x10f669086a11112)) (q (w 0xdbc0e5812b0075 0x9b410d82330672 0xc1403585e105d2 0xeec1c5873d0e42) (w 0x106a01dc2e70ee2 0x111222dc72b1732 0x102c06a8129006e 0x1bc427180dd0396))) (q (q (w 0x194444821b1126 0x9a41d8805900ba 0xce4119826d14f2 0x25f4406836f08b6) (w 0xe2c01d83bd0722 0x1cf43f183bb0332 0x1fd43f587f10ee2 0x22540b98305087a)) (q (w 0xf3c42b8675110a 0x226c305800905ce 0x2201dc32105fe 0x223c190805d8cd2) (w 0x226a01dc5130076 0xec446832d05fe 0x35619686688077 0x106c0dc82a518ad)))))) (q (q (q (q (q (w 0x223400480d5111e 0x226417f889b065a 0x5aa01dc3210076 0xc40f640d58dba) (w 0x1a8449041299226 0x7bc0de82c082d7 0x13c3d08075144a 0x14a467f83c71b9e)) (q (w 0xb2c0aa81ff0a5a 0xb1408a404f914e 0x33fa0dec075148a 0x9a60aa81ef83fe) (w 0x71c13481970f59 0x7fc45381bd020e 0x2b1c2ce8df5013e 0x21c030404f809e))) (q (q (w 0x45c69d85d50f42 0x229c48981ed03b6 0x6fa027c04f03fe 0x14c43cb408781ba) (w 0x65e43188d2820f 0x21e20483c5010e 0x704084831b0549 0x1b740508c570c22)) (q (w 0x21c1f583e909f6 0x21e1e284090a26 0x17c4698343114d 0xf843ca803100c2) (w 0x17e1e280870f36 0x10241f48031032d 0xf1402f80870f36 0xbf4063844880bf)))) (q (q (q (w 0x114347841d0b8e 0x188c228847d08fe 0xfac1f6841f09c2 0x1a8446980030dbe) (w 0x1024043805f0f2e 0x1161e282870502 0x35a202fc6a50f2d 0x1b641f48cad0996)) (q (w 0x13bc3c9840910c6 0x41c1e2867711a6 0x190c1e240878f36 0x67439988a6818f) (w 0x19dc46980030f66 0x1f040638793078a 0x152a022c087008a 0x1cb43e040878686))) (q (q (w 0x1e4c321851308c2 0x65c03040c7808a 0x31c204879b0556 0x17e3c9805f0012) (w 0x102433b854511a5 0x39e41a8405f80be 0x18602f83c9008a 0x142428a808701c9)) (q (w 0x1ed41e480450812 0xc40ca881b00c2 0x17c22c845f08a6 0x14242b98126810f) (w 0x189402e80c78a1a 0x14b202ec6d90d62 0x1fcc0958a0316a6 0x6b2072c6ad1aea))))) (q (q (q (q (w 0x110c02c85770962 0x37e470784a70f3a 0x3942f685f10c12 0x142407685490f26) (w 0x117c22c83c714a2 0x1ed402e894508a6 0x102402f83c900c2 0x1e6c02284610f82)) (q (w 0x189c0044045810e 0x96270802480bb 0x60200ac01500bd 0x16741b540198032) (w 0x1862eb839c80bf 0x131a043c5970729 0x7f416340e58006 0xd610980348213))) (q (q (w 0x343a002c0050c3d 0x38c05d418181ba 0x38e1e1829a8177 0x3220cac57d07e1) (w 0x1b0424d40c98872 0x26606e8098832f 0x220dec659042d 0x189400441bf869a)) (q (w 0x84e17a8008838f 0x2210bc2f70011 0x188400442698c52 0xa1e1a180088503) (w 0x2214dc2fb0011 0xbbc00442ab85e2 0x22e04580088583 0x2203ec07d0011)))) (q (q (q (w 0x91c00442c78642 0x92e1258008848f 0x22042c0850011 0xbc00442cb863e) (w 0x2613c8008805f 0x95212bc25d04ad 0x974118425584ba 0x9e612e83008463)) (q (w 0x18c2177c25d05f9 0x97431542f184ba 0x24612e809085eb 0xd1a17bc25d09d9) (w 0x114083425d84ba 0x85c1558290808b 0x85e4cd87de820f 0x1120e6c5950399))) (q (q (w 0x3600b8013001a 0x18145b58cd7015a 0x11c06740178dbe 0x10ec3e0404781a6) (w 0x1a420240cf83aa 0x1f046598575061a 0xf8425282cd0a52 0x13bc65288bd07ca)) (q (w 0x5440a5804480d3 0x103c12585e88297 0xb366378cb282a3 0x222034c069019d) (w 0x97408c408987de 0x389419840cf831a 0x15dc5788c2684bb 0xbee659882107de))))))) (q (q (q (q (q (q (w 0x1a62778ca500d1 0xbf659782f7038d 0x168c7318db30469 0xfa423e847f0422) (w 0x34e40638cad1a36 0x13bc007800702d2 0x112007c6d90fd2 0x31e3bb8b1d0242)) (q (w 0x32ca090c4ef0599 0x13bc185804d809a 0x12402642358006 0x1361a289148093) (w 0xa8e15185a71301 0x19603282210629 0x9de173897d04ed 0x292c38f8769044d))) (q (q (w 0x1bc413b8de90ea2 0x19617385fb00ca 0x2e00580110029 0x462b485590019) (w 0x1a2a00ac59514b5 0x9de1878a0f05de 0x1a2a166c4d10019 0x32177c4db0ca2)) (q (w 0x5b65b5816d0c22 0xc0601185990019 0x2542185c6f117a5 0xa8c4b4408d811a) (w 0x23c5f6830a8547 0x1a6c0e5430b8646 0xc56059800c861b 0x26a218dc2eb1c81)))) (q (q (q (w 0xa8c424431f804a 0xc8601285c68547 0x34a004c24b0011 0x2760fa809d0426) (w 0x2cda109c2f50895 0x7fc1be424b8a4a 0x47c5c781ca83ff 0xcc60aa807e865b)) (q (w 0x321a1c06d0c7d 0x177450d43478aba 0x13bc08e843e869b 0x24ec18a80d086a3) (w 0x34a40a3431583ea 0x1354006436b8c6e 0xc5614d893b062a 0x20ca027c04f102d))) (q (q (w 0x13046fb437d82ce 0x12e41ec844e872b 0x56c1be439d8af2 0x390c712831a82b7) (w 0xdf60df883c8637 0xa563b887530529 0x124a18ac1f50629 0x31a21d8c7c30fa2)) (q (w 0x255c41789b10986 0xade15b84f4878b 0xec43be877104f5 0x1ac213dc7610aaa) (w 0xc1c75f41c7838e 0xf2613486b0878f 0x130413d857913e9 0xf3e260829e84f7))))) (q (q (q (q (w 0xe5c1f5c2871221 0x258413d8471079e 0x67c0d48947124e 0xf1c0018b7112ca) (w 0x6ba13dc6a91d7e 0xf3e0058405174a 0x112c160847f17f1 0x27c26c809d01a6)) (q (w 0x222c56381f5079e 0x211440f80790116 0x24441cb81bf0636 0x2dc413d828704d2) (w 0x3afc1e3800312ca 0x22e00585490d52 0x27626081f90b69 0x2744a781eb1299))) (q (q (w 0x7840b2852b07de 0x15dc27780030b52 0x24a204ec3e9079a 0x10640d382830512) (w 0x15d422484a1035e 0x345c1438269081a 0x17540248663013a 0x9146648ce5018e)) (q (w 0xf1c001808b09de 0x22e00585491d7e 0x67c4b285ef12b9 0x21342fc8842813b) (w 0x1dc43af830a813f 0x24643e18067072e 0x17e42da81ad131a 0x17bc4a640d38982)))) (q (q (q (w 0x352c04f80d3129e 0x19542fb409f8aee 0x10640d382830512 0x112425081af0d66) (w 0x27c68b840d0aea 0xa1c01e80490cc6 0x28fc06385d501da 0x22c2f6809d048a)) (q (w 0x1aa475f8003078e 0x1dba045c00b0a92 0x262a04ecd1f0606 0x27204fc9930bde) (w 0x258442283771b6e 0x23c13286a910d2 0x218c1928287037e 0xfac1bb85d2813b))) (q (q (w 0x2743548b7110d2 0x27675f80030116 0x345c00685750175 0x84409381211a36) (w 0x347a05dc4ef086e 0x2ea069c37703c6 0x13bc51f8ce5037e 0x22c75f8003013a)) (q (w 0x294c73c408b8a92 0x13bc4308883021e 0x43e2cd800c813b 0x49e43881171099) (w 0x69e425811710dd 0x6b63b88721044d 0x292c3f18de9093d 0x78617387690eda)))))) (q (q (q (q (q (w 0x1ee03d80830089 0x7843f1865b0f4d 0x61a041c5fb0eda 0x78e75f81e18006) (w 0x15240768a3f0e9d 0x69c18b894c83f3 0x329404e41a78d4e 0xb9c3b280d9034e)) (q (w 0x3394387866309de 0x15240d484ef147e 0xd1448b409d8e9e 0x89e3b282118d4e) (w 0x28fc67280bb0cc6 0x9162a4800309de 0x1443a6837b146d 0x278c52584b70b56))) (q (q (w 0x27bc3b387690106 0x154c2a68377077a 0x25945b8886905ce 0x2741228961124e) (w 0x3afc001808b03f2 0x31a028c6a903c6 0x20e0058863001e 0x1442d482fd12ba)) (q (w 0x2572028c6a71d7e 0x152435380511256 0x28fc67280ba80a3 0x257404ec00309de) (w 0x21bc11d8a908177 0x1a9c05d8345122e 0x3afc04580510a92 0x6e2028c6a903c6)))) (q (q (q (w 0x257462b816d0382 0x1b64353808b92ee 0x9162ec897883f3 0xc132c3a90d61) (w 0xa0e06e8e5684f7 0x2574141821504f5 0x2644bb42158d4e 0x186213dc6a70133)) (q (w 0x251c4b28b7104ba 0x207c134891112ba 0x1b6c1fb8d47050e 0x6fc001827b12b6) (w 0x7e602881f9042a 0x13210ac2170c65 0x1aa40fc404d8eca 0x134c26e800c83f3))) (q (q (w 0x2ee35380ba842f 0xa4418782f905dd 0x71421182770d6a 0x3432684db01aa) (w 0x1cc436d800304ea 0x1aa405d425d8016 0x1f92141c1f90a92 0x67a144c6db01ba)) (q (w 0xa2454389650eca 0x6fc72b817304ba 0x15240fc82830d52 0x7040b6405180a2) (w 0x7e662b81b90dba 0x7dc0b08e050019 0x320b0c6dd0b2e 0x1b741548429002a))))) (q (q (q (q (w 0x1460288ebe802b 0x251a12ec659053d 0x23410e86a90a8e 0x2edc0be408d8476) (w 0x1974133415782ae 0x4bc033838c843b 0x38414a817f02f6 0x1f0c39087710982)) (q (w 0x36c2f2406795be 0x3840bf82b506be 0xedc19f81b7077a 0x261a06dc37701ee) (w 0xcfc1db85b11dbe 0x1c84525876f0f86 0x4be1bb87190e3e 0x320bdcc751ad9))) (q (q (w 0xa420dbc9e9053a 0x2c1ae42678016 0xa4600587fe8507 0x2a214ac00b0809) (w 0x2c73140a98016 0xa7e005853c853b 0x317a0edc00b03b5 0x2c21942b58016)) (q (w 0x94600582508583 0x42a0aec00b02b9 0x2c064410b8016 0x65e00581968193) (w 0xe12177c00b1479 0x2c06f42f98016 0x3e005800e81bf 0x5da005c00b020d)))) (q (q (q (w 0xa540c0410780d6 0x60636e842917aa 0xca085c10b0c35 0xe2c124403386ee) (w 0x161c02942498516 0xa2e353828c80a7 0x4fe0a1813f15f1 0x50e001831712bd)) (q (w 0x23416b839f0291 0x278c3f18af9186a 0xfe43af87210e7a 0x35ac3e187b70f7a) (w 0x13040388adf191e 0x3a1c0a180fb01e2 0x2dc44b0892712be 0x21144b289470006))) (q (q (w 0x8dc623826c811b 0x3ee566839c81e3 0x249c14380671221 0xa1c48c414392c2) (w 0x13bc52380ed00ce 0x24dc3b880db10e2 0x1d4c39284c10e42 0x26344c88adf0f86)) (q (w 0xc354895f0006 0x8b46638b1280cf 0x2aac6598d1b07de 0x2b7c07087bb0256) (w 0x218206dc4ef0982 0x2442070c08f0622 0x23c07087770622 0x51c1cb825c81c3))))))))) (q (q (q (q (q (q (q (q (w 0x17e406d41498c6a 0x36e75f80510286 0x3b407b828701c1 0x13042fc814901b6) (w 0x1aa40288ebf00ce 0x2992033caa30cc6 0x23407f84c100e2 0xc7438513084a)) (q (w 0x297c124408d8cc6 0xe5402987df02b6 0x213474382f70cb2 0x23442984c10006) (w 0x19e75f805100ce 0x31c4a6816505f5 0xe5c019888910ce 0xc4a7865900f2))) (q (q (w 0x2222019cebf12aa 0xcc487408d8eb2 0x210c0808ebf050e 0x3b40d3403380ce) (w 0x25343bc88670eee 0xcc001894f1086 0x40403389551d7e 0x1854613403380ce)) (q (w 0x1f1c17d83ef0256 0x19e32c84ef072e 0x3afc019827b0da5 0x36e354895e8067) (w 0x6fc01940e18006 0x1d940f040ff9d7e 0x278c40788208203 0xe5444187df02aa)))) (q (q (q (w 0x1304001891900a6 0xc7438101068a 0x14c3b280e080a7 0x4063548a8481c3) (w 0x25e2029c05301c2 0x1360018053009a 0x1d94001828901b5 0x14e75f803301fe)) (q (w 0x13402982890201 0x14475f803301fe 0x14e1bb8d1e809b 0x14c43b8d4b0909) (w 0x8ec54589b70ece 0x2262029c0031322 0x247a06dc8770a32 0xcc0268053068a))) (q (q (w 0x243a026c0ff1d7e 0x253c3b28053868a 0x3fc02689550006 0x2242019cebf0066) (w 0x212c06f80790d3a 0x13bc0338c1b0f8e 0x13601986d30cb2 0x2ae40dd822d0139)) (q (w 0x78a03cc4ef14a6 0x19c04c404d809a 0xc02689790f7e 0xa1c162404d9d7e) (w 0x9a46a3804d1d7e 0x13633180331d7e 0xc3318765030d 0x257403c889080cf))))) (q (q (q (q (w 0xb9c06c86a90d4e 0x31c06d409983c2 0xcc2778ca502ba 0x19c1628099090a) (w 0x19e75f8033009a 0x1e44bc81bd111d 0x19c369800301ba 0x13675f8033009a)) (q (w 0x1344bf80dd0909 0x782019c0670066 0x3afc01981bf044e 0x3ec0bf40338cc6) (w 0x2994259807106b2 0x2214097404d80e2 0x1c461a817b10ae 0x4840958167011a))) (q (q (w 0xbf400780b50106 0x14401983070006 0x132007cebf0b52 0xc1c05a8cdf0f32) (w 0xcc75f800f00a2 0x159405d400f94ea 0x13ec4bb808b00a3 0x20c43640678db2)) (q (w 0x14203cc0331d7e 0x19c6f3807903f2 0x3afc01982fd09f6 0xcc1838a7500e2) (w 0x3e369800f1d7e 0x2a8a028cd1b1975 0x3afc0198863001e 0x108c0658276801f)))) (q (q (q (w 0x62428486cb0902 0x1b641a9864d1aba 0x4c21f81170006 0x48411a8d1b050a) (w 0x6fc00184ef1966 0x4e36980bf02aa 0x19e449851910e1 0x8ec54783770f3d)) (q (w 0x34ec1a2806704e6 0x4c0df84ef0006 0x62402840138da6 0x2b436f816d0306) (w 0x4c3698e5709de 0x3afc019800f10c6 0x1f7c2378498801f 0x12ec3e78a5f15da))) (q (q (w 0x159427184a88027 0x15fc2c789811136 0x12dc51a40338aee 0x1bfc1de405187f6) (w 0x16418a89b080f3 0x113c3ba83588107 0x1eaa045c4b908d2 0x4c40458535035a)) (q (w 0x15fc6d789ad1562 0x18040ca83f50206 0xe4431c408b80e2 0x12242b280bc811b) (w 0xfd43008ab08133 0x2ee2bf80d2813b 0x27603784c30139 0x3b7c5f482d1089d)))))) (q (q (q (q (q (w 0x2fe3b387b707b2 0x1222063c3a70419 0x4f42a140cb8aca 0x37e0e1891481b7) (w 0x9ba06dc0db123d 0xb82070cebf001e 0x2e1c68f40fb8442 0x78c1bb8659072e)) (q (w 0x3fe16280e10afe 0x15fc07f80d3123d 0x2b544c140d381c2 0x2f3c3b389e30afe) (w 0xa1c1bb80030d4e 0x3840698ebf0cc6 0xdc414786f081a7 0x54c765813b00ca))) (q (q (w 0x1e7a07fc57f0bf6 0x4ec03240d381a6 0xa1c1738a390262 0xc4bc897b125e) (w 0x3dc1bb89bb122a 0x3afc00782a312d2 0x196069897f10da 0x34e2e385630601)) (q (w 0x2462080c477108d 0x3c001894f0226 0x357418041219d7e 0x7f42b285c10b8e) (w 0x4f40c2881703da 0x3dc1bb85431c76 0x4be75f86db001e 0x243c09e839708e5)))) (q (q (q (w 0x1940708121025e 0x25cc06d89548243 0xc00781211322 0x99414340db9d7e) (w 0x48675f80030db6 0x20f206dc06501b6 0x50e0df812f8226 0x231c6ae821709d5)) (q (w 0x224c0c48eb50b8e 0x1840a28565117e 0x404001884d01ca 0x18675f86db001e) (w 0x14fc361864100f1 0x231c2588d5d001a 0xbdc0c485c70b82 0x1b6c1bb8565117e))) (q (q (w 0x1d940f6407985ce 0x50c743806100f2 0x1860078ebf0006 0x8c10b80d30b89) (w 0x18403240d383f6 0x3a1c03c406181b6 0xc0818947037e 0x19403088431d7e)) (q (w 0x48400780db0202 0x34c210406180ca 0x62444c85c7118e 0x247c2b288bf028a) (w 0x40c36d834512ca 0x40403088531d7e 0x186032800f01b6 0x1e675f82691a8d))))) (q (q (q (q (w 0xbdc0c482390641 0xda436d8565117e 0x3afc032800f00f2 0x266c4c1407980c2) (w 0x15dc5e789ef0ece 0x8e407680250b7a 0xc36d8565117e 0x1960328ebf050e)) (q (w 0x19439787790b01 0x9bc0818079050e 0x1841bb8ebf001e 0x2462030c79f0cc6) (w 0x19600182871176 0x25e403281bf1099 0x30ac53a40658006 0x252c14380de80f3))) (q (q (w 0x3c137806500f2 0x67416240799d7e 0x133c00640d3850e 0xfbc41184491492) (w 0x1bd43b38cdb0c32 0x15dc3ae89b7164e 0x27840da8ced111e 0x1d5403e80d3122a)) (q (w 0x9a4007826f0ae6 0x19403c8ebf050e 0x3afc030800f04de 0x3afc0df884280f3) (w 0x309c42540d380f2 0x20241198ded07de 0x1d7c0b88e431516 0x4ac40388010ee2)))) (q (q (q (w 0xe5c1d788331b52 0xdf40df865913c2 0x34c143875500fa 0x9bc03285731856) (w 0x1e41518ebf00c2 0xdd41454065801e 0xe641c88bcf0c66 0x2fdc3b387df097e)) (q (w 0x19642bf8ed712c6 0x1e60f085fb05ce 0xcd45e0880704c5 0x4ec07f81750eea) (w 0x17ec2bf865912c6 0x385439a40d385ce 0xb9c2bf87fd01a6 0x9bc0f080790bf6))) (q (q (w 0x395c0328ebf001e 0xd1442c891880f3 0x3afc001884d0006 0x34e00782a305ce) (w 0x2a8a029c0531085 0x1843b2805303b6 0xd1444140539d7e 0x1d9406c80531066)) (q (w 0x19406982a305ce 0x1e40078ebf04de 0x14c20f87a480a7 0x3c0328ebf04de) (w 0x19623185b080a7 0xda203cc00f06d1 0x14e331800f00a6 0xf2405081c10fed))))))) (q (q (q (q (q (q (w 0x852069c8bf0db6 0x15dc0e08ccf0c82 0x8e401285bd0b8e 0x15b41738d470752) (w 0x1b6c00185a9048a 0x18402980d3117e 0x14e03c86631d7e 0x186042807d0089)) (q (w 0x3b45558b770a21 0x13140d28e3b0ed6 0x3afc0e38052810b 0x36608180e081a7) (w 0x3afc02986d901a5 0xc045b3800c81a7 0x132011c6110046 0x13607b8377088e))) (q (q (w 0x22a011c1f70045 0x26d41d5404d809a 0x3192045c3c10e6a 0x134052c637014a) (w 0x136300857f0116 0xeac18984670f19 0x1c7438f87870ede 0x180403886f902fa)) (q (w 0x22e2c6858907ea 0x376407d808d0209 0x23603880f706ee 0x25dc4488d3f10dd) (w 0x22c098813b011a 0x1c41fa8dd10aee 0x38406981e3009a 0x22e0298ebf0db2)))) (q (q (q (w 0x25dc448802310dd 0x36bc4d68131011a 0x1c41fa8dd10116 0x38406981e3009a) (w 0x1a9c0298ebf0db2 0x13626f800c8047 0x8e66f80b50045 0x3afc02988631299)) (q (w 0x25da011c0230d4e 0x1e2045c94d0bfe 0x1a9c04540238046 0x23662c80be80f3) (w 0x213c41f8b0d017d 0x2134007810107ea 0x2d60118ebf0006 0x27ec51d82331b19))) (q (q (w 0x8cc3e440bf87ea 0x66c00686e90cda 0x31c0f484fd00b2 0x2c405f812b053e) (w 0xa7413f83a705e6 0x2d4418857303ea 0x16a402986d91096 0x2024735883d0c02)) (q (w 0x3afc001884d013a 0x8c00781010afe 0x2d601180d3108a 0x277c288811b1461) (w 0x49c2b981f3031a 0x228405d812b10e2 0x14c36c83451232 0x3c0118101083e))))) (q (q (q (q (w 0x2ee75f8003016a 0x2182027c573009d 0x39ac41f804f011a 0x15fc30080a5013a) (w 0xd1400780230202 0x2d406980bb1d7e 0x257c7358a86809f 0x15cc6a7408d8006)) (q (w 0x45c1b78a470db2 0x21344498067197e 0x8c0298ebf0006 0x2760118aa280cf) (w 0xdbc2b98d4f1a75 0x220c28c8cbf10c2 0x3afc02986d9068a 0x13c0338e6b013a))) (q (q (w 0x4040698ebf011a 0x112027c00f0046 0x15fc080406788da 0x210a046c00f0046) (w 0x14c01180a590c6 0x68406940b59d7e 0x2d2046c08d03c6 0x3afc027808d0422)) (q (w 0x14c36f81c6809f 0x3afc00780230546 0xe6c111851c811b 0xd144418817122e) (w 0x17b404e81df040a 0x284358811306de 0x3afc02986df0aca 0x3c01182a3083e)))) (q (q (q (w 0x14a007c04f011a 0x3c0278ebf00f2 0x3c1d28844801f 0x1072007c0d90046) (w 0xc0a011c443091e 0x1cfa027c323011e 0x1a8c007405382be 0x1e614b8ea4801f)) (q (w 0x10c2046cac702c1 0x2a021c17d0086 0x3b8c0e2868f0d6a 0x11842b28b991462) (w 0x17b420f83f30dba 0x2d62c8800c813b 0xb3205dc5650029 0x387400640bf89b6))) (q (q (w 0x330c2b8878c818f 0xd1a069cedf17d2 0x91443840d98ade 0x5e401f8c5a81b7) (w 0xfe35687f50e42 0x28fa06fc1670a59 0x3862d880ed0a92 0x3964aa80dd12c9)) (q (w 0x2522070c0e102f1 0x2b1c18f40f784be 0x167408740fb83ee 0x244c06e891081ff) (w 0x17c12d8044820b 0x3641f282950b3a 0x13bc51f850d0aba 0x43e0b381b680bf)))))) (q (q (q (q (q (w 0x4208bc7651099 0x345c02f40b38166 0x46e20887ee80bf 0x2ad203ac0750089) (w 0xfbc3f788910b0e 0x260c1cb823b1982 0x3c1da80d9122e 0x34c77082be8243)) (q (w 0x4865b78120824f 0x342a00ec00f0039 0x1da098c00f0692 0x2aa03bc3971396) (w 0x2b24159832b17da 0x1fd43b8875f0e42 0x2ae1cb86ad121a 0x72a09dc397085d))) (q (q (w 0x50e00786c90a0e 0x1b841eb807710ed 0x278c1b586ab0b52 0x51600786ad0fd6) (w 0x3c37083d710d9 0x1b8c09d88708293 0x6c400c887710ae 0x1d040a2814918ae)) (q (w 0x1d7c4f1836b0156 0x13ec35687f50fd6 0xc8c04784ef0d56 0x3b8476d4019801e) (w 0xc9c43082db01a6 0x130437085b507ae 0x1dc448f808f0b52 0x3c3f98a030fea)))) (q (q (q (w 0xd2418683668277 0x4c20a2c00f0246 0x49a0a4c57313ba 0xec40788be91dbe) (w 0x278c39c876f0f86 0x1c5c38e871f0e42 0x48c0a440f18c02 0x3c0174127801e)) (q (w 0x252c0ce890e805f 0x2a7461a4149929e 0x28b417f891e82a7 0x56e007857f1526) (w 0x1c40018e950c91 0xbfc48c415d8982 0x15fc0ad899102ba 0x2c5a0adc00f0006))) (q (q (w 0x25ca0aec5e90962 0x6c44a440e581ca 0x57e00788671296 0x1a20b0c00f0675) (w 0x1ea034c00f01ba 0x55408a842706da 0x34c6d8407b801e 0x5c63b88a0302cb)) (q (w 0x2a020bac54904b1 0x40c137417b801e 0x61600783488307 0x48a0c3c00f0395) (w 0x3c0884123801e 0x46600781188223 0x4920c4c00f0549 0x3c18e4125801e))))) (q (q (q (q (w 0x66e0078304832b 0xd3a0d2c00f0679 0x3c54141a7801e 0x6d600782fe835b) (w 0xa0a0ddc00f06a9 0x3c1b341bf801e 0x70e007836c8383 0xe020e2c00f06fd)) (q (w 0x3c1c141c7801e 0x76e007827c8397 0x19a20f0c00f18e1 0x3c0ea41e3801e) (w 0x7a600783b483ab 0xf2a106c00f077d 0x3c1eb4211801e 0x77600781dc842b))) (q (q (w 0x6c210bc00f0581 0x3c1ef41b1801e 0x88e00783ac8443 0x73a113c00f0b41) (w 0x3c0c541cf801e 0x8b600782428317 0xe8a01ac00f0069 0x3c0864235801e)) (q (w 0x4560078114821b 0x47a08ec00f0239 0x3c0cb411f801e 0x8de00782ca832f) (w 0xbe201dc00f0075 0x3c0e44243801e 0x91600782c68393 0xd42124c00f0659)))) (q (q (q (w 0x7bc03a400f801e 0x1203ac115031a 0x45428b81ff016a 0x29c444740b58bd6) (w 0x47e08f8044831b 0x255a07dc56d01f5 0x34920f7c843044e 0xb9c03784c51d52)) (q (w 0x1bc05a882e80df 0x15b40c281cf0126 0xc33a8201022a 0x24e0c9836080df) (w 0xe8400d813f1871 0x285c2bb858b000a 0x1d9c4f189b70cea 0xe5c1dd876d0fc6))) (q (q (w 0x197c3d3400585ce 0x24a05ac613096a 0x12d4428413f86e6 0x5ae0d6816a8327) (w 0x7fe0358c7b1afd 0x13606684d50099 0x2482066cc110201 0x226a100c9170d3e)) (q (w 0x22113c8910d3e 0x142c0228061032a 0x5d40f440098446 0x32030c319044e) (w 0x18406641758a76 0x1a7c4b3406198ba 0x1860308bd08447 0x132412cc7230ccd)))))))) (q (q (q (q (q (q (w 0x2f6c38b80e084b7 0xe5c09a8587159e 0x38612d89211136 0x96e48987231119) (w 0x38448887231115 0x18662e806104b6 0x3860ea8a150089 0x36408d869f0241)) (q (w 0x4740f4823700be 0x96e49689530243 0x3c0aa8c1f1041 0x33412d896710aa) (w 0x44407f80e084b7 0x209202fc05f1a2e 0x38634f894d0956 0x17a46a284910485))) (q (q (w 0x3842f68ebd138e 0x35c11985770cae 0xa5c0ed8d79142e 0x2b241db8c4706d6) (w 0x1fac3b8875f13c6 0x17c1cb84ef0fea 0x2dcc02b40d7879a 0x1140538293082e)) (q (w 0x14bc00d8021001a 0x4ac09c82331b4a 0x1c346a68bed0652 0x17b41cb875f0e42) (w 0x61a010c2d90d5a 0x178c6a286990922 0x34a41f785770cae 0x1f0c403842d17ba)))) (q (q (q (w 0x130c1e684ef0f16 0x1dc40108ac8814f 0xf4c261806d014e 0x253441285ed1d7a) (w 0x7d406b869f0d5a 0x614563818b038a 0x6a409181c30ae6 0x8602f84ef03c6)) (q (w 0x278c1b5848b0939 0x5fa036c6ad0fd6 0x1d2c24682ed00c6 0x1d0c3778139176e) (w 0xdac14b83730656 0x278c56483b7188e 0x1fac3b8875f0e42 0xca2031c3970fea))) (q (q (w 0x14e1cb82b300a6 0x120c4038c8b056d 0xa5c1b980530ebe 0x26141cb8ac9076e) (w 0x10475c40538d3e 0xca41958d2901ea 0x26dc4f1804f17da 0x253402987670ede)) (q (w 0xa842e7869f130a 0x17c010806d1d7a 0x23c33381e3072e 0xfa400d81e08043) (w 0x4e4390846502fe 0x2c4460c878b0ec2 0x130c38885790b06 0xf340fa882f078a))))) (q (q (q (q (w 0x2b1c0c581c50106 0x266427781a90ae6 0x45db404192ae 0xd0c3a185c302fa) (w 0x1c845f68c471dc2 0xdcc56482970ebe 0x3b82000c397076e 0x1f0c029c0d3188e)) (q (w 0xe5c1db8ac90002 0x16c438a8c5480db 0x3b7c07a8df11dc2 0x35e501804f01a6) (w 0x1b440388050ebe 0x26744cc804110f2 0xdbc564805f12ae 0x82a020c397076e))) (q (q (w 0x6c00680450526 0x4ac09c8da50a5e 0x1d7c6a68bed1af2 0x20bc16c81db014e) (w 0x62c0e2808303ea 0x48c0e18573158e 0xa5c4cc84ef0352 0x17cc4c985ed06de)) (q (w 0xe5c02f89571316 0x406b88048037 0xe5c1db8ac90ebe 0x1f0c40380528003) (w 0x10400d88790002 0x26744cc8ac9076e 0x61cb805f12ae 0x3b7c07a81570579)))) (q (q (q (w 0x10b200dca03009e 0x4ac2618bdd0dae 0xf340fa817d105e 0x2b1c0c581c50106) (w 0x6c43c8573030a 0x2aac4e18a0317da 0x1d9c3b5876f136e 0xe5c02f89570002)) (q (w 0x844908999133a 0x96c0f1808f09de 0x61048bd100c2 0x860c285730389) (w 0x912000c00118b9 0x13e65c804183c6 0x14e08881250089 0x13c0b0804110a9))) (q (q (w 0x2082000cc5d0002 0x254c0f484ef119a 0x2e6c4dc8cf08083 0x1140ea8889121e) (w 0x1040958159029e 0x254c11b82e70242 0x2242d640418002 0x1fcc5768a031626)) (q (w 0xf345f780410712 0x7a40dd82370a92 0xe4a020c00112a6 0x18612c84c900be) (w 0x278c1b580770275 0x184690860f0fd6 0x433a804103c6 0x18611b88548083)))))) (q (q (q (q (q (w 0x339c44d81551841 0x13bc42a800f00c2 0x125c10e400f9242 0x1d7c394835b03ae) (w 0x320c1ab8615100e 0x26644c9809f0cb2 0xf6a036c3971316 0x32bc03682810a06)) (q (w 0x186441781e312ae 0x267c1b78ac905c6 0x4d42c38bdb0ece 0x2b4a036c89b1242) (w 0xe5c44d806d0982 0x268c069406d9242 0x6a03bc341069a 0x1dbc4db89c317da))) (q (q (w 0xf7200dc7670ed6 0x34c03b87bb0272 0x6c564834105b6 0x85443c401b872e) (w 0x1b402f89570036 0x1044908999001e 0x404786750dc2 0x662e820917a2)) (q (w 0x2152007c04f16c1 0x584007898103c6 0xaea000c001048a 0x3e06280c100b6) (w 0x43b186a10001 0x6e01c82308003 0xfa47718481008d 0x43408f4041800e)))) (q (q (q (w 0x13e0178000808f 0x214a02dc4ef0381 0x13c00e886303c6 0x74421405f8002) (w 0x402f81e300db 0x6240f8405f809e 0x13bc2858cc919ca 0x280c3b3816480ef)) (q (w 0x4ac197875d136e 0x8ec03b80d91a36 0x213441886d9072e 0x23c42981ad109e) (w 0x13bc00181b503c6 0x13c02d801d083e 0x2b0a02dc05f0002 0x4027801d03c6))) (q (q (w 0x74000405b80b6 0x19340c486ca80bf 0x346c04380d91976 0x218c27787e91042) (w 0x4ac715895b0db2 0x252c038818d169a 0x25fc1cb823b10c6 0x2124000800312f2)) (q (w 0x17e027805b00be 0x17c03bc1b51229 0x45a02dc00100b6 0x17e0d68003003a) (w 0x78c02d8001009e 0x53403b4083809e 0x25e44bb805b009e 0x16e00080030106))))) (q (q (q (q (w 0x16c23b827112d1 0x600086ab009e 0x8dc027c22f10a9 0x445d805b8002) (w 0x21e0b089208107 0xccc044c2451241 0xbc041c0010106 0x30645d8000814f)) (q (w 0x9540c3827f0461 0x8c2062ce9d032e 0xf840ba40d38c9e 0x69c288869709e2) (w 0x1a642d780c481af 0x2ff4203853b099a 0x264c73380d701b2 0x316191841f0342))) (q (q (w 0x514288864f0035 0x34a00dc573024e 0x1a6c09881870492 0x6142b980210d26) (w 0x5c4402402183e6 0x8443c8a17100e 0x177c44d80c512ae 0x7644ce89990afe)) (q (w 0x21c00080310206 0x29c41f803110aa 0x143c3c840218002 0x1966cf810300ca) (w 0xb741bc84471409 0xdcc33240878afe 0x1d0a061cadd0186 0x2fda062c3990722)))) (q (q (w 0xdcc5ad874305aa 0x15fc2a984470a9a 0x30e043857f0186 0x270c5018bbf00c9) (w 0x1dac3b7841313c6 0x31dc3a184010ece 0x314043857f08aa 0x250c2bf838f010e)) (w 0x48c00d40659332 0x4018806510f2 0x6c018899c8037 0x6e05380010042)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1835094),(1,2040039),(2,2576028738689616574064547746201500915910123551),(4,4706091022844116721689205050212392),(5,132503634845736),(6,14631420108),(7,45199228305374108293393177624015151116),(8,15101305038),(9,888875104420059277859792461897),(10,1085491220154384599),(11,9187564039927511048352),(12,4868310683473058090224885308915737),(13,1117015867185299553),(14,2039961),(15,1013428127954034847),(17,70126184003807081819349188),(18,123709689569481),(23,2039848),(24,14295179351),(25,74961260034385656849096791),(26,990909027084042374),(29,100615917387801),(31,544992731194359815),(32,7379584935378174484615),(33,29963905811183059431264723578822685079682607546372),(34,9798992004),(35,10537312390),(36,118211795296391),(37,117112150016204),(38,72845824204910803681378440),(39,136349643104280),(40,4169428084752600719439),(41,14295408774),(42,15034122336),(45,136354474557464),(46,132506789158952),(47,136896781295640),(48,136347495235608),(49,113945390866619125316427801),(50,74957828471581694486618137),(51,959376681725902980),(52,968391031363395680),(54,136902620020760),(55,38386022452811940332320390036578615337),(57,7382482992),(58,5903665252851260735633),(59,136904230830134),(60,13577312605488242204717),(61,64987179111562612062994462),(62,110510113611816),(63,5866753748655930482821),(65,136354475024424),(66,4462657509416094720941868980576273),(67,262472607989657004178732720153),(68,136347495350312),(69,1121528805078073416),(70,8892344074404871004317),(71,1491011),(72,7379382251952721133609),(73,15384854805890692538397),(75,1013432518416449566),(76,74962293160182513147650168),(78,596755108871764584077768335400),(79,1117019159479066729),(80,1153045213960798396),(82,1121528808567537688),(83,15033180200),(84,1040453574142902404),(85,299613529878533380590677499929),(86,1121520016971981000),(89,1013431422864728207),(90,1657386790581510185),(91,108313439338637),(92,549707643026093256057979797638),(93,1085491220154343637),(94,1085491220154384585),(95,132506252427473),(96,123151812321305),(97,65798935981816290539748119767700185113),(99,72846082657526355554730143),(100,584378126589241337263773245580),(101,1117016417478819960),(102,14362001432),(103,614073271513988318779958927401),(106,132506252320956),(109,126450683084828),(110,123709488275657),(111,999917328065290399),(113,252565763055637102942576877574),(114,8855450526875166343240),(115,84632924899798656936517640),(116,116010960257179),(120,5699619573047866741973516560867336),(123,117661972889672),(125,1013428127148531869),(128,117655797940248),(129,712789),(130,8301940156755729874998),(131,10330361342607443001361),(132,1013430876330254481),(133,70125999567895390808834249),(135,8302003219252859297951),(137,123709420019767),(138,10537345173),(139,8486186883175852351512),(140,10268876933),(141,1040449725315408025),(142,14295441557),(148,117659958976566),(151,8301998703555314786328),(159,1878033483897757725),(160,122060220391571),(161,75566571548492149470675108),(163,876598),(164,69521499670006186296016921),(165,87421443301508),(166,508963389520142377),(168,8781695141206379520040),(169,3468316678869515182102),(173,75264487145063044220264473),(174,6653219679582668614819682835791880),(175,7859213748108073173020),(176,1499289),(181,100061262823448),(182,9445818456958974992544),(183,963870386419859607),(189,136903425425432),(192,8892375602351042011312),(193,16711860309),(194,1548445),(195,103366039732372),(196,1548437),(199,140754200436937),(201,13577312602188029698096),(202,1351829),(204,175924880678941),(205,1499315),(206,463924093772029977),(207,116556286443604),(210,1548475),(213,60479649857628),(214,16710549528),(215,131956026753228),(216,123709488275613),(217,16644882534),(218,2039991),(219,1013428127350202518),(220,1085491219684565180),(222,62129319518239),(223,1548462),(225,118208171581587),(227,136905372573853),(228,8117414157133750182035),(229,14295826579),(230,9150598493086072537208),(231,1013397887625887884),(237,3910984495092619116572),(238,140753663393979),(239,1085491219549905049),(242,176477455179807),(243,1117020816129196073),(245,508963389520461894),(246,117661972742198),(247,109959216431128),(252,1085491219684565149),(255,31433842382079911780319249),(256,16644489270),(258,9445818456959310045329),(262,140753663393965),(263,136351656902697),(264,17181663389),(265,614090803521164627243407835177),(266,17181614237),(267,140753663393966),(268,1013428126947205273),(272,16107872413),(273,136353669750868),(275,16644292638),(276,216189826221916168),(277,31133566412661804285370376),(278,131955691167901),(282,123709488275609),(283,1253416),(284,140753596276949),(286,1085491219550281929),(288,3837386685925652897799),(290,1499176),(291,127005338427432),(292,8117414167029421940869),(293,67405547466815706261233797),(295,4169459615997910106153),(296,1040453574142976132),(299,1035927981531652137),(304,3837251564191997018129),(307,12483674284),(309,1950081180317679633),(311,16711860310),(314,9187564039927376830671),(316,131953274781737),(320,128108608430120),(328,1013427027636813958),(330,981902929958609095),(332,1153042465181696188),(333,132503030603816),(337,123159664394264),(340,132506252460237),(341,132503030849576),(342,130302598029444),(346,66498779297091501581082772),(353,131957436039345),(356,4868350296952988682477744485089430),(359,72240992360238507778736264),(367,121502746542108),(372,89464680084040120937947153),(375,968384434159108228),(376,1117024664621219881),(378,1117024664621465641),(388,62128715653161),(396,16644243480),(408,7932816108158431928453),(421,9150553418602596302968),(433,1040455223410417811),(434,89770933429067899971493926),(437,3129451),(451,508960090045734953),(457,13422764104),(468,1080992019110232105),(473,14647012049144898576388),(476,84633957858870501090467860),(499,1013427027905249413),(500,112163609419908),(510,4026982422),(511,136353669906519),(513,210021686665247),(522,5192891137763879513674653631381534),(532,140752589643991),(533,60478978392095),(538,1013428125940572281),(550,8523251546600273862791),(554,423386195674996755),(555,633900262407274879412805566584),(558,9445795936212058947734),(560,123709488275652),(572,2150175606465101724096830399414301),(580,136353804877944),(582,262463237855234218180017823750),(583,1044949476249731207),(584,108312969494662),(586,1116979577060253721),(628,25636298783),(636,176479200403518),(647,983009019209995691254937231378),(675,89464311009554755215458329),(679,3837107434709196111889),(685,1085491219885858916),(701,279245718563242001),(704,14363033700),(723,123153423269975),(737,1002816059322052934992117514246),(740,131957301747884),(762,1261048030455603207),(767,136905372737737),(769,1040455223410835663),(778,24092532758),(780,175929444196369),(793,13577312604388663361577),(797,10920940921525658525704),(809,136353803968598),(814,13208377720715449131055),(819,12214804534),(828,14228070500),(830,14362288228),(831,1013427028241252552),(871,116558433919000),(885,2695441),(888,1823994134176776196),(889,72544072541029185182908548),(893,31435871731111196889497625),(894,16107864176),(900,3318031),(909,594271973283083419918869364882),(911,3514649),(912,3547417),(915,3383583),(920,136904298946775),(924,3481897),(928,170427993546777),(929,1783483730447679532),(934,25636487227),(943,3547447),(945,16643981397),(952,3547457),(963,3481929),(966,14942340130748496445506),(979,13577312605488242360361),(997,123709354033300),(998,3481959),(1009,3481969),(1012,14698586312),(1014,3449209),(1020,116558836572190),(1022,508965588745044016),(1044,1035890043413520425),(1055,548888),(1056,227054990057503),(1073,16712081609),(1081,122406174390860263425384454),(1119,1121528263711826068),(1141,99135754491495030840434713),(1174,1736825),(1184,109959283875945),(1214,222108462866476),(1229,227056735281246),(1235,210013029589023),(1240,9150485859658302169097),(1241,3383639),(1249,3449113),(1252,1261055728110739476),(1262,138003474981012),(1263,1153051261744619668),(1265,3383679),(1267,8302025743298712887456),(1268,1013428127551529110),(1278,508963939410173993),(1284,116560447184950),(1292,66527433310256),(1300,9445818456959310438560),(1302,3800421132487614603289),(1304,130305551278212),(1316,1044947826982305928),(1319,1153054009516851357),(1327,3383655),(1335,93695551328666361425813529),(1336,247718872306884616),(1337,34154847844943360432480276),(1340,89464347903039054343880729),(1341,89464679944432381115809817),(1353,508963389050642505),(1355,2629929),(1360,6715317487940734992405),(1365,3449161),(1367,58492522465415955934110635123087319069),(1374,3449129),(1380,21475287088),(1381,72845455265533977341075592),(1387,3394583752915957219336),(1393,175929444081695),(1398,3514697),(1404,1787965337157812228),(1405,123709756727494),(1406,99135643779503741924089881),(1411,900819986737045558),(1433,118210789040275),(1435,923348437818286213),(1441,9150553435095270719608),(1452,279249566853939220),(1455,4169432582853663203376),(1460,9445746393866908729503),(1464,1080990368634101844),(1484,123709488275589),(1495,122060489285782),(1498,2150190453584585897409895756611588),(1500,126451958226985),(1502,7674638256168252850309),(1506,129757137567923),(1510,8523301086194899755143),(1511,175929444237353),(1512,16644735060),(1514,1085495068646285488),(1517,27716730935),(1519,596749970605233053198351302801),(1526,1396149973036507155),(1527,136347026006057),(1531,60479448268848),(1539,13208337187766832390185),(1541,8892344075504718176401),(1546,981888633085845650),(1547,1013428127752511641),(1554,14942159953224739758086),(1556,886440029462153668466274345064),(1567,8855482117502895767718),(1572,153941627314184),(1574,89464348029139843910148101),(1579,123709488275604),(1581,544992731194359816),(1596,1819512527466668073),(1602,7932955736241568268447),(1603,118210788769887),(1606,855784546460033047),(1610,227053312335894),(1612,3837202016899514548232),(1618,968389382095954055),(1620,136353669906533),(1624,67103316034419602213765266),(1629,8043739798320541401236),(1639,1153051262080164028),(1640,77380144848956865694474416),(1650,120960574963845),(1656,175925551824927),(1658,9445818456959444811977),(1664,8302025738900263403679),(1680,206716307120201),(1681,34088887443478),(1682,175926021529617),(1687,136905372795105),(1698,8523395679382683246727),(1699,16712007905),(1703,140752254034108),(1706,138003609215111),(1707,1013428127148531847),(1714,72544293924463971663061140),(1716,140751247286460),(1738,30830486416546749686530052),(1739,262472003526792244406432153644),(1751,423386198627786759),(1752,14906410421715883859997),(1771,544975689837912084),(1800,9150287705672744869909),(1805,9150598493085333971064),(1807,77380144848943670346776751),(1820,13208377720165559361609),(1845,3800466176181677776937),(1848,9445746396615621025951),(1856,8523220018653901873302),(1868,1130507972356915350),(1873,1819630178432057388),(1886,126457259958377),(1892,9150233644879728287753),(1910,614086269791109173350273114232),(1918,8523413689382341042342)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2695528 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x40c00d82230b01 0x214a00dc0010a26 0x8620f801d014a 0x744268e6b0359) (w 0x29c000802100da 0x247a010c01b0006 0x218c4c8819d036a 0x54c0a4406d8006)) (q (w 0x42bf8323027a 0x143c4be80c2814b 0x115404380f10b86 0x246443080711b5e) (w 0x15fc047890f1236 0xc36c8215036a 0x30c0ad89548187 0x4010806d014a))) (q (q (w 0x8600d8003014e 0x5ec0da819d1221 0x1aac2898183033e 0x6e000801b0042) (w 0x16a010c1291241 0x42bf80c10612 0x19f44c5405b8036 0x2960b0804e80db)) (q (w 0xc410a806510f1 0x19d43708083014a 0x144c02d80210036 0x40818bd10002) (w 0xc633c898a8043 0x29c00d83870001 0x1960da891680b7 0x15fc04384790355)))) (q (q (q (w 0x20c0da88608107 0x1ff45fb83990722 0x19d4110857f05ce 0x14403281eb0786) (w 0x1962bf85fb0cb2 0xc03281b51231 0x402d80a7035a 0x76a02dc0210036)) (q (w 0xe445e78aaf00f2 0x1d9c3db87df0732 0xb9c028899b17ee 0x67c5b885ef014e) (w 0x60c4ae8961124e 0x19d4000857f0a26 0x8435580030036 0x12344e4401b80b6))) (q (q (w 0x348c1208717047e 0xfd42f98c950df6 0x63c4a54021827a 0xa8c4bb83970042) (w 0x25e4289897b125e 0x1b6410a886d0006 0x6c00085a71302 0x42d3898100ee)) (q (w 0x8600d897f0036 0x25e44bb814d005d 0x169c4c080210006 0x260403b801b0002) (w 0x15400d80010b4e 0x8d449640018036 0x33d2010c0010037 0x1b74270805d0216))))) (q (q (q (q (w 0x23443740518176 0x36c202ac5a905be 0xfc62d806310e6 0x2ec4ae805501f2) (w 0x1d045f68891012e 0x1dc43af80211096 0x261449986ad0fea 0x26244b58001072e)) (q (w 0x165400881dc8043 0x2e0c080510016 0x842f68bb91d7a 0x25ac4c480010dba) (w 0x6240dc40218b9e 0xb940ff403f98ae 0x2da40fe80f9104a 0x2574538889100aa))) (q (q (w 0x212c2f68071007e 0x34bc11d894d0ab6 0xbc2ff8731003a 0x262436e80211316) (w 0x262a010c00112d6 0x2aa028c0030036 0x25340768dd7013a 0x85406e8c5710de)) (q (w 0x25ac36e89851266 0x144425892d0002 0x844c180031316 0x864b589890002) (w 0x315c4a680ed1bad 0x245c2d48069048a 0x25ac0b0884b125a 0x1460008021122e)))) (q (q (q (w 0x245c02881b51315 0x28b404540218042 0x7401789171096 0x1b40018983036a) (w 0x42d480210a26 0x15dc4d340219312 0x1562b6808c80a3 0x387a02dc69f0041)) (q (w 0x1b7400886c109a2 0x746544063837e 0x1960108001046a 0x15b40e382750019) (w 0x18a006c5ff015a 0x1b3a031c1bf05e6 0x8aa01fc001007e 0xfc429406986ca))) (q (q (w 0x8402d810100ca 0x13bc0e58cb0807f 0x1de154810e80cb 0x31a005c6dd0015) (w 0x1e636e856d0422 0x32ea041c0530521 0x180c0298ce50aae 0x13bc2cb8d4504a2)) (q (w 0x2e02e800a810f 0xaac05780490099 0x6fc2408053040e 0x315c0b6867f0fd2) (w 0x13bc0d881b908c2 0x744654800b0dba 0x342045c02f02e6 0xa6c0fe8c0b0166)))))) (q (q (q (q (q (w 0xbc02c89b109ce 0x32a202cc5970016 0x22c44d85970176 0x73405e408d805e) (w 0x1b742b68185149e 0xc8c2ff820e812f 0x83a052c001013b 0x132053c323001a)) (q (w 0x81c02480af05e6 0x19fc0df848100a6 0x6e42308c5702da 0x12636e842909de) (w 0x1bc4246809318f1 0x89416a83f901de 0x151c53c8c0702ee 0x1d7439c87cd0e3e))) (q (q (w 0x8ec03887570eb6 0x25844a3886914de 0xe5c191808f033e 0x29402486a5026a) (w 0x5cc04680a703a2 0x1243fc40938002 0x1a453c40a582e6 0x1c40fe881f05ca)) (q (w 0x67c4a380170476 0x2ec352859712ce 0x24c04e80a50b2e 0x841cb808d014e) (w 0x402d803f02e6 0x1a60178088802f 0x3ac064809b05dd 0x68c29081890302)))) (q (q (q (w 0x85c0ee845d05e6 0x4406a82a90c9a 0x1b7421489e9036e 0xdc0c340118336) (w 0x35414a84450072 0xe636e842909c2 0x18c05e824b0399 0x445a180810072)) (q (w 0x138422b8097040e 0x460cd86dd0bfe 0x2484008859700ed 0x3465440118bfe) (w 0x32a4010400d83f2 0xe40da8a088073 0x44010800d0092 0x2b5a006c00102e6))) (q (q (w 0x2a842a48071160e 0x6d400a890f1222 0x165c02a80bb0072 0x5cc0348011001a) (w 0x16c01f80170002 0x561378974801b 0x1a32005c09d0015 0xaac335824702ba)) (q (w 0x1c742a48787042e 0x38441ea817f15ae 0x21c02a805912ce 0x17cc04589931136) (w 0x5cc00589570c1a 0x42f68d2f0dba 0x255c30682448017 0x34bc00580111242))))) (q (q (q (q (w 0x400a800d0bda 0x16c01f81730042 0x326415c8bf68017 0xecc378874318f2) (w 0x2672006c39b0266 0x46005805b005e 0xea420f86a501c9 0x8400880031a8e)) (q (w 0x2c02d899d0002 0x461a580a88017 0x1e200ac05b00c1 0x5e36e8185149e) (w 0x386c10382ad059d 0x3344346800700fa 0x8f404180991452 0x255c15584e100ba))) (q (q (w 0x12240898217042a 0x91449086dd0196 0x4005851302e6 0x5a00ac01500b6) (w 0x794490401783ee 0x20bc0b0839b1a4a 0x12240ef82051136 0x144c00086dd0196)) (q (w 0x16c42a800b002a 0x5cc10780148073 0x1254005403f8072 0x262024c03900b6) (w 0x2c289823d1c36 0x15602d80010092 0x66c1308c8d0af5 0x11340f34059874e)))) (q (q (q (w 0x2b2c5de8bd50122 0x7f417980b117be 0xe9c00b819b09ce 0x3094112854e80bb) (w 0xe443a1897d15f2 0x18ec54b819880c7 0x11546d7806280d3 0x18e010860d0016)) (q (w 0x25447586eb001d 0x16346cb84bd07a2 0x1a44be870900c6 0x20bc17280590722) (w 0x5c158887900ba 0x144c36e80cb042e 0x5cc4a189990016 0xfc000804903a2))) (q (q (w 0x255c03880210c1a 0x5401c805b00aa 0x3e005805b07fe 0x4ba00ac0010bfe) (w 0x144c00a81ef003a 0x400786ab0016 0x8608981ec802f 0x12b4016804d040d)) (q (w 0x12c1f480b70b32 0x142c288864d0d0e 0x6242e385bd13be 0x284358820d017e) (w 0x1b7c2b282150fd2 0x5cc000800f002a 0x8407b4017802e 0x144c0008017002a))))))) (q (q (q (q (q (q (w 0x6d400740158016 0x16c4ce400f802a 0x5e00e8015801e 0x10543af880709d1) (w 0x28409e8397065e 0x142448f823b1ad2 0x6d401781891a9e 0x1b6c45f85650472)) (q (w 0x5400189910016 0x3c00b88530002 0x332005c00f0dfa 0xc62007c00101ba) (w 0x5ac0824015846e 0x27f400540178002 0x262c352819e8043 0x2fbc00b8021125a))) (q (q (w 0x3e007800b002a 0x16a411a811302bd 0x7bc0378100802f 0x5c018869f10f2) (w 0x42d4802101b6 0x5e0058bef0736 0x244c11a816b1221 0xc640078001002e)) (q (w 0x252200bc319046e 0x2d4002402d8226 0x8d4496899303de 0x1db43f1883f0002) (w 0x1da409f8bef0042 0x2c1cd82e70776 0x80418c8001005a 0xeec3b389e306d6)))) (q (q (q (w 0x3c00b801505ce 0x89c002c00b0736 0x562058218801f 0x1c6c5e282490295) (w 0x15b408a81c91aca 0x36c00a886b030a 0x7ec11b8bef0042 0x2c33a80010b52)) (q (w 0x211c07d8830802f 0x3a200bc001002e 0xac0e78187034a 0x33c05c869b004e) (w 0x105c60b81190662 0x8406d811b04a2 0x8dc0aa821917de 0x165c00585a903f6))) (q (q (w 0x5c01683190002 0x13aa00bc00f0002 0x1d44f381cf08f6 0x15b408a81c30b7e) (w 0x1ec0fd81550432 0x244c41e88610b2e 0x2c33a8001002e 0x6ca002c00f000a)) (q (w 0xad200ac001002a 0x5e0fd8565023a 0x2fbc01080150199 0xc64007800b046e) (w 0x400d802c802b 0x2e460a81868037 0x2ebc03f802b0d36 0x105c08c80cf182e))))) (q (q (q (q (w 0x264c008811b06c6 0x8645f780210036 0x2c0fd823702aa 0x401685970352) (w 0x1400780150632 0x1618c81610402 0x3e48b80211305 0xba008c01d0009)) (q (w 0x2c008883d022e 0x140da80050006 0x406e892c800b 0x253400c892c8023) (w 0x19d448b80111282 0x46002869f0016 0xe5c00582e71431 0x199c008800b17de))) (q (q (w 0x406e8ca88023 0x355200ac0111316 0x28402086c90b72 0x2e6423080531462) (w 0xb4c6548c570aca 0x20bc1db8ac906de 0xe5c4c580010c32 0x13e400cc9210016)) (q (w 0x6e49083970016 0x6600880150031 0x21c03280511135 0x32a449081730002) (w 0x264c00c876713c6 0x262c00280150036 0x1d8c4b340118022 0x102c1f18212802b)))) (q (q (q (w 0x50429684d7008a 0x2c33a810f1aae 0x660b380010b2e 0x91457184350075) (w 0x44002800b0002 0x24b406e83928037 0x6c3b587ed1a42 0x61a00dc00b0002)) (q (w 0x504022802b0052 0x165c0cd8d570032 0x2bb402140198002 0x1cec07e80f30e3e) (w 0x1c453d83d514e6 0x259c119801912ae 0xdbc1c5801f190a 0x2b8c5e783bb1136))) (q (q (w 0x2c1228bef05ce 0x440cd8323000a 0x400d89431316 0x94c4f482c88033) (w 0x2c33a8169194a 0x20ba00ec0010336 0x61c101821b05d2 0x42b680470492)) (q (w 0x32013c00b17de 0x41c095812d190e 0x614013400d80d6 0x34201852c804f) (w 0xba4083821f0256 0x3600582e7189a 0x1a5c0df83371df9 0x124401b8527030e)))))) (q (q (q (q (q (w 0x11140e681b7035e 0x2c33a8081166e 0x11457d80250336 0xa60008b33003a) (w 0x3844014800d105d 0x264c00e8045004e 0x51c0cd8173037a 0x2af44f189430646)) (q (w 0x30a459980dd12ce 0x2fbc3b38a5f1316 0x643b589c3048a 0x4400d800b000a) (w 0x165c06f400d8002 0x297c614800d1136 0x641228bef0ece 0x2c008801b0002))) (q (q (w 0x72c5cc86f2801b 0x2c33a800109de 0x17d40718afc803b 0x744b383b907aa) (w 0x764ab898b1326 0x7c0bf80f312cd 0x6f43a6889b176a 0x64c31d801d0cb2)) (q (w 0x344ab807114f6 0x9145f782e7189a 0x2aac55e89c30fc6 0x1d9c3b5876d13c6) (w 0x6c4c589430032 0x51c002800b0002 0x67a002c0110646 0x3635289110042)))) (q (q (q (w 0x17b41d4800f01ba 0x19d40178d47036a 0x435580030016 0x2c4148916801f) (w 0x1600780048023 0x144b5826f0ca5 0x144c34f806c800b 0x42007c6ab000a)) (q (w 0x46007898b0006 0x66007802f00c1 0xbac5ed8033105d 0x12340bc8b590e2e) (w 0x266404786150cba 0x8b443c813d072e 0x20c01e800b0cea 0x144c490811312ae))) (q (q (w 0x6e000800f000a 0x128c02582c30011 0x103c0a884491492 0x1c00586750502) (w 0x6c1fe400980fa 0x20c0048993013e 0x2484089813d12ae 0x3c0028513005e)) (q (w 0x6400085650016 0x21043b38cf08013 0x44c0f780171136 0x14289892110aa) (w 0x241738001001e 0x17c00540178016 0x15a00bc009002e 0x12b4738825702de))))) (q (q (q (q (w 0x6bc21c844104fe 0xf8435885c90b7a 0x2846678299004a 0x1b6c0c480530472) (w 0x19d41078003117e 0x159400285130016 0x5c0b980090002 0xc00780148007)) (q (w 0x181c0064009805e 0x2c00180090022 0x260b08003801e 0x8a006c2450005) (w 0x39c401281af07c2 0x144c00586750472 0x460008565000a 0x1f9c3e587211891))) (q (q (w 0x12c426b87a70096 0x5600586590002 0x20c2df8eed091d 0x6f401d867505ea) (w 0xc005800d1326 0x42b28009009e 0x14007810312ce 0x138c7648014802f)) (q (w 0x6f401d8d01002e 0x2c0068bef1326 0x1594004804f0006 0x3c08189670002) (w 0x9341334015800a 0x50c15786b51d32 0x5e0cd81950312 0x1b240df824d0671)))) (q (q (q (w 0xc0cd801713ba 0x5e00080830aca 0x61c3f380ed04d5 0x1af42e482a70c66) (w 0xc0cd86750c82 0x1ca00cc00b05ce 0x28c00c80170716 0x9e4417848f07c2)) (q (w 0xb9c00a81fd0b76 0x58c32c8007045a 0x6f401d80110106 0x2402780031326) (w 0x2c33a800d05ea 0x3c002810312ce 0x365428f40118002 0x2af40e98c4d0322))) (q (q (w 0x1d9c3b587271366 0x4dc2158ae30cbe 0xb9c002858f0736 0x31240c340158016) (w 0x2af44e182e90436 0x6fc1dd806b0ed6 0x2f34740838b105e 0x5401d8163089a)) (q (w 0x21e401e80110b9e 0x19d420f822d0106 0x13c001898b0336 0x1408189670012) (w 0x2fbc000800f05ce 0x3a8a008c00b001a 0x93c3c687710c8a 0xfd42c487d10026)))))))) (q (q (q (w 0x266432c8a931c72 0x255c5af898b1286 0x4400682e717de 0x4e002800f0016) (w 0x5600281370451 0x1b244e18a3101cd 0xeec34886970ed6 0x3a041c581bf187e)) (q (w 0x1c0b18253089a 0x15940cd800b0cea 0x20ba003c0030002 0x12c1b78109010a) (w 0xd43e583e7030e 0x14c5f7819b00ce 0xc00a803b000e 0x255c03880131326))) (q (w 0xb9c008867505e2 0x24027800d0016 0x40c4b380010aca 0xc0da800f000a) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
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
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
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
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  intro h16 h28 h32 h44 h58 h63 h64 h92 h108 h114 h123 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2695528 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3883,(R u1 Z3 1),(R u1 Z3 1)⟩,Z816,Z1788,Z2657⟩,⟨⟨Z180,Z3964,Z180,Z180⟩,(R u85 Z1061 85),(R u101 Z1938 101),(R Z2885 u64 64)⟩,⟨⟨Z478,Z4043,Z478,Z478⟩,(R Z1233 u96 96),(R u58 Z2137 58),Z3341⟩,⟨⟨(R u92 Z594 92),Z4138,(R u92 Z594 92),(R u92 Z594 92)⟩,(R u126 Z1536 126),Z2389,Z3652⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3908,(R u1 Z40 1),(R u1 Z40 1)⟩,Z897,Z1824,Z2683⟩,⟨⟨(R Z294 u69 69),Z3983,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u85 Z1106 85),(R u101 Z1986 101),(R u58 (R u57 Z2949 57) 58)⟩,⟨⟨Z503,Z4062,Z503,Z503⟩,(R Z1339 u122 122),Z2207,Z3439⟩,⟨(R Z666 u69 69),(R u63 Z1571 63),(R Z2431 u127 127),Z3715⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3927,(R u1 Z102 1),(R u1 Z102 1)⟩,Z956,Z1860,Z2753⟩,⟨⟨(R Z377 u16 16),(R Z4002 u114 114),(R Z377 u16 16),(R Z377 u16 16)⟩,(R u85 Z1157 85),Z2028,(R u126 Z3204 126)⟩,⟨⟨Z528,Z4096,Z528,Z528⟩,(R u92 Z1428 92),(R u101 Z2317 101),Z3519⟩,⟨Z709,(R u37 (R u1 Z1666 1) 37),(R Z2484 u108 108),Z3763⟩⟩,⟨⟨⟨Z151,Z3945,Z151,Z151⟩,Z995,(R u101 Z1901 101),(R u63 Z2815 63)⟩,⟨⟨(R u65 Z440 65),Z4024,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u32 Z1196 32),Z2054,(R (R Z3315 u96 96) u127 127)⟩,⟨⟨Z554,Z4118,Z554,Z554⟩,(R (R Z1470 u25 25) u61 61),(R u126 Z2365 126),Z3591⟩,⟨Z757,Z1749,Z2639,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3895,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z826 u96 96),Z1798,Z2661⟩,⟨⟨Z185,Z3969,Z185,Z185⟩,(R u85 Z1066 85),Z1958,Z2906⟩,⟨⟨Z488,Z4047,Z488,Z488⟩,(R u121 Z1271 121),(R (R Z2164 u108 108) u122 122),Z3388⟩,⟨⟨(R u92 Z603 92),(R Z4144 u114 114),(R u92 Z603 92),(R u92 Z603 92)⟩,(R Z1547 u96 96),(R u63 Z2394 63),Z3658⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3912,(R u65 Z63 65),(R u65 Z63 65)⟩,Z906,Z1837,Z2693⟩,⟨⟨(R Z323 u5 5),Z3990,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1110 85),(R u101 Z1997 101),(R u58 (R u57 Z2956 57) 58)⟩,⟨⟨Z507,Z4082,Z507,Z507⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R Z2219 u108 108) u123 123),Z3467⟩,⟨Z671,(R (R Z1601 u96 96) u127 127),Z2435,Z3722⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3931,(R u65 Z116 65),(R u65 Z116 65)⟩,Z971,(R Z1869 u108 108),(R Z2777 u62 62)⟩,⟨⟨Z400,Z4007,Z400,Z400⟩,(R u85 Z1168 85),Z2034,(R u126 (R Z3209 u122 122) 126)⟩,⟨⟨Z538,Z4104,Z538,Z538⟩,(R u92 Z1435 92),Z2329,Z3525⟩,⟨Z720,(R u101 (R u65 Z1703 65) 101),(R Z2537 u114 114),Z3784⟩⟩,⟨⟨⟨Z157,Z3950,Z157,Z157⟩,(R Z1011 u28 28),(R u37 Z1907 37),Z2838⟩,⟨⟨(R u65 Z450 65),Z4028,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1201,Z2058,Z3320⟩,⟨⟨Z558,Z4124,Z558,Z558⟩,(R u85 Z1490 85),(R u126 Z2369 126),Z3615⟩,⟨Z771,(R Z1761 u114 114),(R Z2645 u123 123),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3899,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 (R u1 Z842 1) 21),Z1808,Z2665⟩,⟨⟨Z191,(R Z3973 u114 114),Z191,Z191⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1962 37),(R u121 Z2939 121)⟩,⟨⟨Z495,Z4054,Z495,Z495⟩,Z1288,(R (R Z2169 u108 108) u122 122),Z3417⟩,⟨⟨Z619,Z4150,Z619,Z619⟩,(R u63 (R u32 Z1557 32) 63),Z2409,Z3665⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3918,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z932 u114 114),(R Z1842 u44 44),(R Z2699 u114 114)⟩,⟨⟨Z334,Z3994,Z334,Z334⟩,Z1129,Z2011,(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨Z516,Z4086,Z516,Z516⟩,(R (R Z1367 u25 25) u59 59),(R u37 Z2278 37),Z3506⟩,⟨Z688,(R u32 Z1608 32),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3746⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3935,(R u65 Z128 65),(R u65 Z128 65)⟩,Z981,(R u101 Z1889 101),Z2795⟩,⟨⟨Z404,Z4011,Z404,Z404⟩,Z1180,Z2045,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z543,Z4108,Z543,Z543⟩,(R (R u92 Z1442 92) u96 96),Z2342,Z3569⟩,⟨Z724,Z1724,Z2613,Z3792⟩⟩,⟨⟨⟨Z161,Z3954,Z161,Z161⟩,(R u92 Z1017 92),(R u37 Z1913 37),(R Z2856 u127 127)⟩,⟨⟨Z462,Z4034,Z462,Z462⟩,Z1215,(R u121 Z2096 121),Z3325⟩,⟨⟨Z563,Z4128,Z563,Z563⟩,(R u32 Z1501 32),Z2373,Z3619⟩,⟨Z776,Z1770,Z2649,Z3862⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3904,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 (R u65 Z875 65) 85),Z1813,Z2679⟩,⟨⟨Z284,Z3977,Z284,Z284⟩,(R u21 Z1081 21),(R u37 Z1972 37),(R u121 Z2943 121)⟩,⟨⟨Z499,Z4058,Z499,Z499⟩,(R u92 Z1317 92),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3433⟩,⟨⟨Z647,Z4156,Z647,Z647⟩,(R u63 (R u32 Z1562 32) 63),Z2417,Z3677⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3922,(R u65 Z71 65),(R u65 Z71 65)⟩,Z944,Z1847,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R Z349 u69 69),Z3998,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1142 21),Z2022,(R u126 Z3188 126)⟩,⟨⟨Z520,Z4090,Z520,Z520⟩,(R Z1393 u123 123),(R u101 Z2310 101),Z3512⟩,⟨Z698,(R (R u32 (R Z1630 u16 16) 32) u64 64),Z2471,Z3759⟩⟩,⟨⟨⟨Z141,Z3941,Z141,Z141⟩,Z985,(R u101 Z1894 101),(R u63 Z2811 63)⟩,⟨⟨(R u1 Z411 1),Z4020,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u32 Z1190 32),Z2050,(R u126 Z3301 126)⟩,⟨⟨Z547,Z4114,Z547,Z547⟩,Z1447,(R u126 Z2358 126),Z3575⟩,⟨Z751,Z1728,Z2623,Z3823⟩⟩,⟨⟨⟨Z174,Z3958,Z174,Z174⟩,Z1038,(R u101 Z1934 101),Z2878⟩,⟨⟨Z472,Z4039,Z472,Z472⟩,Z1224,(R u121 Z2109 121),Z3333⟩,⟨⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z4134,(R (R (R Z588 u16 16) u28 28) u44 44),(R (R (R Z588 u16 16) u28 28) u44 44)⟩,(R u32 Z1514 32),(R u63 Z2385 63),Z3644⟩,⟨Z808,Z1775,Z2653,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3884,(R u1 Z9 1),(R u1 Z9 1)⟩,Z818,Z1791,Z2658⟩,⟨⟨Z182,Z3965,Z182,Z182⟩,(R u85 Z1062 85),(R u101 Z1940 101),Z2886⟩,⟨⟨Z480,Z4044,Z480,Z480⟩,(R Z1234 u96 96),(R (R Z2139 u41 41) u44 44),Z3351⟩,⟨⟨(R u92 Z597 92),(R Z4141 u114 114),(R u92 Z597 92),(R u92 Z597 92)⟩,(R u126 Z1544 126),(R u63 Z2390 63),Z3653⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3909,(R u1 Z43 1),(R u1 Z43 1)⟩,Z898,Z1825,Z2690⟩,⟨⟨(R Z295 u69 69),Z3984,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u85 Z1107 85),(R u101 Z1987 101),(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨Z504,Z4079,Z504,Z504⟩,Z1341,Z2211,Z3452⟩,⟨(R Z668 u69 69),(R u63 Z1572 63),(R Z2432 u127 127),Z3716⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3928,(R u1 Z103 1),(R u1 Z103 1)⟩,Z959,(R Z1865 u108 108),Z2765⟩,⟨⟨(R Z378 u16 16),Z4003,(R Z378 u16 16),(R Z378 u16 16)⟩,(R u85 Z1159 85),Z2029,(R u126 (R Z3205 u122 122) 126)⟩,⟨⟨Z529,Z4097,Z529,Z529⟩,(R u92 Z1429 92),(R u101 Z2320 101),Z3521⟩,⟨Z711,(R u37 (R u1 Z1672 1) 37),Z2485,Z3764⟩⟩,⟨⟨⟨Z152,Z3947,Z152,Z152⟩,Z996,(R u101 (R Z1904 u69 69) 101),(R u63 Z2823 63)⟩,⟨⟨(R u65 Z441 65),Z4025,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u32 Z1197 32),Z2055,Z3317⟩,⟨⟨Z555,Z4119,Z555,Z555⟩,(R u85 Z1475 85),Z2366,Z3602⟩,⟨Z760,Z1751,(R Z2641 u123 123),Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3896,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z829 u96 96),Z1799,Z2662⟩,⟨⟨Z186,Z3970,Z186,Z186⟩,(R u85 Z1068 85),(R u37 Z1959 37),Z2909⟩,⟨⟨Z489,Z4051,Z489,Z489⟩,(R u121 Z1274 121),(R (R Z2166 u108 108) u122 122),Z3395⟩,⟨⟨(R u92 Z608 92),(R Z4145 u114 114),(R u92 Z608 92),(R u92 Z608 92)⟩,Z1553,(R u63 Z2398 63),Z3660⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3913,(R u65 Z64 65),(R u65 Z64 65)⟩,Z908,(R Z1839 u44 44),(R Z2695 u114 114)⟩,⟨⟨(R Z326 u5 5),Z3991,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u85 Z1111 85),(R u101 Z1998 101),Z3052⟩,⟨⟨Z512,Z4083,Z512,Z512⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R Z2220 u108 108) u123 123),Z3488⟩,⟨Z677,(R (R Z1602 u96 96) u127 127),Z2437,Z3724⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3932 u114 114),(R u65 Z117 65),(R u65 Z117 65)⟩,Z972,(R Z1870 u108 108),(R Z2778 u62 62)⟩,⟨⟨Z401,Z4008,Z401,Z401⟩,(R u85 Z1169 85),Z2042,(R u126 (R Z3210 u122 122) 126)⟩,⟨⟨Z539,Z4105,Z539,Z539⟩,(R u92 Z1436 92),Z2330,Z3545⟩,⟨Z721,(R u101 (R u65 Z1704 65) 101),Z2560,Z3787⟩⟩,⟨⟨⟨Z158,Z3951,Z158,Z158⟩,(R Z1013 u28 28),(R u37 Z1908 37),Z2839⟩,⟨⟨Z455,Z4029,Z455,Z455⟩,(R u32 Z1202 32),Z2060,Z3321⟩,⟨⟨Z559,(R Z4125 u114 114),Z559,Z559⟩,(R u85 Z1493 85),Z2370,Z3616⟩,⟨Z772,(R Z1762 u114 114),(R Z2646 u123 123),Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3900,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 (R u65 Z862 65) 85),Z1809,Z2666⟩,⟨⟨Z247,Z3974,Z247,Z247⟩,Z1076,(R u37 Z1969 37),(R u121 Z2940 121)⟩,⟨⟨Z496,Z4055,Z496,Z496⟩,Z1305,Z2170,Z3424⟩,⟨⟨Z621,Z4151,Z621,Z621⟩,(R u32 Z1558 32),Z2412,Z3666⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3919,(R u65 Z68 65),(R u65 Z68 65)⟩,Z936,(R Z1843 u44 44),Z2700⟩,⟨⟨Z335,Z3995,Z335,Z335⟩,(R u21 Z1130 21),Z2016,(R u126 (R u121 Z3137 121) 126)⟩,⟨⟨Z517,(R Z4087 u114 114),Z517,Z517⟩,(R u92 Z1369 92),(R u37 Z2285 37),Z3508⟩,⟨Z690,(R u32 (R (R Z1627 u16 16) u28 28) 32),(R (R Z2459 u16 16) u64 64),Z3747⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3936,(R u65 Z129 65),(R u65 Z129 65)⟩,Z982,(R u101 Z1890 101),(R u126 Z2799 126)⟩,⟨⟨Z405,Z4012,Z405,Z405⟩,Z1182,Z2046,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z544,Z4109,Z544,Z544⟩,(R (R u92 Z1443 92) u96 96),Z2344,Z3570⟩,⟨(R Z747 u16 16),Z1725,(R (R Z2615 u49 49) u59 59),Z3816⟩⟩,⟨⟨⟨Z164,Z3955,Z164,Z164⟩,(R u92 Z1020 92),Z1931,(R Z2858 u127 127)⟩,⟨⟨Z463,Z4036,Z463,Z463⟩,Z1218,(R u121 Z2100 121),Z3327⟩,⟨⟨Z565,Z4129,Z565,Z565⟩,(R u32 Z1503 32),(R u126 Z2374 126),Z3620⟩,⟨Z804,Z1771,Z2650,Z3863⟩⟩⟩,⟨⟨⟨⟨Z35,Z3905,Z35,Z35⟩,Z883,Z1814,Z2680⟩,⟨⟨Z286,Z3978,Z286,Z286⟩,(R u21 Z1085 21),(R u37 Z1973 37),(R u121 Z2944 121)⟩,⟨⟨Z500,Z4059,Z500,Z500⟩,(R u92 Z1325 92),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3434⟩,⟨⟨Z648,Z4157,Z648,Z648⟩,(R u63 (R u32 Z1563 32) 63),Z2421,Z3680⟩⟩,⟨⟨⟨Z87,Z3923,Z87,Z87⟩,Z945,Z1848,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R Z352 u69 69),Z3999,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u21 Z1143 21),Z2023,(R u126 Z3192 126)⟩,⟨⟨Z521,Z4092,Z521,Z521⟩,(R u92 Z1422 92),(R u101 Z2311 101),Z3514⟩,⟨Z700,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),Z2481,Z3760⟩⟩,⟨⟨⟨Z146,Z3942,Z146,Z146⟩,Z986,(R u101 Z1895 101),Z2812⟩,⟨⟨(R u1 Z417 1),Z4021,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u32 Z1191 32),Z2051,(R u126 Z3302 126)⟩,⟨⟨Z548,Z4115,Z548,Z548⟩,(R u21 Z1449 21),Z2359,Z3577⟩,⟨Z753,Z1732,Z2626,Z3824⟩⟩,⟨⟨⟨Z176,Z3961,Z176,Z176⟩,(R u21 Z1044 21),(R u101 Z1935 101),(R Z2880 u64 64)⟩,⟨⟨Z473,Z4040,Z473,Z473⟩,Z1227,Z2117,Z3335⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4135,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1517,Z2386,Z3645⟩,⟨Z810,Z1782,Z2654,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3885,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z821,Z1796,Z2659⟩,⟨⟨Z183,Z3967,Z183,Z183⟩,(R u85 Z1064 85),(R u101 Z1941 101),Z2897⟩,⟨⟨Z484,Z4045,Z484,Z484⟩,(R u121 Z1265 121),Z2148,Z3372⟩,⟨⟨(R u92 Z599 92),(R Z4142 u114 114),(R u92 Z599 92),(R u92 Z599 92)⟩,(R u126 Z1545 126),Z2391,Z3654⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3910 u114 114),(R u1 Z44 1),(R u1 Z44 1)⟩,Z899,Z1828,Z2691⟩,⟨⟨(R Z298 u69 69),Z3985,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1108 85),(R u101 Z1995 101),(R u58 (R u57 Z2954 57) 58)⟩,⟨⟨Z505,Z4080,Z505,Z505⟩,Z1358,Z2214,Z3458⟩,⟨(R Z669 u69 69),Z1591,(R Z2433 u127 127),Z3719⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3929,(R u1 Z104 1),(R u1 Z104 1)⟩,Z962,(R Z1866 u108 108),Z2766⟩,⟨⟨(R Z379 u16 16),Z4004,(R Z379 u16 16),(R Z379 u16 16)⟩,(R u85 Z1166 85),Z2030,(R u126 (R Z3206 u122 122) 126)⟩,⟨⟨Z531,Z4098,Z531,Z531⟩,(R u92 Z1430 92),(R u101 Z2322 101),Z3522⟩,⟨Z715,(R u101 (R u65 Z1692 65) 101),(R Z2486 u108 108),Z3776⟩⟩,⟨⟨⟨Z155,Z3948,Z155,Z155⟩,Z1001,Z1905,(R u63 Z2824 63)⟩,⟨⟨(R u65 Z443 65),(R Z4026 u114 114),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u32 Z1199 32),Z2056,Z3318⟩,⟨⟨Z556,Z4120,Z556,Z556⟩,(R u85 Z1481 85),(R u126 Z2367 126),Z3613⟩,⟨Z761,Z1753,(R Z2642 u123 123),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3897,(R u65 Z23 65),(R u65 Z23 65)⟩,Z830,Z1800,Z2663⟩,⟨⟨Z187,Z3971,Z187,Z187⟩,(R u85 Z1069 85),(R u37 Z1960 37),Z2910⟩,⟨⟨Z491,Z4052,Z491,Z491⟩,(R u121 Z1277 121),(R (R Z2167 u108 108) u122 122),Z3399⟩,⟨⟨(R Z613 u108 108),Z4148,(R Z613 u108 108),(R Z613 u108 108)⟩,(R u32 Z1554 32),(R u63 Z2399 63),Z3661⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3914,(R u65 Z65 65),(R u65 Z65 65)⟩,Z926,(R Z1840 u44 44),(R Z2696 u114 114)⟩,⟨⟨Z331,Z3992,Z331,Z331⟩,(R u85 Z1112 85),(R u101 Z1999 101),(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64)⟩,⟨⟨Z513,Z4084,Z513,Z513⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R Z2221 u108 108) u123 123),Z3500⟩,⟨Z678,(R (R Z1603 u96 96) u127 127),(R (R Z2456 u44 44) u64 64),Z3733⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3933,(R u65 Z118 65),(R u65 Z118 65)⟩,Z979,(R u37 Z1873 37),(R u126 Z2793 126)⟩,⟨⟨Z402,Z4009,Z402,Z402⟩,(R u85 Z1170 85),Z2043,(R u63 Z3231 63)⟩,⟨⟨Z541,(R Z4106 u114 114),Z541,Z541⟩,(R u92 Z1440 92),Z2333,Z3546⟩,⟨Z722,Z1712,(R Z2564 u49 49),Z3789⟩⟩,⟨⟨⟨Z159,Z3952,Z159,Z159⟩,(R Z1014 u28 28),(R u37 Z1910 37),Z2842⟩,⟨⟨Z459,Z4030,Z459,Z459⟩,Z1205,Z2061,Z3322⟩,⟨⟨Z560,Z4126,Z560,Z560⟩,Z1496,(R u126 Z2371 126),Z3617⟩,⟨Z773,(R Z1763 u114 114),Z2647,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3901,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 (R u65 Z868 65) 85),Z1810,Z2667⟩,⟨⟨Z262,Z3975,Z262,Z262⟩,(R u21 Z1077 21),(R u37 Z1970 37),(R u121 Z2941 121)⟩,⟨⟨Z497,Z4056,Z497,Z497⟩,(R (R Z1309 u25 25) u28 28),Z2188,Z3427⟩,⟨⟨Z625,Z4154,Z625,Z625⟩,(R u32 Z1559 32),Z2413,Z3668⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3920,(R u65 Z69 65),(R u65 Z69 65)⟩,Z941,(R Z1844 u44 44),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z343,Z3996,Z343,Z343⟩,(R u21 Z1131 21),Z2017,(R u126 (R u121 Z3138 121) 126)⟩,⟨⟨Z518,(R Z4088 u114 114),Z518,Z518⟩,(R u92 Z1372 92),(R (R Z2299 u41 41) u61 61),Z3509⟩,⟨(R Z692 u16 16),(R (R u32 (R Z1628 u28 28) 32) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3756⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3937,(R u65 Z130 65),(R u65 Z130 65)⟩,Z983,(R u101 Z1891 101),(R Z2802 u114 114)⟩,⟨⟨Z406,Z4017,Z406,Z406⟩,(R u32 Z1187 32),Z2047,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨Z545,Z4110,Z545,Z545⟩,(R (R u92 Z1445 92) u96 96),(R Z2354 u62 62),Z3572⟩,⟨(R Z748 u16 16),Z1726,(R (R Z2616 u49 49) u59 59),Z3817⟩⟩,⟨⟨⟨Z172,Z3956,Z172,Z172⟩,(R u92 Z1023 92),(R u101 Z1932 101),Z2859⟩,⟨⟨Z470,Z4037,Z470,Z470⟩,Z1220,(R u121 Z2102 121),Z3328⟩,⟨⟨Z567,Z4130,Z567,Z567⟩,(R u32 Z1511 32),(R u126 Z2375 126),Z3632⟩,⟨Z805,Z1773,Z2651,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3906,(R u1 Z37 1),(R u1 Z37 1)⟩,Z894,Z1817,Z2681⟩,⟨⟨Z287,Z3981,Z287,Z287⟩,(R u85 Z1104 85),Z1983,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z501,Z4060,Z501,Z501⟩,(R u92 Z1326 92),(R (R Z2195 u44 44) u59 59),Z3436⟩,⟨⟨Z651,Z4162,Z651,Z651⟩,(R u63 Z1566 63),Z2426,Z3689⟩⟩,⟨⟨⟨Z88,Z3924,Z88,Z88⟩,Z946,Z1850,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z353,Z4000,Z353,Z353⟩,(R u21 Z1144 21),Z2024,(R u126 Z3199 126)⟩,⟨⟨Z522,Z4093,Z522,Z522⟩,(R u92 Z1423 92),(R u101 Z2313 101),Z3515⟩,⟨Z702,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R Z2482 u108 108),Z3761⟩⟩,⟨⟨⟨Z149,Z3943,Z149,Z149⟩,Z989,(R u101 Z1896 101),Z2813⟩,⟨⟨(R u65 Z434 65),Z4022,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u32 Z1193 32),Z2052,(R u126 Z3304 126)⟩,⟨⟨Z550,(R Z4116 u114 114),Z550,Z550⟩,(R u21 Z1455 21),(R u126 Z2361 126),Z3578⟩,⟨Z755,Z1734,Z2630,Z3825⟩⟩,⟨⟨⟨Z177,Z3962,Z177,Z177⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1936 101),(R Z2881 u64 64)⟩,⟨⟨Z474,Z4041,Z474,Z474⟩,(R Z1229 u96 96),Z2135,Z3337⟩,⟨⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z4136,(R (R (R Z590 u16 16) u28 28) u44 44),(R (R (R Z590 u16 16) u28 28) u44 44)⟩,(R Z1525 u62 62),Z2387,Z3649⟩,⟨Z812,Z1785,Z2655,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3886,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z824 u96 96),Z1797,Z2660⟩,⟨⟨Z184,Z3968,Z184,Z184⟩,(R u85 Z1065 85),Z1957,Z2898⟩,⟨⟨Z486,Z4046,Z486,Z486⟩,(R u121 Z1268 121),Z2161,Z3384⟩,⟨⟨Z602,(R Z4143 u114 114),Z602,Z602⟩,(R u126 Z1546 126),(R u63 Z2392 63),Z3656⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3911,(R u65 Z62 65),(R u65 Z62 65)⟩,Z901,Z1830,Z2692⟩,⟨⟨Z300,Z3986,Z300,Z300⟩,(R u85 Z1109 85),(R u101 Z1996 101),(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨Z506,Z4081,Z506,Z506⟩,(R (R Z1362 u25 25) u28 28),(R (R Z2217 u108 108) u123 123),Z3460⟩,⟨(R Z670 u69 69),Z1596,(R Z2434 u127 127),Z3721⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3930,(R u65 Z115 65),(R u65 Z115 65)⟩,Z969,(R Z1868 u108 108),Z2769⟩,⟨⟨Z396,Z4006,Z396,Z396⟩,(R u85 Z1167 85),Z2031,(R u126 (R Z3207 u122 122) 126)⟩,⟨⟨Z532,Z4103,Z532,Z532⟩,(R u92 Z1434 92),Z2325,Z3524⟩,⟨Z719,(R u101 (R u65 Z1698 65) 101),(R Z2487 u108 108),Z3783⟩⟩,⟨⟨⟨Z156,Z3949,Z156,Z156⟩,(R Z1010 u28 28),(R u37 Z1906 37),Z2829⟩,⟨⟨(R u65 Z446 65),Z4027,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u32 Z1200 32),Z2057,Z3319⟩,⟨⟨Z557,Z4121,Z557,Z557⟩,(R u85 Z1487 85),Z2368,Z3614⟩,⟨Z763,Z1756,(R Z2644 u123 123),Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3898,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 (R u1 Z836 1) 21),Z1801,Z2664⟩,⟨⟨Z188,Z3972,Z188,Z188⟩,(R u85 Z1073 85),(R u37 Z1961 37),Z2911⟩,⟨⟨Z492,Z4053,Z492,Z492⟩,Z1282,(R Z2168 u122 122),Z3412⟩,⟨⟨Z618,Z4149,Z618,Z618⟩,(R u32 Z1556 32),(R u63 Z2401 63),Z3663⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3915,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z931 u114 114),Z1841,(R Z2697 u114 114)⟩,⟨⟨Z332,Z3993,Z332,Z332⟩,Z1128,(R u101 Z2000 101),(R u92 Z3096 92)⟩,⟨⟨Z515,Z4085,Z515,Z515⟩,(R (R Z1366 u28 28) u59 59),(R Z2222 u123 123),Z3505⟩,⟨Z681,(R (R Z1604 u96 96) u127 127),(R (R Z2457 u16 16) u44 44),Z3742⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3934,(R u65 Z127 65),(R u65 Z127 65)⟩,Z980,(R u37 (R Z1888 u5 5) 37),(R u126 Z2794 126)⟩,⟨⟨Z403,Z4010,Z403,Z403⟩,(R u85 Z1171 85),Z2044,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z542,Z4107,Z542,Z542⟩,(R (R u92 Z1441 92) u96 96),Z2340,Z3564⟩,⟨Z723,Z1723,Z2594,Z3791⟩⟩,⟨⟨⟨Z160,(R Z3953 u114 114),Z160,Z160⟩,(R Z1015 u28 28),(R u37 Z1911 37),Z2851⟩,⟨⟨Z460,Z4031,Z460,Z460⟩,Z1214,(R u121 Z2093 121),Z3323⟩,⟨⟨Z561,Z4127,Z561,Z561⟩,Z1500,(R u126 Z2372 126),Z3618⟩,⟨Z775,Z1765,Z2648,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3902,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 (R u65 Z873 65) 85),Z1811,Z2678⟩,⟨⟨(R Z270 u5 5),Z3976,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1078 21),(R u37 Z1971 37),(R u121 Z2942 121)⟩,⟨⟨Z498,(R Z4057 u114 114),Z498,Z498⟩,(R u92 Z1315 92),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3432⟩,⟨⟨Z645,Z4155,Z645,Z645⟩,(R u63 (R u32 Z1560 32) 63),Z2415,Z3670⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3921,(R u65 Z70 65),(R u65 Z70 65)⟩,Z943,Z1845,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z346,Z3997,Z346,Z346⟩,(R u21 Z1133 21),Z2019,(R u126 Z3187 126)⟩,⟨⟨Z519,Z4089,Z519,Z519⟩,(R u92 Z1375 92),(R u101 Z2304 101),Z3510⟩,⟨(R Z694 u16 16),(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3758⟩⟩,⟨⟨⟨Z139,Z3940,Z139,Z139⟩,Z984,(R u101 Z1892 101),Z2806⟩,⟨⟨(R u1 Z408 1),Z4018,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1189,Z2048,(R u63 (R (R Z3237 u59 59) u61 61) 63)⟩,⟨⟨Z546,Z4111,Z546,Z546⟩,(R (R u92 Z1446 92) u96 96),Z2356,Z3574⟩,⟨(R Z749 u16 16),Z1727,(R (R Z2618 u49 49) u59 59),Z3821⟩⟩,⟨⟨⟨Z173,Z3957,Z173,Z173⟩,(R u92 Z1033 92),(R u101 Z1933 101),Z2869⟩,⟨⟨Z471,Z4038,Z471,Z471⟩,Z1221,(R u121 Z2106 121),Z3331⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R Z4133 u114 114),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,(R u32 Z1512 32),Z2382,Z3641⟩,⟨Z807,Z1774,Z2652,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3907,(R u1 Z38 1),(R u1 Z38 1)⟩,Z896,Z1818,Z2682⟩,⟨⟨Z288,Z3982,Z288,Z288⟩,(R u85 Z1105 85),(R u101 Z1985 101),(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨Z502,Z4061,Z502,Z502⟩,(R u92 Z1328 92),(R (R Z2196 u41 41) u59 59),Z3437⟩,⟨(R Z665 u69 69),(R u63 Z1569 63),(R Z2429 u127 127),Z3708⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3926,(R u1 Z90 1),(R u1 Z90 1)⟩,Z954,Z1856,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R Z375 u16 16),(R Z4001 u114 114),(R Z375 u16 16),(R Z375 u16 16)⟩,(R u85 Z1156 85),Z2025,(R u126 Z3200 126)⟩,⟨⟨Z524,Z4095,Z524,Z524⟩,(R u92 Z1424 92),(R u101 Z2316 101),Z3517⟩,⟨Z705,Z1659,(R Z2483 u108 108),Z3762⟩⟩,⟨⟨⟨Z150,Z3944,Z150,Z150⟩,Z990,(R u101 Z1898 101),(R u63 Z2814 63)⟩,⟨⟨(R u65 Z437 65),Z4023,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1195,Z2053,Z3307⟩,⟨⟨Z551,Z4117,Z551,Z551⟩,(R u21 Z1461 21),Z2362,Z3579⟩,⟨Z756,Z1737,Z2636,Z3826⟩⟩,⟨⟨⟨Z178,Z3963,Z178,Z178⟩,(R u85 Z1060 85),(R u101 Z1937 101),(R Z2884 u64 64)⟩,⟨⟨Z475,(R Z4042 u114 114),Z475,Z475⟩,(R Z1230 u96 96),(R u58 Z2136 58),Z3339⟩,⟨⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z4137,(R (R (R Z591 u16 16) u28 28) u44 44),(R (R (R Z591 u16 16) u28 28) u44 44)⟩,(R u126 Z1533 126),(R u63 Z2388 63),Z3651⟩,⟨Z814,Z1787,Z2656,Z3881⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
