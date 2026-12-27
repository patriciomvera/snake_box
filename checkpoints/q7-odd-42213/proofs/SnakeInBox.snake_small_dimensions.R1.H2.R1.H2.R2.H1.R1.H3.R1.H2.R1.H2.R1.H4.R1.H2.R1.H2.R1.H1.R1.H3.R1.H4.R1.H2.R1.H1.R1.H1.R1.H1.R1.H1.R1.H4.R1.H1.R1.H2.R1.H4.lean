import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s2611605 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 92368640737296) (lf 57349) (lf 57349)) (lf 106113677893785) (lf 4228243487) (lf 1843297)) (node (node (lf 84122371432581) (lf 12214255651) (lf 84122371432581) (lf 84122371432581)) (lf 3288670217) (lf 13356277897) (lf 7449927759)) (node (node (lf 86321931657363) (lf 14227767363) (lf 86321931657363) (lf 86321931657363)) (lf 35737416605737) (lf 15101206735) (lf 68727664902204)) (node (lf 87971199107220) (lf 8254890043) (lf 14698569883) (lf 3326251))) (node (node (node (lf 1335443) (lf 92369177608216) (lf 1335443) (lf 1335443)) (lf 811043) (lf 106115691323553) (lf 1153045214564843680)) (node (node (lf 918828892453732493) (lf 876579) (lf 918828892453732493) (lf 918828892453732493)) (lf 385059) (lf 1679555) (lf 140753462198448)) (node (node (lf 6641530511650192507012) (lf 126458065109076) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12953460905) (lf 5839167571) (lf 7449862207)) (node (lf 1286173) (lf 33539064504349) (lf 68725718556701) (lf 3195205))) (node (node (node (lf 13221601413) (lf 92369446043676) (lf 13221601413) (lf 13221601413)) (lf 99517413499013) (lf 1614019) (lf 56631493189671)) (node (node (lf 7674638247921714299016) (lf 15771959336) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 7315267629) (lf 7315496973) (lf 2056439)) (node (node (lf 47830836371475) (lf 16912449643) (lf 47830836371475) (lf 47830836371475)) (lf 1482805) (lf 414377900465750036) (lf 3293443)) (node (lf 18144022454295) (lf 139101174472891) (lf 139103322218653) (lf 3244381))) (node (node (node (lf 11208351879) (lf 12080021534) (lf 11208351879) (lf 11208351879)) (lf 127005875314855) (lf 1630279) (lf 1941739)) (node (node (lf 15944596496403) (lf 116560447045686) (lf 15944596496403) (lf 15944596496403)) (lf 3288719375) (lf 7449731143) (lf 16443416757)) (node (lf 819738705199775878) (lf 34638307680279) (lf 1108007568553951430) (lf 3326231)) (node (lf 53328528793625) (lf 9298023808194401632412) (lf 6510338127) (lf 3309933)))) (node (node (node (node (lf 286727) (lf 9664225296) (lf 286727) (lf 286727)) (lf 123708011454621) (lf 105565935583406) (lf 53332622835744)) (node (node (lf 11342520453) (lf 548899) (lf 11342520453) (lf 11342520453)) (lf 97318121824393) (lf 114362498449544) (lf 16040911023)) (node (node (lf 117108525670547) (lf 15033172035) (lf 117108525670547) (lf 117108525670547)) (lf 11215841098488869093392) (lf 14027448465) (lf 139105067180253)) (node (lf 1269787) (lf 12685107379) (lf 53332555817045) (lf 3309875))) (node (node (node (lf 1409359877) (lf 10201096216) (lf 1409359877) (lf 1409359877)) (lf 1859747) (lf 141300197728433) (lf 1892579)) (node (node (lf 113261375774854) (lf 16912449571) (lf 113261375774854) (lf 113261375774854)) (lf 1433773) (lf 1794255) (lf 140753327751344)) (node (node (lf 7822230220957885309060) (lf 123159664394326) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 1466419) (lf 5839151123) (lf 7382745150)) (node (lf 2213753419977885646860) (lf 68723839311925) (lf 105181121517887267174711324) (lf 3227975))) (node (node (node (lf 7231862348606289805445) (lf 10469531676) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 6641602578041397330052) (lf 1613893) (lf 1108016365720846502)) (node (node (lf 1543675923) (lf 12080144436) (lf 1543675923) (lf 1543675923)) (lf 11879686309) (lf 14832738501) (lf 2056419)) (node (lf 47832447049751) (lf 29140413874196) (lf 990909030104334484) (lf 3178761)) (node (lf 52231030448159) (lf 106115557138605) (lf 139103053652125) (lf 3211615))) (node (node (node (lf 1122313) (lf 1597470) (lf 1122313) (lf 1122313)) (lf 127005875298439) (lf 12027736546106338197510) (lf 1941613)) (node (node (lf 46732801122323) (lf 12214689846) (lf 46732801122323) (lf 46732801122323)) (lf 7449600047) (lf 14027448519) (lf 2056315)) (node (lf 963870385950048390) (lf 34088551759894) (lf 1108007568553853078) (lf 3293473)) (node (lf 18143888220177) (lf 35738356244511) (lf 52232909938719) (lf 3260783)))) (node (node (node (node (lf 9518817198302440767492) (lf 123154966773776) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 123708011454609) (lf 35738356260897) (lf 123710025113761)) (node (node (lf 11342651529) (lf 14227767331) (lf 11342651529) (lf 11342651529)) (lf 792726454291169416) (lf 630851) (lf 17248936173)) (node (node (lf 117108525703317) (lf 876611) (lf 117108525703317) (lf 117108525703317)) (lf 12953460911) (lf 15101206733) (lf 139104127525053)) (node (lf 120407060603027) (lf 16845889723) (lf 68725718605853) (lf 3277117))) (node (node (node (lf 2483200005) (lf 123155503644696) (lf 2483200005) (lf 2483200005)) (lf 29140078338053) (lf 9445602264933595480224) (lf 129757540286628)) (node (node (lf 44533509398537) (lf 105564391079976) (lf 44533509398537) (lf 44533509398537)) (lf 1532079) (lf 1053962173398220994) (lf 811059)) (node (node (lf 47830433718291) (lf 138552827412566) (lf 47830433718291) (lf 47830433718291)) (lf 3959873587) (lf 14295916691) (lf 17248821441)) (node (lf 121506840682651) (lf 33538661785629) (lf 139103053766869) (lf 3244363))) (node (node (node (lf 4764803079) (lf 123155772080156) (lf 4764803079) (lf 4764803079)) (lf 56628540153895) (lf 1679557) (lf 9076870067985174806694)) (node (node (lf 10403094675) (lf 123157382692916) (lf 10403094675) (lf 10403094675)) (lf 11611185293) (lf 15906480269) (lf 1859763)) (node (lf 84023517546408279781031942) (lf 134702322458773) (lf 1098999269653250196) (lf 3227925)) (node (lf 3468267126628559306774) (lf 139101174472877) (lf 9298154428528259072156) (lf 3228003))) (node (node (node (lf 22541666164741) (lf 15435874334) (lf 22541666164741) (lf 22541666164741)) (lf 1384489) (lf 15503909063) (lf 1941677)) (node (node (lf 29138736029701) (lf 13087801408) (lf 29138736029701) (lf 29138736029701)) (lf 12819226791) (lf 16040714439) (lf 1007707)) (node (lf 144128933447761928) (lf 855784546461073558) (lf 6376087635) (lf 3326245)) (node (lf 53328528777233) (lf 4362592311) (lf 6375989279) (lf 3252619)))) (node (node (node (node (lf 1597573) (lf 85772107743256) (lf 1597573) (lf 1597573)) (lf 1335331) (lf 35738289045536) (lf 1153045214564942032)) (node (node (lf 95118293082253) (lf 15033172003) (lf 95118293082253) (lf 95118293082253)) (lf 385069) (lf 745539) (lf 17248919761)) (node (node (lf 99516339626117) (lf 16912449603) (lf 99516339626117) (lf 99516339626117)) (lf 106114751766673) (lf 15101206673) (lf 9445872513899808129212)) (node (lf 119857237680274) (lf 1548349) (lf 68725987057741) (lf 3309887))) (node (node (node (lf 10000343173) (lf 138548666662936) (lf 10000343173) (lf 10000343173)) (lf 11611218085) (lf 565315) (lf 1892455)) (node (node (lf 114910844559501) (lf 117659019165736) (lf 114910844559501) (lf 114910844559501)) (lf 1053944579064430754) (lf 7315529805) (lf 2056437)) (node (node (lf 30238247673863) (lf 138553498501216) (lf 30238247673863) (lf 30238247673863)) (lf 12550840499) (lf 1744981) (lf 3195139)) (node (lf 8117288054694580748428) (lf 95509714830349899919622172) (lf 139103322218709) (lf 3178833))) (node (node (node (lf 10134560903) (lf 138548935098396) (lf 10134560903) (lf 10134560903)) (lf 100617059377319) (lf 1613957) (lf 893035)) (node (node (lf 14161207443) (lf 138550545711156) (lf 14161207443) (lf 14161207443)) (lf 8707709976289488437388) (lf 6376005711) (lf 16980549845)) (node (lf 118207768879239) (lf 1098977826827436180) (lf 47834259308566) (lf 3211543)) (node (lf 35736342749213) (lf 139100905971869) (lf 53332690034719) (lf 3211625))) (node (node (node (lf 9731907719) (lf 11274616867) (lf 9731907719) (lf 9731907719)) (lf 26940786663433) (lf 118211393151111) (lf 16980484301)) (node (node (lf 46731190509573) (lf 126456722931776) (lf 46731190509573) (lf 46731190509573)) (lf 16040583343) (lf 1712209) (lf 16846119099)) (node (lf 17593863929864) (lf 1107989974220062870) (lf 16846135515) (lf 3195179)) (node (lf 53330676293657) (lf 4228341815) (lf 123160269373654) (lf 85771570872336))))) (node (node (node (node (node (lf 155653) (lf 98965710602256) (lf 155653) (lf 155653)) (lf 123705863938201) (lf 96111964126363120197550110) (lf 53332690051105)) (node (node (lf 9731907717) (lf 12215148598) (lf 9731907717) (lf 9731907717)) (lf 216195324652584968) (lf 14027366537) (lf 7449927727)) (node (node (lf 99516071190675) (lf 14228676692) (lf 99516071190675) (lf 99516071190675)) (lf 35737416605713) (lf 1712335) (lf 68727664771132)) (node (lf 84122707067016) (lf 4228341811) (lf 16846119067) (lf 3178801))) (node (node (node (lf 1597587) (lf 98966247473176) (lf 1597587) (lf 1597587)) (lf 1351843) (lf 141300197744817) (lf 1153045214430625952)) (node (node (lf 918828892453707908) (lf 1925155) (lf 918828892453707908) (lf 918828892453707908)) (lf 483375) (lf 1794253) (lf 130857723101360)) (node (node (lf 7822122132367603810436) (lf 14227955796) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 11879653521) (lf 6107603027) (lf 8188182622)) (node (lf 33537319477269) (lf 68723570860085) (lf 68725718491165) (lf 3227973))) (node (node (node (lf 11074183301) (lf 98966515908636) (lf 11074183301) (lf 11074183301)) (lf 12148121765) (lf 1630403) (lf 61029808136231)) (node (node (lf 7674638256168252850316) (lf 138549740404776) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 4094009381) (lf 14027432133) (lf 2023651)) (node (node (lf 47832446984211) (lf 16913358972) (lf 47832446984211) (lf 47832446984211)) (lf 33538661720085) (lf 50583239688212) (lf 3318163)) (node (lf 34636831121435) (lf 103916399665309) (lf 139103053717709) (lf 3277149))) (node (node (node (lf 11208417415) (lf 12214255646) (lf 11208417415) (lf 11208417415)) (lf 127004935774343) (lf 56630687948871) (lf 1958123)) (node (node (lf 29138736029715) (lf 117659958689846) (lf 29138736029715) (lf 29138736029715)) (lf 7449485359) (lf 7449862223) (lf 16577781975)) (node (lf 963853893275631750) (lf 34088551858214) (lf 999917328870719638) (lf 3244315)) (node (lf 35736342749201) (lf 9298010295745849426076) (lf 53332689936415) (lf 3342701)))) (node (node (node (node (lf 548871) (lf 13087408144) (lf 548871) (lf 548871)) (lf 106113677861009) (lf 105015844192430) (lf 53332488618016)) (node (node (lf 92919001391241) (lf 1597475) (lf 92919001391241) (lf 92919001391241)) (lf 97318121808009) (lf 13289160840) (lf 16040714415)) (node (node (lf 117110136283283) (lf 15033983072) (lf 117110136283283) (lf 117110136283283)) (lf 106114751783081) (lf 15101206733) (lf 139105067049149)) (node (lf 10404224882845128286226) (lf 12685107355) (lf 68725987057755) (lf 3326259))) (node (node (node (lf 2483101701) (lf 13087473688) (lf 2483101701) (lf 2483101701)) (lf 1351717) (lf 869299194305052832) (lf 15906660549)) (node (node (lf 26939175854089) (lf 16912769148) (lf 26939175854089) (lf 26939175854089)) (lf 1532077) (lf 1925327) (lf 1007699)) (node (node (lf 1237015) (lf 126458199326806) (lf 1237015) (lf 1237015)) (lf 3691421747) (lf 102157552558725185994768402) (lf 17249050849)) (node (lf 3394345040695296950284) (lf 35738221912093) (lf 123709890978005) (lf 3342663))) (node (node (node (lf 1105927) (lf 13087506460) (lf 1105927) (lf 1105927)) (lf 1368103) (lf 46734412128261) (lf 1071983720075411622)) (node (node (lf 3422724115) (lf 13087703092) (lf 3422724115) (lf 3422724115)) (lf 12685025453) (lf 15906480325) (lf 2056403)) (node (lf 47832446984199) (lf 270245118056103956) (lf 1098999269653364884) (lf 3244301)) (node (lf 52228882882575) (lf 106115557138589) (lf 9298167940976811344076) (lf 3293535))) (node (node (node (lf 13745036271623) (lf 14227767326) (lf 13745036271623) (lf 13745036271623)) (lf 6715398561535624495238) (lf 14430101703) (lf 1639370194860736556)) (node (node (lf 15944596496389) (lf 15772074038) (lf 15944596496389) (lf 15944596496389)) (lf 11879702695) (lf 14966989007) (lf 1024123)) (node (lf 1253401) (lf 105015642841239) (lf 9076798001593970114710) (lf 3178789)) (node (lf 35736342732825) (lf 4362592315) (lf 6376087583) (lf 3285391)))) (node (node (node (node (lf 1106053) (lf 126453501706256) (lf 1106053) (lf 1106053)) (lf 864779649611399312) (lf 292768064666468384) (lf 141302345490593)) (node (node (lf 6198790635083801870468) (lf 14228414548) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 92919873962120) (lf 745549) (lf 16040960209)) (node (node (lf 99516071190661) (lf 1925187) (lf 99516071190661) (lf 99516071190661)) (lf 11879702673) (lf 123709085556881) (lf 9445872513900345131228)) (node (lf 120409073885339) (lf 12550824091) (lf 53332555767885) (lf 3309885))) (node (node (node (lf 4630683653) (lf 126454038577176) (lf 4630683653) (lf 4630683653)) (lf 10773096719422698307588) (lf 1153027620231053472) (lf 134155586797732)) (node (node (lf 2951623176328392572936) (lf 11274838056) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 1925295) (lf 1679437) (lf 679987)) (node (node (lf 17044108140551) (lf 126458870415456) (lf 17044108140551) (lf 17044108140551)) (lf 3691405331) (lf 14698602707) (lf 141304157438144)) (node (lf 121506572230797) (lf 68723570810925) (lf 121510733455517) (lf 3260747))) (node (node (node (lf 2617434119) (lf 126454307012636) (lf 2617434119) (lf 2617434119)) (lf 56628540203047) (lf 13758931077) (lf 843817)) (node (node (lf 12013707411) (lf 126455917625396) (lf 12013707411) (lf 12013707411)) (lf 15906218149) (lf 8707854109071898083468) (lf 1728691)) (node (lf 100615582834835) (lf 846776247694688404) (lf 1761367) (lf 3293461)) (node (lf 3468267126628559306766) (lf 139101174472861) (lf 1826911) (lf 3309923))) (node (node (node (lf 22541666230281) (lf 876574) (lf 22541666230281) (lf 22541666230281)) (lf 26940786663461) (lf 14430036103) (lf 16980484301)) (node (node (lf 46730922074117) (lf 116561118134336) (lf 46730922074117) (lf 46730922074117)) (lf 11745419407) (lf 13893165199) (lf 1007675)) (node (lf 17593863946260) (lf 1107989974220161190) (lf 4501428942933745877018) (lf 3211559)) (node (lf 53330676293661) (lf 35738356146207) (lf 105784551419033653416149022) (lf 3187075)))) (node (node (node (node (lf 1204359) (lf 10200793112) (lf 1204359) (lf 1204359)) (lf 303139) (lf 35738154827808) (lf 1013431976714698912)) (node (node (lf 112710479126669) (lf 15033720928) (lf 112710479126669) (lf 112710479126669)) (lf 368675) (lf 876635) (lf 17248919729)) (node (node (lf 117108525670533) (lf 16913031292) (lf 117108525670533) (lf 117108525670533)) (lf 12953460909) (lf 1712273) (lf 9335178535360133824700)) (node (lf 119859250954395) (lf 35738222026805) (lf 68725987057693) (lf 3326271))) (node (node (node (lf 11074084997) (lf 10469228572) (lf 11074084997) (lf 11074084997)) (lf 99517145063557) (lf 581699) (lf 7449927751)) (node (node (lf 97317584773257) (lf 123156577386536) (lf 97317584773257) (lf 97317584773257)) (lf 1417261) (lf 6241755205) (lf 2007267)) (node (node (lf 47830433718279) (lf 15435915366) (lf 47830433718279) (lf 47830433718279)) (lf 12148170899) (lf 50583239802948) (lf 3227907)) (node (lf 8117414157133615939732) (lf 95509714816837451367415836) (lf 123709890928797) (lf 3227987))) (node (node (node (lf 11208302727) (lf 286750) (lf 11208302727) (lf 11208302727)) (lf 96218610196615) (lf 14295867589) (lf 909419)) (node (node (lf 12013756563) (lf 105565330604086) (lf 12013756563) (lf 12013756563)) (lf 1433647) (lf 7449747535) (lf 16980549813)) (node (lf 118209782161559) (lf 9002857884217955877012) (lf 51682885550102) (lf 3227927)) (node (lf 53328528793629) (lf 139100905906333) (lf 53332690001999) (lf 3228009))) (node (node (node (lf 92919001325703) (lf 11275624488) (lf 92919001325703) (lf 92919001325703)) (lf 3288670247) (lf 127008023044231) (lf 16980484269)) (node (node (lf 46732801187861) (lf 12885778496) (lf 46732801187861) (lf 46732801187861)) (lf 1450033) (lf 53331750412305) (lf 2072701)) (node (lf 88520954929289) (lf 9076653868811560468630) (lf 14832853147) (lf 3244331)) (node (lf 53330676293649) (lf 4228341791) (lf 123160269373646) (lf 9663922192))))) (node (node (node (node (node (lf 286725) (lf 100065222246416) (lf 286725) (lf 286725)) (lf 106113677893777) (lf 106115691405495) (lf 53332622934096)) (node (node (lf 92919001325701) (lf 12885426211) (lf 92919001325701) (lf 92919001325701)) (lf 97318121824421) (lf 13960265924) (lf 13503516619794991923246)) (node (node (lf 117108257235091) (lf 14362001475) (lf 117108257235091) (lf 117108257235091)) (lf 35737416572945) (lf 15101206735) (lf 68726725247036)) (node (lf 87971199107208) (lf 4501284810151336230938) (lf 9224371956933029675162) (lf 3309873))) (node (node (node (lf 873787397950718084) (lf 100065759117336) (lf 873787397950718084) (lf 873787397950718084)) (lf 1368227) (lf 141300197744801) (lf 1859683)) (node (node (lf 1171471) (lf 1335403) (lf 1171471) (lf 1171471)) (lf 483363) (lf 1925325) (lf 1153052362329948336)) (node (node (lf 7822230220957885309074) (lf 15772319828) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 12953460881) (lf 5704933395) (lf 8188182590)) (node (lf 51129505521685) (lf 35738221977645) (lf 105180088500219139439820828) (lf 3293509))) (node (node (node (lf 13221666949) (lf 100066027552796) (lf 13221666949) (lf 13221666949)) (lf 11611185285) (lf 1728707) (lf 495452590436827174)) (node (node (lf 7674638256168252850312) (lf 100067638165556) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 7315234853) (lf 14832771277) (lf 2023635)) (node (lf 30238650327047) (lf 32988906012708) (lf 121510330671253) (lf 3326211)) (node (lf 34636831121431) (lf 139100906021045) (lf 121510330736797) (lf 3293533))) (node (node (node (lf 13355901063) (lf 12885426206) (lf 13355901063) (lf 13355901063)) (lf 100617059360903) (lf 47834057990151) (lf 1925347)) (node (node (lf 46730922074131) (lf 123157516910646) (lf 46730922074131) (lf 46730922074131)) (lf 4228243495) (lf 6375989263) (lf 16577781943)) (node (lf 963870386017198226) (lf 34088551858198) (lf 1108007568553951382) (lf 3277083)) (node (lf 53328528793617) (lf 1564735) (lf 6510338079) (lf 3211631)))) (node (node (node (node (lf 286739) (lf 116557896908816) (lf 286739) (lf 286739)) (lf 123705863905425) (lf 1581121) (lf 123710025212113)) (node (node (lf 10268844169) (lf 1335363) (lf 10268844169) (lf 10268844169)) (lf 792726454291169416) (lf 13960265864) (lf 131407143362735)) (node (node (lf 86321931657349) (lf 15435874371) (lf 86321931657349) (lf 86321931657349)) (lf 11879702697) (lf 1712333) (lf 141304224653501)) (node (lf 10404368998033204142098) (lf 16845873339) (lf 53332555816989) (lf 3178813))) (node (node (node (lf 4630585349) (lf 116558433779736) (lf 4630585349) (lf 4630585349)) (lf 29140078370853) (lf 1153027620231151792) (lf 134156258132164)) (node (node (lf 44533509398543) (lf 98967321215016) (lf 44533509398543) (lf 44533509398543)) (lf 1925293) (lf 1794243) (lf 1007667)) (node (node (lf 17044108140563) (lf 14362173526) (lf 17044108140563) (lf 17044108140563)) (lf 3959857203) (lf 14430150867) (lf 17249050817)) (node (lf 88521223397517) (lf 68723839311917) (lf 139103322218715) (lf 3162443))) (node (node (node (lf 1543577607) (lf 116558702215196) (lf 1543577607) (lf 1543577607)) (lf 30239724216359) (lf 1459208065340948484) (lf 1108012517094375590)) (node (node (lf 5570224147) (lf 116560312827956) (lf 5570224147) (lf 5570224147)) (lf 15906250925) (lf 13758931085) (lf 2056371)) (node (lf 84022336846697872777953286) (lf 32988905898004) (lf 1098995421161226388) (lf 3211535)) (node (lf 52231030431767) (lf 139101174472885) (lf 8265136760400524181660) (lf 3318163))) (node (node (node (lf 22541666164743) (lf 14362001438) (lf 22541666164743) (lf 22541666164743)) (lf 8486285992611741450374) (lf 15503843527) (lf 2072813)) (node (node (lf 29139004497941) (lf 138550679928886) (lf 29139004497941) (lf 29139004497941)) (lf 12819243183) (lf 16040730831) (lf 8389615707)) (node (lf 18143619768341) (lf 105015642742935) (lf 1794139) (lf 3227941)) (node (lf 53328528777241) (lf 35738356211759) (lf 6376054863) (lf 3309935)))) (node (node (node (node (lf 1204357) (lf 15771762704) (lf 1204357) (lf 1204357)) (lf 1008894837687255184) (lf 35738289143856) (lf 123709890896033)) (node (node (lf 9887797121270329483268) (lf 14362001443) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 96768366002312) (lf 647235) (lf 17248936113)) (node (node (lf 117108257235077) (lf 1597547) (lf 117108257235077) (lf 117108257235077)) (lf 106114751766697) (lf 14027432081) (lf 9445872513900345131196)) (node (lf 120409073868947) (lf 16845856923) (lf 68725987057749) (lf 3162431))) (node (node (node (lf 4630814725) (lf 10201423896) (lf 4630814725) (lf 4630814725)) (lf 99517413531813) (lf 1153027620096835744) (lf 1099008066618687652)) (node (node (lf 2951695233922430500872) (lf 13087604776) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 1532067) (lf 5436448837) (lf 67076786634802)) (node (node (lf 30238650343447) (lf 15033262176) (lf 30238650343447) (lf 30238650343447)) (lf 92484965266054652776169490) (lf 14430134419) (lf 3162371)) (node (lf 121506840682637) (lf 68723570810909) (lf 139103053766813) (lf 3293515))) (node (node (node (lf 4764917767) (lf 10469859356) (lf 4764917767) (lf 4764917767)) (lf 56628540137479) (lf 1745093) (lf 24160026664)) (node (node (lf 14161191059) (lf 12080472116) (lf 14161191059) (lf 14161191059)) (lf 15906349229) (lf 1695823) (lf 9224480056518695862450)) (node (lf 118207768879251) (lf 1098981675319574692) (lf 51682885648454) (lf 3326229)) (node (lf 1318945) (lf 103915996946589) (lf 53332690034775) (lf 3342691))) (node (node (node (lf 9740061023700435124228) (lf 1925150) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 22542605918217) (lf 15503777927) (lf 16980484269)) (node (node (lf 46732801155093) (lf 117660629778496) (lf 46732801155093) (lf 46732801155093)) (lf 16040452263) (lf 16040845519) (lf 16980599003)) (node (lf 13745371906056) (lf 1107989974220161174) (lf 14967087323) (lf 3309863)) (node (lf 35736342700049) (lf 4362592303) (lf 123710025195735) (lf 3219847)))) (node (node (node (node (lf 1335431) (lf 10200834072) (lf 1335431) (lf 1335431)) (lf 319523) (lf 106115691421873) (lf 1153045214564941984)) (node (node (lf 112710479093893) (lf 15435874339) (lf 112710479093893) (lf 112710479093893)) (lf 483373) (lf 12175328519692063703106) (lf 15906513073)) (node (node (lf 117110136348821) (lf 117661971955796) (lf 117110136348821) (lf 117110136348821)) (lf 11879686289) (lf 15101206673) (lf 9445872510601273245884)) (node (lf 981886983818403986) (lf 35738222026781) (lf 68725718556749) (lf 3350935))) (node (node (node (lf 13221568645) (lf 10469269532) (lf 13221568645) (lf 13221568645)) (lf 12148088997) (lf 680003) (lf 7449927719)) (node (node (lf 114910844690577) (lf 126455112319016) (lf 114910844690577) (lf 114910844690577)) (lf 3288703013) (lf 7315497029) (lf 2007251)) (node (node (lf 47832447000599) (lf 15772467302) (lf 47832447000599) (lf 47832447000599)) (lf 12550856883) (lf 50583239802900) (lf 3252619)) (node (lf 8117414155484147122316) (lf 106115557187765) (lf 139103322218701) (lf 3277139))) (node (node (node (lf 13355786375) (lf 1335326) (lf 13355786375) (lf 13355786375)) (lf 127005338443943) (lf 13758931077) (lf 876643)) (node (node (lf 7748434236364146507923) (lf 12214362166) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3288719399) (lf 5436465167) (lf 2007253)) (node (lf 118209782145171) (lf 1098981675319459988) (lf 118211661586583) (lf 3277079)) (node (lf 18144022437905) (lf 7084401006900703232156) (lf 6510338135) (lf 3342697))) (node (node (node (lf 10268778631) (lf 12080021539) (lf 10268778631) (lf 10268778631)) (lf 26940786647049) (lf 8486466157489704943750) (lf 139104127393965)) (node (node (lf 46732801122309) (lf 15772155968) (lf 46732801122309) (lf 46732801122309)) (lf 35737416622121) (lf 53331750395921) (lf 68726792364093)) (node (lf 720660063086346376) (lf 4228358203) (lf 14967070931) (lf 3260715)) (node (lf 87046201075363972919820304) (lf 4228309039) (lf 123160269340878) (lf 9663963152))))) (node (node (node (node (node (lf 548869) (lf 105562780467216) (lf 548869) (lf 548869)) (lf 123705863938193) (lf 106115691372719) (lf 53332622934048)) (node (node (lf 10268778629) (lf 12886237248) (lf 10268778629) (lf 10268778629)) (lf 92919941079177) (lf 114362498449544) (lf 16040911055)) (node (node (lf 99516339626131) (lf 14362894422) (lf 99516339626131) (lf 99516339626131)) (lf 11215908654132681343016) (lf 123709085573265) (lf 141304224768221)) (node (lf 87971199090824) (lf 12819341499) (lf 1810525) (lf 3277107))) (node (node (node (lf 1089541) (lf 105563317338136) (lf 1089541) (lf 1089541)) (lf 1466531) (lf 106115557105825) (lf 13060772241828601151522)) (node (node (lf 9961593105863934074886) (lf 1925283) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 10994736881380318609442) (lf 1695939) (lf 140753461969072)) (node (node (lf 7822230220957683957892) (lf 138552693194836) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 7084346957107568115856) (lf 6107619411) (lf 8188051518)) (node (lf 51131384569877) (lf 35738221977629) (lf 105181121531399715726917660) (lf 3342661))) (node (node (node (lf 13221798021) (lf 105563585773596) (lf 13221798021) (lf 13221798021)) (lf 12148056197) (lf 1859779) (lf 1108016365720846534)) (node (node (lf 7674638256168252833928) (lf 105565196386356) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7315365933) (lf 15906513101) (lf 2023603)) (node (lf 47830836371463) (lf 32988906012692) (lf 1098999269653364932) (lf 3350935)) (node (lf 52229017165847) (lf 139100906021021) (lf 139103053717661) (lf 3342685))) (node (node (node (lf 13356032135) (lf 548894) (lf 13356032135) (lf 13356032135)) (lf 127005875364007) (lf 56630687883271) (lf 2056427)) (node (node (lf 29139004465171) (lf 126456051843126) (lf 29139004465171) (lf 29139004465171)) (lf 7449468967) (lf 7449731087) (lf 16577650871)) (node (lf 963870386017198214) (lf 30239925518358) (lf 1108003719927611542) (lf 3293467)) (node (lf 53330676293663) (lf 35738356244535) (lf 6376087639) (lf 3244399)))) (node (node (node (node (lf 548883) (lf 117657408552976) (lf 548883) (lf 548883)) (lf 123708011454617) (lf 35738356260913) (lf 123710025212065)) (node (node (lf 11342585993) (lf 1597603) (lf 11342585993) (lf 11342585993)) (lf 96768366002340) (lf 13960249480) (lf 1076488969238724782)) (node (node (lf 99516339658901) (lf 15436636262) (lf 99516339658901) (lf 99516339658901)) (lf 106114751783057) (lf 14027432081) (lf 141304224522429)) (node (lf 10404369013426366930962) (lf 12819325083) (lf 68725718605909) (lf 3244349))) (node (node (node (lf 2483134469) (lf 117657945423896) (lf 2483134469) (lf 2483134469)) (lf 29139809902597) (lf 1153027620231151776) (lf 134156258132132)) (node (node (lf 44531361882121) (lf 100066832859176) (lf 44531361882121) (lf 44531361882121)) (lf 1433763) (lf 1925339) (lf 811091)) (node (node (lf 30238247673875) (lf 15772336214) (lf 30238247673875) (lf 30238247673875)) (lf 3557187603) (lf 14698586323) (lf 141304224555201)) (node (lf 103914654638235) (lf 68723839311901) (lf 123709890977949) (lf 3195211))) (node (node (node (lf 2617319431) (lf 117658213859356) (lf 2617319431) (lf 2617319431)) (lf 30239321546759) (lf 14295867589) (lf 1108016365720617126)) (node (node (lf 10134659219) (lf 117659824472116) (lf 10134659219) (lf 10134659219)) (lf 12684992677) (lf 15906611405) (lf 1859795)) (node (lf 84023517438318590189256710) (lf 103915996881045) (lf 9003002017000365523092) (lf 3178773)) (node (lf 2287540397372235497486) (lf 106115557073053) (lf 9298167940976811278492) (lf 3195235))) (node (node (node (lf 13745036271621) (lf 15033171998) (lf 13745036271621) (lf 13745036271621)) (lf 8486322024707295297670) (lf 13893165191) (lf 1941709)) (node (node (lf 46731190542357) (lf 12885450816) (lf 46731190542357) (lf 46731190542357)) (lf 16040468655) (lf 14966972615) (lf 8389615675)) (node (lf 13745439023113) (lf 135801968320663) (lf 6376104027) (lf 3309861)) (node (lf 35736342732817) (lf 35738356211743) (lf 6376054815) (lf 3342703)))) (node (node (node (node (lf 1335429) (lf 138548129792016) (lf 1335429) (lf 1335429)) (lf 1008911880453062800) (lf 35738289143840) (lf 141302345474209)) (node (node (lf 86321394720901) (lf 14362632278) (lf 86321394720901) (lf 86321394720901)) (lf 96768365985928) (lf 745551) (lf 16040730801)) (node (node (lf 117110136316053) (lf 1925315) (lf 117110136316053) (lf 117110136316053)) (lf 11879686313) (lf 1843409) (lf 9445872513900345000124)) (node (lf 102265051635858) (lf 9224227824150620029082) (lf 53332555767837) (lf 3211583))) (node (node (node (lf 9463472261) (lf 15771828248) (lf 9463472261) (lf 9463472261)) (lf 95119098552453) (lf 1597507) (lf 134156257886372)) (node (node (lf 2951695242168969052172) (lf 116559507521576) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 1925307) (lf 6241787981) (lf 2023669)) (node (node (lf 47830836387863) (lf 15772418144) (lf 47830836387863) (lf 47830836387863)) (lf 12282405043) (lf 14698569875) (lf 3187075)) (node (lf 6936696433977169445004) (lf 95507501207548606221221916) (lf 123709890928845) (lf 3342667))) (node (node (node (lf 4765048839) (lf 15771861020) (lf 4765048839) (lf 4765048839)) (lf 88859811084653856798556166) (lf 14295801989) (lf 1925227)) (node (node (lf 10403111059) (lf 15772057652) (lf 10403111059) (lf 10403111059)) (lf 15906218125) (lf 5436465223) (lf 2072821)) (node (lf 100615582834823) (lf 1098981675319574676) (lf 51682885648406) (lf 3162391)) (node (lf 18144022470681) (lf 139100905971885) (lf 6510338139) (lf 3178857))) (node (node (node (lf 84122371432583) (lf 16912449566) (lf 84122371432583) (lf 84122371432583)) (lf 2751782949) (lf 127008023109831) (lf 15906480301)) (node (node (lf 29139004465157) (lf 123158187999296) (lf 29139004465157) (lf 29139004465157)) (lf 12819226767) (lf 8781650092566125265038) (lf 16980598971)) (node (lf 17593863946248) (lf 1107986125593821334) (lf 14832853203) (lf 3162411)) (node (lf 53328528744465) (lf 4362592287) (lf 123710025162959) (lf 83572547584016)))) (node (node (node (node (lf 1597575) (lf 10939990040) (lf 1597575) (lf 1597575)) (lf 417827) (lf 106115691421857) (lf 9445746397716005126304)) (node (node (lf 918828891648401540) (lf 15436374118) (lf 918828891648401540) (lf 918828891648401540)) (lf 876589) (lf 1695949) (lf 140753462198480)) (node (node (lf 117110136283269) (lf 123159530176596) (lf 117110136283269) (lf 117110136283269)) (lf 106114751733905) (lf 1728595) (lf 8255168575)) (node (lf 119859250946194) (lf 68723839311931) (lf 51132995575837) (lf 3178821))) (node (node (node (lf 11074117765) (lf 10940022812) (lf 11074117765) (lf 11074117765)) (lf 11342749829) (lf 811075) (lf 6912794663)) (node (node (lf 6493974569610265067656) (lf 11275165736) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 4094042157) (lf 7315628109) (lf 2007219)) (node (node (lf 30238650327059) (lf 138553901154406) (lf 30238650327059) (lf 30238650327059)) (lf 12282388627) (lf 46734747664404) (lf 3260675)) (node (lf 8117414157133615890572) (lf 106115557187741) (lf 123709890863261) (lf 3178845))) (node (node (node (lf 10134610055) (lf 11274616862) (lf 10134610055) (lf 10134610055)) (lf 100616656707719) (lf 14295801989) (lf 1007723)) (node (node (lf 1220629) (lf 13087719478) (lf 1220629) (lf 1220629)) (lf 4228259887) (lf 6375989319) (lf 2007221)) (node (lf 118209782145159) (lf 1499191) (lf 122609976533143) (lf 3293463)) (node (lf 35736342749209) (lf 9298023808194401697964) (lf 53332690001951) (lf 3178861))) (node (node (node (lf 11342520455) (lf 12080930868) (lf 11342520455) (lf 11342520455)) (lf 2751766537) (lf 14027382981) (lf 1957999)) (node (node (lf 83418980732527781374738436) (lf 138551351017536) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 35737416622097) (lf 1513254010252525584) (lf 68727664902236)) (node (lf 720660063086346376) (lf 4094124083) (lf 14967070875) (lf 3309867)) (node (lf 88521223381137) (lf 4228309023) (lf 122610177982670) (lf 10939924496))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x25160ec83ef082d 0x176e23185db0aa9 0xdc61b886c706f1 0xd4e1a986bf06b9) (w 0xd4a1aec33706e9 0x1c9a1bcc1190476 0x25261ff89478dd6 0x6da4a5c5210aad)) (q (w 0x14ea4a6c2cf05a2 0x1c9a4a7c6ff0d56 0x133404f49518d56 0x1c7435c871892a7) (w 0x1c762ef855a8e33 0xcac4aac0f5068d 0x25661e5835692af 0x25224adc0f502e5))) (q (q (w 0x1aec31b495d8bca 0x9341b146318c62 0x1dec11982a707fa 0x1cec39b873d0ed6) (w 0x192231bc0110e6a 0x67a4afc6c70da2 0x6e60dc81bf0716 0x1c9c4b0c6ad06c9)) (q (w 0x2596359855692c7 0x15262a886bd0a91 0x5242a8c32b06c9 0x25a6290853c92cf) (w 0x155a4b5c1490ab1 0x25b629081490bde 0x158e2b186c50ad1 0x15322b4c5f708d6)))) (q (q (q (w 0x25c608f896f88ae 0x1c724b9c0ed068d 0x19b446c471d826e 0x25de336892692eb) (w 0x152a4bcc6c10e25 0x1fd43d7497b822e 0x25fe107886e92fb 0x15524c0c5170c31)) (q (w 0x19b431649838a42 0x1b8c130864c930b 0x11c42b3498788e2 0x262e37587229313) (w 0x1aac39144e789ce 0x151a4c7c555131b 0x1bac3924991889e 0x25ee370897a9327))) (q (q (w 0x1c9a4cac4730ac5 0x2666375899787e2 0x20ea4cdc5170919 0x1d640a6499d8402) (w 0x210c08b884c933f 0x268e36383569343 0xd224d2c3150571 0x113c2a449a78656)) (q (w 0x26a61f88418889f 0x188a4d5c3210869 0x1ab439149ad8a2e 0x26c63368718935f) (w 0x23323a1c7430ebd 0x1ed23afc6db0db2 0xa9c24e877f0f9a 0x26d612f83769367))))) (q (q (q (q (w 0x924dbc33b06ad 0xf941ba49b988e6 0x1b6c1e687169377 0x161c1cc8716937b) (w 0x1e020d4c1ab0352 0x159a0d5c2a70e8e 0x14b42a547818d7a 0x270612f8370937f)) (q (w 0x270e1ec86db0e2d 0x18224e2c6f70571 0x1fc43ad49c78bba 0x43c08888cc8eb7) (w 0x1b642a549a19342 0x130c24649c98b8e 0x1d1c3b049cb8916 0x273616482b88ec3))) (q (q (w 0x1c624e7c6bd0e2d 0x15fc2fd49d18ce6 0x275619f802493a7 0xdc24ebc3d906ad) (w 0x165441c49d984b2 0x234410788c693b7 0x26e622189b893bb 0x277e48f820f11e5)) (q (w 0x2786101820111ed 0x21ba309c6130e2d 0x89414949e38406 0x148429f49e58446) (w 0x27a62fa899493cf 0x1a7a4f5c6f10e4d 0x1cac28b89ed8cda 0x1b14369837693df)))) (q (q (q (w 0x27ce356872693e3 0x14fa4fac66d0d41 0x1dfc15349f78d66 0x27e613182948eff) (w 0x1a3a4fdc5c11385 0x1cc435349fd89e2 0x11d44ea837693ff 0x12c24eac2610dca)) (q (w 0x188c27785750992 0x6442c24a018c42 0x19fc39441918a6e 0x19d418b86a89407) (w 0x281e4a88556940b 0x2826100810f030d 0x21a642e88690049 0x21b4505c15902aa))) (q (q (w 0x283e3738376941b 0x284611282271106 0x284e19b86db13ad 0x10d250ac3210529) (w 0x105a50bc20107a6 0xcac1a34a1987e2 0x28762cd87029437 0x113a50fc5790da9)) (q (w 0x2340bf4a218b8a 0x289637587029447 0x289e27c8069091d 0x1c02514c08d0309) (w 0x28b63348a2b8dd6 0x265a517c3050ff5 0xfc41b14a318ba6 0x28d608681869467)))))) (q (q (q (q (q (w 0x1b5251bc4550c65 0x17742aa4a398df2 0x28f635983469477 0x1f9251fc1e71035) (w 0x2906342849d12fa 0xfdc20c4a4387ea 0x1cea523c1e7148b 0x443bd8a498fe2)) (q (w 0xf141eb82b89497 0x4452487b0949b 0xcac1a24a49893a 0x29463f887b0949f) (w 0xd8a529c6790c59 0xf6c15c4a558656 0x1d1c3a24a57878e 0x1d1e19d80dc8e8b))) (q (q (w 0x296629d84490c59 0x1c9a4dbc107136d 0xae252dc3e50dd2 0x4645094a5d867a) (w 0x298637586fe94bf 0x1b52531c3f114a9 0x3ec29e4a658dea 0x10142174a678b2e)) (q (w 0x29ae077884294d3 0x1bfa536c4f90c15 0x29c63178a6f8cd2 0x42539c6ab0a79) (w 0x10b239dc73d0e76 0x14f239ec2f105d6 0x29de1a48a758d66 0x21b253cc07302ed)))) (q (q (q (w 0x28e253dc5dd0bca 0xea43814a398a66 0x29fe0d587ee94fb 0x1bfa540c12b02e5) (w 0x29741ba4a83897a 0x150a52ec22504ce 0xcdc1aa4a8581be 0xcf41c886d4950f)) (q (w 0x99c11282b914ba 0x2a2e12e82b89513 0xa9a546c0f5134d 0x90c5434a4b9496) (w 0x2a463568346951f 0x29f653e83a901ea 0xa9a549c8b1115a 0x1aac37f477b8ef6))) (q (q (w 0x1ec424e4a958a7a 0x2a5e1de82b88f63 0xf561ea83c30571 0x2a6629d86ab0e05) (w 0xd2254dc5970a85 0xb3c1ab4a9d93ee 0x2a8607a8348953f 0x265a535c0f514d5)) (q (w 0x19ec3174aa38d5a 0x2a9e224853e954b 0x211a554c13506d1 0x42555c1f903da) (w 0x2aa239ac7370e6a 0x165c4b4473787fe 0x2abe2cb853c955b 0x181a558c5211475))))) (q (q (q (q (w 0x4ac2ad4ab38b2e 0x86c10f8aa0956b 0x2ae6224853a956f 0xe5a55dc13902ed) (w 0x17743034abd867a 0x2b062cb8844957f 0x29fa561c13710c5 0x1c9c174868507d6)) (q (w 0xcac1b34a7f8e46 0x2b1e22f8632958b 0x1592564c0f102f1 0x1ab43814acb8ba6) (w 0x1522567c347159b 0x177445c4ad188be 0x2ab607d8aac95a7 0xd1a56ac5c70a95))) (q (q (w 0xfbc52a4ad781f6 0x2b6e0ed860695b3 0x1f2256ec52d0ac9 0x61a3e4c49d12fa) (w 0xc1420d497d8122 0x2a5e1e48a9695bf 0x106a570c52d0a99 0x1c9a571c3af03d6)) (q (w 0x1c0a572c5ef07ee 0x2a2573c3b50b42 0x740b14ae985e6 0x17bc2ad4aeb8042) (w 0x2bbe077884495db 0x3bc578c5a112d1 0x1b34164835495e7 0x201257ac2cd0e2a)))) (q (q (q (w 0x168429e4af783ba 0xaa4155840895f3 0x54009816295f7 0x2bfe2fb856095fb) (w 0x2c0629985f50ac1 0x1b9c0ae85350acd 0xf344a18a969607 0x2c1e09b886a960b)) (q (w 0xefe1df83cf0571 0x10d23d0c7f50f41 0x19c1bb4b098412 0x1a0c4d94b0b80ca) (w 0x16845124b0d8d02 0x2c463148648961f 0xd62589c05b0309 0x2c5608981870076))) (q (q (w 0xefa58bc5ef1291 0x2c662198435080e 0xc4415c83bf14d1 0x188a534cb190636) (w 0x2c762de8b1b8a16 0x188258fc15b1421 0x28d2590c5050bee 0x11843284b23810e)) (q (w 0x2c9e2f78876964b 0xe40c04b299262 0x161c2a44b2b830a 0x2cbe0958374965b) (w 0x37c38b86cd06ad 0x2cc629d853f0b0e 0x1014203831b0571 0xdca599c42f086a))))))) (q (q (q (q (q (q (w 0x101415c4b3584ce 0xe401d8352966f 0x2cee33f86469673 0x1c5259ec0930919) (w 0x14844954b3f8cda 0xbb44e64b419242 0x2d0e02e864c939b 0xd525a2c1170a99)) (q (w 0xd625a3c6bb0da2 0x19425a4c6bb0da2 0x14b45a24b4b8dc6 0x145c3534b4d8dc2) (w 0x2d4626880a2969f 0x1a923a2c7450021 0x2d4e188843305f2 0x18a45aac6e30c99))) (q (q (w 0x2d661f2842e96af 0xdda5adc311152d 0x101c54b4b5d84d2 0x10225afc4350866) (w 0x91c1ac4b61870e 0xbd41b94b638dbe 0xd74178837696cb 0x1bdc15c8b67866e)) (q (w 0x1b9459a4b698d82 0x2dae372835c966b 0x2d861ae8b6716c1 0x31a54fca9f06b1) (w 0x1bac5724b6d8a3a 0xcdc5b0835696df 0x2dc622a854c96c3 0x5960b3801b02c9)))) (q (q (q (w 0x152a0b3c35f163d 0x11443164b1f8b72 0x174c30e4b738cde 0xf441e082b896eb) (w 0x2de62308b3a96ef 0xac41f14b7b8e46 0x18a43234b7d8552 0x2e0601e854c96ff)) (q (w 0x214a5c1c4751335 0x1e8a5c2c93f075e 0x2946226849d14a2 0x2e1e43b814911d9) (w 0x2d6e5af8b5b1665 0x2d7e38986c90c69 0x254a5c4c5ef128d 0x18457449538082))) (q (q (w 0x1a3e331868e95d3 0x9aa23ec44308f9 0x894137426b844a 0x9b6112826c84df) (w 0x27f2124c2230491 0x88c4e649fd8cc6 0x25660878958939b 0x95a335c6590cd5)) (q (w 0x87c19a4257843a 0x14ae21e852a866b 0x11a2226c4390899 0x196c34244698876) (w 0x189e32e86268d0b 0x27e2119c21b0465 0x1b7451b49f980fe 0x2a9636b8aa4946f))))) (q (q (q (q (w 0x2d12563c6dd158d 0x1b5c5af4b458dc2 0x2bd61eb8af496bf 0x2972500c4411401) (w 0x110c4ea4a5d8dca 0x2e2e2cd8ada93ab 0x2a22586c65b1619 0x1b6c5984a898dca)) (q (w 0x18de10d86369663 0x423a0c7410021 0x1cfc00847398e72 0x1cfe3bb82a68023) (w 0xa9a3bbc779054d 0x1e1c19a42a78efa 0x1df63c483348ef3 0x127219ac78b0669))) (q (q (w 0x1ebc24e47878f5a 0x1e2e3d9849c8f13 0x12723d6c7b50939 0x1eec295449d8f6e) (w 0x14ae3de852a8f5f 0x189a3d9c7d10c4d 0x1f3c31347b58faa 0x189e3e986268f6f)) (q (w 0x1d5a3cac7f30f29 0x1fcc39f47578fe6 0x1e1e3f987868e7f 0x1dda39cc7f50e71) (w 0x1fd43c447778fea 0x1ede3fa87b68f13 0x1db23a8c7f10ea1 0x1fc43d1476d8fe2)))) (q (q (q (w 0x1ea63f887a88f47 0x1eba3ddc7f10fb5 0x1fc43d947af8fe2 0x1ef63f587e88f67) (w 0xa9a008c7eb0021 0x1fac3c542a78fd6 0x1d4e3e687528f17 0x1da23b3c7cd0ecd)) (q (w 0x1f343d247698f9a 0x1f163e687c48f4b 0x1d023e5c7cd0f95 0x1f343d647418f9a) (w 0x1e6e3ce879a8f5b 0x1d523b8c79d0ee1 0x1e7419a47558f3a 0x1e7648b8024866b))) (q (q (w 0x92253c4a70049 0x11040124445888a 0x1f3644580248883 0x923e7c9150049) (w 0x110c0124437886e 0x111e22380248887 0x92250c4a10049 0x22d401244ad895a)) (q (w 0x1f4e48180248fa3 0x923eac8f10049 0x241c01247db9236 0x1fae46f80248fd3) (w 0x923f8c90f0049 0x242c01247f39056 0x20ae46580248feb 0x92405c80b0049)))))) (q (q (q (q (q (w 0x8c25840259096 0x212e44784b08047 0x12c200cc0190961 0x229c425401f803e) (w 0x1e76453879c8963 0x1f3a3e6c2190f99 0x223421b47cf914a 0x111e1148446886f)) (q (w 0x189a3dac2210f69 0x8843db46278442 0x1ece11087b28f6f 0x1f4a3e8c87b0fa1) (w 0x221c3ea47d39126 0x1f6e45587da8fab 0x1faa3f4c8970fd1 0x227c3f847eb9106))) (q (q (w 0x1fce40f87f28fe3 0x20aa3fac89b0fe9 0x1ffc405482b90fe 0x9641f80248fff) (w 0xdc2405c6db15e9 0x54c3ea484b94ba 0x1f45c1488b82ae 0xcbc1968a4a911f)) (q (w 0xd341a3822f114f 0x232e22a848e916b 0x116424748df8a2e 0x54c22048f18a2e) (w 0x5241b2490382ae 0x1b94326490787de 0xf72487c2611217 0x1c4c35486f7062e)))) (q (q (q (w 0x245636b866d0e32 0x18bc19c867107c1 0x1b7c5a4835306b2 0xffc4b343e1847a) (w 0x246e1fb8416922f 0x110c2454967874e 0x292e0a981571206 0xcdc52ec23b06b1)) (q (w 0x210a5c1c6db15eb 0x11125c6c3a9075e 0x18625c7c9f104be 0x14c42204b918a0a) (w 0x55c0a987d09727 0x2e5e1d78944972b 0x2e660ab81531055 0x2cda5cdc2610c91))) (q (q (w 0x10d4217830f0632 0x2cde20384328633 0x29225cec04306a9 0x150a524c5250a46) (w 0xd1a5cfc59701de 0xb344e249f793ee 0x1cea4e2c7190e2e 0xf942154ba1825e)) (q (w 0x27ae2eb89ea9747 0x181a5d2c6cb0acd 0x4d44b145d98bb2 0x443ae4ba787fe) (w 0x5b41b24ba982a2 0x2eb625e85429757 0x4bc5d7c33306c9 0x2ece06f853e9763))))) (q (q (q (q (w 0x14ea5dac1d51501 0x175c3034bb78b12 0x17625ddc5891773 0x4b40b94bbd8b12) (w 0x1acc1b2412d81ca 0x2f0609a8172977f 0x1e425e1c6f70e2d 0x2ee21ddc3bb054e)) (q (w 0x4d40bb4bb98b1a 0x2f1e08e854a978b 0x2f261ff85e50e51 0x2f2e085811f086d) (w 0x152a5e6c5c31321 0x8c3ea4bcf823e 0xd8a5e8c019003e 0x93c1b34bd38d5a))) (q (q (w 0x25c04180c697ab 0x2f661fd872697af 0x2f6e036813302ed 0xd925d0c1391741) (w 0x16543054bdd826a 0x197c380894097bf 0x1e341db4be18cb2 0x2f8e06f854a876f)) (q (w 0x1ad25f2c65f0dfd 0x1bbc3814be78662 0x25c6370897097d3 0x2fae16f82e30e49) (w 0x2fb621e84390a75 0x2fbe16f82e30e51 0xb7c16e8bd317d5 0x2fc639f878297a7)))) (q (q (q (w 0x13fe27f87870f71 0x1ee637184710ac1 0x29325f9c33706ad 0x2fd6112866305ea) (w 0x2fde0af815d0fb5 0x2fe616f82dd06d1 0x1c125f2c65917c9 0xe7c5f44bfb857e)) (q (w 0x1c4079817897fb 0xf341e5885897ff 0x1b6c1e68bf29803 0x2d562388b549807) (w 0x301636d83cd150d 0x301e48c872d11dd 0xf341ad86cd0e2d 0x196c3914c098db6))) (q (q (w 0x1bcc3934c0b8cbe 0x191a607c3eb181b 0xe6420b4c1188e2 0x182426d87229827) (w 0xfac20b4c158bc2 0x1b842968bc6982f 0x137626e86089833 0x105a60dc0470881)) (q (w 0x2aea1f4c39f07d2 0x17943034abb80da 0x2fee1608bfa983b 0x106260fc52d1311) (w 0x9d41b34c2187ea 0x3096373835c9847 0x2c161e688ab1609 0x309e296811d0a9d)))))))) (q (q (q (q (q (q (q (w 0x1c9a614c0df0375 0x88c60d4c2b87ca 0x2f4647e8bd09837 0x1c9a616c6d30ac9) (w 0xfcc20c4c2f8bc2 0x30c6379872487e7 0x30ce43585c71075 0x30d62a684c90b9d)) (q (w 0x253a61bc0230885 0x19aa4a7c4b50972 0xb1c61cc7ad0fc2 0x30f63f786849877) (w 0x305a61fc6690d51 0xc043bf4c17873e 0x99c3244c4185fa 0x7c3f44c438d12))) (q (q (w 0x311649780230032 0x2892623c4070859 0x42c5b84c498732 0x57c2b34c4b8dc2) (w 0x26ca626c6e708e6 0x148c29d4c4f981e 0x314e3a680a698a3 0x2fca551caa306c9)) (q (w 0x315637083cb023a 0x1c8a3dcc52d0f71 0xf942164c578cfe 0x316e238848c98b3) (w 0x13fa62ec6f70e29 0x179443b4c5f89b6 0x4b45ff873a98c3 0x7c60d4bdb97b6)))) (q (q (q (w 0x166c1d7870298c7 0x17842eb87ac98cb 0x17842eb87b098cf 0x2ede2918bb698d3) (w 0x181a635c5950c0d 0xc4415c4c6d8b36 0x88c1aa4c6f8636 0x1b3c3264c71844e)) (q (w 0x16544764c738ad6 0x47408f802498eb 0x20fc1e58c7098ef 0x11ac2398c3698f3) (w 0x31ee229848e986f 0x4ac63ec4710ac5 0x320603c848c98ff 0x2a8a63bc10b18ed))) (q (q (w 0xbd41354aa387e2 0x1232641c64d0c8e 0x1212642c0790a36 0x1532643c48d007a) (w 0x2e741ab4c898216 0x11cc0af8562973b 0x323629a84449917 0xfca647c13510d9)) (q (w 0x3bc57c42ff85fe 0x32465f6890087e7 0x324e09a83ef06c9 0x1f8264ac22b0521) (w 0x325e335844d0f4a 0x326629e82c70066 0xa425f8cbf10611 0x94c1b14c9b80d2))))) (q (q (q (q (w 0xd9a64fc3ed193b 0x1dec3a08ba104aa 0xc0c20d4ca18efe 0x329612c83729947) (w 0x1c02653c6010e65 0x7cc5594ca98752 0x32b608783569957 0x61a657c4ef08f9)) (q (w 0x184a658c0870226 0x1cac38946138c1e 0x32d62dc85489967 0x2cda65bc66d0e25) (w 0x2ccc1e08b7718de 0x32e65b7885e9667 0x18c25aec6e516b9 0x16c5a14cbb8cd2))) (q (q (w 0x32f633786a89687 0x32fe1bb805b0305 0x3306420859b1185 0x217a661c1550fa1) (w 0x56c2b24cc58bca 0x33262f28b8a998f 0x166c665c3b51449 0x2cce3968b32999b)) (q (w 0x159a667c081030d 0x1112668c15b13e2 0x1640c34cd380fa 0x1e7c2264cd58302) (w 0x1b841ab479f8e6a 0x19c4121862e99af 0x79c2ef860899b3 0x3376314862e99b7)))) (q (q (q (w 0x1f425b2c2f916c9 0x11542a44cdf820e 0x338e031826c99c3 0x151a672c52d0a8d) (w 0x10144e64ce788aa 0xdc4175826c99d3 0x33a66748a8699d7 0x1aa2676c5b90e31)) (q (w 0x1bac5734cef8a2e 0x33c608c8b6295cf 0x181a66fc11919bd 0x106a679c58b0baa) (w 0x18825fdc3ad17f6 0x15c429e4cf58a2e 0x87c1b14cf78ade 0x4f42ac4cf9843a))) (q (q (w 0x1dfc3b3818e99f7 0x10640558303039e 0x8240bb880911de 0x212444481d5040e) (w 0x10f421d8cfa8607 0x1cc41048b5a99fb 0x16542d089091092 0x10f429d8913111a)) (q (w 0x14fa67fc9190872 0x340621c843d01ea 0x33fe6808cff1191 0x33fc39683cd1661) (w 0x34044648439087a 0x340e39689b099ff 0x219c03981dd1789 0x2d3a5e2c3251012)))))) (q (q (q (q (q (w 0x223416882b905f2 0xd6a682c7311226 0x341e1b283290dbe 0x341c684c13510cd) (w 0x10c41f2838f1a0a 0x6ec4d588b3178a 0x24243988209037e 0xf2c68189190b2a)) (q (w 0x161c06f80ef1092 0x33fc46e8c910a7e 0x232421c843d0a72 0x1bac48c4bc59a02) (w 0x1874681c72f19ff 0x341e31486d49a0b 0xd92685c5e503a1 0x1bac35a4d0d87e2))) (q (q (w 0x151c022854a9a1f 0x344e1d78a249a23 0x16545f64d158b42 0xd5c19d8c1a9a2f) (w 0x3b40b94d1986a6 0x343a68ec1ed1a37 0x7e40b94d1f8656 0x348e0f088669a43)) (q (w 0x219a692c0d1086d 0x17746554d2796de 0x34ae2d08bec9a53 0xd1a696ca3b1209) (w 0x3492697c32b17c6 0x34bc4804d25822a 0xe641e9884914ce 0x34942a54d2f887a)))) (q (q (q (w 0x34bc60387169a63 0x10342bd85810b06 0x91c21b4d2f9232 0x34ce1ab83530676) (w 0x34cc0818113086d 0x246469788c9079a 0x343a697c9190dae 0xcac687c43f087a)) (q (w 0x34d668b89009a67 0x34de69988c90dc2 0x34dc68b8d311201 0x34be2c0857b1a5e) (w 0x1ad269cc5df15b5 0x341621f843d1a0a 0x34bc484820f0656 0x34ee46e857f0af6))) (q (q (w 0x34f62bd857f0c39 0x34ac4244d3f841e 0x10f435a832912b2 0x25ec48086eb087e) (w 0x34fc39789190dbe 0x34bc4848d3b1192 0x34be46e857b0b02 0x152a69dccfd1209)) (q (w 0x2f144808bcb0dc2 0x346a5e2c57b0b02 0x8244338849026a 0x34161958d0503aa) (w 0x2322568c11b15a1 0x15ec2bf8bc51a0a 0x2f16697882911ba 0x342a682cd0f1231))))) (q (q (q (q (w 0x624433813507fe 0x2f144848d2311ba 0x24625e2cd2f1052 0xe9c4244d0f8dae) (w 0x232408d832b068e 0x37c0688bcb086e 0x34fe1cc8a189a5f 0x79c4334d418e36)) (q (w 0x34be697854a9a87 0x343c6a1866d1a81 0x343e48c857b0b06 0x1cac6a1cd3f0e2d) (w 0x24246a2c57b0b06 0x186a6a3c9191a1e 0x78c4048d498a32 0x15ec2bf886703aa))) (q (q (w 0x15ec2c08d309a97 0x24246a58d469a63 0x4ac2b24d0f9a1e 0xfbc4838365120a) (w 0xcac477858110ce 0x1b6c46488dd0afe 0x237448c8d0f0d6e 0x2372687cbc511de)) (q (w 0x352e6878d479a66 0x23226a6c5170c35 0x314a6a5cd4b0dbe 0x73c1d687770156) (w 0x105c1f48bf902ee 0x244444484950832 0x4d40ef83ef0016 0x10f421d896a8157)))) (q (q (q (w 0x21241018d4c839f 0x25ae2bd857f1a56 0x314e1018d151091 0x25ae698896b1201) (w 0x2ae0c480ab10cd 0x352c4b58d2b9052 0x2f144778d0f11ba 0x219c1f7855092d7)) (q (w 0x1adc46485650256 0x15fc2c08d3112f6 0x73c43345818af6 0x1604698c905039f) (w 0x345c48080ab1052 0x23bc687896b1212 0x34ba2c0c8dd178a 0x11b4323496b8db2))) (q (q (w 0x343e11e8352978b 0x34be21e843b1475 0x1ddc0d6839d1091 0x22c3a680c1018a) (w 0x13e40568809014e 0x244444484950c12 0x105c15f82fb0016 0x6240e982e1014a)) (q (w 0x2960f383ef0832 0x1ddc198827b06c5 0x22cc18280a70e9a 0x74c15f82e1014a) (w 0x222424a84170832 0xfbc0c4800b1222 0x219c052c5e503ce 0x1dea053c8ef1212))))))) (q (q (q (q (q (q (w 0x15441cd814f0eb6 0x3c00589111112 0x10f41c08be6835b 0x29c46e427b887e) (w 0x1b646998918814f 0x25ec2a582e19192 0x251a3a6c52d1a4a 0x2740dc475b8ba6)) (q (w 0x244c21b81990032 0x2f9e10181988373 0x352e2fb85010c35 0x10dc0cc810d0371) (w 0x1b8c60841b99a96 0x24346a7c6291823 0x174c39486530cfe 0x24430d83f11166))) (q (q (w 0x35c011817f0a16 0x244c6a581b901a2 0x354636b86128373 0x24646a8872b0c31) (w 0x15a40118c530a16 0x66c06b838b072a 0x24040dc820317ce 0x23bc69889130e9a)) (q (w 0x6e62c088dd014e 0x10da3a6c2850c91 0x14146a8c0230032 0x246468988489aa7) (w 0x6e42c385b90b76 0x2fb2053c8ef014e 0x29c689c9010b0e 0xf2c0ce40a78372)))) (q (q (q (w 0x307448441b98716 0x161c0c081d5041e 0x61a6aac0d710ce 0x8040cc4d57810e) (w 0x355e21b8d571ab3 0x29c6898d251aaa 0x1b8c2b34d558b02 0x11c43148c829ab7)) (q (w 0x22cc329890d0dc6 0x357e16982489abb 0x60a6b0c3d30e31 0x35964598d638122) (w 0x3242692cd2519c1 0x24244248d678b2e 0x35a6480820f0402 0x355e0c080d71aad))) (q (q (w 0x26226b5c5591209 0xf4c38b49898dc6 0x35be6ae89049adb 0x35546928d691aad) (w 0x24045d980a70b02 0x355421c843d1a4a 0x130c2758d50814f 0x83c311861d0a92)) (q (w 0x14446a94d259226 0x8f467e8d6e9aa7 0x355646e80a71052 0x16040dc8d0f1ab9) (w 0x6e406d83588373 0x20a469d8d550dbe 0x24020dcc8dd014e 0x6e406f8bcb0a7e))))) (q (q (q (q (w 0x1c6a0dcc439087a 0x152a6aac6d90b8e 0x1c5c1c5819d01a2 0x3404480852d0dba) (w 0x1ad26abccfd120a 0x357621f843d0dd2 0x1d2c13a876d0465 0x2bc38f809514aa)) (q (w 0x6a4303860b0762 0x269c35a8179068e 0x161c2dc890903da 0x10fc003843d1aae) (w 0x212407681890922 0x340448086dd1aba 0x1bec2068c070656 0x34408d8436800f))) (q (q (w 0x1b7400385c70a96 0x241468089010a5a 0x814062400799fa 0x2be1da8346812b) (w 0x232419580071a09 0x29c41485810372 0x32ec382400791ba 0x24640538d2a8353)) (q (w 0x6e646e800711de 0x1b6c06d80d113ad 0x105c1cc83568923 0x1b6c46e83f111de) (w 0x1d2e41488ef03d6 0x18c24ebc629146d 0x1d2c4244cbb88aa 0x6e400380a70922)))) (q (q (q (w 0x219a068c0db01a2 0x124619580db9926 0x23223a5c6d9163d 0x29c41480d10922) (w 0x34600388ef11ba 0x16e4688852d1a75 0x67a248c4370db2 0x21241ec83570672)) (q (w 0x1b6c29f80df01de 0x10e421e8d011192 0x160424888291202 0x6e446e80a71052) (w 0xafc1dd449181a2 0x106420b8bd304f6 0x34045cf83f11927 0x1bec21c89111112))) (q (q (w 0x341641488ef03f2 0x14b442485c712d5 0xd5a4b5cd2f120a 0xe9c4b94bcb9796) (w 0xe2c5e588c90656 0x16040d0819d0726 0x240436c882911de 0x34424889091a0a)) (q (w 0x6e446e80a7000e 0x2424682890112d6 0x1c47781b90922 0x5fa003c8dd014e) (w 0x29e08681bf006e 0x159a068c5070c41 0x2f720dcc56509de 0x13242a643938656)))))) (q (q (q (q (q (w 0x30d42a544918a96 0x25ae17d82968b03 0x10625e5c1e70c0d 0x244c6a94c35860a) (w 0x354e2e989989a0b 0xe4a6abc32b0d69 0x35be433839387fe 0x35c62b080650ac9)) (q (w 0x6626b9c4790ac5 0x10626bac01b0b82 0x7a6bbc3ef03ce 0x19b43174d7989d6) (w 0x35f622a862c9af7 0x2dc26bfc5dd1331 0x17944334b718dba 0x152c2c386071b03))) (q (q (w 0x354c48c4d838a5a 0x1adc36c8d711b0b 0x361e0fc852d1b06 0x14b45e6c6d91799) (w 0x362e1ff88669b13 0x362c43381e11a15 0x342e41488dd0312 0x67637b85830339)) (q (w 0x23744148d091a15 0xeec05281ac9a13 0x2f4c13d82bf0b2e 0x222420c841717da) (w 0x2961f8816b1222 0x6b636c811115a9 0xe9c46481171b05 0x212448083f1082e)))) (q (q (q (w 0x240429686d9035a 0x29637d8905014a 0x1a1256ac52d0359 0xd8c3de82e70c7a) (w 0x1ca40a786ad0eba 0x2fb43018aa30e4e 0x7cc4248ad51202 0xfc439980a503ce)) (q (w 0x3c0058495081a 0x2e482816b0c02 0x10e421e8bb302fd 0x158c2bf8d59092b) (w 0x56400d847300fa 0x2ece2bf81988f7b 0x342e00d84730ac6 0x5643de890115aa))) (q (q (w 0x10f46ab47bd91de 0x15ec6ac4d83887e 0x14b408b897b0302 0x360c4648d351ab3) (w 0x23bc3de89190dd6 0x24140ac801b0016 0x5640d68d0a8017 0x2c68447bd8a5a)) (q (w 0x2e46e80071a5e 0x272a684c503091d 0x1ef448c4d0b88e6 0x35644648d830dd6) (w 0x5fa3dec1590036 0x14fc6b480df00fa 0x10e421e87bd1202 0x15ec00f47bd82b2))))) (q (q (q (q (w 0x1b844bd84790922 0x174c4648563022e 0x244c37589991b06 0x212223cc52d02b2) (w 0x24640528ad503e6 0x1ef4477855308f2 0x37c0d78180814b 0x11e621e84390a7e)) (q (w 0x1b043748a311ae1 0x273a248c6d70e2e 0x56423c84910d96 0x23bc5f68587000e) (w 0x2fb42cb884911ba 0x2944808d171232 0x2c46e80070f7a 0x11e668b8918814b))) (q (q (w 0x294248cd2f1209 0x33f46728904814b 0x115469186070b0e 0x273e27c86048f7b) (w 0x181a3dec7bd1051 0x1b841704a3183c2 0xb846c087bc85c3 0x340459888c885c3)) (q (w 0x246421c843d07a6 0x2e7c42447bd9a2e 0x1ef648084390f7a 0x1ef2598cd011191) (w 0x2402170c82905c2 0x1ef636c86db1662 0x2462598cd331191 0x361a5f6c7bd1a6e)))) (q (q (q (w 0x1bac6328849023a 0x33f44828d171202 0xb844778d331192 0x2c0528829000e) (w 0x67a632c91911ba 0x160e00d86f70b06 0x6c38b857b0331 0x31942c181f91a7e)) (q (w 0x20a417088ef17da 0x1c46e800b014a 0x232468989c29a67 0x350a4e1c9011a02) (w 0x160c69989c30b8e 0xb844778bed03f2 0x2c0528829000e 0x122a005cc6511ba))) (q (q (w 0x73c46e40a588ea 0x270e36b8cb685c3 0x2fb6107872f0c39 0x188c30e84cb1af1) (w 0x1b2c38b4c658e26 0x1b646808900996f 0x27ec689c7171192 0x20a42e083d30b06)) (q (w 0x1ef438b45838e5e 0x67439781970716 0x15ec6ba41978036 0x65e4148583032e) (w 0x35120cec01b0331 0x67442481eb0f7a 0x676414819711de 0xfc448888891925))))))))) (q (q (q (q (q (q (q (q (w 0x324e39589088b07 0x34ce36086cb1ae1 0x18744fd81af1a25 0x20a46998c930b82) (w 0x24241708905033a 0x67646e80070016 0x4d40ef83ef03a1 0x23bc0ce85d310ce)) (q (w 0x1c0c48829032e 0x626005890911ba 0x1af42b3805d0929 0x56433c871b0d6e) (w 0x2b541c583951202 0x2f9c0cf801f0b82 0x244c2bf85f71766 0x6240ac89950036))) (q (q (w 0x242400382e1120a 0x5644f441898016 0x6766938918832f 0x24120d7c0df16e1) (w 0x105a0cbc197033a 0x65c695419d83d6 0x354c2b141979232 0x6620e8c15908e6)) (q (w 0x37c4f389010222 0x6c0e889050872 0x1f40c380ab1052 0x2464055882917ce) (w 0x24240c481970036 0x2ae46e80070016 0x34c2057c32b015d 0x83c03e818502b2)))) (q (q (q (w 0x5cc0eb8866832f 0x339a0e8c12b01de 0x2ecc2bd8d710d6e 0x24040b281990a5a) (w 0x65c414801b03a2 0x2c48480ab11de 0x74642488dd000e 0x7440cc89e91a75)) (q (w 0x23bc0cb88290036 0x1c00589090156 0x174c4a441d191ba 0x33f448284730ac6) (w 0xe2e0cb882910ce 0x23221cac50b0c35 0x12562dd8c191ade 0x27ee2858451090d))) (q (q (w 0x14ec2c38d4b003e 0x240421c843d1226 0x34f224ac209092a 0x20a40b284950e62) (w 0x1640328209032e 0x2ac47781d10716 0x2c48481891232 0x3242003c00711ba)) (q (w 0x6ea005c5870b76 0x105a055c2090796 0x6261f7816583be 0x3bc46480ab1091) (w 0x14fc680858701be 0x240421c843d1922 0x65e19086a88157 0x23ba0e8c0df13cd))))) (q (q (q (q (w 0x1a7a1c5c20f18a6 0x2934677849585de 0x246439589b10cda 0x244c44685170716) (w 0x2b5608b8ce08717 0x2f9e1c58bb39202 0x1214298805d0889 0x11546738a370076)) (q (w 0x3066446851711be 0x23bc40483051489 0x3bc4248209040e 0x2404433813502e6) (w 0x6f260cc1d51832 0x23bc4a983ef1826 0x3bc4248209040e 0x1c09a817301be))) (q (q (w 0x6f643388dd03aa 0x18cc0de8a371201 0x22cc11e862f0ce2 0x23745f388291832) (w 0x266448c41bd8dbe 0x174c398872b11de 0x34125f3c61b0c46 0x145c5f34c13803e)) (q (w 0x6f646e81bd1833 0x1b440aa810301b9 0x11cc2464c938d9e 0x324e649843700fa) (w 0x25ec480838b0c45 0x34160de85170d9e 0x1cc44778c5317cd 0x18ac65989191a0a)))) (q (q (q (w 0x240436486df11ba 0x145c0de86cf12f6 0x11f4277861a8c57 0x1740438c930716) (w 0x145c3158485091e 0x25ec4808629000e 0xc0a1c5c1bd0d9e 0x62417f83ef04f6)) (q (w 0x81c4338809026a 0x14fc47780ef1092 0x3c488843d0156 0x237400384990872) (w 0x3064007c53903aa 0x2ae46e838b1052 0x1b3c0558ce71201 0x372055c6df037a))) (q (q (w 0x554081833b0a6a 0x15a44f4801e837b 0x16e4007890084f7 0xe2e17d8a448607) (w 0x2e5c48c866d0d52 0x75410188671092 0x126418188288933 0x237405586150c2e)) (q (w 0x1c1417d8c3e8607 0x2c42483af0836 0x7542c383031232 0xc0e05586170c2a) (w 0x24040bb806911bd 0x219c09a81d5001e 0xc0c477820f1052 0xe44217400f91ba)))))) (q (q (q (q (q (w 0x2cfc4a489188607 0x1b7c007830310ce 0xc4454b85d30e62 0x2374446891318de) (w 0x126600f8d508607 0x1aa435384cf09ea 0x183418185751226 0x1cc467a87310156)) (q (w 0x19b462e4303801e 0x14144898c128c1b 0x161c2d58c908c57 0x27a6262862a92f7) (w 0x1c0c00583af1091 0x161c39589190dd6 0x32442dc8d848017 0x27a400586210b0e))) (q (q (w 0x237418188ef12f6 0x1262005c00f0156 0x5646b9400f9226 0xc0e04388f08157) (w 0x56423989fb04f5 0x14c45b8427b80fa 0x25ee31486328933 0x2f9a4f4c6d7167d)) (q (w 0x30624fdc5110b7e 0x161c07d88490406 0x34044148c910a7e 0x24044648439087a) (w 0x3a59fc8dd0016 0x10525cbc5f50bee 0x36c4774c1387e2 0x36e10182091052)))) (q (q (q (w 0x174c2fa85551209 0x10ec6c186e90b0a 0x18ac2978007087a 0x36c4fd85bb17ce) (w 0x237400588c90656 0x319469240db967e 0x2c7c414852f041e 0xd1c06f80ed0a92)) (q (w 0x246436c87170732 0x1ba419589130dd6 0xe9c4a288668b0b 0x360c2c2862b91de) (w 0x1614681862a8b0b 0x360c06d8849167e 0x36e46e800b1192 0x360c06d85b919fd))) (q (q (w 0x2c46488dd167e 0x36e23684848017 0x1c4a2c2c0910919 0x11c4327462b8d96) (w 0xcac68649458dc6 0xd1259fc13d13f7 0x14d44c44be78752 0x145404d80c69833)) (q (w 0x30fe1ec89b08a2b 0x314e2c385951232 0x317634585030d4d 0x1aa4632c4ed0d41) (w 0x33fe19589729927 0x1a7a3a8c7510f1d 0x22245f8478f8cd2 0x25c0db4bf19222))))) (q (q (q (q (w 0x34162968b709a07 0x1154689c6290c59 0x5e4513860a9a4b 0x37c2c38d23144f) (w 0x11542968b710a8e 0x33f448089050dba 0x2c48488dd1a2e 0x14b42e385469a47)) (q (w 0x348c48c87bd08aa 0x349e46e8cfd120a 0x324429f85871851 0x21241e98d271202) (w 0x7540fc81ed11de 0x24640038439087a 0x30a600589091a46 0x22cc404813514f1))) (q (q (w 0x349e687820510ce 0x6ec693858311dd 0x232406f884907b2 0x340429f8b9f0b0e) (w 0x10e421e89011922 0x24246918919000e 0x349e61488dd0016 0x151c06f8587144d)) (q (w 0x349c22a852d0a9a 0x1ef467e89051852 0x2c4848d231232 0x1f424547bd91ba) (w 0x4540828c29894e 0x2234235845516e2 0x33f629687bd1052 0x11ac28184550909)))) (q (q (q (w 0x349e11586309a47 0x3a695c68b0d41 0x33f62e185b119fa 0x2412698cd2f1211) (w 0x283267eccfd05c2 0x55421b4d3387fe 0x351c48c4d3582b2 0x61c4144cfd99fa)) (q (w 0x1f421b4d378f7a 0x6f45a68d37007a 0x1554303890503aa 0x2424003843d0876) (w 0x1ef441481170016 0x34d44ca84369a6f 0x1c29681bd12e2 0x34dc2e987bd1052))) (q (q (w 0x242421e843b1a5a 0x161c67e88c90016 0x1ec0428436932b 0x34b62ef860699fb) (w 0x161c4ca853b1201 0x2eca4cac439087a 0x20a400589091a2e 0x2ece48c89950f7a)) (q (w 0x2cc269ac26b0c91 0x2cc648c88dd1766 0x160a5d9c2bd17e1 0x14e46b3458383aa) (w 0x26fa5f8c00b1212 0x160c6034d37822e 0x37c1ec8c530376 0x32445f8853f1092))))))) (q (q (q (q (q (q (w 0x10f41a08d371202 0x2c48480070872 0x1bec4ca87bd1052 0x2cc436b82e1120a) (w 0x9cc5d9400791ba 0x298c0fd841505ba 0x301c1a28d4107e2 0x1c6c38986f30732)) (q (w 0x23241958d831aba 0x23740058909000e 0x19b436b86fb132a 0x115467240079662) (w 0x3c5818c288017 0x1c489888d186e 0x24042cb854085c3 0x37c08081051092))) (q (q (w 0x10dc484833f01ba 0x1594626857f172e 0x10e421e82e10a66 0xb86003815b0dce) (w 0x123a2c1c3e506f5 0xb8617087bd8a1a 0x14d44c486531219 0x24403e88b3086e)) (q (w 0xb86003815b05c2 0x2e5c46ec5330ac9 0x1c373850b001e 0x212454d8900801f) (w 0x60c06f810d022a 0x122c274800f1212 0x10e41708087091e 0x18b2007c00702b6)))) (q (q (q (w 0xbbc34742e18d9e 0x18cc6af862c932b 0x123a598c6bd0d9e 0x17bc2aa4b978a2e) (w 0x241421e843b10ce 0x41424c400f801e 0x2fc603e81849767 0x55c65f4c0782ae)) (q (w 0x314e36b89849853 0xdea648c72b1361 0x15d42fd4cbf8dce 0x34ee048848e99cb) (w 0x1b4c1ba4d3d8a2e 0x16e436c85469a7f 0x350e13083769a83 0x351608b86e106b1))) (q (q (w 0x60c60d84811605 0x30a60ad86e71852 0x351e01e80450305 0x1b9c02d805d19a1) (w 0x354619483469a97 0x3a4b3c1d912cd 0x56c4c44d5988aa 0xcf417c82b89abb)) (q (w 0x98411c837706e2 0x359e0038913111a 0x30a26b4c5870e35 0x37c48289890da6) (w 0x10f421d853f1476 0x240400780070872 0x7440c14c299ab2 0x10e42388481120a))))) (q (q (q (q (w 0x12066ac8901001e 0x223400389031851 0xc144774c29801e 0x23410782831012) (w 0x37c0c1818100d2 0x10dc581890513ce 0x1204326824b04d2 0x1b946ac89010872)) (q (w 0x3c44680071206 0x18a41158c291212 0x23bc0d384169013 0x80c107853b1092) (w 0x279c06f818103aa 0x2c0c1ba890507ca 0x19341348437067e 0x240421c843d0902))) (q (q (w 0x240c31486e51ab2 0x30a6007888d000e 0x1b5c54485350921 0x1c3148913154a) (w 0x1934134843708f2 0x18a46ac89010902 0x2024007888d1206 0x1c3728c291212)) (q (w 0xcfc67e829288f3 0x98432483771ace 0x223448184791166 0x18a400386e5001e) (w 0xd62007c00f08b2 0x359223cc3370dbe 0x56c6b544818ca6 0x14fc06f84810256)))) (q (q (q (w 0x1c21c843d0876 0x12064868d591202 0x1b7c11e810306b1 0x3e00784808923) (w 0x922240c0910309 0x8f423c480985a2 0x30a61d48416911b 0xd9a67ec083090d)) (q (w 0x8c3e94d5992ca 0x3596492801f0032 0x359e08181130fa5 0x158c2b2847b1919) (w 0xce41aa4c8d8dc6 0xc2c4d24d6b847a 0x1a2418686a0934b 0xdca6b7c71914ae))) (q (q (w 0x14842ac4d738dca 0x13c402e847c9aeb 0x12726bcc485091e 0x307a6c0c4bf0ade) (w 0xff44d94c1f8dc6 0x11c1244d8587f2 0x362e1ec88469b0f 0x1fea6c6c629121d)) (q (w 0x28fa6c7c1fb03ce 0x1cb438c4a3f83f2 0x3f43a24d9187a6 0x8c3f94d9381d2) (w 0x365641b8019003e 0x365e280850b003d 0x366609e896506c9 0x360268dc1d71a35)))))) (q (q (q (q (q (w 0xd1c38080310e8a 0xa326c0c3450e06 0xd1a01bc03f006e 0x1b7400548a7914e) (w 0x28761da8a1c8017 0x158a6cdc3b30e05 0xf4c38a4d9d82b6 0x26426cfc6bb0d92)) (q (w 0x2f5411949918b6e 0x1dec3a0876d0296 0xb143824da18efe 0x15626d1c3b3068a) (w 0x36960a5836700ae 0x281a6d3c4d708d1 0x2f9a6d4c3f10bba 0x1f326d5c21b043e))) (q (q (w 0x36b60c08b2b0202 0x56c42d895d1101 0x36ae6d5887c9b5f 0xfdc0c780ad03a5) (w 0x7fc3b287fd148a 0x135c25b883d0f16 0x336c3038ab3177a 0xa9400685210aaa)) (q (w 0x2b62ef88a11112 0x1d962f783f7140d 0x36c6329888d10f1 0x1f346d9c11316c5) (w 0x36d619b815702a6 0x159a6dbc4071949 0x47c52e4db982b6 0x57c4da4a5d8dc2)))) (q (q (q (w 0x44c12f87cc936b 0x36d4446849106ee 0x54c3e64db5866e 0x8f41494dbb82ae) (w 0x1f3412f807b1b7b 0x22746d881030226 0x22a26d8cdb50dca 0x22141aa86db1a2a)) (q (w 0x345619b8405070e 0xa5c0f5806902f1 0xd5454b82cb110a 0x8f468a82b90dbe) (w 0x42c0838891107a 0x36c440e88a30432 0xcdc1ae8b6701be 0x36fe36f8b9c9b6b))) (q (q (w 0xa5c68a82b90596 0x46401c8891107a 0x36d43e68a5d0476 0xddc5b3835d04be) (w 0x345619b88a30432 0x36d611d80390525 0xd3c67487651109 0xa4c14a885b06a2)) (q (w 0x1f340af8059112a 0x4ac451836d1b6a 0x7ac0b94351819e 0x33a4190888499d3) (w 0x46401c883d052e 0xdcc03187cd0476 0x345409580cf06a2 0x37c6d8881d066e))))) (q (q (q (q (w 0x1f3402c8dbc86a3 0xd44067836f1b6a 0x345620389d886df 0x86411e8355152e) (w 0xd4435b83371146 0x1a414b4db586de 0x7ac20d817905f6 0x228c10c83d5107a)) (q (w 0x22146d8881d01be 0x1adc1aa83991b6a 0xa3a1a8c33706a2 0x9641b88db185da) (w 0x1d921a8c36f06a2 0x8f41a8436f826e 0x36d61b7885a86a3 0x1a8a1a8c3511119))) (q (q (w 0x99c5884dbd8a2e 0x370632988789623 0x1a245884dc386a2 0x2c466e1889d0dca) (w 0x1f9a5abc47116ad 0x29940114dc38f52 0x18b460d84510a6a 0x1582532c66d0c5e)) (q (w 0x1ad4391851f0ba6 0x1a1c53288a90dd6 0x11c413486470cfe 0x884451821f16ae) (w 0x194c44e86290dca 0x18b42c38a6e94cb 0x224422a8ce714df 0x1bac35a851f0a42)))) (q (q (q (w 0x37163148221043e 0x22726e3c5df10b5 0x299444a86531b8a 0xcdc1a888790dbe) (w 0x14846b4853a9b8b 0x115415c88910dee 0x18bc31682430892 0x37144548a4d0cda)) (q (w 0x228c10c8a65112a 0x18a436f8b11066e 0xd4443c8653113a 0x29962cb8ada86a3) (w 0x2c4628e820d0189 0x5e24c6c98d0aad 0x1b4c1ac4dc580e6 0x7c01187cc9b93))) (q (q (w 0x4f41b34dcb8032 0x373e1218aa49b9b 0x1ad26e8c3ff10b5 0x374e110821f0a42) (w 0x373610f821d1b99 0x375637585dd0e45 0x25a26ebc66b0e01 0x13d400f49698b2a)) (q (w 0xd4467c88809bb3 0xd461a888811ba2 0x216a6e9c6eb1ba5 0x87c10e83670292) (w 0x312e2988c4a9bb7 0x377636f83bd1ad5 0x20f26efc1e902f1 0x37c088834b076a)))))))) (q (q (q (q (q (q (q (w 0xd4443e821b043e 0x1ad428f889116e2 0x36aa6f0c21f0442 0x16cc6e54dab86a2) (w 0x156a6f1c8a30b8a 0x19fc6ea4de582da 0x194c43c83210d46 0x11543168629113a)) (q (w 0x140c37f86690dba 0x161c2dd8de31132 0x37c6d5888519c2 0x87c1a480ed107a) (w 0x22441a8887d0436 0x153a6f0cde1103a 0x29ba6f1c6dd08aa 0x1b7422a8de30c52))) (q (q (w 0x34b2537c653113a 0x1bac6f04d2d83c2 0x379e1b388809bc3 0x226442d8cc91079) (w 0x37826f4c20f0402 0x3ec1a54dd39ba6 0x21f410d821f076a 0x2adc43e4de186a2)) (q (w 0x161c55c4deb86a2 0x20f41d383449bdb 0x87c1078203110a 0x26b41a8887d0436) (w 0x3ec41e4def8e56 0x21f42c385c10a7a 0x374c4548def06a2 0x37be6f5881d0a42)))) (q (q (q (w 0x5f40958dc71295 0x5f26f8c0911b8f 0x37c444c4df38122 0x103c21588849be3) (w 0x5f4034828305f6 0x33e41b383e50256 0xe6410d821f043a 0x21c6dd8180881f)) (q (w 0xd1420788811b8e 0x86c10f8df110f2 0x103e44c835110fa 0x1b5c6ddc66d0e35) (w 0x11246e3c53b0b0e 0x37ac207881c9be3 0x2b442d440f9bde 0x2b60ea8201110a))) (q (q (w 0x21f410d821f0691 0x103c06f8df586a2 0x2264533883d015a 0x14846f5881d1bde) (w 0x1c5a056c35110fa 0x171c41e440f8b82 0x21f41cc83a70e2e 0x2c7a6f7c6d906a2)) (q (w 0x2c7e36c85b9196e 0x37bc41e86cb0359 0x22446e988a9074e 0x32de1a8887d015a) (w 0x141dc875101fd 0x1d46152829b001a 0x1d440d381a3157d 0x2b440e8cb70347))))) (q (q (q (q (w 0x87c1a283491ba6 0x1d461a8887d0436 0x2fb465bc4eb0c45 0x132c442801f041e) (w 0x1f3441e8d41074e 0x44408286cb0dea 0x2c7c6768717022a 0xd4443e88a30732)) (q (w 0x22641a285b90db2 0x22a410d821f0ea2 0x21f405688911ba6 0x22a23a8c81d06a2) (w 0x1d463a88dd30e56 0x68e0568dd30345 0x87c29386f10d69 0x5345034b1f8442))) (q (q (w 0x182466d8bed8822 0x37be2ee800d0012 0x2fb26fbc4b70b51 0x37bc6fb860703ce) (w 0x1d5c3e385dd163e 0xe9c07f874f0eaa 0x22646fa83450346 0x1410f8ddb0ea2)) (q (w 0x374c10d800d0012 0x161a8887d015a 0x262ee81f90c0d 0x26b2006cdb50009) (w 0x2b444885b90e5e 0x20f20d1cdd31152 0x4dc0d182091a36 0x141a8887d10b6)))) (q (q (q (w 0x1e5420189508347 0x7840b6878d0aae 0x37341a286070772 0x22642ee8df501da) (w 0x87c00688850346 0xa94150829b0436 0x141a8887d1ba6 0x5b42018a068ea3)) (q (w 0x1f146fb860903c2 0xee43c687930f2a 0x374c15282a10536 0x21f407685dd015a) (w 0x1aac51d429b86a2 0x1e1c150cc1509ae 0x18246fb84b70f7e 0x37341a2829b03f2))) (q (q (w 0x17746fa80ed163e 0x2284444821b043e 0xd4443e80ad1ba6 0x2212002c751000a) (w 0x1444c81a3001a 0x364c4889c800b 0x379a056c8a31b95 0x261a0d1c12b02b6)) (q (w 0x21c245429b8c52 0x55460c42a588b2 0x272c2998dd88ea3 0x5645a189890ac6) (w 0x191c15287510f9a 0x228c371862908e2 0x68a152c005112a 0x1444a821f043a)))))) (q (q (q (q (q (w 0x1aa4276868e8347 0xae433a821d8d42 0x228c10c8407080a 0xdc412c8b7689db) (w 0x86419084ed085a 0xa9444e8dc11146 0x269c06f8d6289db 0x22041a8887d0436)) (q (w 0xa9444e8dc109da 0x37d406f818089db 0xc146b188788eab 0x7540ff84190ffa) (w 0xd141d3883d0eaa 0x86c10f8df501be 0x13b4442835110fa 0x1d541fb885a8eab))) (q (q (w 0x13b60d184ed110a 0x21f42e38ab71121 0x130c056475586a2 0xc3435086a90d16) (w 0x18bc31680470492 0x1b2437a83db14ae 0x86433689c31362 0x1d5436b83511146)) (q (w 0x1aa2056c4ed103a 0x37d210cc6730a22 0x2074056883d01da 0x22a41a8887d09da) (w 0x602261cdab015b 0xed441e82090346 0x13b61a8887d015a 0x2adc44885bb1359)))) (q (q (q (w 0x221410484ed103a 0xd141da883d0986 0x21f4056821f0436 0x26ac44244ed86a2) (w 0x147c53747558986 0x87c37582210d6a 0xd4443e8ab71122 0x179462c89468f1b)) (q (w 0x1e3443c832110b6 0xd141cc84c3110a 0x21f427688990436 0x1e3610f80ad06a2) (w 0x1d5443c86530019 0x1e3440e8de91b5e 0xe6406f84ed1132 0x1ad428f83451bea))) (q (q (w 0x88410d821f0dd6 0xd4443e8005112a 0x362618885015a 0x20f40828de11121) (w 0x6146a58dad0f9a 0x56c6f481811656 0x22a2056c005112a 0x3600680ad0e5a)) (q (w 0x1444a8d051121 0x20746fa80df01ea 0x361a8887d001a 0x344408dd119f1) (w 0x2b60d18d62801b 0x14b46d589c91151 0x37ac0768891107a 0x225406f80ad103a))))) (q (q (q (q (w 0x21f40068885000a 0x2272006cdf506a2 0x3443c8653054a 0x37d429681ae801b) (w 0x3440e8deb1122 0x20a2002c005112a 0x10fc313400d801e 0x2b621f87b2801f)) (q (w 0x1eda0d1c43f0f69 0x340400641af887e 0x87e08b8d668437 0x309a110c6e11a6d) (w 0x1b7467342a58dc2 0x130e36b860c86a3 0x26d2276c6e1179d 0x1b7c6b5460d8dce))) (q (q (w 0x1d563738cd08c4f 0x4a217fc1e305fd 0x17f2092c125002a 0x193a094c5f90952) (w 0x12422fcc64b0d86 0x16744a744918676 0x192e11a8c048bfb 0x193e2c485930939)) (q (w 0x318a3c6c5c1187d 0x143cf47938046 0x132e26587188f2b 0x5d23cfc5190c45) (w 0x17742ab47b3827a 0x19d41eb87188f6b 0x1f3609885568f6f 0x145c2dd82090c45)))) (q (q (q (w 0x97c14947fd8e62 0x13bc4e9481d80f6 0x49a414c5670aca 0x14ea41ec01b0026) (w 0x1d143ca849d0b1e 0x2a0c29d485b800a 0x44c66748798b3a 0x554081818090fb)) (q (w 0x221610781869103 0x222652e86d312e1 0x12b422085cf0a9d 0xffc50348918942) (w 0xa3244ac1490bde 0x24414a489984b6 0x269444c82b8913b 0x160444884af00f6))) (q (q (w 0xf2c11386d30676 0xd641e483cd077a 0x222408b86e106a6 0x7c441d4581847a) (w 0x7943fc48898ff6 0x1872444c88903b6 0x170438d4891996e 0x14442df861e9133)) (q (w 0x14ae2b8852a9143 0x53a2b8c1f51945 0x228e1b2836300a6 0x22a602c805d0ac5) (w 0x253e37184711601 0x1c8a4b8c45719f9 0x26324c3c6f10bce 0x155a4dac1370bde))))))) (q (q (q (q (q (q (w 0x1c922f4c1370bd2 0x1eac234496192c2 0x179c2f689b293a7 0xcb44aa4a5d800a) (w 0x1aec367854e92ab 0x182425b860694df 0x29fe0028a7e896f 0x22d255bc0051619)) (q (w 0x1439a48b5800a 0x4600280108e6b 0x292239cc0050e71 0x143a24a49800a) (w 0x1cee002873a8e8b 0x1dfa3a0c0050e81 0x140d5477f800a 0x1dee002877a8357))) (q (q (w 0x1dda39fc0050e7d 0x141534777800a 0x2c060028ba8854f 0x26ca586c005189d) (w 0x1462049b3800a 0xeee00283ba963f 0x2e825d4c00517b5 0x146504ba1800a)) (q (w 0x2f6e0028d84979f 0x3602453c005114d 0x146c94bed800a 0x160028da09833) (w 0x28920b2c3f702c9 0x97c14a4c278752 0x1dd412b4c3f80f6 0x1e2c3e147758e82)))) (q (q (q (w 0x313e4eb892a9883 0x31661fb81e7082d 0x2e6a631c7410efd 0xb243514ca18c52) (w 0x1cd43a44ca385a6 0x1d043b7407580ea 0x162430347498466 0x17743944cb78baa)) (q (w 0x6400f87f4999f 0x1a7a668c9370046 0x127267cc6730a1a 0x16d46ca4cfd8e8a) (w 0x7cc6364d018b92 0x2ce419d87f29a6f 0xefc5844d4b86aa 0x359e0ed881a9613))) (q (q (w 0x35ae12983fd14a9 0x14d4373815d0ac9 0x145c33686a89b03 0x132e26484ca9b0b) (w 0x1c5438c86f50b99 0xa5404487f28b9b 0xec14749f993f2 0x7a441d4d93852a)) (q (w 0x3b44264da183ba 0x2a2a6d6c0f51b57 0x36be2fc8a8b844a 0x1efe3c387bf0b49) (w 0xd141a380310e91 0x264c1738a548e93 0x16742c78bdb1366 0x267a6dac3b30746))))) (q (q (q (q (w 0xac41ee499f8e72 0xb8c34242b18552 0x168407d8ace9b83 0x373616b80a09b97) (w 0x350a6e8c3a715ad 0x16545e54d438dca 0x115c08a85489ba7 0x152401c84869bb3)) (q (w 0x4f41b24ddb88ae 0x155a6f3c32b1bc3 0x6da6f4c5ef026e 0x1e7404680d7013e) (w 0x2c8c66a81870302 0x3d407d883710ae 0x35e25282ad01be 0x198433185170d3d))) (q (q (w 0x1c526f7c4231bd7 0x37d633086670dae 0x14f2650c6e51941 0x14844a18df98b2a) (w 0x198c608892f1bea 0x35c20e84230cca 0x12ac2528def19a2 0x35e20e8421095e)) (q (w 0x199433086dd1af9 0x35c6f7c9251afb 0x2e6e3728b9a81af 0x1d326fac4610bf1) (w 0x191a3a6c6650cc6 0x1994331864900ce 0x1e726fec6c71bf7 0x2e741ab86d501aa)))) (q (q (q (w 0x37ec36f86650cce 0x37fe06b88d7083a 0x38063d887a908d1 0xacc6ff86e50815) (w 0x37f66fe840b856e 0x37fe33286631821 0x44c1a9874d1a69 0x37fc4978de1106e)) (q (w 0xcdc4758dfd0f3a 0x102c36383290676 0xacc33180d711ae 0x35e20e83e50cca) (w 0x102e329823d1181 0x1d3632983211181 0x61a06bc0d7127a 0x295269ac185019e))) (q (q (w 0x9445544de184a2 0x251c2f58ab69553 0x7740bb4dfd8e4a 0x380e07a81749bff) (w 0xdd2702c37311d5 0x2212671c37319c6 0x38260438e07822a 0x382e475889510e9)) (q (w 0x2ac46f74e0d925e 0x24bc372864708c2 0x24f433186651822 0x92c6fa4e0f8e9a) (w 0x23ac09e8d590ab6 0x37ac66885dd1c1e 0x36543328c11125e 0x24f425284ab095e)))))) (q (q (q (q (q (w 0x35626f5c6630e9a 0x4f42ad4e0f827a 0x274e3a289d29c23 0x2ad61bd84611569) (w 0x215a709c6e50ca2 0x37ba70ac9431aaa 0x1184475813d1aea 0x24bc32485f90dca)) (q (w 0x24f433186651822 0x12ac2578d950e9a 0x7441ab4e17894a 0x18b449282490892) (w 0x9ac0098d7d0c5e 0xab435b86c70dca 0x37ac21486610566 0x198c3328c11125e))) (q (q (w 0x74670b874d127a 0x1afc550822b0c5d 0xd741ba88d70652 0x35f44928d750256) (w 0x1184608892f0cc2 0x9ac33286630c8e 0xacc70b81d11bf6 0x36543a6893d01ae)) (q (w 0x74625284ab095e 0x10a61b386b319f5 0x98423088eb027a 0x24bc32486470496) (w 0x37ae33186651822 0x7446f586e51c15 0x198c3328c11125e 0x12bc6ca874d127a)))) (q (q (q (w 0x18b20e8c4a50956 0xab4252c62f1b0e 0x35d26f5c6650cc2 0x37ec230826b165e) (w 0x1adc35f86490c8e 0x24bc6be89251bd6 0x35c15983211822 0x19943a6893d0682)) (q (w 0x14a435a4b2f8cc6 0x37ee086817c9bd7 0x2bb2705c1430aad 0x24bc43a864708c2) (w 0x1b941ae812b02b6 0x24f406b86650cc6 0x2cbc46b81d10e9a 0x40c089879c81af))) (q (q (w 0x602576c47512fa 0x22544754e17820a 0x11c443a892f01ae 0x2c1206bc74d127a) (w 0x250a582c399161e 0x2bc4587c5870e36 0x2c141ab80df0a7a 0x256449788570a42)) (q (w 0x199c35b86c70dc6 0x235c32386610566 0x7443328663165e 0x249406b874d127a) (w 0x18c58940d79afa 0x1d360ad818483a3 0x11c44978b6f10e9 0x1a7c47e872b1286))))) (q (q (q (q (w 0xc9c33186610a3a 0xc9e15982ad01ae 0x191c37286e31c19 0xc9e19386630cca) (w 0x21d2582c1f91351 0x24dc523c2fb148e 0xc9e06b88fd064e 0x18ba589c4d919f9)) (q (w 0x2cbe3328661047a 0x2e6e33286631735 0xfc420c81e710e9 0x24dc17d8b9b11d6) (w 0x383619380d711fa 0x92c70cc9f306c5 0xda40e388749c37 0x92c1f88e190832))) (q (q (w 0x387606b88fd05f6 0x2efe09e8bbf19f5 0x7545df8aed106d 0x118449783f10832) (w 0x387432485f90dc6 0xc9c17d86650cc6 0x2262576c0d711fa 0x250c42b86490d6e)) (q (w 0xe641d483a70496 0x198c333841514aa 0x23f417d86650cc2 0x383457688d701ae) (w 0x2bb606b88fd07e2 0x3442706c52d1a81 0x34462dc86d90a5a 0x38761fb81df0831)))) (q (q (q (w 0x23aa70fc9f10ac9 0xc9e1938aed1736 0x7ec576c3231029 0x2e6e06b88fd126e) (w 0x32b44a183a911ad 0x7d442b88371132 0xc8c40a889983de 0x304c20c83991736)) (q (w 0xbec330866707e2 0x1b1c35b80d711fa 0x19843338898995b 0x10641cc86c70d6e) (w 0x226606b88fd05f6 0x17743038947161d 0xe6444c89371736 0x24bc35b86610cce))) (q (q (w 0xbec57684150dce 0x32b447580d711fa 0x2bb62c380089133 0x23f444c83f710e9) (w 0xea470a489981ae 0x19843338399074e 0x18b46f6871a961f 0x250c49286d70a42)) (q (w 0x199c1cc83a9161e 0x38125cdc6650cc2 0x8ac1a283290656 0x5fc032847c995b) (w 0x254c05c808b091a 0x161c42b8837037e 0x2a646e580f501be 0x24944a183df13ce)))))))))) (q (q (q (w 0x18c436e86d70892 0xf940ea8cad0c5e 0x154c5cd84150836 0x198425582b7055a) (w 0xd0444c82fb0cca 0x22e06b88fd064e 0x215c0df832312a5 0x27dc6e5858701be)) (q (w 0x24944a183df1532 0x18c436e86d70892 0xf940ea8cad0c5e 0xadc15684150836) (w 0x23f417d86650cc2 0x1e7205cc34101ae 0x20dc0c1815902aa 0x161c2a180df01ea))) (q (w 0x1c6c145823f0892 0x249436b862f0c5a 0xe641d48b0f1286 0x199c045892f0172) (w 0x23f444c86650cc2 0x8b81ae 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,144294180267714720978730915843553859092484),(3,1491011),(4,436899747228819481),(5,14765711573),(6,548888),(7,27112816739),(8,1805979735667294212),(12,1053962173398220933),(15,1053962173398220935),(17,1053962173398220947),(18,702641815212294172),(27,792726454290980997),(58,19948751844240868136501252),(69,1058443230553882677),(74,62871263855893024783581320),(82,127006747459719),(83,66497856775238581711192197),(85,999917328669024391),(86,26643054691),(87,562980193548083220),(104,9445746397715132317841),(107,15772164273),(109,127007553347780),(146,954862087519273109),(148,15034212566),(150,382823562593116179),(178,35738154688537),(179,118209782243481),(196,292766964819157017),(200,9224371956933029240979),(203,1153051260939149481),(206,292768064666312729),(209,27381252195),(212,882795695307456572),(213,1842030525603495980),(214,1139527817807241369),(215,26374619235),(220,1108003719927685270),(222,968373436022988947),(231,5839020087),(232,91819959591047),(268,1153060607928934576),(269,5704802357),(270,1153051262415405230),(271,815235655193903188),(272,990910129817165977),(281,1315075283132653572),(292,810742502202318980),(299,10847144907794660253702),(309,819750800968704134),(310,1035923583082487942),(311,1035927981531652230),(317,1053966022292480135),(333,127008022913193),(336,436896998047211552),(338,8117535783463230546077),(339,1806001728584532012),(344,864795044384989340),(368,134156258009284),(383,35737282273297),(385,15100747909),(396,633896029395852146353091379345),(403,15772475569),(410,15089697890763104739346),(424,14765695186),(425,103366241058964),(430,1107989974220185750),(439,47833118138393),(440,104465886920854),(444,846776247090651269),(453,97311141396511),(457,30240126787609),(458,1013431976714674336),(475,117268165960611931365933084),(477,307041168527758110209454997532),(479,8633945525139679756445),(490,8633927506343123763357),(496,9298023803795214139540),(500,562985691508899871),(505,562996688168656921),(517,129204764319847),(519,77380587633871626576560285),(532,3210048751038498021398),(539,80273342496835),(544,887298196832829572),(545,896305396087570564),(546,950348591616016516),(547,124804368744580),(550,178125984538628),(551,120960574922900),(564,1468229558850871302),(572,100617461989524),(574,1035945575865442438),(576,92919471218838),(584,99517144965267),(586,1153051260939018415),(588,14295400595),(590,15053020595190753755202),(592,923326993851793540),(594,9003074081739215569064),(595,932334193106534532),(598,986377388634980484),(600,119860593524899),(603,53332622811168),(609,140754468438203),(613,1153060606586691772),(622,436900846203305999),(627,68725785616399),(630,990909030104211589),(639,32039854998555396720312336),(650,7563957791726800871560),(661,14757823148216879308818),(676,120960574849172),(680,34088551882774),(689,122060220711062),(692,123709488226454),(696,292766964148019217),(704,8265100717857529208985),(705,9076622340864584368191),(706,114362498228377),(742,5192923329947888899567644306800796),(748,436899747496984607),(749,463924093772251215),(756,409875400349704217),(764,130857387475110),(766,68725181653069),(774,968374537145360519),(777,76473782561664169179316385),(787,103366643851433),(789,9445872510601273245907),(792,15839297700),(795,17613609726801645458219823203482648580),(805,9334921796642577686697),(807,123314344747336099095494722),(821,200118431744044),(834,1648378493358686254),(839,131407076245678),(908,1153060608667254972),(910,436896997308620825),(922,1751936540138848260),(923,30239120154649),(924,1769950938648330244),(925,1787965337157812228),(926,1153027620096827559),(927,1751958533056086060),(928,1823994134176776196),(929,3318039),(930,1842008532686258180),(931,7748447747163028619411),(932,163426221028544491710826299398),(933,1139534415078768788),(934,968374535937269896),(936,127008022667411),(937,3318037),(938,968382783818088601),(939,3186967),(941,14966300734),(943,139104663273524),(944,3350807),(946,47833118138390),(947,3318043),(948,3318049),(950,3252517),(952,3350821),(954,252559716987521837668862312452),(955,1769972931565568044),(956,14757656497436332810258),(957,1783483730447679532),(958,14905230450026009223186),(959,1819512527466643500),(960,1108020212937572502),(963,14352044320389790793794),(964,14499618272979467206722),(965,14794766178158820032578),(966,1153060607928737949),(967,140753461969005),(969,8634058124478226407589),(970,2804215883863232135172),(973,3350847),(974,129202415255684),(975,1153045214430232721),(976,3219781),(977,3252549),(978,3318085),(980,3252551),(982,14942340130748496445506),(983,14647120165776485146642),(984,14610298737421724516418),(985,391843405828882440),(986,53332153090070),(987,1153060607593193645),(988,127008492937429),(989,3252585),(990,13758922888),(991,2150173130585465956269840052797468),(994,3318109),(996,12950091770787864870978),(997,3318111),(998,423386199231766547),(999,80273342496875),(1000,756685010740740136),(1001,954843394345042004),(1002,864771401797632064),(1005,1134987379439861884),(1012,963850593599782998),(1013,819735405523927094),(1016,1035908187637710950),(1017,684627416702812184),(1018,1008886589873487968),(1022,123709353894045),(1023,657604719426961424),(1028,810740302977540228),(1029,1153060604975915181),(1038,824251651548455047),(1044,9076807008793224503446),(1045,810728206269186100),(1054,954862087519248519),(1061,8634116662475879710870),(1069,20771337580031890127038055711911231492),(1076,80273342496798),(1084,563017029335531597),(1086,815239503753126021),(1088,968373436425642131),(1090,1013416029299310728),(1092,85771571437601),(1093,7084373967159050666048),(1094,100617462030484),(1095,127008693756039),(1096,1153045214430617760),(1098,5838921759),(1102,96768366002329),(1104,9445746397714998100125),(1105,688320656035437137980463185938),(1107,2150098844208105591415719610859524),(1108,122060220211335),(1114,2150098844208105591415721020260358),(1125,14295892104),(1134,1108007568822427798),(1135,15101239432),(1144,15100608645),(1153,7268841412844082880644),(1155,391848905400533023),(1157,1040455772025577638),(1159,1040455772025577641),(1162,633901772789709572763544789148),(1163,47832447229983),(1165,35738154696735),(1186,130857387614374),(1187,8389378110),(1188,68725785419807),(1189,51682885672982),(1190,6383316631413488566420),(1191,127008694296791),(1192,6308913214),(1194,382838957635182617),(1195,382838957366747161),(1196,9002880402216092672153),(1197,382835107532316694),(1198,68725986746399),(1199,130857387319462),(1200,60477300727830),(1201,51681207705622),(1202,51682885394454),(1203,35737684926493),(1204,563003285574426644),(1205,92919739514929),(1206,47834460512287),(1207,1098995421160833157),(1208,959381083127947397),(1209,270245118056046617),(1210,130304208502836),(1211,130306355986516),(1212,9445872512251077689564),(1213,134155922342052),(1214,92919471218836),(1215,869283249036984350),(1216,140752589668572),(1217,51682885673030),(1218,139104597328068),(1219,7382720599),(1220,127008023134358),(1221,8389509214),(1222,60479448473622),(1223,60479448473670),(1224,1099002018432434381),(1225,8389509182),(1226,131407076245681),(1227,67076518060087),(1228,68725785501751),(1229,15101116552),(1230,869283249036443676),(1231,163424406791147737239764647940),(1232,689132662241525788),(1233,1112523260997050516),(1234,8633945523490613698722),(1235,30240126828564),(1236,35737819283488),(1237,1153027620096778400),(1238,140752589652128),(1239,7382745139),(1240,140754468700348),(1241,262470492037476332793191841836),(1242,60478978252825),(1243,1098981675319402643),(1244,968383332164452484),(1245,1107986125593690175),(1246,9445872513898734166197),(1247,1098999269787607188),(1248,855784545856962695),(1249,140754468946140),(1250,5192923329947815094563755007525026),(1251,53332153073696),(1252,1139527817807241364),(1253,13758939272),(1254,1053947328648847525),(1255,114905475432540),(1256,1153060607593390268),(1257,30830486412040401280090116),(1258,69822808711137822655037572),(1259,15503892644),(1260,855784546259771542),(1261,9297843613625530097688),(1262,6641553030194527731764),(1263,7822144650911939199040),(1264,725165861937872960),(1265,725165861937872926),(1266,11342733448),(1267,47834460618772),(1268,140754468946108),(1269,6510305342),(1270,140754468847824),(1271,16980492513),(1272,116010759012502),(1273,6308741171),(1274,140754468847792),(1275,382843355748802580),(1276,69821960097858387293913112),(1277,35737819324438),(1278,131407076188334),(1279,1071980420332527792),(1280,77379886544987041975279776),(1281,16039788606),(1282,1153060606787821737),(1283,51682885484566),(1284,869294244422164616),(1285,968358042658701342),(1286,689133764974657566),(1287,968374537145335958),(1288,118208439959606),(1289,1139511323186667668),(1290,106114214838408),(1291,9445872482559699689625),(1292,35738154885152),(1293,32989040254996),(1294,563017030140600349),(1295,74357940935342691024781490),(1296,117111746961556),(1297,720660063086346385),(1298,8389361724),(1299,7231560576637681737748),(1300,87971199107217),(1301,8389492796),(1302,15905824828),(1303,648554083757924382),(1304,436900847075713049),(1305,35737819299878),(1306,720662262310830213),(1307,15168348324),(1308,74357940935341591244529842),(1309,53332153090118),(1310,45633759518740),(1311,83569393803297),(1312,274854729019115366590001463342),(1313,2251609940124593083105291987853375),(1314,35737349390367),(1315,129204495327297),(1316,262468981064678267941168398340),(1317,6752237998240103989380),(1318,9335106447525834768546),(1319,32989040255012),(1320,32039854985043497856811012),(1321,1139544861311606980),(1322,34088551882790),(1323,9335106447525364908189),(1324,9003074081733309276242),(1325,16845889630),(1326,262472003526792244406432153644),(1327,1139511323186667653),(1328,8389492828),(1329,35737819324454),(1330,436900846605951005),(1331,436895898602479645),(1332,77379886400858107520745629),(1333,810733700538114069),(1334,114905475416096),(1335,1022438075987951764),(1336,9003029011654390005852),(1337,67626139820052),(1338,50583239548948),(1339,414377898519330836),(1340,184665178586136593),(1341,14362091615),(1342,4612100396326712680473),(1343,36876148667408660526800940),(1344,83015275585556),(1345,563017029805252677),(1346,81919790981188),(1347,1098981675453816996),(1348,4949487369053198098334472266375318),(1349,8634116660276118233255),(1350,382836208453320729),(1351,1098981675453817005),(1352,67623992074260),(1353,475423382946137693177195593753),(1354,563009333223923732),(1355,8633945525140149616802),(1356,563000536661000252),(1357,436895897662758932),(1358,382843355278901268),(1359,1098977826827509908),(1360,382835108740366361),(1361,51681409032214),(1362,139103388934308),(1363,108307600261140),(1364,3800308532600386084889),(1365,864776896871931929),(1366,436896998315434013),(1367,436895898602283028),(1368,53332153114694),(1369,436900846605959197),(1370,609126650398519927660924878935),(1371,33551491928950896100589612),(1372,108308070047826),(1373,247720521641435143),(1374,9224227824150620070042),(1375,53332488675360),(1376,6715317457704702353462),(1377,819702964561322007),(1378,30240126844950),(1379,124259109470341),(1380,238708374114467845),(1381,1108003719927218271),(1382,68725651243059),(1383,563000534983155732),(1384,120960574529669),(1385,963862685744357416),(1386,120960574726297),(1387,382838957232504861),(1388,292764215905927199),(1389,436900847075713053),(1390,1108007568553975958),(1391,292766963879641105),(1392,1098996520874180756),(1393,562985690770677785),(1394,67076048298015),(1395,68725181423645),(1396,13825794191),(1397,117658684162199),(1398,995348849801830425),(1399,6715317451105014849557),(1400,562997787881611284),(1401,562997787881611289),(1402,9002835366219214913669),(1403,6715263390865646936089),(1404,562996688168656916),(1405,12886466733),(1406,117657945956485),(1407,9076811512392852299974),(1408,212945636025492529259076435972),(1409,118210789040275),(1410,436884901674221593),(1411,954810955395702807),(1412,633896030576466281221154160797),(1413,1107994922022486151),(1414,2150168177918171692144604718940204),(1416,8301827550826086908040),(1417,2150170653798360943369593620054020),(1418,9002826357370088792197),(1419,68725315657759),(1420,633896029395829624506663829661),(1421,1153045214430601376),(1422,1153060607928934560),(1423,14905446628855839596585),(1424,1153045214095073440),(1425,87971467567237),(1426,9076870067985174544455),(1427,138546787377239),(1428,138552827412575),(1429,87971199107205),(1430,117111142907997),(1431,134156190654633),(1432,950367285595668612),(1433,9335106449724992143520),(1434,1040435979809603759),(1435,9445602261084499468448),(1436,103366240837765),(1437,1108012517094375535),(1438,62871448287302216013889668),(1439,391848905400557593),(1440,1035945576267300947),(1441,1108012517093875847),(1442,959382182505652377),(1443,124807187701924),(1444,124806717800596),(1445,8781690634858913120422),(1446,968391031027835033),(1447,140753462108336),(1448,1067447680156934276),(1449,9445795929613512597664),(1450,127008761372838),(1451,15503909030),(1452,1153027620096704575),(1453,77379886400858108795830432),(1454,1040432131183132807),(1455,9445872506202152796324),(1456,74357940782199410422628500),(1457,99517748904069),(1458,1108016912255041711),(1459,1107986125795221654),(1460,626473528607483721824894992534),(1461,1040435979809628310),(1462,8301827554674377588872),(1463,68725315739679),(1464,14295908500),(1465,16376414413),(1466,1153045214430232671),(1467,9335106449725394895010),(1468,1108012517093662791),(1469,9076838540032023969863),(1470,1135011022027219100),(1471,135255904018630),(1472,9002970490149545255045),(1473,9334876759545986842757),(1474,9298194926832661831741),(1475,1135007169977704471),(1476,68725315715103),(1477,563003286043746333),(1478,810733703222796349),(1479,63777589254200074196631684),(1480,1153045214564942031),(1481,7859263343234412232836),(1482,6752265019837868179496),(1483,15101100168),(1484,6752319063033396625460),(1486,1098981675319574661),(1487,436895897662758937),(1488,14647012062339038109700),(1489,869298093987987519),(1490,1130538760830238870),(1491,51680737746969),(1492,119989023840504593755922457),(1493,2287643990609495269397),(1494,490942942623146004),(1495,34088551628819),(1496,34088551653395),(1497,14295441555),(1498,88520819679252),(1499,53332421550148),(1500,53332421115933),(1501,53332421550112),(1502,436899197338517535),(1503,391851654649405465),(1504,247715573772001300),(1505,9445872510600199241915),(1506,1108016365720846543),(1507,9003002017000365400221),(1508,60479649538079),(1509,436900847075991583),(1510,139102516822221),(1511,144296838723706290810476723457673614475268),(1512,981897982156210240),(1513,3691388975),(1514,247725470047715335),(1515,7674638256169058181253),(1516,67076518010911),(1517,262470492037476332793527459884),(1518,279253416822431769),(1519,563003285440167968),(1520,16912310332),(1521,1098999269653364757),(1522,8389484636),(1523,562985691106394148),(1524,68725651243067),(1525,8187682863),(1526,170161456337575601869779096912309474443270),(1527,6308634671),(1528,87971199107207),(1529,1098981675453816980),(1530,1139542110049312935),(1531,9298127387684947132540),(1532,30239858483222),(1533,563000535318634528),(1534,68725651284027),(1535,382828510462550021),(1536,869298644079050780),(1537,1139516820879220884),(1538,1139516820879220900),(1539,100616052613255),(1540,77380587498735597255950484),(1541,876638),(1542,6308741179),(1543,6308765755),(1544,130857387704535),(1545,35738154885168),(1546,67076719501344),(1547,68723839295520),(1548,15089819494550180372486),(1549,108312969494662),(1550,53332488224799),(1551,127008023158934),(1552,35737349513248),(1553,2029367050631890780169),(1554,968378385771700374),(1555,68725651284021),(1556,562985691710398496),(1557,12818792542),(1558,1108007568553697430),(1559,67076719501374),(1560,7382483003),(1561,1139532207396995100),(1562,292768063391268881),(1563,70730204196258027511496836),(1564,32947139699609123953328172),(1565,32947139699609123953328189),(1566,1837529677708247086),(1567,824255500174696583),(1568,12876304794493026664514),(1569,1108012517094252719),(1570,981902380337037398),(1571,9445602263833748308143),(1572,12684599388),(1573,14295670931),(1574,118211594346631),(1575,963887429252333654),(1576,50583642480708),(1577,16980394180),(1578,959372835784401053),(1579,16040018014),(1580,53330676514847),(1581,127008023117960),(1582,140751381332143),(1583,33551602609418087808122896),(1584,138546787393631),(1585,262463237744553761983627837444),(1586,1153051261006373040),(1587,14942340134597927993410),(1588,14610298741271156064322),(1589,563003286044188704),(1590,563003286043754525),(1591,1053948428160475298),(1592,134153036538019),(1593,74357461301979076122427542),(1594,9297978721614351212598),(1595,959366236432547868),(1596,1098984424098521116),(1597,114362967720069),(1598,127008492937366),(1599,127008492937239),(1600,114362498031751),(1601,74357461319984127709347974),(1602,13288743047),(1603,13960265861),(1604,9002970490152766840979),(1605,122060220588167),(1606,8523395679379461947524),(1607,963817602948472855),(1608,139103322210492),(1609,140753327743152),(1610,792726454290939941),(1611,490934145456111620),(1612,32946623168259260972310589),(1613,792726454291169289),(1614,463904850171019311),(1615,463906499438460975),(1616,130857387352233),(1617,130855843766437),(1618,9076653868811560542377),(1619,141304157175905),(1620,563017030878896181),(1621,436900846606229533),(1623,1035950524204638342),(1624,99516540985477),(1625,9335178535360133865692),(1626,1139534415078654100),(1627,436899197473169440),(1628,756673462713983016),(1629,15839436964),(1630,140751448678576),(1631,7932955736241568268438),(1632,9297915703655429546024),(1633,64985961599428849659052072),(1634,92365487071272),(1635,9076798001593969991833),(1636,68725986549789),(1637,68725651185693),(1638,68725986730013),(1639,60479649800254),(1640,1008926177124515936),(1641,7785255666367503343748),(1642,87971199090823),(1643,959370086871089300),(1644,134155586674861),(1645,436896997979987999),(1646,134156258173092),(1647,6678478045741919027240),(1648,14765695124),(1649,74357424264358147099312296),(1650,123160269398222),(1651,134155184283858),(1652,292749920375586836),(1653,69520245214845237038596230),(1654,9445872506202488479932),(1655,140753327890608),(1656,99517748977797),(1657,563003285842878496),(1658,140752589668512),(1659,52232909922324),(1660,140754468847821),(1661,391858252256043033),(1662,262470492037476332790507159556),(1663,270246217769000985),(1664,9335047910074916995096),(1665,56825417187140972093513861),(1666,14430150804),(1667,9224480056519031406770),(1668,13893140616),(1669,118211258417287),(1670,35737819299862),(1671,103366241099924),(1672,1139534415213011077),(1673,134156258173124),(1674,869295345141883030),(1675,68725986992195),(1676,9002898420463094104198),(1677,238707824627228694),(1678,436878302859436054),(1679,563003834994450485),(1680,436884899660742676),(1681,14430150863),(1682,134156258173141),(1683,15839297573),(1684,436896998315532317),(1685,1153051260871901359),(1686,436899747228540953),(1687,6510272579),(1688,15033098307),(1689,5645383802672395051063),(1690,87971199082632),(1691,563003286044024861),(1692,436899747228540957),(1693,114362364010649),(1694,123708212846745),(1695,1108001519562055830),(1696,1139534415078768836),(1697,1040432131183288470),(1698,959366238378950809),(1699,108312164221061),(1700,1013431976714305681),(1701,604171565363247490315808981016),(1702,123709958095008),(1703,15973802199),(1704,98410317651988),(1705,122603935637559),(1706,9335178530960543547549),(1707,549493036112338997),(1708,423386197419933718),(1709,1040449725517054102),(1710,1040449725516931225),(1711,1067452079008948356),(1712,9445872506202152771741),(1713,92919001432212),(1714,981901280825409620),(1715,684600471889092632),(1716,9335178535360133562461),(1717,56628540252207),(1718,77380587633871626241056925),(1719,5192923327529963504891684208263325),(1720,1108007568553951367),(1721,1040435979809603750),(1722,47834460635158),(1723,436884901674221599),(1724,1076486769141743812),(1725,139104597328036),(1726,1925333),(1727,563003285574262839),(1728,122060220588179),(1729,67074706038837),(1730,140754468741296),(1731,887308094182588581),(1732,139102651064525),(1733,9334917296341484306460),(1734,127006882062505),(1735,79171347292193),(1736,1139540462862344349),(1737,96768366002309),(1738,981897982155882520),(1739,1053966022494265479),(1740,423386197889835033),(1741,563017029805056045),(1742,999917328065290393),(1743,9445872506202622533789),(1744,85764121763857),(1745,563000534513369133),(1746,391858251249369095),(1747,1468229559052197894),(1748,436896996973273110),(1749,7822122094977765023765),(1750,954848886466486293),(1751,71939720383737310022566057),(1752,860283747437953188),(1753,99517748945029),(1754,2535563671855448907461402873487413),(1755,9076667379610442653865),(1756,9076766473646994022553),(1757,1139548161054572732),(1758,130857723240624),(1759,103366241173637),(1760,1648378493358686257),(1761,3006791),(1762,184665178586120209),(1763,9335178504563673677892),(1764,1098994319703179412),(1766,1067465272343003277),(1767,139103388999853),(1768,382841706011574301),(1769,4612122919273994133535),(1770,68726859505751),(1771,13429792702689284948012),(1772,120960574496901),(1773,990909029970133125),(1774,106115422920873),(1775,130618134431408136),(1776,463904850171043881),(1777,120960574963860),(1778,3468379737510098706453),(1779,391847256133115929),(1780,47834258989081),(1781,549493036447842323),(1783,1925204),(1784,9335178509518388240466),(1785,761196308224721044),(1786,130857387212871),(1787,105181121517887267174752284),(1788,563003285440184340),(1789,5903665252851260653701),(1790,2535603288958688493228051057180703),(1791,139625333820366856),(1792,262474119257666047147430658054),(1793,382835107062530056),(1795,8301994206003068993669),(1796,1013427027099984005),(1797,423386199232012307),(1798,1139534415213011140),(1799,423386197419933721),(1800,423386198426705945),(1801,4827785482278566801817606686490711),(1803,959354691829022867),(1804,51681207705638),(1805,91815529660471),(1806,35737349382169),(1807,9076798001592157913238)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2611605,get4 s2611605 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2611605 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x235c05cc6df165d 0x26ca045c08b055b 0xe940d542b785d2 0x8ec14943df8736) (w 0x2342464667810a 0x254e3a287aa9133 0x230419386531279 0x4ac1bd408b8116)) (q (w 0x7e420c4b0f87ca 0x2e6e080879c965f 0x1bfa656c76d0ef5 0x252a6e5c6ed0b1e) (w 0x1b1c1aa4ded826e 0xa241364e058d6e 0xa14317428980b6 0xa1604586650cc2))) (q (q (w 0x105270ac1ab0fdd 0x1e741d4815d1376 0x19c4a1826f08fa 0x23c435b86bf0dae) (w 0x2e414288d71336 0xbec25586531182 0x24f4159808b0512 0x24dc06b88fd064e)) (q (w 0xa162ca8c268117 0x35c47e8a470115 0x35e1f887288117 0xd32144c58b156d) (w 0x4440c043278456 0x3c40718bce9377 0x309e5d0877a948f 0x22c33086630d41)))) (q (q (q (w 0x38462ee8e109c43 0x7dc30485e510e9 0x1a8c27c851b102a 0x24dc33086630116) (w 0xd8a711c8fd0e62 0x1a043914e258662 0x388c7104e278bc2 0x10346534e21906e)) (q (w 0x1cfc3ef4ca78df6 0x329c6de89369c47 0x388404586610cc6 0x22c33086630d42) (w 0x30444e3892e994f 0x194c351893d09f2 0x22c33286610cc6 0x24dc71081f91182))) (q (q (w 0x20dc65389430e56 0x22c33086630d42 0x38ae07a82ac9c53 0x24924dfc6d9137d) (w 0x5e406f89bf1c56 0x14fa715c5871286 0x193c5248c1914a2 0x2e449288d70b26)) (q (w 0x2054037806b1afa 0x244c32b851b1c56 0x1984331808b0d46 0x15bc2f085dd125e) (w 0x1a8c27c860b0c12 0x198c395893703f2 0x1a844a1808b0cc2 0x198c7108ca71c52))))) (q (q (q (q (w 0x20de41b808b0cc2 0x1cea492c3eb1861 0x1d12127c77b049e 0x1c02653c1310276) (w 0x24f26bec6ef0746 0x11244f34e219822 0x14402784289c53 0x1ddc3b94429827a)) (q (w 0x38b61f284169c57 0x1dfa715ce2b04ad 0x21e2717c3f507d6 0x17046b04e318a42) (w 0x92c1b44e338e5e 0x10602081be9c6b 0x36f271bc51d0d49 0x24dc04586610cc6))) (q (q (w 0x18240fd8814926f 0x38e649b84f90a36 0x26ca71dc10f1be5 0x2146fd4e3d89b6) (w 0x5244b289069c7f 0x1dea721c5df1c83 0x9cc1a24e4587ce 0x1d72139c41514aa)) (q (w 0x2052008c8a30022 0x20dc0ea81fb1446 0xfc46f0475d926e 0x26ee10089ba902b) (w 0x2e6e41b810d1735 0x299a6f0c1fb1869 0x38e2723cdd10d66 0x1a8c608892f0bba)))) (q (q (q (w 0x198c4608653127a 0x24dc04586650cc2 0x215c0808d629c73 0xa5c11f8e470f3a) (w 0x30fc05c88d70122 0x38e449b88370116 0x24bc72188748173 0x392649b80b911d6)) (q (w 0x38e449b8e470559 0x20dc0878d62855b 0x269c03d8c949c8f 0x20dc04580df1736) (w 0x392e07e873a992b 0x21d44d3877b027e 0x8ac64f82bf0736 0xa4449e8419082e))) (q (q (w 0x198c0488c110eba 0x22c48986650cae 0x1544029832b106e 0xfc452a824b192a) (w 0x215c7248e4711ae 0x38e405c88eb055a 0xab62ee86048173 0x13e439689430b2a)) (q (w 0x198433186a30d42 0x20da32bc9370116 0x8ac4d346619c76 0x30fc14b88eb0ebb) (w 0x22c06f8b9b00f6 0x198446b8df3106e 0x24ba330c8c10402 0x195e05c88fd0cae)))))) (q (q (q (q (q (w 0x199433186531c41 0x198641b866110af 0x20f42fd8d8104dd 0x24f4021840b024e) (w 0x30446b18295052e 0x12ac15986630122 0x18040458665095e 0x20dc42b88c1126e)) (q (w 0x2e447e86570cc2 0x4ac3da40b98a72 0x102e49b85210172 0x1e746c98c1104dd) (w 0x56c0ac81551182 0x2e4205892f10ae 0x22c33282b30cc6 0x5d2045cdef106e))) (q (q (w 0x369a05cc06d0276 0xb0c3bf42b392a6 0x1cac1ec840e8817 0x12ae270898a881f) (w 0x169a257c5ed0aaa 0x12aa32bc78b0f86 0x369c2aa44ab89be 0x198e37687028cc3)) (q (w 0xf346c546658b1e 0xe0e1c1877c8f3b 0x1df62d785bf17a1 0x300c60280430245) (w 0x1f0e1f289928f6b 0x20de38d86e90e45 0x375a3c6c72b0f19 0x1c0242bc7df0dde)))) (q (q (q (w 0x17b43c446ef8dde 0x2306104886e90eb 0x1e5246bc3f10e49 0xb452848eb805a) (w 0x23f62ac817509be 0x23f2489c02d02f1 0x14fc25d894b19ee 0xda247ec5210a7a)) (q (w 0x24de4b0892f8c86 0x23ea37ec6fd0699 0x196432f893d9952 0xee415387909287) (w 0x146400c809e8773 0xb5c33c86f50a02 0x1b5c38b861f037e 0x1cbc2e08e3307a6))) (q (q (w 0x12123c8c08b0412 0x1f43ed49538a2e 0x280e50185f89737 0x10d2377c39f0ddd) (w 0x53264ac3cd0e5e 0x193c52887610006 0x5362c484bb001a 0x20da3b0c4e11c01)) (q (w 0x22c5b44d8b89c2 0x375e134864c96d3 0x1b043748c2b06e9 0x101c11282b89bdf) (w 0x22c1ba8377080a 0x197c32e86b49c43 0x32561078c949c73 0x38ee32c8a611281))))) (q (q (q (q (w 0x391e11683a50699 0x12725ecc6f317b1 0xfe46064e498de2 0xcac1168636981b) (w 0x1bcc1be87268c6f 0x3e3d6800e9c9b 0x236a727c2031359 0x1ec2728c84507a6)) (q (w 0x18c2729c59d0b1e 0x7041c24e558cda 0x12ec3ca41c1838a 0x2d7a72bc53d0a7e) (w 0x19b44d88399064e 0x393e2e08e4e9cb3 0x396e395872d11ed 0xdca404c03f1011))) (q (q (w 0x234272ec227044a 0x1e943b74e5f8e56 0x55c3ed4e61889a 0x3996364862c9cc7) (w 0x2eba733c72b11c9 0xcc4e94baf8286 0x39ae33d82489cd3 0x6960d381a5082d)) (q (w 0x28020d3c08b0571 0x22c42542b98116 0x28060458a889097 0xf5252bc08b14ad) (w 0x22c54b43d58116 0xefe04583be9513 0x2d6a54bc08b1631 0x22c4e64b198116)))) (q (q (q (w 0x2d6e0458b76939b 0x62526c08b1499 0x22c18c40198116 0x271604589c48633) (w 0x8a00fc08b003d 0x22c63740238116 0x2cce0458b3296ef 0x30da534c08b14d1)) (q (w 0x22c13d4c378116 0x269604589a484f7 0x365a637c08b1add 0x22c3c94d6f8116) (w 0x2c260458b088f27 0x2a2a6cbc08b1b5d 0x3244cf408b8116 0x25fc40d4a8b801a))) (q (q (w 0x39b61e58bf29b5f 0x39be100820f10a1 0x39b64728e6d10a1 0x20aa738c7311631) (w 0x1b7c4ac4e738032 0x39de1f6877e9ceb 0x1faa1dbc73f076d 0x1f6a73cc0190046)) (q (w 0x7c3f84e7b8046 0x26aa73ec0190046 0x36924d5c3cb0412 0x3a0660c8e7f8656) (w 0x2a22460c8c11075 0x7c7394e8384b2 0x19c43174e738046 0x19c43184e858472))))))) (q (q (q (q (q (q (w 0x8c3e84e878472 0x10144d24e898032 0x2cda745c435085e 0x3a2c1e08b5b134a) (w 0x268e35b89a2966f 0x3a3640d80f510c1 0x31a740c5211d01 0x1ab41a240c78a36)) (q (w 0x6400f8e7a9d1f 0x1d2415e84149cf7 0xe943bf4e91868a 0xebc4204e938736) (w 0x20c407a88d09d2b 0x3a66048899a9d2f 0x29ac40c80fb1045 0x278e4f1883a9d37))) (q (q (w 0xa5274ec3a51365 0x8f44bd4e9f8646 0x2bac1bb4ea18dbe 0x55c4e04aeb844a) (w 0xc3418b81a69383 0x23f2752c2911d47 0x4dc68d4ea7827a 0x3aae10488649d53)) (q (w 0x3ab636f823d150d 0x3abe10483d31d15 0x2a2a758c12b1295 0x2442444eb381fa) (w 0x3ad627c844908c2 0x209275bc5b517a1 0x4643f94aef95de 0x15ca75cc819020e)))) (q (q (q (w 0x398c4764ebb8dda 0x3af601a8e569cc7 0x350a75fcd8d1265 0x7c7444ec1867e) (w 0x39e600f8e789d13 0x243a761c405034d 0x1272762cd430da2 0x2eec25b8ca709ae)) (q (w 0x17740b680f30c12 0x35e45a74ec78876 0x30144554ec98642 0x1cbc7574ecb8446) (w 0x26ae39889aa9d5f 0x8f46ee89a5052d 0x3b0e2038ec29d9b 0x3b3e07280f30e89))) (q (q (w 0x3b4649f8a1310a5 0x3b4e52682ed0519 0x264a76ac2c50689 0x370420a4ed79c5e) (w 0x141430f4ed98e4a 0x1cc45344edb8e56 0x1cc439588fe9dbb 0x3b865f584149dbf)) (q (w 0x270c33686d71cc9 0x207c75788189dc7 0x3b8c41c4eaf9072 0x3b9e4ea8ec49dcb) (w 0x8ca762cec511f1 0xefa774c3470586 0x2a5e7458a970616 0x3bc4184e8b8402))))) (q (q (q (q (w 0x4ec3a04eeb90a2 0x252c76385549ddb 0x38845b04ec78a42 0xeda777c337153e) (w 0x36dc5444ef1858e 0x195e25d86569b6f 0x48a769c34f1da5 0x3bce067801302ae)) (q (w 0x36da77acc79110d 0x9c3a04db7866e 0x3be623e84889def 0x3a7a77dc2391549) (w 0x177c5e54e9f811e 0x3bf6395879e9797 0xc3477fc68b0d49 0x252a780ca4d0e22))) (q (q (w 0x270a781c13d0bba 0x19ec0d34f058e56 0x2d1c55281a69e0f 0xa5c1758a4d0c4e) (w 0x8f404886278526 0x816102842a954b 0x3c26042807b0fb5 0xf5608783d506a5)) (q (w 0x1922785c06704dd 0x189a786c7250cfe 0x69a313c23d13ca 0xd5c1a98339046a) (w 0x16bc2df80229e1f 0x210c1e988c69e23 0x2c8c69a882a9e27 0x3c5e17387249e2b)))) (q (q (q (w 0x252a03ac04f00e9 0x82454b4f19827a 0x3c062828f009e37 0xae278ececb110d) (w 0x34f474c820f0a2e 0x21403d84469e3f 0x8f424886271af6 0x19bc22886309e43)) (q (w 0x381611e8e049e47 0x3c962d685bd1ce5 0x11f2770c3f51dc1 0x3c9e245848f09d2) (w 0x18c2794c67f0bf1 0x27da795c23f08b2 0x1b0c3194f2d806a 0x2c2c2214f2f8d6e))) (q (q (w 0x3cc6175826e9617 0x26ca799c2970526 0x19aa79ac59d0b1e 0xae469e4e239c46) (w 0x181279bc5171d32 0x143435446618cc2 0x3cee2df8d949e73 0x14f279ec1df02e5)) (q (w 0x168440c4f3f8b0e 0x88c112828e9e83 0x119c2318cfc9e87 0x3ca62308f2899fb) (w 0xd2472b80350a7d 0xd241d282329e8b 0x32b41194f47868e 0x14fc32b853c995b)))))) (q (q (q (q (q (w 0xf9e1f38e768caf 0x1b5c78286c91af5 0x141428887929cef 0x39dc48a8ee30dea) (w 0x3af41a649159e0a 0x39943894ebd93ee 0x3d2636b867908a2 0xee27a5c02b0699)) (q (w 0x10b27a6c37d0586 0x3d3e19086751d86 0x3ada79ec1371e79 0x8bc31b4eb78b92) (w 0x3d4617689c48c6f 0x371253cc1f714f1 0xe641a64f5383ee 0x3d5e0eb81729eab))) (q (q (w 0x1cf46714f59826e 0x1a1c2fc4f5b86e6 0x1a1c3534f5d88da 0x3d86343869e9ebf) (w 0x1b5c31684510b99 0x37ee0438dfa9ec7 0x18ca7b2c2eb0bf1 0x39ae36b862d1cd6)) (q (w 0x3d8e314866d1ec5 0x3d9e22c82470c65 0x1e4a7b4c0630c99 0x27a435086f50d0e) (w 0x11446c383d10636 0x18a4336862f0c5a 0x25b440d4d878dae 0x207c59988251ed7)))) (q (q (q (w 0x271c27c8a049edb 0x27e419f83731d86 0x3dac41286e504c2 0xc847b681d5103e) (w 0x3d3c4b68824938f 0x33bc5a7868916b6 0x3db44e388311b5e 0x20cc6c3881f0642)) (q (w 0x30643d549c78682 0x1986290853d0cc2 0x2ddc2288c930f25 0x27e6317862d0dea) (w 0x2dda502c68913e9 0x83c7b14c938986 0x35ea50bc435142e 0x88c1148d7b8dae))) (q (q (w 0x271c6498a169b5f 0x28124e3cdaf0a72 0x285e5ad8a0596ee 0x271e6d789c70782) (w 0x35ca44ec2611139 0x269414a4f63867a 0x1b244fc4f6b93ca 0x19b436b89e90986)) (q (w 0x33bc533893293f3 0xf041e98b7710a6 0x3db644f866d13f2 0x27924e3c521138e) (w 0x36bc4fc49e58122 0x39a62708e689edf 0xf041e6887f142d 0x207a50bc9c71ede))))) (q (q (q (q (w 0x227c4fc4f7193ca 0x271c50b88d3079a 0x3e402a82b2938f 0x28ec4a586050192) (w 0x165c2ee85210a7a 0x3e639689c68193 0x2f22159c4431b19 0x37c55349c78cfe)) (q (w 0x2a9e40f89f8942f 0x1aa27b9c87b13f1 0x19b44d885cd098a 0x3ec3ae45cd8dae) (w 0x3dcc7b889f88ebb 0x3dce07c86530e5a 0x19b46778aad1061 0x207c4108819134a))) (q (q (w 0x3dac17a86a09eeb 0x2d6c7bcc66d1eef 0x210441f89a50122 0x22ea7bdc3d30782) (w 0x2447bc4f7d9b0a 0x2d6c5bb8aad1efa 0x279443d4f798782 0x3dd47bd8f791efb)) (q (w 0x194c7b983d30782 0x26947bb4f7581f2 0x22b44ba809116b6 0x1bec7ba882310fe) (w 0x194c7b983cd0782 0x296207cc72d01f2 0x26c44f485870d92 0x2af252cc6d70cda)))) (q (q (q (w 0xcbc72b4f738dee 0x1d843914f758436 0x1ab451d844b0b12 0x279c7a28e570a7a) (w 0x37ba225c5210436 0x1b5c4bd4def8d9a 0x395e50288d292f7 0xf042908a051ed9)) (q (w 0xf345ad8e5716b6 0x194c6d78f6f0782 0x395e1908f42940b 0x281650289f910f6) (w 0x244e4f389130f29 0x1484489859f0a79 0x244e2f7885e8b3f 0x19746abcd5711a9))) (q (q (w 0x14840e78ea70cbe 0x4ec098859e9edb 0x167e4f3843902e6 0x279c2248f3f1dc5) (w 0xf4c5358f3f8a42 0x3e607c8a05079a 0x3db478c85dd1d2d 0x3afc4724a0582d6)) (q (w 0x1ab4391863b0896 0x4ec09884611e8a 0x14844a585551816 0x1cb407c444b8436) (w 0x3a5e2c38e5881f3 0x3afe350868916b5 0x1a8437a868717a1 0xb3c16484cb13d2)))))))) (q (q (q (q (q (q (q (w 0x18a431784a50c5a 0x194c47c86d70cda 0x25b44324f4584e2 0x140c75b4f6d81f2) (w 0x3a8c6c286a90b9a 0x14e4261866d1362 0x3e47a288b1110e 0x3ade07a8f3e8b9b)) (q (w 0x3a8c1c483871ae5 0x23e44ea8ec49e7f 0x96414a49d5910e 0x1a7a762ca57061a) (w 0x3dbe74c851713fa 0xac47b78a6711ed 0x275431c8ec5108e 0x3cac7b688db1116))) (q (q (w 0x231c44385210cda 0x22c441380910b9a 0x231c75b80f91e8a 0x114452942b181f2) (w 0x222e2818f5e8b9b 0x1a244eac5030d3d 0x130c37a81a717a2 0x294e336888713d2)) (q (w 0x1a7c350847f1ec9 0x11445298a4d0d12 0x23e43148dcf0c5a 0x19b436d88870ca6) (w 0x2fd42418ea494a7 0xf1418686a10d52 0x18bc36489e9149a 0x294c458823d1caa)))) (q (q (q (w 0x1b6c07c88870cda 0x1a3432442b18562 0x1bdc5e881a70116 0x120e44386c10dea) (w 0x22c44438aa5104d 0x1543b088368d1b 0x28ec4a585870b26 0x11241ed853b176e)) (q (w 0x18a4423862d094a 0x9c432988f90192 0x1b5c47d88ef0a42 0x396c2ee80f90cda) (w 0x148429d47618562 0x1a8c23f8d96954b 0x295c1e38689061a 0x161c2cb871b108e))) (q (q (w 0x11242288483154a 0x221c3148efb0c5a 0xac43368e5b0dae 0x18121e3c0f91162) (w 0x20dc2c3853b1d6a 0x17742908a3b0c76 0x19b436b82b11cb6 0x1d841e388f91162)) (q (w 0x2814225448381f2 0x193c55c444b81ea 0x176c1158e811caa 0x148419583451436) (w 0xf1c47c88fb11de 0x112c41384830732 0x396c2ee87611162 0x3e415888c70e56))))) (q (q (q (q (w 0x3b145568846878f 0x24424183c711b6 0x231c443844b104e 0xac472d85dd0e56) (w 0xf1e07c87611162 0x28ec36086e916f5 0x1484064879d1be2 0xac472d85dd11de)) (q (w 0x23e4314866d0c5a 0xf1c36d80f90ca6 0x1e745558ab28897 0x3c6446d8a8707b2) (w 0xf1c36d823d0d1a 0x177407c844b1162 0x3d8207cc2b11cb6 0x3c1c38c42b18a06))) (q (q (w 0x1c5c36486f71886 0x112e3438bc4878f 0x1a7a241c2eb0d41 0xbd424147618d16) (w 0x1294164862e8907 0x1bd42da871a940b 0x2dee1258f28955b 0x1b2437b8c43034d)) (q (w 0x2fd636484a4978b 0x3af26cbc2d7036d 0x1d047494df18262 0x3ad637b8f069d4b) (w 0x3ade33c85c90e25 0xd125facbf50e25 0x3ad438c49af935e 0x374275aca570e2e)))) (q (q (q (w 0x170475a4ec58656 0x143c04d84d29e0f 0x26e33c84510b92 0x3732287c22d0689) (w 0xcdc6d94dcd89a2 0x86639582189b67 0x393a207c6db081d 0x1b7c7b34e4f8e56)) (q (w 0x36163958d849ebf 0x3ada621c6e51885 0x10f45244eb78dae 0x17a629385e89493) (w 0x31ca3cac4390f29 0x1b9c70f4c738dc6 0x267e006899e9c3f 0x23aa4e9c43b13a5))) (q (q (w 0x89c57548eb8876 0x3b761048edc95d7 0x3c3a759c0f51d65 0x1b5c75a4f0f98e2) (w 0x3c1e36b8f069ecb 0x380221cc43914a1 0x10ec67e4a518876 0x38063968f4e99fb)) (q (w 0x3d12780c72b1e01 0x302c53f4a5394a6 0x216e524885a94ff 0x3d3e36d83d9136d) (w 0x171c1ab86d30a95 0x3d9e1ec811d0db6 0x3c82475c05111d5 0x3bc7ac4f218dae)))))) (q (q (q (q (q (w 0x3dbe27486469edb 0x3dde36086cd06f5 0x3de62c386c90e35 0x161c2248e650e35) (w 0xd541218b689ccb 0x3dee19b86db13d2 0x626e1cdc30d09 0x102a7bfc50b0a02)) (q (w 0x8bc1a4440b8e82 0x3e0e5bc87289f03 0x3e160f981f91031 0x21027c3c96d10dd) (w 0x214a7c4c82101de 0x15c4e94f8b81f6 0x3cc09e8cfb06d2 0x19127c6cbaf0a42))) (q (q (w 0x19164cf805308ce 0x14f233ec67d0031 0x267e29089e71cca 0x399645d86531265) (w 0x20847c7c6531065 0x17746058ec69f23 0x3acc2088a909f27 0x336c30487230e52)) (q (w 0x28ec02a84d709c2 0x2a4629085dd0aae 0x19842c9858914a1 0x1986290855700aa) (w 0x14842ee8a3b1522 0x38645bd87289f2b 0x29fa7cbc5dd1476 0x177451d883709c2)))) (q (q (q (w 0x1c6c37480f90a42 0x112c2e68cd0906f 0x267a53fc6290dae 0x1ca43748dc71cd2) (w 0xfc44cb814307b2 0x19b436b88e710a6 0x155c51d80551a52 0x265e29080f90bba)) (q (w 0x39a62ee8c0b1f29 0x371a7cac3f11f2d 0x11246e78a4d178a 0x1b9433686d70c5a) (w 0x29fa5e2c6291886 0x371c41b86c10dea 0x337431c82bb059e 0x18b4224853b0b0e))) (q (q (w 0x148433686d70c52 0x29441ec8d8a906f 0x302c2ab8055108a 0x3e540648bb70b26) (w 0x161c31c85dd1476 0x1c07c85210a76 0x2ab44d18a7e8193 0xfc40d2885107b2)) (q (w 0x37c29d80c911ca 0x2f14316844913ce 0x1b5c3148837094a 0x148407c8daf0cda) (w 0x18ec33088d28193 0xdd20d2c43b09c2 0x371a330c6c30da2 0x18bc2528449059e))))) (q (q (q (q (w 0x1b5c6f786610c5a 0x194c45748378cda 0xf9441b83f111ce 0x302c51d81a50e52) (w 0x39942ee85570256 0x20de29080f90192 0x3bbc06f834f133d 0x1b5c72a862d0d86)) (q (w 0x17742ab812b0cda 0x20dc29080c91cca 0x3b44329884094ff 0x279c6e380df07b2) (w 0x1bec6f78a7f0892 0x17742ab812b1a52 0x148407c80c91cca 0x35c4574a7f906e))) (q (q (w 0x29fc4cb86530c76 0x177451d843b106e 0x3e429080c91cca 0x337416784a48193) (w 0x338c43140d78c52 0x1b0c36883e507ee 0x281417784151826 0x145c6c2869f05f6)) (q (w 0x1cac33686d701ae 0x12546c2443b8732 0x296421d8a4d0a2e 0x148433680c90e56) (w 0x39a2064cdaf01f2 0x10ee10d85211f2a 0xfdc2f78f830aa9 0x20de23a8442892b)))) (q (q (q (w 0x4f447e85ed1f19 0xf9439448fd9e32 0x17e4368867f06f6 0x155c230812b0c9a) (w 0x265e2ee86e51476 0x29fe4628f9511a1 0x10ec3ee8e8111c9 0x10ee10d86390caa)) (q (w 0x9844cb849510dd 0x14844f3843b0dca 0x240c773443b84e2 0x21841b7882314fe) (w 0x36bc07c85210876 0x11240648cdd047e 0x1b5c33686290c5a 0x19b42e08c6e8877))) (q (q (w 0x3d823eec72b1b5e 0x16b42de87930a2e 0x10ec39587dd122a 0x10343148cdd0c5a) (w 0x19b436b80c901f2 0xe640268df08877 0x7e44cf817902e6 0x86c36b852101ea)) (q (w 0x3a6c2cf479381f2 0x14fa2cfc8431046 0x154759853d029a 0xfdc0d28728829b) (w 0x2a446058557029a 0x14842ee87931476 0x8ac72a414d81f2 0x14fc1cc8449069a))))))) (q (q (q (q (q (q (w 0x19b436b8521133e 0x1e4e31d8554834b 0x21bc1fb85ef0e52 0x14841af814d1266) (w 0xb9c3ba47dd81f2 0xfc453187290c7e 0x28ec0a68aa300aa 0x32413885210bba)) (q (w 0x3a420a6c0f90436 0xcac73f82531d4a 0x24d447283f114c6 0x3f43ee814d1266) (w 0x148410d81a501d2 0x10ec33680c904e2 0xfdc430414d81f2 0x28ec31d872904a7))) (q (q (w 0x3e446885dd0a42 0x5360a6843b11a6 0x17047b2830d1b09 0x10ee3958daf1032) (w 0x3cac0488a4b1ac5 0x37c6d7866d0876 0xcac73f8e908877 0x393c41247dd87e2)) (q (w 0xe6421d87dd108a 0x3ec07480f514b2 0x3e4290821b034a 0x53439580c904e2) (w 0x13c474c859e834b 0x24544218f2503de 0xc8c18688031e0e 0x69428b8d850d3e)))) (q (q (q (w 0x19b46d7814d0e56 0x53606480f9081a 0x164c0bc88eb1475 0x279c0b986070262) (w 0x6962ee852103f2 0x11409180cf16cd 0x3ab444683d9149a 0x3c0c69488188877)) (q (w 0xf644f38aef1dd6 0x1b24224843b1b8e 0x36bc6bd8e550d86 0x148429c8f21047a) (w 0x3e60a680c901f2 0x1b6c5268bc3034d 0x8c00c84468877 0x27a4780859f803e))) (q (q (w 0x35ec2d685bd0d92 0x1cac11e8daf1cee 0x326064814d01f2 0x3e636486bb0e2d) (w 0x21ba0a6c5ed13a5 0x80c41e46bb826e 0x1f7623e8d630902 0x10ec12c8db106e5)) (q (w 0x3cbc114870d0e22 0x8f436b86330c62 0x1c3675683d7066e 0x25443918c151485) (w 0x2456098817291d7 0x155a4cfc13b02e5 0x10c65a4a438276 0x18a422a8a371cd6))))) (q (q (q (q (w 0x19b406b8c9094b3 0x16c42e18e8894ff 0x42429889c89523 0x1fdc1e9831895df) (w 0x206c0ed81e51032 0x358218cc81f03aa 0x1a243534bb78b8e 0x212a5e2cb5b1787)) (q (w 0x10c2a44cb59d86 0x358622f8ac71a53 0xf1c5ad84271785 0x16e43728517135a) (w 0xc3c4e24d8b8e5e 0x38bc20c430f8862 0x17746078b1f138b 0x32448089230e82))) (q (q (w 0x106c13e834c9b63 0x112c33984b09b8f 0x1c6407c86e5078e 0x37ba339c7170dea) (w 0xe6438b8dcf8bba 0x2bb46d886d91b8e 0x391c038812b0262 0x2bb605c817902e6)) (q (w 0x2bb46d8c36f10c1 0x2c7c6108e9295db 0x371c09887410736 0x2e40bc817300e2) (w 0x2bb400388c511d2 0x2bb479e885e95db 0xc945e283c695db 0x217443587fb0db2)))) (q (q (q (w 0x182427c86e50192 0x5ca5e2cf530bba 0x2f147a24c21826e 0x30845768abf0b0e) (w 0x2f162938a3a95db 0x218c6108aed10bd 0x7e47a24aed9842 0x30ce0648c329bdf)) (q (w 0xf4c1878a5b0e2d 0x1fec41d86d90bba 0x37bc619885d10d6 0x7dc0f081d50192) (w 0x2bb40f0885f03da 0x89c1128376861f 0x3a4c17e89c494b7 0x21cc72387411b8e))) (q (q (w 0x4c4432886710c2 0x2e40bc817300e2 0x2716610885f1842 0x2712576c2a10c11) (w 0x21924e2c30f0e5a 0xdea619c1e103f2 0x13844e94dc78652 0xc3c3968c329bdf)) (q (w 0xac205430f938a 0xb3c66e440b86fa 0x2c324e2c6750e36 0x27ac39482fd09b6) (w 0x271442583e50832 0x181c30484b70b0e 0x20d400685dd1b9e 0x391c064882d0db2)))))) (q (q (q (q (q (w 0x209c51f8821104e 0x254427082b6938b 0x155c2ad898d0a4e 0xade2ee8c0f096e) (w 0x4ac51f8835001a 0x208c4138e47138a 0x99c6e349c59042 0xf445ad83471d86)) (q (w 0x19ca586c6e50732 0x1b6430385870e5a 0x271458685dd105a 0x30ce411881f0192) (w 0x19cc2e38d671031 0x20b440f8b0d0db2 0x4ac619872d0192 0xc3c41289c51046))) (q (q (w 0x18a459d898c938b 0x17744e2855b08c2 0xc3e18788250dca 0x27164798f3d10d5) (w 0xcbc4b2814d0ab1 0x3cf4430414d8d66 0x16b42de8d649677 0x359e0648b069867)) (q (w 0x1c40a6827f0691 0x22dc05c8d6702ea 0x9fe0648639119a 0x275a35dc30f0d75) (w 0x5341a48d678456 0x2e431c817500e2 0x9fc45d88d10d76 0x4dc430414d861e)))) (q (q (q (w 0x37c602889d28d77 0x53613f8a590299 0x9fe2178f510869 0x20c40648a591059) (w 0x69a0a6c14d061e 0x1ba4572430f85da 0x3a06169828e9cd3 0x1b342108ec30e2a)) (q (w 0x2cdc1308d4306e2 0x30541fa8e9c9d23 0x1aac2938951068e 0x265c60784b70d66) (w 0x244284e9d8bba 0x105a752c5870b8e 0x3b460f58ce9161e 0x106c0bc82fb1935))) (q (q (w 0x308661088609937 0x302c4cb843d1d39 0x3a7613081f90bba 0x21ba193c3271935) (w 0x3b4264dcf3d1d3a 0x23aa6a8c3a71aa2 0x12dc4cb86ab0a4e 0x232446881f90bba)) (q (w 0x98431c8c9b11aa 0x18a411f8ac691d7 0x23ae475814c9937 0x19fc2fc895f1569) (w 0x1aac4a8872307ca 0x265e37285dd132e 0x53413088eb11ee 0x16e42e0884c91d7))))) (q (q (q (q (w 0x192417c8408956b 0x1c5c07c86f71eee 0x3a7655a82610dca 0x4ac19383990e56) (w 0x9846a880c902e6 0x2dd42ad43278dca 0x3e4095890f08c2 0x243e0648ab51d3a)) (q (w 0xa4430f86970bf1 0x156403485d308c2 0x1566359817512ca 0xe1c20482f91941) (w 0x8ac2ac812b06f6 0xe641a3834d0652 0x9846a88ab5121e 0x75439580c90dca))) (q (q (w 0x156a17ccb3b064e 0x26d42f7867f1bea 0x98417c8865026e 0x271217cc8eb029a) (w 0xbe606482f90db2 0x179c29386f10ae5 0xe841d8877e864f 0x2c3435f8e908ab3)) (q (w 0x7540b9812b1a86 0x7546108573966e 0x15ca34bc72f166e 0x265c46845738e5a) (w 0x2bac34b82610ae6 0x5342a986e505f2 0x236c79e886285f3 0x2bdc431457385f2)))) (q (q (q (w 0x7542dc872f0f3e 0x2b0c06488e102e6 0xd24174840a8d2f 0x14a44a88051068e) (w 0x155c2ad8965131a 0x23a400381750bba 0x15cc34b88e51586 0xaca17cc2f9118a)) (q (w 0x11d464d83510a62 0x16e4412881f1b1a 0x53417c80c9105a 0x15ce13089968817) (w 0x209234bc32d068d 0x53420588310ae6 0x1b446b9414d85f2 0x118433f83e50ca2))) (q (q (w 0x155c2ad898d12a2 0x2c942aa42f98dca 0x102e39489510cfe 0x258433f8df5177d) (w 0x194609e8e35027a 0x23ae463879f87e2 0x1dda487c5290ee9 0x1dd43b985291c72)) (q (w 0x10a4161837d04ae 0x1ecc50d82e50056 0xcac4d38de706ce 0x95e09e835f000e) (w 0x3564172cb7b1319 0x225443047739c22 0x269c611825692c3 0x1ecc4b0813d0656))))))))) (q (q (q (q (q (q (q (q (w 0x243a4e2c14d0c72 0x36646ac855707fa 0x243e09e835f000e 0xe941a682bd0835) (w 0x177409e87729587 0x2bae0f088648ee7 0x2bde2ee89511f2d 0xd9c586c0570ab5)) (q (w 0x359c4d34b258296 0x271441180c9105a 0x1ba4786414d829a 0x211a4e2c6c10d92) (w 0x16e46704b3b9d56 0x21bc5bac14d01be 0x315c7094b7b8bde 0x30ac36486cd0dd2))) (q (q (w 0x19fc4c74c218dd2 0x263e6c68ca108c2 0x16e4611c6cb06a1 0x211c1b7883a98af) (w 0x272429785fe9acf 0x36662dc89811eba 0x2dec5ba898f11c9 0x2dee09582f8931f)) (q (w 0x8c2204df584ce 0x117c22d84b1003e 0x117e1338eb488b7 0x23dc709c36f10dd) (w 0x21aa4c7c98f14b2 0x263c52cc8f306de 0x19b4637498f8192 0x15cc44188450b8e)))) (q (q (q (w 0x31be4c7814d01da 0xc0458f8eed056d 0x303c33983990836 0x211c55588491d4a) (w 0x1b6430088451082 0x117a15bc5dd1816 0x21264cb845f844a 0x182434484f913d9)) (q (w 0x220c46d8eb503f2 0x177415b85c71092 0x3c40768c6f0db2 0x29644c7814d01c6) (w 0x1cac70942b78192 0x37c215bc2b71cb6 0x5bc2ad898d09c2 0x5be2ee80e301e2))) (q (q (w 0x1f1c6d38bc51bed 0x5dc09d8ca70f56 0x7e4304800902de 0x36ea424c00711b6) (w 0x7e40bb812b1b9e 0x263e52b863902de 0x219409b81e102ed 0x99c6b385c7131e)) (q (w 0x18e40b78997044a 0x1bec42486d901da 0x3c407686390192 0x32415b8a590bba) (w 0x82413f416f829a 0x21144728e510b8e 0x20fc6c5427f9106 0x19ca15bc6d910a2))))) (q (q (q (q (w 0x1b6415b83d30b8e 0x9fc0a680ed02de 0x5bc206814d01da 0x1b2c4e4427f8db2) (w 0xade1e985c70e2e 0x19cc4cb826716b5 0x20ea339c83f0db2 0x211433985871a5a)) (q (w 0x37c36c827f056e 0x9fe0b7814d01da 0x359427784f50c8d 0x6ec0df857f09a2) (w 0x824719879101f2 0xade42683d3156a 0x134606486fb12ed 0x36442c38d2d10d5))) (q (q (w 0x1b9415b891f09a2 0x32413f88e1109a 0x5bc0a680ed01be 0x37ba0b7c16f0e5a) (w 0x5dc2ad898d00da 0x9fe6d888c680db 0x17bc43042b782de 0x218409b82f889a3)) (q (w 0x2342268c4d104c2 0x21fc4668d8b0ae6 0x29fa2bfc0c90ebe 0x15fc3af88cd0b72) (w 0x1aec03646738192 0x22b407080eb03da 0x1b631c85dd0afe 0x171c38b845f1841)))) (q (q (q (w 0x1774036884307a6 0xadc396867311a2 0x5bc466875f118a 0x3662036c14d0192) (w 0x92c3b988f71cb6 0x27ec1b388f3108e 0xcac09e80c90aa6 0x3ae09e8da881c3)) (q (w 0x23ac06f80ed01c1 0x1872070c06d029a 0x174c437872f156a 0x5dc708855b03aa) (w 0x9c43ba804f00ae 0x245c1af80070192 0xff4195813d06ce 0x8b4002416f9bce))) (q (q (w 0xd1442a8841000b 0xd7c003839907a6 0x1dcc46042b78656 0xff41fc82b7085e) (w 0x5bc6f3891707ca 0x3c4076806d0c72 0x384396814d01c6 0x3564586890e81c3)) (q (w 0x3844b0414d827a 0xfac58f406d80da 0x12070c41b082e 0x161af80070656) (w 0x1dd20b7c1910045 0x149c2ab42b78852 0x20c222fc5e70853 0x324036882d16ea)))))) (q (q (q (q (q (w 0x1cd43a780fe8aff 0x14a47054673801a 0x1d3e3968d868d77 0x378439489eb18bd) (w 0x28fc1fb8cdb096e 0x20843a788271036 0x1b441a800d0ae6 0x245c40d474f8bba)) (q (w 0x208c2bf874f104a 0x14a42ab457f80da 0x29523a7c6731516 0x3b023afc3fd049a) (w 0x1d94437477382a6 0x76420c47758256 0xe9c50d479187ee 0x22544b388449093))) (q (q (w 0x236c44a88649107 0x17bc72048eb841e 0x25860a58bd4921f 0x263e472891710dd) (w 0xf1a4f6c72b1e6d 0x106c1f283991cba 0x75444e82fb0832 0x1cac2dc86d913da)) (q (w 0x16e44d649ed8dca 0x259c42f4a598e56 0x39a44f14a7f9082 0x2a2e1cc83a70e2e) (w 0x2a2c48d8a2f0835 0x83410181d514fe 0x1b642bf89ed14b2 0x22724f6c72b0b72)))) (q (q (q (w 0x1b6413083c71e7e 0xf1e372872b0b72 0x221c1e38f451161 0x83c4d6489d8e56) (w 0x15fc2dc89ed113a 0x220c475489d8e56 0x220e52c820310c6 0x241c41d83a71431)) (q (w 0x227444188eb0656 0x15fc52c820303aa 0x22765958ee69107 0x133403b82ab013d) (w 0x5fc29787f5033e 0x29c0df81bb0a92 0x214408881ad15de 0x2f8a04fc399074e))) (q (q (w 0x8ac38d834d0d96 0x27c3368cdd01ae 0x3dbc351409f8db2 0x1a1c314866d140a) (w 0x27c2d885c319a2 0x1b9444d86d9113a 0x30f204fc57f0eea 0x2fbc27080a78356)) (q (w 0x291439489510aaa 0xe944f183f70bde 0x6b60ea83a70736 0x7540d6891b10dd) (w 0x24d42bf8639013e 0x2d6c6fa884a813f 0x17bc4fc841f07a2 0x396c47b8b3312fe))))) (q (q (q (q (w 0x27e44d857f013e 0x3de07380f70e81 0x27e441809f131d 0x231418283c71159) (w 0x200c43f890f0f22 0x80c4218861041a 0x29644ee857f14b2 0x27e2bf809f11a2)) (q (w 0x6b6095876510d5 0x1b5c3148a051b09 0x1bec0d6889d12ee 0x27c48f88930afe) (w 0x243c43541ad8192 0x27c0d688e10192 0x3dc2ac41ad8192 0x21ac48b88e081ef))) (q (q (w 0xf1e36b8cdc8377 0x6b44798b330375 0x32404f88cd1126 0x21ac4b3884c835b) (w 0x15fc0d689df0406 0x32404f891f119a 0x10d41788b5a813f 0xb845b841ad8866)) (q (w 0x6ee36c866d08aa 0x1b642d8852f0a8d 0x13367b8887a85c3 0x15661cc80df1435) (w 0x35a3b2c0911429 0x1b4c1b940d78cda 0x4f453c47758d8a 0x19d416586a48f23)))) (q (q (q (w 0x52409e881a8ceb 0x1114090854e9097 0x12c40118019003e 0x220e36c867908b6) (w 0x35b244ec6c913d1 0x116a475c6d90b8e 0x241e4e18ee30dea 0x3652487c6f51385)) (q (w 0x1b2c2a349178b62 0x263e06b8e6492ff 0x1b642a780df1cb1 0x27b627a86a493bf) (w 0x3bfa517c5051db6 0xf061e08b5b16ee 0x334253fc5030919 0x241c545c5b10b86))) (q (q (w 0x3a8c69581a6961b 0x19b436486f71df6 0xc846958b5a96eb 0x2f565ba8906978b) (w 0x4825f1c3cd1c09 0x142c30c4c21819e 0x317e12c8b5a987b 0x3502637c5c710a1)) (q (w 0x1b6422d88830c56 0x12c4222462b8b72 0x1b2c75b801f194f 0x18ac6a08aef15a2) (w 0x2cca315c5b908b6 0x1edc21d4b33841e 0x359437a8cb28877 0x86435485051866))))))) (q (q (q (q (q (q (w 0x86636b866d0642 0x10623dbc3f90efd 0x225442f42fd85fa 0x13fc037874499b7) (w 0x5e448a899f093a 0x182425b8bb901da 0x524503499f8bba 0x370c234414987fe)) (q (w 0x28ec32182e709c2 0x254439489f306c6 0x17746d483f10296 0x26cc1d585708297) (w 0x2ee415083ab89fe 0x17746078609096e 0xbf61fa82fc8543 0x26c41e883cd17e9))) (q (q (w 0x2fd633686d9140f 0x200419285090d51 0x161c548860703e2 0x2edc42085dd17ea) (w 0x2d6a5fac66d1162 0x21725a9c1d516a6 0x171c5a9883f03b6 0x20fc0f887fe96a7)) (q (w 0x324c0108017003a 0x1c8c33f86a5064a 0x19b45a989e90dd2 0x21925a9c5c70bba) (w 0x171c5a9884703b6 0x281e3368a0696a7 0x181c30284f916a5 0x294c50385870bba)))) (q (q (q (w 0x1a92529c6d917ea 0x182420d84f905f6 0x2fd628487fa96a7 0x3d92695c3130ff5) (w 0x1a941ee8d2b10ba 0x2d4c0fd8bf50cea 0x177462c87230cfe 0x10341a089df08b6)) (q (w 0x1bdc37486cb0cda 0x26c41cc89c30dea 0x2d7c1a7854e87bb 0x22b433ac4550db2) (w 0x26c44e186cb0cda 0x194c46949df87ba 0x26c436c80d716a7 0x1b2c33a89df07ba))) (q (q (w 0xf7633689c31362 0x181c4efc1f31075 0x171c2c38bcb0bba 0x79c4ef43dd87ba) (w 0xf761ee8a5293bf 0x263a189c313034d 0x294e1ee86d90682 0x1b2c529867511a1)) (q (w 0x19d61ee866d1386 0x263c526868b13a9 0x19b436c86751516 0x399233ac3dd1136) (w 0x19d44d88a8b0562 0x1fda158c66d07ba 0x3c4a1eec81903e2 0x1aec33946758f3a))))) (q (q (q (q (w 0x1e76046848e8ce7 0x35ca4bfc97f0e2d 0x1b644bf498f84d2 0x2756638887e92ff) (w 0x2cba529c91b10bd 0x2b4c15083f517de 0x7cc45f88b30aa6 0x16a662085a88543)) (q (w 0xeaa038c0711591 0xc1420c83eb07ea 0x17745dc860909fe 0x177457643ab83f2) (w 0x12da1d5c3ab1517 0x22c25dcc5dd03e6 0x18041588bcb8e5a 0x1c8c174868497eb))) (q (q (w 0x310635589510d0b 0x15542ab805514a1 0x1e7622a879c98e3 0x1cb43368d2511f1) (w 0xac45fa86530db2 0x163430342b18c02 0x2b54598458d8baa 0x181c2c38dd919ce)) (q (w 0x33f44e94bf588aa 0x21040f98bf499cf 0x2fd2695c2b10db2 0x34944294bf58db2) (w 0x34ac3298bf503e6 0x2fd633682b10db2 0x2fd42e3811119c1 0x2084150884097eb)))) (q (q (q (w 0xeaa150cbf50562 0x20cc429893b1772 0x11543168629121a 0x1b641508f850ca6) (w 0xa863368bf50562 0x46c08e83db0491 0x18b43648a6f1aaa 0xa842e384551caa)) (q (w 0xa862ee86d90cda 0x218a158c4010e51 0x65a1d5c84503b6 0x115469d41978e5a) (w 0x940ed886887b7 0x45408883ab180e 0x754048897d1a6a 0x2ee636785cc8757))) (q (q (w 0x1d1607880e30e89 0x190c4e980f104ad 0x9c44c6805709c2 0x4f42ad86bb0542) (w 0x138622a848880af 0x3c2a5fac23d1809 0x24450a848b05ea 0x1cb431c89f508aa)) (q (w 0x245a4fac2a10642 0x65c5e28ee50a1a 0x27d4553866d08aa 0xa847b886fb0e5a) (w 0x1f54170801e922f 0x115408a85030a1a 0x209c0dd83db1766 0x20ca48bc2a1122e)))))) (q (q (q (q (q (w 0x52443849f58afe 0x20dc245414991ce 0x326c0488bb308aa 0xa847b88149106f) (w 0x5262ee891713ea 0x15e09e80571ab1 0x143448385b11ce5 0x25d44fc8197178a)) (q (w 0x241e39686fb10fe 0x16a4353867f130d 0x181c25b899f09f2 0x17745768c0b0c12) (w 0x1bec190872d120e 0x15a483c2a10192 0x1c48340578bba 0x15c46d49078292))) (q (q (w 0x15e0a48907118e 0xa8430484f907b5 0x52c41241498bba 0x52602b8149120f) (w 0x28ea48bc3f115ed 0x25d629389870c76 0x2425b899f0b52 0x3ac47485dd1516)) (q (w 0x15c00380c90df6 0x3ac46240098292 0x260a480570012 0xfb41b382b702ed) (w 0x95c2a880f101c6 0x239c469813d0656 0x5ac0368009000e 0xa8413880570292)))) (q (q (q (w 0x8f422a8e548013 0x1d92004c0090542 0x15e190872d035a 0x2f34170850317a1) (w 0x11546d783db00ae 0x2edc28d888880af 0x15c413872d032e 0x1b6422a862d0d9e)) (q (w 0x15e15081d50cda 0x65c5db851b0ff1 0x7840fb88650e5a 0xa84336805703da) (w 0x1b60a580578012 0x1b40fc83ab1049 0x2600480570542 0x11f400f8bb91799))) (q (q (w 0xf6c170848b09d2 0x15e22a86d90122 0x27e2036c2a10aa6 0x1cb4761837318be) (w 0x1e4c4c341499b5e 0x267c2d4414b8a4e 0x17745768607096e 0x209c2ee814b15d6)) (q (w 0x23bc47d88f9118e 0x18b436186d10292 0x19b422a8e870e1a 0x1b6406486fb00da) (w 0x152a036c0090542 0x1b2085c5310216 0x1b615080090ae6 0x35420a4c0190889))))) (q (q (q (q (w 0x19fc4d741ad81da 0xbec71786a3057a 0x106c20b87ad09f2 0x16345458609096e) (w 0x302c69781f3074e 0x36c441141f38bba 0x3d520f9c1f3056f 0x1b64537871b01be)) (q (w 0x3a9440c43ab8d92 0xadc30083ab0b8e 0x3954316822b03e6 0x1b642a9845500ae) (w 0x1b6150866d00da 0x29347518259051d 0x1b411e8ead078a 0x15cc00482a11b5e))) (q (q (w 0x28da004c2a10012 0x1cfa036c2230452 0x8cc3b587351222 0xb7c196832f0276) (w 0xd1c0b98ac3069a 0xe9c076841b082e 0xa867a5817883e7 0x7ce1d380ed03e6)) (q (w 0xade7b584051ec5 0x32ca2c6c0091cc9 0x19b42c685b91846 0xfc124458d8db2) (w 0x123c02e8484807f 0x2d6c20f8ca48e1b 0x62477c6d30d8a 0x156a488c5030a1a)))) (q (q (q (w 0x1f324cfc13b08ce 0x81c6a447cd8a52 0x7ce0f581f2935f 0x36bc2dc8bd51e09) (w 0x15c41849f58e56 0x1634004855313ea 0x65c6328b0c80af 0x23dc3368e5b0642)) (q (w 0x21442e383aa832f 0x8ac11e88d103e6 0x65c22a862d1caa 0x9c400486d90cda) (w 0x262c6805713ea 0xa4202bc4051579 0x69c5a1895f05de 0xcec19c84410116))) (q (q (w 0x11544c2408b8d8e 0x2600486290db2 0x248a0cbc9a1030d 0x8c3e742919a22) (w 0x15821d5c01f0032 0x24f446a458d8a5a 0x257e69f8564927b 0x1b9c1ba86d31595)) (q (w 0x1c924c2cc0b02b6 0x196c32f898507ca 0x14b44e4498591d2 0x3b4491885513eb) (w 0x1f3a537c0df01ea 0x11ac2808d81190e 0x2a9e474892d1916 0x158255ec68716fd)))))))) (q (q (q (q (q (q (q (w 0x37c0df4acb8d7a 0x27447d81730412 0x21cc3e783f70392 0x152204ec12b02be) (w 0x215408d82090082 0xe6427688d5076a 0x235419b8cf08083 0x16840b9885501ea)) (q (w 0xfdc47d80411246 0x157443987cf0392 0x257c2c3812b02be 0x38ec4c5872507ca) (w 0x196c32f86590e02 0x1066c089410dce 0x161c2d0809d10a9 0x1c0471d898b0732))) (q (q (w 0x248c29983ab1326 0x1042c685610ac6 0x1b9c32d865f0cb2 0x5ca020cd811282) (w 0x20d204ec1c9039a 0x23a449689850082 0x3b4c1b94041954e 0x2e0c526803904b2)) (q (w 0x18346c087cf173a 0x1b6c19b86e7114a 0x5e4140841a8237 0x215447d80ef03d6) (w 0xa061cc83d9079a 0x13b62d685bd0755 0xdec133872b0875 0x197c452872507ca)))) (q (q (q (w 0xdee19b86e70cb6 0xcdc0ae8b9d0f9d 0x194c49d443b8db6 0xa04148437b86f6) (w 0x57c0ae843b0f9e 0x13b408d88bf06f6 0x1c940e48c0a8237 0x197c095887302e6)) (q (w 0x29bc61682818cb6 0x10408d88d50dce 0x24b44c28835154e 0x1c941f2837511d2) (w 0x46c46a8a6f0502 0x20d4373865b0cbe 0x104474892d130a 0x174c6054041954e))) (q (q (w 0x179443940418082 0x10602089351816 0xe6408dca3d0a79 0x1a3c65142818b0e) (w 0xa46154849f0a1a 0x32a2126c24d049d 0x237c493424f8cd2 0x2e841b342a99272)) (q (w 0xcac07180f1049a 0x191c033826a86f7 0x16b44c0443b8c92 0x1acc1978ebc89db) (w 0x7d40ef87fa8abb 0x21940ee8806914b 0x17d42764807914a 0x233406488ce89db))))) (q (q (q (q (w 0x1bd42d68f0492bf 0x28f632988b6930b 0x3240048a6f9242 0x3243e94aa78afe) (w 0x2cdc51e4aeb8012 0x28f62bf89210e5e 0xf341218ec3085d 0x22444414aed980a)) (q (w 0x28f42dc88eb0e26 0x1cbc4c286d715da 0x15fc62b8a6e9107 0x220c3978b3715da) (w 0x28f600488929107 0x10b2586c4ef1bb5 0x1cbc10c4b43934a 0x3dea10ccaa70012))) (q (q (w 0x300c3da83cd019e 0x220c10480090432 0x10b210cc72f147a 0x1cbc1218ec31926) (w 0x1bec7658c05079a 0x28f623585609107 0x14b468881210e95 0x132c44884b096ff)) (q (w 0x2dfc2dc83d30412 0x8444b88931c1a 0x321c3e944cb8e5e 0x14042358c8b1b02) (w 0xfa5bfcc330bee 0x134c38c8b5f07a2 0x1cbc28584510cf2 0x2d7e2fb8b90807f)))) (q (q (q (w 0x2dfc397803f1aca 0x864441891d130a 0x16e436b8a06807f 0xd4201fc03f0e5e) (w 0x1cbc2dc8b3711de 0x1bdc7618b4296ff 0x2dfc67687170cf6 0x26143978bf50996)) (q (w 0x1b642dc803f0432 0x322c04484a68997 0x3604280846b090e 0x30cc4e84b7f8bee) (w 0x36043e94bb79aca 0x17dc5bf84591916 0x1cbc4498985176e 0x5746c987d296ff))) (q (q (w 0x2d6c12c89d902be 0x2cdc5bf841f084e 0x38825bfc72f1126 0xcdc32587b502ba) (w 0x132c5bf891c8c97 0x192a01fc219007e 0x10140cd42198dce 0x14d40ae837501ba)) (q (w 0x1c62265c6e7067e 0x159c30784430cfa 0x1b9c4c285690aca 0x1c52325c72f166e) (w 0x192c36586bd0cf6 0x18341ba8e21083e 0x3c6c2658b370dce 0x2d6a325c9850e5e)))))) (q (q (q (q (q (w 0x159220fc41f13b2 0x1afc369841f0c26 0x2cdc373864b0d9a 0xdac5a1464b8e5e) (w 0xe5c4d2436b867a 0xdb4740467d885a 0x1c5433e8ec30842 0x261478d8199166e)) (q (w 0xb621b5c72f06d6 0x15842218237006e 0xde365860f0e12 0xdb401b867b0e31) (w 0x1bdc4d2842d1d86 0x1cbc59b86e706d6 0x3c6c26586d702be 0xde32589850e5e))) (q (q (w 0x110c2b086110909 0x23bc12c8d930882 0x57c01b842716b6 0x86409284cb0c96) (w 0x26143978f1b166e 0xde373803f0a72 0xc7c3ff81dd02e5 0x3d4095885d1e86)) (q (w 0x7478e887f1422 0x1bec01b8021002e 0xde01f835f081a 0x10844d284271ee5) (w 0x1afc3098e1e846f 0x183412f841f0d9a 0xdae3978b3702be 0x36542b184f10d49)))) (q (q (q (w 0x1c642de860f0c2a 0x132c0cc82371c02 0xfc29c8219024a 0x261437d8eaf0342) (w 0xdc40f872f166e 0x8dc2168d9306da 0x1fcc3978b370332 0x494265881f06d6)) (q (w 0x68401f85390432 0x261437d80371d5e 0x2d6c12c8d9286db 0x2cdc0cc823706da) (w 0x207c1b587f30e5e 0x14e410c81250996 0xdc75781a1007e 0x27e201bc9850df6))) (q (q (w 0xfc064872f112e 0x2a0420f4199806e 0x213c0ea80ef0332 0x225c4178f1b166e) (w 0xfc064872f006e 0x1b5c06b89f8806f 0x22e444b86531256 0x220c01b872f0192)) (q (w 0x17dc51e4037807e 0x36046438444807f 0x1404235803f1916 0x37fa0ccc5f70dce) (w 0x30dc4a9421980e6 0x8c00c82378882 0x16f47a4436b803e 0x6641b6c72f06d6))))) (q (q (q (q (w 0xde01b89851b5e 0x6045958023024d 0x49e107815b1642 0x107e01b88931665) (w 0x132e01b88971665 0x132c0b38aed024d 0x2c744c2841f0192 0x16e401b820f0e5e)) (q (w 0x1b9c6dc41278b82 0x35940648c45083f 0x110422184451a82 0x224425880230032) (w 0x1cbc6038b1d024e 0xde01b820f130a 0x49e62280c91ac9 0x342265c6cf0ac1))) (q (q (w 0x1adc4bc40d18bee 0x184e35b8aca8c23 0x2c741b6c4b106d9 0x83c39784ed1642) (w 0x1cbc27682368c2b 0x17dc454848c846f 0x30dc11b8d6f003e 0x15a211bc72f09da)) (q (w 0x8dc00e84b102c2 0x1cbc2768615006e 0x11cc02c89ca846f 0x19f63608ba48c97) (w 0x19f430887810e25 0x11cc39785bd0cf2 0xe4c41546118c96 0x1fac43482231812)))) (q (q (q (w 0x48c30884a10fe6 0x16f46c48b1d0412 0x185401b872f046e 0x2c845da85688247) (w 0x1cbc276836c846f 0x1846009816086db 0x158c2b3857d0bf5 0x57c0ae84408afb)) (q (w 0x192e1da8cfe8bf7 0x19f64c58f290aa9 0xa60bb802902e5 0x1c261d6839f14b9) (w 0x200a389c2110189 0x11b455e4781811a 0x143a441c6e30f6b 0x19cc3a7450f8766))) (q (q (w 0x91c5a48ac68e9f 0x1340168a4891df 0x5cc0bc85430a7a 0xcfc0ae80dc92f3) (w 0x2fe420c40dd8a6a 0xcc40278c62930b 0xd941b4802902ee 0x92198cbb1130a)) (q (w 0x16542cd87d3054a 0x32447042a58b0e 0xea462c498591c6 0x276619e8b769397) (w 0x2b7a508cce30866 0x93c3184a3d83ea 0xd341a3822b0d5a 0x214159424f8752))))))) (q (q (q (q (q (w 0x1dcc1308293103a 0x324004891e8567 0x2f408882169493 0x30fc60381830842) (w 0x122c79380651382 0x24422a883707b6 0x29765448f0e906f 0x2a0611282290c99)) (q (w 0x2af644b86e308e2 0x257e467800912bd 0x2d2a565c5af0961 0x227a56fc229044a) (w 0x19b41e34aed957a 0x2b2e2df8aca878f 0x17ca3dfc4bf0f7d 0xfdc42e47c98f92))) (q (q (w 0x5c01087d51326 0x2bac55e4b33803a 0x8433f8b331156 0x2cce44f801d002e) (w 0x217256fc47115bd 0x225c57588ab162e 0x5c010801d15be 0x192437287eb113e)) (q (w 0x89400e80170042 0x2b7e599889f0452 0x207c56f86531ef9 0x1b5c336863495bf) (w 0xe52114c2290446 0x3f400843958b7e 0x392a008c32b01d2 0x149429e4aeb81d2)))) (q (q (q (w 0x13325a1c0e91667 0x1b6c4ea44cd8ca6 0xd925a5c87f079a 0xfe46184b7f9a66) (w 0x2ed62ca8a94974b 0x35125dbc5bb0a91 0x29825dcc223044e 0x7d46e24bc58cd2)) (q (w 0x149c2f38a42979b 0x3b407185a50e82 0x290e3e280f101ea 0x3ab25eac0f504ad) (w 0x4d44344bf58732 0x394079874097f3 0x10bc4e684349807 0x30263708546885f))) (q (q (w 0x35c2611cdb71d59 0x17d46b84c2d8bee 0x30fe08a854c9867 0x315e08181130fd1) (w 0x317e0a981570fd1 0x1fa2632c11719ad 0xd2a64dc07b010a 0x78c20d434b94ea)) (q (w 0x11c6944a75860a 0x2dc422a8b30994b 0x388419e81a69967 0x33fe7b48c8299af) (w 0x2bfe371847715fd 0x2c6a644c6e11911 0xb0420d4d118b6e 0x18a44854d25858e))))) (q (q (q (q (w 0x3b41da834c9217 0x34ae2bd819e9a53 0x3222699c1370431 0xe8c1264c898a62) (w 0x11d403c84889a7f 0xcac5f34d418a36 0x118e23185549a8b 0x14fc29e84491d2d)) (q (w 0x35562fa88dc9aa3 0x30fa6b2c47112a5 0x16cc2a54c3f88ae 0x2ede0888bb69acf) (w 0x42a6b6c5bb0c35 0xaf41a6410b8dc2 0x34c2214d71857e 0x21c2474d738086))) (q (q (w 0x152c01e8b929b0f 0x16ec5db8cd5030e 0x194c49f403d8406 0x2ca46ce84711727) (w 0x38a26c5c5d31186 0x118402a89531d66 0x24c429085551296 0x223c18187db0ea2)) (q (w 0x36461af8653127e 0x1d4449885210929 0x1b9444786290fb6 0x362c6c88b930606) (w 0x78c61a4d8b9186 0x36463758878986b 0x364e2ca85fd0c15 0x159a33bc6771e71)))) (q (w 0x12a42e74d9982aa 0x11ac00c4d9d893e 0x13147394c37986e 0x21826d3c57509d6) (w 0x16ac7394da996de 0x1b63 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,17614035657403322253988199937570127876),(3,1491011),(4,16980287575),(5,14765711573),(6,548888),(7,32040297801484556246286402),(8,14290925122930981590956739835851874310),(12,119860593524869),(15,119860593524871),(17,119860593524883),(18,702641815212294172),(20,17593863946245),(27,139103321989303),(30,73752776990681340564414612),(31,1108009217821393103),(32,7181353014),(43,9224241334949502181530),(54,1745059),(56,238713322386694149),(58,19948751938817560292696068),(69,38386042690662957084099721668462919812),(74,62871263855893024783581320),(77,139101979517073),(78,427876601297051668),(79,1139537711398125655),(82,127006747459719),(83,33551602663459632861003820),(85,999917328669024391),(86,26643054691),(87,562980193548083220),(92,391835709247488007),(99,792721505079361672),(100,16979255381),(104,9445746393866841620625),(107,9335151506612389576872),(109,127007553347780),(110,968374535534575763),(112,14905446628855973748768),(117,436896996973273113),(123,262463237855265752723526688774),(124,1153060608063275196),(133,120960574726291),(141,414377898989232148),(145,9335065929423644672132),(146,954862087519273109),(147,9335034403677772824780),(148,15034212566),(150,382823562593116179),(164,65894242622850079749456006),(165,56631157809239),(166,30831076779902308186267652),(178,35738154688537),(179,118209782243481),(183,75566055071188231870718099),(196,292766964819157017),(200,9224371956933029240979),(203,5903647229102472462364),(204,1013428127551381666),(206,292768064666312729),(209,27381252195),(210,3579060210200840708116),(211,102266259734690),(212,882795695307456572),(213,1842030525603495980),(214,74355690162263947768733721),(215,26374619235),(220,1108003719927685270),(221,16980287636),(222,968373436022988947),(224,36874451373274902995132439),(231,5839020087),(232,91819959591047),(249,3210026231940983791641),(258,7121298999746992775313),(268,184664628830322705),(269,5704802357),(270,1153051262415405230),(271,815235655193903188),(272,990910129817165977),(276,16980148387),(281,1315075283132653572),(283,9445746393866840514580),(292,810742502202318980),(294,2150098843603716459575852614696964),(295,882774250803863572),(297,98960409092148),(299,30830818381368988665061396),(309,819750800968704134),(310,1035923583082487942),(311,1035927981531652230),(313,19647332235249081842548777),(317,123709487784071),(319,864790090340532249),(320,995399427202392084),(322,563003285440045109),(324,2535576054278599099717986134999084),(328,126457595928741),(333,127008022913193),(336,2213847997219260760069),(338,4361203391989789400602839052197981),(339,1806001728584532012),(340,1134981881210339412),(342,53332488675408),(344,60479448145951),(345,8523220013705361375385),(347,8523265057398552051848),(348,9445746390018014355616),(368,139102919499972),(370,8522819148252306530326),(380,8523220012051395698710),(382,35737282355232),(383,35737282273297),(385,15100747909),(391,860289795288826018),(393,837766849014022289),(396,633901771793472780796741034008),(403,50583642497050),(408,2150098845719594947859730302967830),(410,15089697890763104739346),(421,3394583748519789887508),(424,14765695186),(425,103366241058964),(430,1107989974220185750),(437,8302016736099391078562),(438,9335065929424517562561),(439,47833118138393),(440,104465886920854),(444,846776247090651269),(445,65965089389670053909351535265074847765),(449,14905252968024146075666),(453,97311141396511),(457,30240126787609),(458,1013431975707672733),(469,119860593524843),(475,262462633392378466706752110620),(476,307041168638452088749129302044),(477,307041168527758110209454997532),(479,869298643609600157),(480,633901773380005391369460228258),(483,16980435108),(490,6678505071188846551193),(493,117111948386457),(494,5756068777312087449624),(495,15089914069593136472110),(496,9298023803795214139540),(499,14905446628856175190060),(500,562985691508899871),(505,562996688168656921),(517,74357461319966529617059902),(519,1139548159779184797),(527,968389381894627481),(532,51683154124822),(535,9445602263833949544608),(539,80273342496835),(540,3911115110478942609412),(541,74357719596934550942761128),(544,887298196832829572),(545,896305396087570564),(546,950348591616016516),(547,124804368744580),(549,135255434215631),(550,178125984538628),(551,120960574922900),(557,119861063303365),(559,6107619350),(561,463922444504809551),(564,1468229558850871302),(572,100617461989524),(574,1035945575865442438),(576,92919471218838),(577,140753327480999),(584,99517144965267),(586,74357461319923098102276127),(588,14295400595),(590,15053020595190753755202),(592,923326993851793540),(594,9003074081739215569064),(595,932334193106534532),(597,8389255239),(598,986377388634980484),(599,68725315878991),(600,119860593524899),(603,53332622811168),(609,140754468438203),(613,1108010317802823878),(614,10939588632),(616,69822218401816660033306649),(622,436900846203305999),(624,117111948624008),(627,68725785616399),(630,1153060607929049303),(639,32039854998555396720312336),(647,562979093835259945),(650,7563957791726800871560),(661,14757823148216879308818),(676,120960574849172),(680,34088551882774),(684,103913848496181),(686,25692108907273717746401286),(689,122060220711062),(692,123709488226454),(696,292766964148019217),(697,1040432130578718807),(702,9076807008792956420246),(703,1139537711398584407),(704,8265100717857529208985),(705,9076622340864584368191),(706,114362498228377),(710,1108007568553976006),(719,124809201172684),(724,2515281262251981731506388558430236),(742,139104597328077),(748,436899747496984607),(749,463924093772251215),(756,50033617788953),(764,130857387475110),(765,7932987261437885997188),(766,68725181653069),(774,968374537145360519),(776,819738705199775877),(777,134705074331846),(778,1139534415212847257),(787,139100369002632),(789,633901772974222061043531022488),(792,15839297700),(795,2150098843603716500108249126813702),(802,18278974272894313203375646855651278852),(805,562980193548083225),(807,123314344747336099095494722),(808,1040379346839592985),(811,20605184107795874617124120365495451668),(816,124807321936022),(817,68725651497020),(818,68725584339004),(819,815244452427931781),(821,200118431744044),(825,1906761929699564155888179903250436),(826,1139514613868953628),(827,140751247114413),(830,8523143428317742030930),(834,13503566157191332872255),(838,9334917291935585861656),(839,131407076245678),(843,32989308690452),(861,51682885427219),(887,68726725025851),(894,4612176961917619044372),(900,2535563672459985595237813312790574),(902,13960249479),(905,68009752068149049088393352),(908,1153060608667254972),(910,436896997308620825),(922,1751936540138848260),(923,30239120154649),(924,1769950938648330244),(925,1787965337157812228),(926,1153027620096827559),(927,1751958533056086060),(928,1823994134176776196),(929,3318039),(930,15089733919008555704326),(931,7748447747163028619411),(932,163426221028544491710826299398),(933,1139534415078768788),(934,968374535937269896),(935,1906761929698641818684494425669636),(936,127008022667411),(937,3318037),(938,968382783818088601),(939,3186967),(941,14966300734),(942,743140671451734045),(943,30240126918697),(944,1153051260939264175),(946,106114214838425),(947,3318043),(948,3318049),(950,3252517),(952,3350821),(953,1040432130579177619),(954,116011228913830),(955,1769972931565568044),(956,14757656497436332810258),(957,1783483730447679532),(958,8302030241949530955840),(959,1819512527466643500),(960,810732054760554512),(963,14352044320389790793794),(964,14499618272979467206722),(965,14794766178158820032578),(966,139103321890973),(967,140753461969005),(968,3579060193706555678737),(969,499956189795901522),(970,342311506039324676),(973,3350847),(974,117111948255377),(975,1040379347040919577),(976,3219781),(977,3252549),(978,3318085),(980,3252551),(982,14942340130748496445506),(983,14647120165776485146642),(984,14610298737421724516418),(985,391843405828882440),(986,16510673103),(987,14905446627756126617644),(988,127008492937429),(989,3252585),(990,13758922888),(991,2211045119104011747347490360803356),(993,12818817134),(994,3318109),(996,2150173131189928875084353894891550),(997,3318111),(998,51682885181459),(999,80273342496875),(1000,756685010740740136),(1001,954843394345042004),(1002,864771401797632064),(1005,1134987379439861884),(1006,38219868950879570455367047779255001238),(1012,963850593599782998),(1013,819735405523927094),(1016,1035908187637710950),(1017,684627416702812184),(1018,1008886589873487968),(1022,123709353894045),(1023,657604719426961424),(1027,105562780213273),(1028,98967322140813),(1029,1153060604975915181),(1034,463906499438485545),(1038,824251651548455047),(1044,9076807008793224503446),(1045,810728206269186100),(1051,67707742064250118758219929),(1054,954862087519248519),(1060,292764215905853460),(1061,83568722632727),(1067,14315236392937502236716),(1069,2535563669437339004807910449528836),(1076,80273342496798),(1082,118780872914772391302365250),(1084,563017029335531597),(1086,815239503753126021),(1088,968373436425642131),(1089,15503909071),(1090,1013416029299310728),(1092,85771571437601),(1093,140752992198832),(1094,100617462030484),(1095,127008693756039),(1096,1153045214430617760),(1098,5838921759),(1100,114362498097297),(1102,140754468757692),(1104,9445746397714998100125),(1105,688320656035437137980463185938),(1106,79169199546393),(1107,2150098844208105591415719610859524),(1108,122060220211335),(1114,2150098844208105591415721020260358),(1120,869283245211238428),(1125,14295892104),(1131,67077591801911),(1134,1108007568822427798),(1135,15101239432),(1141,9445872513898264404125),(1143,117110136275077),(1144,15100608645),(1150,262474119147017102404402733081),(1153,7268841412844082880644),(1155,6715299443305790054424),(1157,127006882062502),(1159,140754468700379),(1160,14631444613),(1161,92365352788008),(1162,391830761445163027),(1163,1040384846075535415),(1165,35738154696735),(1170,7382507579),(1175,4095641094161963606038),(1179,463909798443147286),(1182,7084360440965059412075),(1185,105561505751093),(1186,130857387614374),(1187,8389378110),(1188,68725785419807),(1189,51682885672982),(1190,6383316631413488566420),(1191,127008694296791),(1192,6308913214),(1193,15101116612),(1194,382838957635182617),(1195,382838957366747161),(1196,9002880402216092672153),(1197,382835107532316694),(1198,68725986746399),(1199,139102583685172),(1200,391843407506776071),(1201,51681207705622),(1202,51682885394454),(1203,35737684926493),(1204,563003285574426644),(1205,92919739514929),(1206,47834460512287),(1207,1098995421160833157),(1208,959381083127947397),(1209,270245118056046617),(1210,56631359135831),(1211,130306355986516),(1212,262471096758649569834780794900),(1213,139103724667044),(1214,92919471218836),(1215,9445872497405590012092),(1216,140752589668572),(1217,51682885673030),(1218,1139528367697477686),(1219,7382720599),(1220,127008023134358),(1221,8389509214),(1222,60479448473622),(1223,1040435979809603719),(1224,1099002018432434381),(1225,8389509182),(1226,131407076245681),(1227,1040432130377392215),(1228,68725785501751),(1229,15101116552),(1230,869283249036443676),(1231,463922444504342535),(1232,689132662241525788),(1233,135802303979668),(1234,869296994543542434),(1235,30240126828564),(1236,35737819283488),(1237,1013416031178530973),(1238,140752589652128),(1239,1013431976714281105),(1240,140754468700348),(1241,262470492037476332793191841836),(1242,60478978252825),(1243,1098981675319402643),(1244,968383332164452484),(1245,959372834039341206),(1246,9445872513898734166197),(1247,1139531666433941652),(1248,855784545856987271),(1249,140754468946140),(1250,138004212793406),(1251,131398149529631),(1252,1139527817807241364),(1253,563003284097769503),(1254,105015844151461),(1255,114905475432540),(1256,1153060607593390268),(1257,3763487110841554223108),(1258,134153036390452),(1259,15503892644),(1260,869295345410384034),(1261,9297843613625530097688),(1262,6641553030194527731764),(1263,85768417058849),(1264,725165861937872960),(1265,725163659088871452),(1266,11342733465),(1267,47834460618772),(1268,140754468946108),(1269,6510305342),(1270,9445795937860856701104),(1271,16980492513),(1272,116010759012502),(1273,6308741171),(1274,1139528917520195732),(1275,382843355748802580),(1276,1153060605781311650),(1277,35737819324438),(1278,131407076188334),(1279,1071980420332527792),(1280,604184562976222496840935071894),(1281,1040440376714575934),(1282,9003074081739215610024),(1283,9445872510600199282856),(1284,869294244422164616),(1285,968358042658701342),(1286,689133764974657566),(1287,968374537145335958),(1288,42540285907390561996504451674289750176),(1289,1139511323186667668),(1290,106114214838408),(1291,108311895253074),(1292,35738154885152),(1293,32989040254996),(1294,563017030140600349),(1295,74357940935342691024781490),(1296,117111746961556),(1297,720660063086346385),(1298,8389361724),(1299,7231560576637681737748),(1300,87971199107217),(1301,8389492796),(1302,15905824828),(1303,633901773380081959710890524832),(1304,436900847075713049),(1305,35737819299878),(1306,720662262310830213),(1307,15168348324),(1308,74357940935341591244529842),(1309,53332153090118),(1310,292766963879583761),(1311,83569393803297),(1312,274854729019115366590001463342),(1313,8214613602077204696530230297436181),(1314,35737349390367),(1315,144296838723706290810587421937615168020501),(1316,139103254085719),(1317,6752237998240103989380),(1318,1139514621721690274),(1319,32989040255012),(1320,32040297760945562395926534),(1321,756640475553005600),(1322,34088551882790),(1323,1139514621251829917),(1324,139103322153120),(1325,135252212474006),(1326,73751596254952032952402068),(1327,1139511323186667653),(1328,8389492828),(1329,35737819324454),(1330,436900846605951005),(1331,436895898602479645),(1332,9445602261083559821469),(1333,810733700538114069),(1334,114905475416096),(1335,126458065649748),(1336,9003029011654390005852),(1337,67626139820052),(1338,292766963879632913),(1339,414377898519330836),(1340,436871705521209361),(1341,14362091615),(1342,4612100396326712680473),(1343,13893157000),(1344,135255433986211),(1345,563017029805252677),(1346,81919790981188),(1347,1098981675453816996),(1348,869298644079460514),(1349,53332153065504),(1350,382836208453320729),(1351,1098981675453817005),(1352,9335047913926496157736),(1353,475423382946137693177195593753),(1354,563009333223923732),(1355,77378373722800370482413725),(1356,563000536661000252),(1357,436895897662758932),(1358,382843355278901268),(1359,1098977826827509908),(1360,382835108740366361),(1361,51681409032214),(1362,50583374045252),(1363,1139509673046769751),(1364,3800308532600386084889),(1365,864776896871931929),(1366,9335151509363181977757),(1367,436895898602283028),(1368,53332153114694),(1369,436900846605959197),(1370,1139534415614607388),(1371,33551491928950896100589612),(1372,108308070047826),(1373,247720521641435143),(1374,15503482966),(1375,53332488675360),(1376,6715317457704702353462),(1377,292763115857379348),(1378,30240126844950),(1379,124259109470341),(1380,238708374114467845),(1381,1013431426018992285),(1382,68725651243059),(1383,563000534983155732),(1384,120960574529669),(1385,963862685744357416),(1386,120960574726297),(1387,382838957232504861),(1388,292764215905927199),(1389,436900847075713053),(1390,1108007568553975958),(1391,12886237208),(1392,1098996520874180756),(1393,562985690770677785),(1394,67076048298015),(1395,68725181423645),(1396,13825794191),(1397,14647097636781151133702),(1398,10939580502),(1399,139102516387987),(1400,562997787881611284),(1401,562997787881611289),(1402,9002835366219214913669),(1403,1040384846075510839),(1404,562996688168656916),(1405,12886466733),(1406,117657945956485),(1407,1040455223410835663),(1408,212945636025492529259076435972),(1409,118210789040275),(1410,436884901674221593),(1411,954810955395702807),(1412,77379554359460933263442077),(1413,74356280534697629862477956),(1414,8228238765904430227589),(1415,9076622340864583655447),(1416,8301827550826086908040),(1417,2150170653798360943369593620054020),(1418,9002826357370088792197),(1419,68725315657759),(1420,9445602261084834906272),(1421,1153045214430601376),(1422,1153060607928934560),(1423,14905446628855839596585),(1424,1153045214095073440),(1425,87971467567237),(1426,423386197420032007),(1427,138546787377239),(1428,138552827412575),(1429,87971199107205),(1430,117111142907997),(1431,436884902143983641),(1432,950367285595668612),(1433,50583239294995),(1434,1040435979809603759),(1435,77380587377132908953485472),(1436,103366240837765),(1437,8301899612812734611484),(1438,62871448287302216013889668),(1439,391848905400557593),(1440,1035945576267300947),(1441,50583239565331),(1442,959382182505652377),(1443,124807187701924),(1444,124806717800596),(1445,139101174259764),(1446,968391031027835033),(1447,140753462108336),(1448,1067447680156934276),(1449,126455917215785),(1450,127008761372838),(1451,15503909030),(1452,1153027620096704575),(1453,1139516821281816738),(1454,1040432131183132807),(1455,1153045214430683343),(1456,74357940782199410422628500),(1457,99517748904069),(1458,1108016912255041711),(1459,1107986125795221654),(1460,76473819180408546650243222),(1461,1040435979809628310),(1462,8301827554674377588872),(1463,68725315739679),(1464,14295908500),(1465,16376414413),(1466,9445872514447617368226),(1467,106115355779234),(1468,1108012517093662791),(1469,8523220012055220961367),(1470,1135011022027219100),(1471,46246984111492259721396246),(1472,9002970490149545255045),(1473,9334876759545986842757),(1474,9298194926832661831741),(1475,1135007169977704471),(1476,68725315715103),(1477,563003286043746333),(1478,810733703222796349),(1479,63777589254200074196631684),(1480,1153045214564942031),(1481,138553901154345),(1482,6752265019837868179496),(1483,15101100168),(1484,6752319063033396625460),(1485,9297848144166145523836),(1486,1098981675319574661),(1487,436895897662758937),(1488,14647012062339038109700),(1489,869298093987987519),(1490,7382458423),(1491,51680737746969),(1492,119989023840504593755922457),(1493,2287643990609495269397),(1494,490942942623146004),(1495,47832917008403),(1496,34088551653395),(1497,14295441555),(1498,563009333559468052),(1499,1013427027301343385),(1500,117110136397977),(1501,53332421550112),(1502,436899197338517535),(1503,391851654649405465),(1504,247715573772001300),(1505,1153048512159940783),(1506,15905824860),(1507,9003002017000365400221),(1508,60479649538079),(1509,1157564203729944616),(1510,292756517445337105),(1511,144296838723706290810476723457673614475268),(1512,981897982156210240),(1513,3691388975),(1514,30830818516478077870342169),(1515,7674638256169058181253),(1516,6308716575),(1517,262470492037476332793527459884),(1518,279253416822431769),(1519,563003285440167968),(1520,16912310332),(1521,1139546508364259497),(1522,8389484636),(1523,562985691106394148),(1524,68725651243067),(1525,8187682863),(1526,170161456337575601869779096912309474443270),(1527,6308634671),(1528,87971199107207),(1529,1098981675453816980),(1530,100617462030397),(1531,9298127387684947132540),(1532,5387052824444715343895),(1533,563000535318634528),(1534,68725651284027),(1535,382828510462550021),(1536,869298644079050780),(1537,14942245541958624911366),(1538,1139516820879220900),(1539,100616052613255),(1540,990909030104334517),(1541,876638),(1542,6308716599),(1543,6308765755),(1544,130857387704535),(1545,35738154885168),(1546,67076719501344),(1547,68723839295520),(1548,15089819494550180372486),(1549,108312969494662),(1550,53332488224799),(1551,127008023158934),(1552,6641530511650326749316),(1553,9076667379610643931298),(1554,968378385771700374),(1555,2150098843603716468584700197396484),(1556,562985691710398496),(1557,12818792542),(1558,9076811512392852299911),(1559,67076719501374),(1560,7382483003),(1561,9076811514592211124359),(1562,292768063391260689),(1563,981902929958592674),(1564,32947139699609123953328172),(1565,32947139699609123953328189),(1566,1153045214564942029),(1567,1098995421160874117),(1568,1648373545019531342),(1569,127008761110703),(1570,981902380337037398),(1571,9445602263833748308143),(1572,12684599388),(1573,14295670931),(1574,118211594346631),(1575,963887429252333654),(1576,50583642480708),(1577,16980394180),(1578,959372835784401053),(1579,7896021699202881994838),(1580,53330676514847),(1581,127008023117960),(1582,140751381332143),(1583,7896030706402270937174),(1584,138546787393631),(1585,262463237744553761983627837444),(1586,959370086871089305),(1587,14942340134597927993410),(1588,14610298741271156064322),(1589,563003286044188704),(1590,563003286043754525),(1591,9335061429123893952540),(1592,262474119405294048980687765580),(1593,8523395679381877997718),(1594,9297978721614351212598),(1595,959366236432547868),(1596,1098984424098521116),(1597,114362967720069),(1598,127008492937366),(1599,127008492937239),(1600,114362498031751),(1601,74357461319984127709347974),(1602,13288743047),(1603,13960265861),(1604,117111143178387),(1605,122060220588167),(1606,8523395679379461947524),(1607,963817602948472855),(1608,139103322210492),(1609,9445872482560505159842),(1610,9335065917328211706009),(1611,490934145456111620),(1612,32946623168259260972310589),(1613,7895967656007152246870),(1614,463904850171019311),(1615,463906499438460975),(1616,130857387352233),(1617,130855843766437),(1618,120960574595205),(1619,65894242622850078675615876),(1620,563017030878896181),(1621,436900846606229533),(1622,32038674249289998237212676),(1623,1035950524204638342),(1624,99516540985477),(1625,959365687951917188),(1626,8523265057398753345686),(1627,436899197473169440),(1628,756673462713983016),(1629,15839436964),(1630,140751448678576),(1631,7932955736241568268438),(1632,9297915703655429546024),(1633,64985961599428849659052072),(1634,92365487071272),(1635,9076798001593969991833),(1636,68725986549789),(1637,68725651185693),(1638,68725986730013),(1639,60479649800254),(1640,1008926177124515936),(1641,7785255666367503343748),(1642,87971199090823),(1643,74356059173766546995822742),(1644,134155586674861),(1645,92364815654952),(1646,134156258173092),(1647,6678478045741919027240),(1648,14765695124),(1649,74357424264358147099312296),(1650,123160269398222),(1651,2150158273491163044394179269541892),(1652,292749920375586836),(1653,69520245214845237038596230),(1654,9445872506202488479932),(1655,140753327890608),(1656,99517748977797),(1657,563003285842878496),(1658,140752589668512),(1659,52232909922324),(1660,140754468847821),(1661,391858252256043033),(1662,262474421489161483201370275844),(1663,74357461319984127709347991),(1664,9335047910074916995096),(1665,56825417187140972093513861),(1666,14430150804),(1667,9224480056519031406770),(1668,13893140616),(1669,118211258417287),(1670,35737819299862),(1671,103366241099924),(1672,1153045213960839328),(1673,134156258173124),(1674,869295345141883030),(1675,68725986992195),(1676,9002898420463094104198),(1677,238707824627228694),(1678,436878302859436054),(1679,563003834994450485),(1680,436884899660742676),(1681,14430150863),(1682,59927746158624),(1683,15839297573),(1684,562979092895604761),(1685,121508518387858),(1686,436899747228540953),(1687,6510272579),(1688,15033098307),(1689,391835709650182161),(1690,87971199082632),(1691,563003286044024861),(1692,436899747228540957),(1693,114362364010649),(1694,123708212846745),(1695,170158797070203461017491916287379673071620),(1696,127006747533447),(1697,1040432131183288470),(1698,562985691240636452),(1699,108312164221061),(1700,1013431976714305681),(1701,604171565363247490315808981016),(1702,123709958095008),(1703,15973802199),(1704,9445872423179762704404),(1705,122603935637559),(1706,1108009218089869462),(1707,6641377364520427208759),(1708,423386197419933718),(1709,1040449725517054102),(1710,1040449725516931225),(1711,1067452079008948356),(1712,124259579633797),(1713,92919001432212),(1714,127008694264004),(1715,9002997513400737833108),(1716,9335178535360133562461),(1717,56628540252207),(1718,8302034749398522790045),(1719,123709689569415),(1720,29140346839060),(1721,7342610376390283010182),(1722,47834460635158),(1723,436884901674221599),(1724,1076486769141743812),(1725,16980394148),(1726,68726724976693),(1727,563003285574262839),(1728,122060220588179),(1729,67074706038837),(1730,16980385968),(1731,114362363879557),(1732,139102651064525),(1733,5111724348452454410455381495521333),(1734,127006882062505),(1735,79171347292193),(1736,68725181661261),(1737,563003285440143392),(1738,981897982155882520),(1739,71635791567149200395419796),(1740,9076766473646993776787),(1741,563017029805056045),(1742,1135030266232430748),(1743,9445872506202622533789),(1744,85764121763857),(1745,563000534513369133),(1746,391858251249369095),(1747,1004424226965717044),(1748,810716658242428980),(1749,7822122094977765023765),(1750,954848886466486293),(1751,2072739),(1752,68010231773583454718296116),(1753,100617461899397),(1754,2535563671855448907461402873487413),(1755,74356059200793093166407842),(1758,130857723240624),(1759,103366241173637),(1760,1648378493358686257),(1762,184665178586120209),(1763,9076653868810755031091),(1764,1098994319703179412),(1765,68726725238869),(1766,130302598054029),(1768,382841706011574301),(1769,4612122919273994133535),(1770,68726859505751),(1771,9076838540037124972679),(1772,120960574496901),(1774,106115422920873),(1775,130618134431408136),(1777,120960574963860),(1778,3468379737510098706453),(1779,391847256133115929),(1780,47834258989081),(1781,549493036447842323),(1782,423386199433142297),(1785,761196308224721044),(1787,105181121517887267174752284),(1788,563003285440184340),(1789,720662262310944901),(1790,2535603288958688493228051057180703),(1793,382835107062530056),(1795,8301994206003068993669),(1796,1013427027099984005),(1798,1139534415213011140),(1799,423386197419933721),(1800,436896997308817433),(1802,1652879341253935148),(1803,959354691829022867),(1804,51681207705638),(1805,91815529660471),(1806,35737349382169),(1809,4021867631414518071340),(1810,34088820334630),(1811,67077122302031),(1812,108307734503444),(1813,262474118076930293647676858374),(1814,105007723020320),(1815,1819512527936544812),(1816,563017029469773901),(1817,1139540463197888669),(1818,91813382119446),(1819,9445804952208077619345),(1820,7181320242),(1821,16912310364),(1822,2251609936497483573855380341899308),(1823,6235720159176139391109),(1825,436896996973273119),(1826,119687567144360528807575596),(1827,292763115857453076),(1828,15053097165180512075842),(1830,6308732987),(1831,139103321694361),(1832,9334903781686459678748),(1833,119688268305299409180672066),(1835,12953395363),(1837,141304223498304),(1839,1157564204535513140),(1840,161083554308100),(1841,76167972019532010070442038),(1842,126458870956128),(1843,1157564204669730870),(1845,9335070422577039343748),(1846,604182446138422438739300499484),(1847,869283249036984348),(1848,8301904128514842706080),(1849,981897982156111924),(1850,869294245831483545),(1851,139103322210468),(1852,981897982156128310),(1853,1135026966690889852),(1854,1035947774888738918),(1855,391858251249393671),(1857,58337644489923968843964578),(1858,134155586609321),(1860,981897982156013608),(1861,77378373722800370482389145),(1862,810731501514899477),(1863,67623992074276),(1865,14905446628856040955950),(1866,6198808639032118452264),(1868,123708347064473),(1869,810733705034899477),(1871,11342758033),(1872,127006747828393),(1873,102266461036706),(1875,32039744336098754493095956),(1876,391842306719981593),(1878,103366375415977),(1880,83019436843093),(1881,25691666153878105062809606),(1882,77380587606836831250038941),(1884,6678405983748827086872),(1885,4612109407376003186714),(1887,633901773380108966464039813282),(1889,869299743725289634),(1890,382841706145816605),(1891,32040113311524172215820309),(1892,633894821650741259777816928425),(1893,869295345544487036),(1894,869294245227544712),(1895,15089819494548301324294),(1898,490925348289396781),(1899,14905532221990992617516),(1900,110621213959702601924067388),(1902,1013416031312691357),(1903,141302344679488),(1904,67074571862063),(1907,8523220013705227059332),(1908,88253540411941717050294276),(1912,269902967459890680502558244892),(1913,7822243731756700311687),(1914,1098977825819983900),(1915,1824030971037630470),(1916,69521130771166710578872454),(1918,1139534415548121233),(1921,436896998315450393),(1922,139104999973084),(1923,9445872500151751557277),(1924,9297920205609078169724),(1928,1013431426018943123),(1930,54407565547911163182891060),(1931,67074370428967),(1932,423386199433338905),(1933,77379554359464781218594973),(1935,1153045212618367129),(1937,1679524),(1938,9335065932723052249140),(1942,3136216737647807332357),(1943,16577495204),(1944,1035927981732978822),(1945,8486322021958314688646),(1946,2535563671855448907461402672087084),(1947,1153045211007680665),(1949,68010231796101449700802584),(1952,5756068766866458976280),(1955,88253983147315782721110020),(1958,307041168638461097597651427356),(1959,139100368904339),(1961,436871705521192977),(1963,139627533044989972),(1964,391830211957825556),(1965,5192905994554511962466671706652840),(1966,15503843494),(1967,15168086149),(1970,9445872497402972487837),(1971,139102516584605),(1974,391859898906026009),(1976,11342733336),(1978,25692699171557777468342276),(1980,9335151509363718848605),(1983,123709689569413),(1984,238718270792957957),(1987,1008859098928291895),(1988,6198808653876867432469),(1989,8486204891529061244949),(1991,126454038077464),(1992,126455112728600),(1993,436896998315204629)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2611605 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x482603cc071055 0x180c20c4db98026 0x2c6c7394dbb8e52 0x2c6e2768b211e4a) (w 0x370e0af815d1055 0x2aa26e7c2070c45 0x34cc4304aa987fe 0x83c10888231006)) (q (w 0x376e32988ac9a67 0x19fc4c54de191a6 0x17bc1908def969e 0x257c46c8de110c2) (w 0x1a3a6f0c7310aa6 0x21826f8c69f0622 0xefc2184df583ca 0x27664ec842c9bff))) (q (q (w 0xede1fc83fd076d 0x15526f8cdf10d51 0x262a5bcc98b16f2 0x32f20e6c993039a) (w 0x2d6c6494cbd8a1a 0x26446d84c938622 0x14b436e800b1a46 0x36c63378d129323)) (q (w 0x1ee42388da70909 0x2c2c3860a9c03 0x39cc2d9884303e2 0x13e428d850d1006) (w 0x5e2702c00b1a46 0x23c411880303ee 0x381424783db00d2 0x22b422a8d0501be)))) (q (q (q (w 0x2c70088d30ca6 0x264446843db88aa 0x1b9c66343db87b6 0x200c0f8860a9323) (w 0x210c2c384f90a36 0x23442628e730b6a 0x29b2663c5031e4a 0x2182700c8d10b0e)) (q (w 0x38044118e0583c2 0x26444674e0191a2 0x369c2c384f9055a 0x25744304da791a2) (w 0x23144688e0b91b2 0x172c2bb8e011b4e 0x106a2bbccc7098a 0x145c2bb45cb83de))) (q (q (w 0x16ac2808e728aef 0xab2663c577098a 0x331c468858709f2 0xab62bb83db119e) (w 0x344a1dbc3f1076d 0x1acc43c45778ce2 0xfc446b8365156e 0x17944304cc78dd6)) (q (w 0x2d6c4fc4da78c12 0x37d46d34e018e5a 0x234427c851b1006 0xab44878e729b4f) (w 0x380465e86a918ba 0x19b443f872d1926 0x31766c28da6921f 0x369e2f283f70e51))))) (q (q (q (q (w 0x231c6c288d110c2 0x3174351867f121e 0x18a44694c5d8cda 0x37d64568a050ca6) (w 0x257c4688e5f09d9 0x30dc74c82129c27 0x3c1458d85bd10fe 0x234472f8e131e0e)) (q (w 0x1bdc1868323121e 0x1b5c3368df51d46 0x84e62e895f10fe 0x84c0fd8a4510c1) (w 0xbec6fa83231006 0x19b448788c718ba 0x1cb464941fb8dae 0x243e01984388427))) (q (q (w 0x31762f281e10c11 0x334a649cc1b0915 0x17945d34cd3810e 0x1a163428726974f) (w 0x356a6fac9a112f9 0x5741bb4d5b88f6 0x1382709c6e7067e 0x153a270c07f08de)) (q (w 0x153e22a85310212 0x1cc471b4e1f8dba 0x4545c04e21864a 0x38de2db8e729703) (w 0x100a518c5e51461 0xba472689b3075a 0x1e6437587271316 0x6c6dc47998f5a)))) (q (q (q (w 0x17d42fb8e729b73 0x392e1df842a9c83 0x28a71bc5ab1c6d 0x30606080c503fe) (w 0x395622b85fb183d 0x324e3a884711925 0x39660ab81530fa5 0xb2e1c382cb061d)) (q (w 0x20f46b1430f851a 0xac4d34e5d80ca 0x213a564cac901e2 0x233c72fc82f01da) (w 0x39341748e149cd3 0x179c4c389470d0a 0x244804e158dd6 0x11d46eb4e4d9232))) (q (q (w 0x14dc50f4e818dca 0x1b7c3148cd88a6f 0xe1e1c38bf2943f 0x3541c380d916d5) (w 0x33c5b540d58dbe 0x1b541c6839117e6 0xcdc31486e501aa 0xebc42640d58dbe)) (q (w 0xb54543438791e6 0x99c0d382430c5e 0x35401086df0c52 0xcdc0678376871b) (w 0xd6a1c8c6e5071a 0x1b7c121862f05aa 0x2dac5b281a696d7 0x3541c686490722)))))) (q (q (q (q (q (w 0xcdc31486e50042 0x1fa455887f481ab 0x5c00e838d8fa6 0x19340318b5c8723) (w 0x1b947af8b0b071a 0x3541c883370c52 0xe463148e80871b 0x18b25f9c223078d)) (q (w 0x3d7c1c8866d0882 0x35436f862917e6 0x3a461fb89929d0f 0x3a5e3ed87d510d2) (w 0x3a5a74ec36f10ed 0x118432682691ebe 0x35431486e5071a 0x3b0c4c7438d9d0e))) (q (q (w 0x3547658a1f0fb6 0x263e31483371ebe 0x90c50085ef1d61 0x1f4c3f4844510d2) (w 0x19345448269150e 0x1b7c3728b0b1886 0x18a419b8f5f01aa 0x17bc0ed8c6a9403)) (q (w 0x31e4449889b150f 0x263c500885d112e 0xe3636f8e87071a 0x110a500cbf31155) (w 0x191c11282691ebe 0x35431486e50c92 0x114740844097e7 0x18a41218b6b0c66)))) (q (q (q (w 0x2dae06a86df066e 0x110c22089530719 0x2fcc33f80d50722 0x35d21c6c6291ebe) (w 0x28042308993161e 0x89444b88931502 0x1b945f9867f071a 0x1b7c66c438d866e)) (q (w 0x18cc56384408723 0x191c1348443048e 0x35436f86290c92 0x2806372838d00da) (w 0x110c31686930909 0x28047408f5f08aa 0x1b7c314838d00da 0x11ec6eb438d81aa))) (q (q (w 0x1a1c00c4a018dca 0x2982587c44108ba 0x1f6c1b587f5054a 0x19a425084a70cda) (w 0x2c3c319862d048e 0x99c5b581a71472 0x1b9432686471502 0x280406a86df066e)) (q (w 0xe342388629071a 0x91c22e863481ab 0xf5c1ad42678dbe 0x2a3a1c6c6df0486) (w 0xf5e36f8ec31512 0x2d7222ec1df1075 0x3244174a8182be 0x32445c4a8f905a))))) (q (q (q (q (w 0x78c4374b0f916e 0x116c3164b5d9022 0x20242694b6b8dba 0x151c2d98db889a7) (w 0x3aea404c52f0a9a 0x19f25f9c5230b1e 0x262c31d883304c2 0x105263cc5210aaa)) (q (w 0x138c3934cd98582 0x19ac3ef87871326 0xea43758cd91baf 0x16742c788350436) (w 0x1bac38183a91456 0x15bc5204cd98752 0x1c9c39282e309c6 0x12fc37d8be1082a))) (q (q (w 0xea451286eb1952 0x16ac2db8e8885c7 0x273619e89cc9d0f 0x2446a18371052a) (w 0x11542bb4d438566 0x361c12445778dba 0x361e4eb84550aee 0x3a5e22184410915)) (q (w 0x26ca6a1c2611a85 0x105c38282df0972 0x1c165fd8bfd0836 0x21aa751c37d1de1) (w 0x3240048ea5912a 0x34610880d09d57 0x2efa6efc0ed1bbd 0x341a49bc13d126e)))) (q (q (q (w 0xb043804d078dba 0x262a757c3ad082a 0x1052758c94705d2 0x9aa75bc3f1075e) (w 0x13dc372806105e6 0x317a030c6470bf2 0x88c6b9426b82b6 0x13de36b85cc85e7)) (q (w 0x3c7a2e6c5b71879 0x47c4774c3d8e62 0x30ce2998c3291df 0xf5a62fc5351b31) (w 0xdc43b43d7880e 0x27e639689f89ae7 0x35a5bacdaf16e9 0x196475140d78dae))) (q (q (w 0x29e32d80a69b33 0x28ba1e0c72d0781 0x1cb45034a2f8e56 0xdae258836a940f) (w 0x42045c2270115 0x302c3cc4011801a 0x1c165f28704844f 0x1e664718c1311e9)) (q (w 0x110a751c451091d 0x36cc248823d103a 0x244766481d9d32 0x19746ab88e89d77) (w 0x3d446c4d578cbe 0x38a41274ebd9072 0x1e52760c0f51c53 0x37c1ac4ecb897a))))))) (q (q (q (q (q (q (w 0x18a47af83910116 0x279c36f823d1d42 0x2e1a045cea10892 0x14ec2aa85ed1ca6) (w 0x11842248d751aae 0x14840648e991a7a 0x209468f88228723 0x148406483911072)) (q (w 0x15b443a4d1f801a 0x1bac6ca8c791c62 0x363441c883508da 0x1eec0648d1f0566) (w 0x9c432a87d9035e 0x3dc4006808b0c72 0x1dcc1c842b39e46 0x31e471888748723))) (q (q (w 0x20e441a86eb1a3e 0x3a5a3b9c00d0192 0x347a750c091111e 0x3dc475087f31d02) (w 0x347c2f38c789d43 0x3a841c888390ee6 0xacc11f800d0192 0x1f640d787bb0c52)) (q (w 0x22c31c82710caa 0x38c42f388748567 0x235446286eb1e32 0xe4600380c911b2) (w 0x29dc72985ed0cf9 0x3d454688ed11d2 0x148406480070722 0x1cc41908b088cfb)))) (q (q (q (w 0x3b0457388db108a 0x97411280c911da 0x1f64159808b0722 0x95c31c82710caa) (w 0x1f64045839101ea 0xacc31c82710caa 0x38c401a844c8ee7 0x2f5447686eb13ce)) (q (w 0xe4407a87730cfa 0x1f643d087bb0192 0x22c31c82710caa 0x371c35a408b8566) (w 0x264c6ba83e50256 0x21da1c8c5210dd6 0x36342308d75026e 0x118433f83910192))) (q (q (w 0x363413086e51942 0x1f640d782b30116 0x22e31c82710caa 0x38c432e843f001d) (w 0x17b44c386eb0722 0x155459485210aaa 0x18e429080c90aa6 0x192433f890b08c2)) (q (w 0x2c9a007c6e50c52 0x3b7442c41af8192 0xace46c88ab01f6 0xe4633784d31e45) (w 0x252c18d812b1969 0x145c39881af0d52 0x125443b443f844a 0x1b94290843f11fe))))) (q (q (q (q (w 0x10fe064800f0c52 0x23fc6c58e9d1071 0x15a269c0c911b2 0x15e37c83bf0326) (w 0x157421c84650aa9 0xe641a68347045e 0x32448c8941072e 0x14f425d86f90ada)) (q (w 0x20e20c9c5210a7e 0x21dc3ed8f6d0606 0x15c42c8193032a 0x134c1598ec3035e) (w 0x236404588c31d02 0x3243378e7b01aa 0x69c19e86e50896 0x18a4621843f0ce2))) (q (q (w 0x33d2007c00f044a 0x243a02bc731041e 0x64e29d853d17ca 0x180439888c10c3d) (w 0x23545ff8438832b 0x279c71488ad1046 0x7544f18b3b1d1a 0x196449e41af8c02)) (q (w 0x6be0d7861a8567 0x64c2c385a1032a 0x174c2f385ed0bde 0x3c3758e3116f2) (w 0x145c29080d50dca 0x6ba007c08b0c52 0x145c63885d30bde 0x1bac718808b0c72)))) (q (q (q (w 0x163c2c3800f1aae 0x6be290853b0b42 0x372c1cbc6691a25 0x18e45bc8c710d6e) (w 0x10fe29084af0c52 0x1adc7978d5f1a25 0x6ac15f828288cb 0x19241bf82db0496)) (q (w 0x19a43488a2b0876 0xd8471788da89a7 0xaec651867f1326 0x119426986310492) (w 0x195435a8a511aea 0x401a802d1302 0x161c3eb80ad004e 0x12743d887ad0872))) (q (q (w 0x174c2f381930f0e 0x145c0d78449087e 0x1c04586290c72 0x3c6ab86eb1c62) (w 0x652013c521095e 0x17bc0c985870b42 0x65629085d30bce 0x31c421f858f1571)) (q (w 0x355c2578027032a 0x145c29086eb1c62 0x21da013c00f0c72 0xd8647681af92da) (w 0x9e00780c9004e 0x1820d7c0c9035d 0x11446d8406188da 0x3c0648360887f)))))) (q (q (q (q (q (w 0x320c360819086c3 0x1184528804b095a 0x174c47d8887108e 0x148478c879f19f6) (w 0x2c5c40d856d0c72 0x148425786eb1c62 0x32c21c89e68097 0xdfc76c40cb8006)) (q (w 0x32c3bc81918706 0x1eb405687e50d6a 0xdfe3d8878b0f12 0x18e402588e911b6) (w 0x64c2d08587000e 0x1bac71884af0ada 0x302c638404b8a42 0x10e64f1861a8707))) (q (q (w 0x174c2f781950096 0x64c2c385a10706 0x18e428b86010ada 0x148425786eb1c62) (w 0x10e630084388097 0x23f2030c68700c1 0x2f446ca83f10756 0x65421c80611cf2)) (q (w 0x161c2d085d30bde 0x18e428b81930706 0x12bc3758e31000e 0xb1c70a40618a42) (w 0x18424d86651b96 0x10fc1b084af0096 0x9c1a086df1ebe 0x18a431c8521001e)))) (q (q (q (w 0x3264628400f8116 0x124c2c786651b96 0xbac21d40278a42 0x26b2025c6a30c92) (w 0x18610780570aea 0x14ec4f185a1170d 0x1944f380df02fe 0x11f422488951aea)) (q (w 0x24474c8d3d08c2 0x148406485530c02 0x38c425781928117 0x206437585a105d7) (w 0xd8629080c91072 0x217c1d5c65310e1 0x12a404588950877 0x20e458b881a8117))) (q (q (w 0x22e00780c90116 0x161c2d085d30871 0x11840c98b6f0aaa 0x30f474c84af11b6) (w 0x1bac3298e31115e 0x22c41288ed11ce 0x3c28b85210192 0x17bc6f6408b8ada)) (q (w 0x3b3a232c08b10c6 0x23e424e8ea708ce 0x196c47e449391f6 0x126e1f888d7126e) (w 0x38c42f681950926 0x6bc3758f191aea 0x145c0458465027a 0x22e003856d001e))))) (q (q (q (q (w 0xd9c0d7c6ad10f1 0x148447c863f0926 0x3c6409e8d7509be 0x124e1d6833088cb) (w 0x134e47c86531161 0x207474c89030fb9 0x194c18188c31a76 0x145c455893f1072)) (q (w 0x3a6472e847c8abb 0x14e42a98361103a 0x3c045856d0952 0x209c5b7881a86c3) (w 0x19f610182090ccb 0x1a4663c85ef1035 0x116434889030901 0x157426683610cfa))) (q (q (w 0x22c2a985390952 0x199233ec0c9001e 0x19f469e84cd1dba 0x12a4045855d06c2) (w 0x154c29c80c9001e 0x32e42694361899a 0x64c2d088411dba 0xd843758e31095e)) (q (w 0x14842b68653099a 0x3c254808b0aba 0xd862a985390192 0x17bc2c385a10871) (w 0xe0c0c985d30873 0x20cc3758e31095e 0x14e42a9855d06c2 0x3c28b85210192)))) (q (q (q (w 0xd86045856d0952 0x3b0406581910669 0x2b43f288f90d6a 0x1ec43c487ad032a) (w 0x38c42578383093a 0x148449d890d0dd6 0xd7c2b6800f0a2e 0x215a056c3610116)) (q (w 0x196c3c38ab70e12 0x2fd45f040cb8d06 0x3b5a0c8c8bf11aa 0x18c2065c7ad0196) (w 0xcd611e888d142e 0x28ac334885f10c2 0x3b040c880cb075a 0x1bac71886530192))) (q (q (w 0x6462f78521095e 0x3ab419a83991459 0x219c0c88864866b 0x22c28b85ef032a) (w 0x38c42578361015a 0x646290856d0dd6 0x6442aec7931315 0x2162056c0ad0a42)) (q (w 0x3b7c78d8d731eda 0x64606488ab11fe 0x4ec25d802d0f29 0x14f429f81790262) (w 0x148407781eb19d2 0x230c74e81908263 0x324056893f0ca6 0x22e1b0808b001e)))))))) (q (q (q (q (q (q (q (w 0x259c240820310b1 0x236443b88ff1496 0xc0c40e8c3d0122 0x179c0a540ad9156) (w 0x37c4468ebc8297 0x195c2f6846286c3 0x644098814b06c2 0x148430080ad1072)) (q (w 0x194c46189191282 0x2b6064800f127e 0x23b4098c89510ed 0x2b606480ad0297) (w 0x646003846511b5 0x3941b381af19f9 0x35d4753863f01e6 0x22fc09e8521004e))) (q (q (w 0x39600388af117a 0x218a0d7c3ad0ae1 0x6546f7436186de 0x118e28b87310642) (w 0x118c0c8849b06c1 0x9c003800f01ca 0x2b425786eb1c62 0x3abc06540e58a42)) (q (w 0x118c413899907e2 0x209441a88331042 0x9c71884af01ca 0x2b400785210dd6) (w 0x65426940e5800e 0x145c375849b1c62 0x3c6426f80ad001e 0x1c138813d1aea)))) (q (q (q (w 0x394329883311ce 0xc5c67740e5801e 0x3b0443041918ce2 0x2b4072833506de) (w 0x15742f788650a42 0x19121b0c521015a 0x119c5f38d750d62 0x306407e80e9058a)) (q (w 0x33647148ca90e42 0xd8441388230196 0x15742f78867093a 0x9c71884af06be) (w 0x148407283350566 0x234a065c0ad0dd6 0x32c41988f91d82 0x3940078521066a))) (q (q (w 0x3b041bf40cb815a 0x9c49d8833121a 0x148425786eb1c62 0xacc329885e8567) (w 0x3c06584d316de 0x32e05680e506be 0x32c0ca855d0705 0x1bac0138e31095e)) (q (w 0x32e05685170a42 0x2b4072c5210ab9 0x2b428b8438832b 0x64a159c5d30196) (w 0x1f423e84d51b22 0x14ec2248953172e 0x154c01381950566 0x32c056800f0a42))))) (q (q (q (q (w 0xacc37582ea8197 0x65605680270a42 0x39f42ce84d518e1 0x254c22484510a76) (w 0x9c0ca855508c2 0x24ec056808b0a42 0xc9a007c00f0196 0x179c342408b8316)) (q (w 0x2b672487ef093a 0xecc51582c5149d 0x62e2ca87028197 0x220c4a7845106d5) (w 0x107c3f541959aca 0x1c0a159c443088a 0x3b3a193c6ed0ade 0xcd60bc81770272))) (q (q (w 0x23d21b0cec306e5 0x25ca1bfc8f3001e 0x5643fa441f876a 0x44c1a9443982aa) (w 0x11963958cec88c7 0x191c11e847f0095 0x344c66e86290dc6 0x144c73e404b8dbe)) (q (w 0x324004892088ff 0x248422d8e0c8903 0x352222dc4811256 0x24ac22d849b8bea) (w 0x116e2e082070902 0x32449585c10935 0x141c23f449b840e 0x17dc04d8e7c88ff)))) (q (q (q (w 0x170424d847f0c36 0x26e064892b040e 0x116c28385f70c35 0x116e04d82070b82) (w 0x248422d80091255 0x1204495409b8136 0x11fe5af8e7c88b7 0x246a24dc5c113a1)) (q (w 0xe641e988f903c6 0x26c40988710936 0x116c2e084ed08fe 0x13644c5409b8e56) (w 0x3a140d3447f89b6 0xea40f184168937 0x1b4419e849a89a7 0x23408b81868937))) (q (q (w 0x141e2ee8c6a89bf 0x144e4618009116d 0x205a2b6c2b9172d 0x16ec568456f80e6) (w 0xe561ca8c368bdb 0x191629785ab06a1 0x8f46ee89a5051d 0x19c6321898c8caf)) (q (w 0x38d411d838b0519 0xe2e47f88ed07de 0xfbc1a983990825 0xe2c4618305048e) (w 0x3c498815b11da 0x83440b81d50256 0x61c10788ff10ee 0xb4673420d8226)))))) (q (q (q (q (q (w 0x4ec0bc8ab11516 0x32dc4f38173122a 0xe2e2ee86070b26 0x24e42ee89411d8d) (w 0x25041c58413801e 0x12121c5c00f1272 0x112455884610a36 0xe2c0fb881713ce)) (q (w 0xe2e209800f1272 0x104e00785731271 0xfd454584111169 0x16242c98ccf0706) (w 0x191c29e8e470cfe 0x125423080551d66 0x35446c8ab11296 0x1b9420988c30c52))) (q (q (w 0x148448c89410c72 0xd7c00789390bba 0x18ec6d388768823 0x24fc00789391562) (w 0x18fc4c144118822 0xfc448b8e19127e 0x24e42ee841111da 0xc842194411801e)) (q (w 0x125653288768827 0x15ce4558e8b10b2 0x299c42c820114d1 0x194c49f898f11b2) (w 0x23fc0a585731186 0x20e429088ab0822 0x3c49c85dd0716 0x1a545d18cce8823)))) (q (q (q (w 0x8041df86470cfe 0x299c558885908c2 0x1b944c78c4311b2 0xe2c41c85211156) (w 0x3c20887331272 0x230c329893f0c52 0x177424a45738296 0x125642c800f1272)) (q (w 0x1f6c14a825f170d 0x38fc6f981011e12 0x1254100894b0256 0x104439985730642) (w 0x20e400789390bba 0x8fc14b438b8716 0x12565be873c8823 0x15be28d856f02f1))) (q (q (w 0x398a2b9c0871735 0x18fe4768af502a6 0xf842c080911109 0x2c5233ec38b124e) (w 0x922348cb810da6 0x275c04187db1896 0x24fc22a8d410aee 0x115424788c30ca6)) (q (w 0xc9404a46958a36 0x21dc5748da711fe 0x12242248b9f10b2 0x220c5ab84710a36) (w 0x65449c8d4f0cfe 0x320c58187da812b 0x1b8c04a80790106 0x249c1c5893108e2))))) (q (q (q (q (w 0x24fc31488390d2a 0x226203cc8c30ca6 0x1e74493409588e2 0x1e404a89310716) (w 0x230c329893f0a36 0x14bc0218b7080f3 0x140c23a8e7b0fb6 0x2ecc2b9848f0916)) (q (w 0x1b7421f845513ae 0x2164076856e812b 0x91c6f188d90b66 0x39ec29789d70086) (w 0x249c36e843f0a06 0x1e4447644898716 0x7dc244824901aa 0x15dc4eb85171272))) (q (q (w 0x25441c8079102e 0x194c49f838b124e 0x14bc68344899186 0x69c73d833d0df2) (w 0x22ac3728c430896 0x1b7421f85770c52 0x1e43c888168adf 0x15bc47680951072)) (q (w 0x194c49f838b124e 0x36c73d40959186 0x122404a89390c8a 0x249c36e8455087e) (w 0x230c329893f0716 0x307c2b78cfe812b 0x36e37184710c52 0x19fc4768bc910ed)))) (q (q (q (w 0x24c40ca89391a9e 0x230c329893f012a 0x114428684848913 0x20e475e8f528adf) (w 0x15bc73d85331aba 0x36c493848901aa 0x11c444181951272 0x1e440b80951262)) (q (w 0x1e64618653127e 0x2560ac81550fb5 0x22ac01e867d00f1 0x88449881170dc2) (w 0x83c1f0403d9272 0xf42dd807912fa 0x15ca01ec1171272 0x36e08b81831896))) (q (q (w 0x1b8408b863f00f1 0x115c04a43e181b6 0x390c4984489969a 0x160447f80db0912) (w 0x21dc01e860100f2 0xec6e4403d87c2 0x36e37081171702 0x24e42468597139d)) (q (w 0x43c42c80911336 0x1f6c23985630ba6 0x24c408980950206 0xf8601e89270716) (w 0x109c1ea80bd042d 0xd4c238825d0b0a 0x8ec7998667052e 0x56c0ac8095041a))))))) (q (q (q (q (q (q (w 0x2441f08d63030e 0x249c1c589311156 0x1af46e4403d807a 0x2f60ac8bf0812b) (w 0x258a106c337141d 0xf403c425d87fe 0x75453d8606807b 0x233c06a892a87c3)) (q (w 0x98415b44898ca6 0x15be2ee8eb0856f 0x15ce3c080bd1e29 0x32022c0c20b1451) (w 0x7e45ef458588ea 0x199e0ee8ba88c7f 0xc4a33ecb6519c5 0x2242474313863a))) (q (q (w 0x178c4d9431d88b2 0x21840f38c1c8d2b 0x20ac2868c7a8d53 0x14d46698473186e) (w 0x21fc2b2856311ba 0x2cc401d8a368d63 0x165455246ed8d9e 0x177437586848df3)) (q (w 0x235460a87ad0fda 0x162c37586391192 0x5ac2bf88d90b32 0x1c0a384c5dd0c0e) (w 0x1c863758a611b32 0x1c22399c6dd19b9 0x34cc4d647099c0a 0x9fc46888ad0e62)))) (q (q (q (w 0x1b943da427f89a2 0x233413f8e3709a3 0x9fe38488d1001e 0x1c2613f829b119d) (w 0x264c39ec1fb11b1 0x126e35f849a8ee7 0x2ea40778e530e41 0x17c40e4809d0802)) (q (w 0x23544c5886107ee 0x22b41ed88cd1192 0x19fc0fd88d91326 0x1afe5d487b0813b) (w 0x1c2413f809d119d 0x27613f88cf1a9e 0x94e2e98253128d 0x236213fc19511a1))) (q (q (w 0x301a384c1fb1b52 0x208c5cc8181020a 0x231c4ee8e09013a 0x233c00788cd0e12) (w 0x234404e882304fe 0x23342ca86a8820b 0x20aa13fc73d020a 0x11c42be46a98202)) (q (w 0x208c082860102b6 0x1b94314844b013a 0x16540f28abe8e13 0x1c86467880310c2) (w 0xc9404680a90189 0x1c24390851b0416 0x414372844b1886 0x208c13f88c7119a))))) (q (q (q (q (w 0x23643148e81013a 0x32d42bb80a983f6 0xab4670410590fe 0x4145cc81151b0e) (w 0x27441180a904e2 0x231c5728860820b 0x257c46c86eb020a 0x2a605483db119e)) (q (w 0x236415b8b6f118d 0x233c4af808510c2 0x274411815b1732 0x22b46a180a9115a) (w 0x21fc04e88230152 0x364c34a8dd2813b 0x2a60f38bbd07d2 0x80c06f8af91085))) (q (q (w 0x2e3c0428b2b0306 0x274469887f1bb6 0x56c2b2851f1b02 0x36f2082c73d0dce) (w 0x1a0479a8a610cd2 0x264c1f48beb0cfe 0xafc0fd88d90dd6 0x77c52282fb02ca)) (q (w 0x23541fb81051046 0x41604e88d31192 0x1ca415f86f1156d 0x29140b2872717b2) (w 0xfdc464882303be 0xa4469e8248822b 0x9fe79184510606 0x174c72084b3022a)))) (q (q (q (w 0x41604e88d3020a 0x23440fd8dd311b1 0x174c3584115820a 0x456373815b022a) (w 0x18fc2f182ff09fd 0x364c5de8dd30152 0x165408a882317f6 0x232446a81fb11b2)) (q (w 0x2a608288d103ce 0xe2c46881e70a0d 0x2a4467895f001e 0x36a446740a990c2) (w 0x4161ed895f11b2 0x182a054c0a9119a 0xa467e41158e0a 0x181425c86fe85ff))) (q (q (w 0x1e040cb45778b32 0x208c0ea81e503b6 0x65e2ef8d2d0c0e 0x13fa31fc09d16a5) (w 0x176c0f280270bfa 0x16542908c6b0c0a 0x177c46488d5119a 0x176e2a9895f11b2)) (q (w 0x1c7409b87cd05fd 0x37d217fc5df03c2 0x210c17f88230402 0x65c2cc858b0b36) (w 0x18fc45685db0a72 0x231c04e88d311aa 0x154c4af88d90152 0x23642ca8c1c832f)))))) (q (q (q (q (q (w 0xf6c46685db83f6 0x18fe0f28197119e 0x76c41185731085 0x165431f860703c2) (w 0x65c46783db119a 0x176a2b9c73d0bca 0xf6c466857303aa 0x65e4308197119e)) (q (w 0x15ce68a849b06e9 0x2332208c0890821 0x58c00780d916e2 0x370c6108063119e) (w 0x104461e857306e6 0x3b0c2168b7d0936 0x1cc478d83210322 0x22b405488c7006e))) (q (q (w 0x21fc04e88d30ca6 0x1b9c6f088ce81b3 0x2a4463809d01b2 0x156a04ec19711a2) (w 0x17c435f40a9826e 0x382a06cc5eb0392 0x234404e88c503f6 0x65e16b8b5082c7)) (q (w 0x231439e8b8d1431 0x80c0ea88c7013a 0x286446241c982c6 0x218216bcb8d013a) (w 0xb5e42182d703b2 0x58c4af872b1635 0x16bc2b48e728937 0x236416b81630b7e)))) (q (q (q (w 0x331c05345738936 0x2a8c1b485eb05ce 0x264c381839f075a 0x135443085730256) (w 0x161c2df85af1ce6 0x23141f881631192 0x236416b86eb013a 0x15ce1ed88cd0936)) (q (w 0x11cc0bf8dfb0d51 0x3a64048861b0abe 0xb5c0b185730a2e 0x35b20bfc49b11b2) (w 0x27446285171aa6 0x5fc467800f119a 0x126c46c82d702c6 0x234a0bfc8c70392))) (q (q (w 0x3c4678653032a 0x4144568163119a 0x231a0bfc8c702fe 0x132c6084105820a) (w 0x234c0e4c6e308e2 0x264c129867f0ca6 0x3c46781fb11b2 0x23141f88105119a)) (q (w 0x22b404e88c702c6 0x4d40ef8492820b 0x16c13741898312 0x29843778f3484df) (w 0x19a475786830d02 0x200a16bc6eb1326 0xbec19189a903ea 0x5fc411809d118a))))) (q (q (q (q (w 0x1a8a082c8c7020a 0x7ec28b88d905ae 0x23541ed88cd020a 0xfc446981631192) (w 0x416463809d118a 0x23644c9892f177d 0x2314467895f027a 0x19fc3b942d7813a)) (q (w 0x234c1f882d7020a 0x208c04e88c7118a 0x163c520410582fe 0xa8e1518bfd0b3a) (w 0x29c1738c7f06d1 0x94c4a384e30546 0xf6c46689931d5e 0x23643758651119e))) (q (q (w 0x232446a83f103f6 0x208c04e88c7118a 0x416082863902fe 0x7ec46c894910c1) (w 0x26042e9809d118a 0x5fe0b181050e62 0x264c33f878f14c1 0x7ec46c886107fe)) (q (w 0x23140b181050e62 0x5fc1568587013a 0x41633f87c2813b 0x29920b1c4b1186d) (w 0x21b20bfc86d14f6 0x213c2cb860703b6 0x174c02b41fb9252 0x39c443688e31292)))) (q (q (q (w 0x3252129c20f112e 0x94c01e42a38426 0x10d2129c8970546 0x84c151892907c2) (w 0x161c44b872d079a 0xa8e1e6872d1362 0x12dc30482bf1c79 0x369c5f789eb17b2)) (q (w 0xfdc0f384191236 0xb5e1e08714855b 0x2ba1e0c2131b09 0x2a2404e43db81f6) (w 0x124e28b8ec887c3 0x126e2d685bd1889 0x2a0a265c3cd0139 0x39a450d455f8976))) (q (q (w 0x225c54483bf013a 0x31122b9c39902d6 0x187431085ab0a0a 0x29cc38145db9a22) (w 0x4bc5e7461d81de 0x30cc616801e8c7f 0x21342ca8c008ca3 0x166c2cb89268d2b)) (q (w 0xfb472246958d2a 0x1db43a980ff175e 0x3fe01882330ede 0x106a1f6cb250e9d) (w 0x7e420b46a983f2 0x11c472a848a8d63 0x1b840bd86908d7f 0x17742578c7082f7))))))))) (q (q (q (q (q (q (q (q (w 0x24c41c589268d23 0xa0e1a182828e0b 0xd0e1e58695157d 0x2fa234ac3fd1939) (w 0x12f464b47098746 0x150c01a8c968e43 0x113a39ec9a7152a 0x11bc242444f8b6e)) (q (w 0x1d4e2e986068e9f 0xb425a81391625 0x182c0bc85250a46 0x2abc5cf8ab302e6) (w 0x1dce0f6859701de 0x1de67568e830cad 0x107c1da859b1599 0x1e1e0ea8c1c8f03))) (q (q (w 0x274a3c4c5870015 0x12dc26b805105fe 0x177c679871d0c12 0xbfe0f0802902ee) (w 0x321a26bc32f1bd5 0xc84208471d88e2 0xdc424a8cd68823 0x125676186e7184a)) (q (w 0x2df41f1838919c5 0xf8e4ec8f5a8713 0x1e2e398842719dd 0x145c0cc868f0d4d) (w 0x2d7c2c685d08f1f 0x27f424f84a90bee 0x107416a86a50d1e 0x1cc401b8ec3080e)))) (q (q (q (w 0x284220ec6e70a2e 0x10ca213c311084e 0x107421387310f16 0x107676e86e70e62) (w 0x91c478803908f1 0xf8c20e82d50712 0x5c76e86e7006e 0x1cc420885170e3a)) (q (w 0x101c5bb878e8713 0x5c3988389080a 0x36aa1c4c5170e3a 0x21321f1c09d14d6) (w 0xd041f18a771a52 0x109e0078b06883b 0x107218dc31b0ced 0xd0428b83910b0e))) (q (q (w 0xe4679184530456 0x4c04482b71df1 0xe4215bc453093e 0x145c15b80171dba) (w 0xe4601b83890e0a 0x20b420ec00f105d 0x114c0438b968b1b 0x21ac10c880c88a7)) (q (w 0x109e0078427116e 0x213c40780ef1b89 0x109c33bc91d1172 0x7543c5c2110e3b) (w 0xe4404e8e711dba 0x145c15b80170b1a 0x173215bc38908a6 0x128c15b83918bfe))))) (q (q (q (q (w 0xade1c48731093e 0x16ac2a48039172d 0x254a229c4570032 0x1084675446d88da) (w 0x15c3108afd0d4e 0x145c3988caf09e2 0x114c23684110026 0x114e28b8c8708ae)) (q (w 0x11b631085750c45 0x11b40ea82090f15 0x145c39880610b1a 0x84438e858c8b9b) (w 0x1c760ea820f0412 0x321a3c5c0f514ed 0x6438e862109de 0x145c39884110b9a))) (q (q (w 0x2d3c33f89b48823 0x109c43583210b9b 0x5e23c7c731001e 0x2c64039809d01ea) (w 0x2474398871d1172 0x10423c8c86d03ba 0xade1c482b708a6 0x225a1c4c4491a4d)) (q (w 0x26b2208c893001e 0x83c76e80610ba2 0x2132229c731006e 0x21aa3c9c84f001e) (w 0xf8c573891d1eb2 0x16845e243e3813a 0x1e3c190891d19de 0xf8c73882110e3a)))) (q (q (q (w 0x1c1420887310f26 0x19a467743e3806e 0x174c6f7478f94c2 0xc943c785870c3e) (w 0x1c1428b8791101e 0xf8c1048f1b006e 0x104439884530b1a 0x21ac19285cc8f1f)) (q (w 0x3c6c3c7800f084e 0x114c2c6873107c6 0x110c24244538822 0x7c01184410b9b) (w 0x254a3c7c5170962 0x1e4631084ef08aa 0xdc23cac5170e62 0x24a3cec05b00b2))) (q (q (w 0x115446f848508de 0x11be108816b0a2e 0x2d3c44584551af1 0x1cc4237879f8642) (w 0x1e3c3ca878f0a2e 0x13447c8446f88a6 0x145c3988791041e 0x1cc43c7846f0f3e)) (q (w 0x114c32284530a2e 0x2df43474453856e 0xa6c0c88ec3085a 0x3c6c5a781991846) (w 0x1cc401b83211cae 0x17ec2e641918dce 0x121214dc15f02ba 0x30dc00f80230882)))))) (q (q (q (q (q (w 0x1b9c0cc829b1aaa 0x21ec3298aec88df 0x154c28b819108de 0x2c0c6aa8c368323) (w 0x7a268c6e702ba 0x1b9c0af8c330ad2 0xadc0c884528b9b 0x114e1118f228323)) (q (w 0xdc76e831b0929 0x128218dc4530e62 0x114c18d815f02ba 0x24ac00789208637) (w 0x1c7445083e288a7 0x127c3988390892b 0x864407471d8946 0x866213886d1172))) (q (q (w 0x862213c3250e25 0x1642c68427142a 0x145c0ab806300be 0x3c6c1f144278256) (w 0xc9465e43e38e62 0x16341f187310432 0x4ac21384a102a6 0x86638e84110e3a)) (q (w 0x3b9c68a868f169d 0xf8e24f87310642 0x127c39885ff0929 0x86420883e30946) (w 0x16342ff80568433 0xe44251849f0432 0x64424f84a30636 0xd320c8c731056e)))) (q (q (q (w 0x8661d98a2b058a 0x1de215bcf9312d1 0x21c218dc09d1cae 0x27442f865301aa) (w 0xc6e518831b0723 0xf2c06a8ead14dd 0x31dc2a543e398aa 0x1046370852d189a)) (q (w 0x152c0858ca50889 0xcdc63b83590dc2 0x42e2c3859b0dc2 0x2a2413287751bc5) (w 0xcdc54f83571d86 0x245417f42658dc2 0x99406f813703c2 0x2134208884f0216))) (q (q (w 0xf8c41d8855107e 0xc6c2c385950b36 0x1de403c410b813a 0x1e604e810b1156) (w 0x3e42085c03d1071 0x27440f80d50ef2 0xc6e3a8826c84cb 0x754444810f0301)) (q (w 0x10461eb835c87c7 0x109e373815b02ce 0x6041008ad51099 0x161c2ca859b1342) (w 0x29ec2c083e30c0e 0xf8e04e8265084e 0x39644348a870049 0x12560a9815704d6))))) (q (q (q (q (w 0x128e2ca859b1099 0x29ec19b8c650c0e 0xd0c2c38ad48a97 0x36cc3f44343957e) (w 0x754100854b0686 0x1a3e0a98157084e 0xf2c4368b8b109d 0x137c25187028e27)) (q (w 0xf2c38983431112 0xd0e53d86eb0732 0x152c21583251111 0x5c23182411d86) (w 0x39d419b8c65092a 0x109c1f1868f0686 0xcdc03c810b04ca 0x3547324079813a))) (q (q (w 0xaca120c89b1d76 0x47c59642658636 0x2bcc48f870308ae 0x1bac1cc83cb10a2) (w 0x47e36f8337173a 0x39b45798c4b123d 0xd7c08f87f5019e 0xd8403188310dbe)) (q (w 0x399208fc3371136 0xcdc6db8a89166a 0x5743fa8dbf1136 0xd84031811f1252) (w 0x47e44d83371d86 0xcdc06786df06ad 0x18c1eb83728637 0x36fc44d83370fea)))) (q (q (q (w 0xcdc08f83c90636 0x47e3bc8e6480c7 0x18c372809d1136 0x1b9408f4063813a) (w 0x18c44d84111136 0x64403c89390482 0xf344fc4063813a 0x18e04e80631696)) (q (w 0x1e66d784071c01 0x16a208fc039094d 0x29244944241896e 0x1b0c368867c8637) (w 0x19b406b84a50d42 0x1cb403183410dae 0x2d6c18883d100f2 0x3a7c10a407993f2))) (q (q (w 0x1e459b82590eca 0x6444fc83d316b6 0xa2203ccdaf0e5a 0x1e5c20140d78b32) (w 0xb546cb42158eee 0x2552144c94d0c5e 0x3a4c07042d58736 0x3d44b440e185fa)) (q (w 0xd0e3568ca88623 0x6aa1e6c0c91251 0xd0c1a343d1875a 0xf8e28c85848687) (w 0x31b214dcc870535 0x34ac0db441183e2 0x16fc2d78018884f 0x125628b856c88c7))))))) (q (q (q (q (q (q (w 0x12962368f3b0c45 0x206a26fcd371089 0x11dc2fc454b98b2 0x15475944778d0e) (w 0x3244b4838a8adb 0x16a62e08dce8b0b 0x42214c5d50851 0x298c1a4801180a6)) (q (w 0x175619583f113f6 0xcac1b2801106c5 0x4ac1258c728023 0x184233ec9fb14c6) (w 0xf3448f4015802a 0x93609f824c879b 0xea4139c32b04e5 0x1c1d98d3e8c23))) (q (q (w 0x179456d468f86be 0x3a407e868e8d43 0x1c4e2978d668d1f 0x1842166c2cd1409) (w 0x18a427b461187e2 0x1c7602d85f889ef 0x118e2318f110885 0x323a3bacf7f190d)) (q (w 0x35bc0a44779827a 0x329a0a4c50b0a02 0x3a54461450b8032 0x1e462238c828f1f) (w 0x213a3cac78f1161 0x23d23cbc8f5075e 0x318a3cfc8f30192 0xbf45d88abb17fe)))) (q (q (q (w 0xfc41af8007182e 0x142e00f850a8f43 0x30a23dac39b1c55 0xed438047c387de) (w 0xecc76a87008faf 0x1f762e38ad08fb3 0x1d221e5c3cb0139 0x286c35580e71b4a)) (q (w 0xcac1da8da30e06 0x1aae2cd8d3881cf 0xbfe3e6813705fd 0x37640888b950301) (w 0x200e45788210402 0x22e240ecb9d0139 0x208e0c888af19b6 0x133c2648d651be1))) (q (q (w 0x145c23686231d12 0xd42264c8230e62 0x2f02415c52d1d0e 0x217c41588b71f12) (w 0x7540c888af1046 0x1324104820f1042 0x123445480928993 0x17dc235820f190e)) (q (w 0x208c2648b2101a2 0x217a264c7310a2e 0x321c2fd88af174e 0x208443d8563090a) (w 0x31ac03c88c28bf7 0x208e5d385e5115e 0x132445d85030bf5 0x3b1c2c245fb88d6))))) (q (q (q (q (w 0x144c17f885e9057 0x17ec45c8ad31056 0x132445d88bf1042 0x10a431d8a408bf7) (w 0x166c420482b8ab6 0x251c0e286071376 0x217c41fc12b15a6 0x37542b785771056)) (q (w 0x22cc45b85130dd6 0x2b4c2fd84d5117e 0x210e26488bb1172 0x1bac71880270325) (w 0x32429088c30b2a 0x132445d88b91086 0x321c661419389aa 0x11ac055856309ab))) (q (q (w 0x64e28185fb0326 0x161c2ca8a071185 0x1adc69188b70c0e 0x79403e87d118be) (w 0x22644008c87091a 0x174c28184c91176 0x17ee0c9885f09de 0x22dc296829b0371)) (q (w 0x78445788230dce 0x217c2fd8821174e 0x140c26488bb10f6 0x64c094819309de) (w 0x156404e41298992 0x26f44578717137e 0x2f2c03c86d91172 0x1c9c46185130dd2)))) (q (q (q (w 0x64e45b840d128e 0x22bc40180791981 0x22dc2c3819307fe 0x64e26488bb0bca) (w 0x22da14dc789116d 0x257445744ef8016 0x28c44108ce51322 0xa6c2778a911186)) (q (w 0x132445d81290a5a 0x11fc4154129916e 0x262c2b78605107e 0xbfc41081930aee) (w 0x4a445c85130dd6 0x179445f88b3116e 0x2902094c4c91176 0x1bac013856f1c62))) (q (q (w 0x230c0e684ab0c76 0x22e4587894b1562 0x14e42f288bf1166 0x11fc5f989b28327) (w 0x15dc16384010386 0x251c38186070c0a 0x2f642ca86eb14c2 0x251445e41c38bca)) (q (w 0x3864125867f0c7a 0x1e445783ff1792 0x4a40c981c31186 0x22ec45f88b30bca) (w 0x4ac4c441298992 0x4a6094885e8327 0x7364a38bdb044d 0xab2113c94f0ee9)))))) (q (q (q (q (q (w 0x177c17f429b8bca 0xbfe1f78188855b 0x3a2208ec11d0139 0x272264cb21163a) (w 0xea4567410f821e 0xcee19d809c89df 0x15664a080091245 0x333c4a886431475)) (q (w 0x7ac0768ac28bbf 0x32a415e8e8e8bf7 0x18161d28d250836 0x27211ac2350139) (w 0xd5404e464392b2 0xd661ac809c86ab 0x2721aec35d0139 0xef404e435786ae))) (q (q (w 0xf261e4809c877b 0x27208bc1170139 0xd4c04e435b86b6 0xde61bc809c86a7) (w 0x272090c3410241 0x46404e46df8dbe 0x41e083809c8233 0x272081c1030139)) (q (w 0x1b6c04e41138226 0x1b86370809c8db7 0x27211dc23b0139 0xce404e4337866e) (w 0xf0e1e1809c8673 0x2721e2c3c50139 0x90c04e423d847a 0x91e123809c8487)))) (q (q (q (w 0x272124c3410491 0xf6404e434f869e 0x1c5e509809c87b3 0x2a4a3baca090139) (w 0x297c04e48018682 0x208e59c809c9007 0x272415cb450139 0x202c04e483f969a)) (q (w 0x210e526809c9017 0x27242acb610139 0x2d8c04e485796ce 0x21d65a3809c90c3) (w 0x27243fcb490139 0x309404e48859706 0x2266602809c911b 0x272450cc4b0139))) (q (q (w 0x337c04e48ad9962 0x2316687809c9183 0x272463cd190139 0x33c404e41bd837a) (w 0x87e10f809c9193 0x2cc23a3c7470139 0x11e404e48cd8682 0x886110809c88f3)) (q (w 0x272248c4910139 0x220404e478d8f1a 0x21f643e809c9103 0x49241ec3411079) (w 0x352c04e41258682 0x23466d9809c919f 0x272469cb690139 0x39d404e440f881e))))) (q (q (q (q (w 0x2366766809c91ab 0x27246ec3411d35 0x3ab404e48fd9d72 0x24564d5809c921f) (w 0x27248bcef50139 0xf5404e492f9346 0x24de4db809c87ab 0x272313c6270139)) (q (w 0x1a3404e493d9ece 0x25161a08e6a8d1b 0x2724a6cf4f0139 0x2f8c04e49519ebe) (w 0x27e1a0809e92b3 0x2a9a315c3410c55 0x23bc04e495f8682 0xa96152809c91df))) (q (q (w 0x2724b1ca5d0139 0xd042bf496d9772 0x25ce1a08c208aff 0x2724becc090139) (w 0xf5c04e49839912 0x99e133809c87af 0x20221c6c38d0139 0xd046dc48098682)) (q (w 0x35606a809c930f 0x27213fc34104fd 0x83404e404b8096 0x195e32b809c841b) (w 0x1bb201ec03d0139 0x25404e46ed8682 0x36e06d809c812b 0x272129c2530139)))) (q (q (q (w 0xa8c04e410b8216 0x262662b809c8547 0x32ca0bdc17b0139 0x3aec04e498d8682) (w 0x264650f809c931f 0x272166c3410599 0x1acc550409d978e 0xb401583418a7e)) (q (w 0x238c3bc8172805b 0x26961958ad69347 0x21b40eb80ef1345 0x26ae44b83c09347) (w 0x7a640781e90ced 0x268a33bc39310d9 0x2474107882f0322 0x2fb24d1c2090f26))) (q (q (w 0xe6409f814509c6 0x21b42a88725128e 0x104c19083e5086a 0x94c19586eb0e62) (w 0x26ac3828905125a 0x20ba0a2c8e31346 0x94e47181450cee 0x1acc1f989150f25)) (q (w 0x20bc48e88e306ca 0x26ac3828253028a 0x94c1ff886c84a7 0x138c3e4425391c6) (w 0xfce3758725128e 0x514417877904a5 0x1cc44d6414591c6 0x20ba129c5871346)))))))) (q (q (q (q (q (q (w 0x24b43d8866700ae 0x174c0a288b9120a 0x19fc710880f09c6 0x298433486eb0e4a) (w 0x1c144a385eb04a6 0x2ca333c91d1356 0x72c0e380b704f2 0x1304359836506c6)) (q (w 0x238c33385fd10f2 0x203c4a381451172 0x1bac392867f1c42 0x24741298a610cd2) (w 0x2d6443689ab0e0a 0x1c0c1cc89a30e62 0x26ac38286eb04a6 0x2de5d081748167))) (q (q (w 0x51607e822f134d 0x72e07e8f2d0699 0x1f22059c1910165 0x3bc7ab425399ee) (w 0x285417a896281df 0x1a406f86e1169e 0x225c0bb81731a36 0x21b43bc83210e62)) (q (w 0x2cc0ea8209109e 0x195a13cc19111c6 0x15cc178886d0726 0x225c13c8433086a) (w 0xc840c888e30e62 0x24c41f2875a84f3 0x83c52c84130bb6 0x20ba178c7310166)))) (q (q (q (w 0x9e645c82f104f2 0xcac1b3875f184d 0x104e1fc863685e3 0xbc2219c0f11f01) (w 0x8bc1168a5507f2 0x24064886a85e3 0x1c2cd80e68983 0x32443640e786be)) (q (w 0xf0c1ad457390d6 0x15ec0cd43c38672 0xe7e1cf83d08337 0xf4656f82b30fe5) (w 0x5846aa81630acd 0x37f20b1c03f0ca2 0x33c682457b8dd6 0x16dc2d580230ad2))) (q (q (w 0x22a408f45db8016 0x237a08fc545090e 0x153422b87f100b2 0x176c005889f023e) (w 0x184c57f85690a2e 0x115e296846b0bee 0x176c0b080590919 0x1b9c23585690a2e)) (q (w 0x129a0b0c52d007e 0x184c296811f12de 0x5ac05584cd08d6 0x2c2fb845702c2) (w 0x16dc1b585170bb6 0x30da08fc00b0b56 0x156a0b0c5ad0b7a 0x2472172cd5905ca))))) (q (q (q (q (w 0x3aac48e44579d4a 0x1b6c26583568a9b 0x132c44989f88b57 0x373413380a08bb7) (w 0x21fc100820b0792 0x21c22c83530092 0x27e2024c247115a 0xcec0b140a18996)) (q (w 0x21aa0b1c6c70da6 0x99e480892305fe 0x5b439d84b70f61 0x47c47145fd81e2) (w 0x3241c5463791c2 0x150c2af873c8717 0x1cf2328c6eb0b2a 0x2f4232bca95175a))) (q (q (w 0x199e4438c3714fe 0xaac1e78427037d 0x12a42e888908557 0xe9c20b43cf893e) (w 0x127e25f866a884f 0x18c2254cc151365 0x2cc49445d1847a 0x123a363c5390b2a)) (q (w 0xca41ac46d39222 0x1cf6468826a8e4b 0x25608b809516e1 0x1960c180650915) (w 0x334c03282470fd1 0x25422a8bb316e2 0x24a2032c117112e 0x24144968d850536)))) (q (q (q (w 0x31402f87e8812b 0x7fc49b8bd702fa 0x2544988797021e 0xc14407851b011a) (w 0xe6420686df05f6 0x2340878186812b 0x78c0ec880f109e 0xfbc471408d83aa)) (q (w 0x31604684890832 0x189c08787971261 0xe6446284911936 0x22e404a80c48c4f) (w 0x256436840d0c4e 0x10541f289c10f31 0x2544c4896b081a 0x3162488c9b047a))) (q (q (w 0x8f42488c9b12d5 0x25420687988923 0x124411e80c508f2 0x79c5888928818b) (w 0x105420b880f05f6 0x16450683ef14ea 0x343202cc01300be 0x26241ac83290256)) (q (w 0x31445c88e300b2 0x105a02cc6df012a 0x91c50683ef011a 0x1cf4471809500b2) (w 0x17e04a8a1880b3 0x16602c81d51445 0x23642781d910d9 0x16602f8059021e)))))) (q (q (q (q (q (w 0x16440783050f31 0x31445c8095081a 0x1224471405986be 0x16606288b900b2) (w 0x288c087817f109d 0x1940598929123a 0x17e02c88f50416 0x2cc494817f1239)) (q (w 0x179412e4095909e 0xf2c1a98247141a 0x1cf44718095021e 0x2cc494805f0256) (w 0x17e032805911ea 0x1f40be812b16fd 0xcec1a982470fd2 0x43c32183cb0652))) (q (q (w 0x25602c88f50dbe 0x1bac5308c3b0e05 0x182c27e82a31262 0x165c0f885e10bae) (w 0x2414496884f03f6 0x247404a80c59252 0x17c40780650166 0x23d204ac05911ea)) (q (w 0x24720bec05900c6 0x203c03280b3018a 0x238c04a820100be 0x16402fc8f502fa) (w 0xa7424f8d7c80b3 0x2565d3886c80cb 0x232a062c11116e1 0x4465d9806d19a6)))) (q (q (q (w 0x2b3a0bec4c50b9d 0x142a0bfc3b50b36 0x18b424584c709d2 0x14bc36784550dba) (w 0x4445d9806d19a6 0x121403e84428223 0x7bc3e141f1891e 0x204447b886f11ca)) (q (w 0x182a0fdc2a910a2 0x1d940fd820b9112 0x3144158539106e 0x146c28b84f90b0e) (w 0x140c262801f0b62 0x2ecc36e8c3f03e2 0x19c088835100da 0x115403e848b08e6))) (q (q (w 0x82e1058e6483f7 0x31403e80a503f6 0x145c1a884f90b0e 0x1b7461f81f10a36) (w 0x1154088806d1766 0x173c048894483f7 0x110c25684470916 0x7c4262851703f6)) (q (w 0x20ac0628351187e 0x1b740368bb30222 0x19b45b540c588aa 0x182a088c5cf0b3e) (w 0x7c640c87f903ee 0x7ee40b8ddf1071 0x21444088ddf1061 0x1e041ee860a84bb))))) (q (q (q (q (w 0x1a406281fb018a 0x4442d8825d03e2 0x131428b851b0a06 0x122c242806909f2) (w 0x7c62c380c508aa 0x269c476817f1089 0x37c1798d070dca 0x173c297857916e2)) (q (w 0x11f44eb843f0456 0x1b742a980091b3a 0x20ea0fdc60103e2 0x206412ec5871462) (w 0x37c0bf429d818a 0x3624170811082ff 0x289a151cd2308aa 0xa8c41c82a983da))) (q (q (w 0x341406f829d02fe 0x18042c380c508aa 0x213c154882e82ff 0x11540fd817f1cbe) (w 0xc6a0bfc587018a 0x8ac69441fb8b72 0x367423e89d7053b 0x31449c88511062)) (q (w 0xaa60bf81fb03e2 0x1cc4170c80702f1 0x23c14584f10d4e 0x37c09082490046) (w 0x18b45b8803b05a6 0x1b7436186c51e5e 0x191428b80c508aa 0xa2e46f80690b6e)))) (q (q (q (w 0x24a169c7310925 0x1bb41088b710072 0x115465782d30c42 0x1cc446f8517018a) (w 0xec01184428423 0x1b431489d70896 0x21140f588da85a7 0xa1c1bb89a702f2)) (q (w 0x1a41158ca30492 0x1a404782e0850f 0x188405d86a685c3 0x1a6c30b80c285e7) (w 0x65c170809305e6 0x34c06f82870c62 0x1b42218499019e 0x145c6bc8caf018a))) (q (q (w 0x11f4279821108aa 0x19142db828b05a6 0x24e0f882a911be 0x22401c86ed16e1) (w 0xed456740c388aa 0x126441c881901be 0x237c06184430126 0x31403681fb0552)) (q (w 0x24e0bf81f10b0e 0x18b437586690fad 0x115436e8add0d86 0x173c14e8f2281a7) (w 0x30c4b980d30aea 0x214415189391a0a 0x24c08f80c51062 0x19782fe)))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,17614035657403322253988199937570127876),(3,1491011),(4,16980287575),(5,14765711573),(6,548888),(7,15100207189),(8,212951378718396210411173249045),(10,100065759912069),(12,119860593524869),(15,119860593524871),(17,119860593524883),(18,702641815212294172),(19,68725584355413),(20,17593863946245),(22,3136185197056112009221),(27,139103321989303),(30,138548733771828),(31,1108009217821393103),(32,7181353014),(36,869278850655232052),(37,8781713155605828911156),(43,123709957873817),(44,117658012532788),(47,963854438668697652),(48,1153045214363394201),(49,12953509940),(50,1639378990081204277),(54,1745059),(56,238713322386694149),(58,19948751938817560292696068),(60,16980123831),(69,698225990808504877984694632466),(70,963856087936147489),(73,8154424768008337539125),(74,963823652343046169),(77,1139537164662710374),(78,9003002017000365203508),(79,1139537705760907317),(80,139101174251572),(82,127006747459719),(83,4095636594410358423596),(84,423386198426509337),(85,999917328669024391),(86,123314344769850798227685442),(87,562980193548083220),(89,1013427578131193942),(91,119988322814681399993368580),(92,391835709247488007),(94,118208238657671),(96,4219246330294658315468693994274948),(97,117107183362101),(98,1745049),(99,792721505079361672),(100,16979255381),(101,68723168157741),(104,9445746393866841890961),(105,67103316047912806694428701),(106,15503646772),(107,309518561313305554164122075180),(108,2150170652287019156372926058717209),(109,959350842464444468),(110,968374535534575763),(112,14905446628855503986720),(114,563006584579088469),(115,37782510923150869070675997),(117,436896996973273113),(119,382823012703084566),(123,262463237855265752723526688774),(124,1153060608063275196),(127,144294180632815425004789590844121796509717),(129,84122639949876),(130,16040583293),(131,86321663205428),(133,138546787024920),(135,86321931657268),(136,67708000341201643986583708),(137,84122639835188),(138,2535541388632694783153534759567392),(139,117108257234996),(140,86321663090740),(141,414377898989232148),(142,117108525670452),(143,15101255893),(144,5756068780064155664437),(145,9335065929423644672132),(146,954848893111279669),(147,9335034403677772824780),(148,12953387048),(150,382823562593116179),(152,138546787311671),(162,382836208453361669),(164,8302016733900568805522),(165,138550679928919),(166,30831076779902308186267652),(176,9335065932723656384674),(177,68010010372108977739857972),(178,35738154688537),(179,118209782243481),(183,75566055071188231870718099),(189,7859002109165579575348),(190,9298167940976811319452),(191,8154420233071152078901),(196,309517048790827842191902367769),(197,563017030140862524),(200,15101075639),(201,127008023134231),(202,15503990999),(203,8154420233071353708597),(204,1013428127551381666),(205,121508518396059),(206,292768064666312729),(209,27381252195),(210,3579060210200840708116),(211,102266259734690),(212,882795695307456572),(213,1842030525603495980),(214,74355690162263947768733721),(215,562985690569318417),(220,1108003719927685270),(221,16980287636),(222,968358592548855860),(224,36874451373274902995132439),(225,4612163453319907917855),(228,130857387671767),(229,46733271146501),(230,20771337602317228685814129921330872350),(231,5839020087),(232,91819959591047),(244,529902416081390982481972535321),(248,995412628926070837),(249,3210026231940983791641),(258,7121298999746992775313),(261,69521499525876708394369104),(262,968374536339898420),(265,139101174374562),(266,262462633466165444101101944862),(268,68723033874452),(269,5704802357),(270,1153051262415405230),(271,689132665597231156),(272,990910129816936500),(275,1040455223410737285),(276,16980148387),(281,1315075283132653572),(282,95119098552372),(283,9445746393866840514580),(285,92919806599220),(286,11342749748),(288,168797668231356120405593561662920270807068),(289,11611185204),(291,11074052148),(292,774711505958502453),(294,17613609726801645236845384620470099972),(295,882774250803863572),(297,17614218290706688381977924330357768212),(299,30830818381368988665061396),(302,995381286065635353),(306,4361148918699826819486629516836918),(307,7821982483390122090521),(309,824242854582845526),(310,1035923583082487942),(311,1035927981531652233),(313,2398355985748178935849),(316,1013427576855248936),(317,123709487784071),(319,1035951623111909429),(320,995399427202392084),(321,18438074320190232779202568),(322,563003285440045109),(324,73752813704024403377078420),(328,126457595928741),(333,477434891244937247),(336,2213847997219260760069),(337,9335061429124029128860),(338,4361203381411245748106015319760948),(339,1806001728584532012),(341,58337054090517623159799948),(342,4612163453320041848857),(344,60479448145951),(345,64985740238497216365363254),(347,563003285574426649),(348,9445746390018014355616),(357,105016045478050),(358,9003029018804437188661),(362,382841706414252057),(363,5192923331761572830935764128243874),(369,4612145421877625995317),(370,1040383196808011798),(373,37783433282891796420665426),(376,262463237633904821090837110809),(380,8523220012051395698710),(382,35737282355232),(383,37782842869974101360107545),(385,15100747909),(391,57733181517058012800630920),(392,4612122915425703338009),(393,102266460979345),(396,633901771793472780796741034008),(397,139103255052384),(398,13960028293),(403,68725852823612),(408,2150098845719594947859730302967830),(410,123615801299356177861386248),(411,12282388532),(412,12550823988),(413,12013690932),(416,3136252766444759228436),(417,4612172442925298786324),(421,3394583748519789887508),(423,103914923008052),(424,14765695186),(425,103365100077108),(426,1098981675118133300),(427,1098981675118002228),(428,1098976176620339252),(429,9002857882567748780084),(430,1107989974219931700),(432,74356059173768746019111074),(437,1013429777355882700),(438,9335065929424517562561),(439,47833118138393),(440,104465886920854),(444,846769649215381556),(445,65965089389670053909351535265074847765),(447,1013427578131185728),(449,30831076793430702073430092),(451,7822284264151601283133),(452,15838257189),(453,8322211925),(454,1139508573870653492),(456,100616588656670),(457,30240126787609),(458,557140121105158535093331165341),(459,134155922341997),(463,15089999660526313381934),(469,15435374622),(475,32038858784290777862602780),(476,307041168638452088749129302044),(477,307041168527758110209454997532),(478,106115557187636),(479,869298643609600157),(480,139103321989282),(481,9002853371271070253108),(482,139100906020916),(483,16980435108),(484,106115557072948),(485,106115556941876),(486,1139533865390080096),(487,77380550627775895078961308),(488,64986847011609844342243352),(490,6420205617060791918644),(491,869299743725207604),(492,139100905775156),(493,562996686356914205),(494,5756068777312087449624),(495,15089914069593136472110),(496,869298643609600052),(497,127008693690503),(499,14905446628856175190060),(500,562985691508899871),(502,15620193728098830376719734457910861828),(505,2535563672762327775647406762737694),(517,74357461319966529617059902),(519,1139548159778988084),(520,563003286043729937),(521,2150098845114873774626535595196422),(526,1013427574103777304),(527,562979093835128857),(531,292768064196575261),(532,53332421566486),(535,9445602263833949544608),(537,238718270792998917),(539,80273342496835),(540,8265109703064537825376),(541,15436415006),(543,16376455373),(544,887298196832829572),(545,896305396087570564),(546,950348591616016516),(547,124804368744580),(549,135255434215631),(550,178125984538628),(551,123709353992340),(553,1035951623716372582),(555,117661971939383),(557,139103657705574),(558,702597278212522009),(559,6107619350),(561,68010231742054406217244806),(562,1139540463198052540),(564,1468229558850871302),(566,1153045214363517088),(567,68010010390135471145762948),(571,127008023109798),(572,100616321007668),(575,8389271631),(576,139103656788055),(577,140753327480999),(586,1153045213020946568),(589,9335065932723589333078),(590,15053020595190753755202),(592,923326993851793540),(593,954848891298914397),(594,633893309866241387797308178456),(595,932334193106534532),(596,20272877111325525395355467232955432992),(597,8389255239),(598,986377388634980484),(599,68725315878991),(600,119860593524899),(603,53332622811168),(608,16979255326),(609,140754468438203),(612,633901772974222062140492349480),(613,139101174472756),(614,10939588632),(616,8302003219251651166355),(617,4611978786491584471057),(618,532377088341000820972862881832),(619,549493036447866899),(622,436900846203305999),(623,55011880739619910873260086),(624,959381083732123783),(627,68725785616399),(630,1153060607929049303),(631,563000535318700052),(635,16980435149),(639,32039854998555396720312336),(643,563003285574426656),(645,981900731069595794),(647,562979093835259945),(649,756672912958324776),(650,7563957791726800871560),(661,14757823148216879308818),(667,74357940935342691024519315),(676,120960574849172),(677,684600474036830232),(678,1139528367696674871),(679,1098999269652930707),(680,34088551882774),(684,68176902283348),(686,563006584579088466),(687,68727664648261),(689,122060220711062),(692,123709488226454),(694,25692293347692855668432917),(695,68725987008559),(696,292766964148019217),(697,139102583947294),(699,563017030140936269),(701,309516142465402516294041174047),(702,9076807008792956420246),(703,1139537709519003701),(704,106113140965521),(705,9076622340864584368191),(706,53332153114644),(710,1013427578130858008),(724,9445872500154033217681),(725,1139516820543406132),(741,292766964349378577),(742,1013428127350055047),(744,129755526799412),(746,212951378829076674853833261080),(748,436899747496984607),(749,1139527266909978676),(751,3800466180030908055591),(756,50033617788953),(758,123709353599109),(764,130857387475110),(765,292763115857354777),(766,1182071540700742911100902374766373612128714758),(770,562985691106353184),(774,968374537145360519),(776,562985691240636457),(777,134705074331846),(778,1139534415212847257),(782,4612100396326376939545),(789,633901772974222061043530793013),(792,15839297700),(795,1013409977488539702),(799,144296838723706290810476723457673614516228),(802,15101288661),(805,562980193548083225),(807,123314344747336099095494722),(808,37782510914143669815967764),(811,37782326446702932720451604),(816,124807321936022),(817,68725651497020),(818,864774699728166936),(819,8043748802220321210432),(821,200118431744044),(824,3800452665382661316630),(825,1906761929699564155888179903250436),(826,1139514613868953628),(827,963817602948702233),(830,69823657405496337778532405),(834,1648384540672770126),(838,9334917227613350330392),(839,2535563669436711720926666868187157),(840,309517050119137546082376630348),(842,56628540227631),(843,32989308690452),(848,53332488216605),(852,436884902009765913),(853,563003285573984285),(856,436884902144081945),(861,51682885427219),(863,8523364153083968110728),(867,7896075727001489162325),(873,119859921879173),(877,16980549684),(879,2007092),(880,16443416628),(887,68726725025851),(892,563003285574426692),(894,4612176961917619044372),(898,138552828133500),(900,68725651234869),(902,13960249479),(905,1098998719897116820),(907,1139511321575981108),(908,1153060608667254972),(910,1071983718195863687),(912,59928014585860),(914,1098968478964416563),(921,129757875970212),(922,1751936540138848260),(923,30239120154649),(924,1769950938648330244),(925,1787965337157812228),(927,1751958533056086060),(928,1823994134176776196),(929,3318039),(930,15089733919008555704326),(931,7748326147773932134452),(932,163426221028544491710826299398),(933,1139534415078768788),(934,968374535937269896),(935,114363102429319),(936,127008022667411),(937,122602056810528),(938,968382783818088601),(939,3186967),(942,743140671451734045),(943,30240126918697),(944,1153051260939264175),(947,3318043),(948,3318049),(950,3252517),(952,3350821),(953,32040113270980228684161049),(954,869281050014056500),(955,1769972931565568044),(957,1783483730447679532),(958,8302030241949530955840),(959,1819512527466643500),(963,88517196349471),(964,14430150749),(965,414377898519330841),(966,139103321694260),(967,9297915703653281800232),(968,609136322100220240775147995268),(969,1013427578130890780),(970,9298023796647515365416),(973,3350847),(974,104465886683271),(975,1139528367697559616),(976,2535563669436859294874308742217753),(977,3252549),(978,3318085),(980,3252551),(982,14942340130748496445506),(983,14647120165776485146642),(984,14610298737421724516418),(985,391843405828882440),(986,17614339910880350967769306588158156806),(987,14905446627756126617644),(988,127008492937429),(989,3252585),(990,13758922888),(991,2211045119104011747347490360803356),(994,3318109),(996,2150173131189928875084353894891550),(997,3318111),(998,51682885181459),(999,80273342496875),(1000,756685010740740136),(1001,954843394345042004),(1002,864771401797632064),(1004,563017027187785773),(1005,1134987379439861884),(1006,139102516387973),(1012,963850593599782998),(1013,819735405523927094),(1016,1035908187637710950),(1017,684627416702812184),(1018,1008886589873487968),(1022,123709353894045),(1023,657604719426961424),(1024,475419754582110236312508629017),(1025,1139511321575858228),(1027,105562780213273),(1028,73752555629771147411775541),(1029,1153060604707446836),(1034,463906499438485545),(1038,1098981675117879348),(1041,103363288014900),(1044,9076807008793224503446),(1054,954848892909838389),(1055,968391031027605556),(1057,1139514621251829812),(1060,292764215905853460),(1061,83568722632727),(1066,74357940782199408342237236),(1067,1107986125392363572),(1069,2535563669437339004807910449528836),(1072,97866468073524),(1076,80273342496798),(1082,124807187562548),(1084,563017029335531597),(1086,720660062750679092),(1087,124805576818740),(1088,968361891083739188),(1089,15503909071),(1090,9334876752947507666996),(1092,85771571437601),(1093,140752992198832),(1094,968378385771446324),(1095,127008693756039),(1098,5838921759),(1100,1139516820879081524),(1102,140754468757692),(1104,14295392308),(1105,688320656035437137980463185938),(1106,79169199546393),(1107,2150098844208105591415719610859524),(1114,2150098844208105591415721020260358),(1120,6198813155830515793960),(1123,9002898420460879396916),(1124,97867072053300),(1126,950367284790067253),(1127,604171564736004140367616573464),(1128,100615582687284),(1129,76473819180403598176731188),(1130,869292595154722868),(1131,67077591801911),(1132,869287647687802932),(1134,702645110458195989),(1135,15101239432),(1141,9445872513898264404125),(1143,14295277620),(1144,15100608645),(1150,5608481308422950846488),(1153,7268841412844082880644),(1155,6715299443305790054424),(1157,127006882062502),(1159,103366375317556),(1161,92365352788008),(1163,1098967923571458076),(1165,35738154696735),(1170,7382507579),(1175,135802303709236),(1179,1098981673708707892),(1182,139102516387892),(1185,105561505751093),(1187,8389378110),(1188,68725785419807),(1189,51682885672982),(1190,139098758209588),(1191,127008694296791),(1192,15167692852),(1193,15101116612),(1194,382838957635182617),(1195,382838957366747161),(1196,1139546508364161076),(1197,382835107532316694),(1198,68725986746399),(1199,1139503074902728757),(1200,391843407506776071),(1202,51682885394454),(1203,35737684926493),(1204,563003285574426644),(1206,117108928356404),(1208,959381083127947397),(1209,5756068781163868618805),(1210,56631359135831),(1211,130306355986516),(1212,262471096758649569834780794900),(1213,139103724667044),(1214,990909030104334388),(1215,9445872497405590012092),(1216,140752589668572),(1217,117111142899764),(1218,1139528367697477686),(1219,702645114753835061),(1221,8389509214),(1222,959359089539842101),(1223,869287647687942196),(1224,15503564852),(1225,8389509182),(1226,131407076245681),(1227,1040432130377392215),(1228,68725785501751),(1229,15101116552),(1230,869283249036443676),(1231,463922444504342535),(1232,689132662241525788),(1234,382838957366747165),(1235,30240126828564),(1236,35737819283488),(1237,1139534415145738326),(1239,1013431976714281105),(1240,140754468700348),(1241,262470492037476332793191841836),(1242,60478978252825),(1244,968383332164452484),(1247,1139531666433941652),(1249,140754468946140),(1250,138004212793406),(1251,131398149529631),(1252,1139527817807241364),(1253,563003284097769503),(1254,860288146155643045),(1256,1153060607593390268),(1258,134153036390452),(1261,9297843613625530097688),(1263,85768417058849),(1264,725165861937872960),(1266,11342733465),(1268,140754468946108),(1269,6510305342),(1270,9445795937860856701104),(1271,16980492513),(1272,116010759012502),(1273,6308741171),(1274,1139528917520195732),(1275,382843355748802580),(1276,139101174464674),(1277,35737819324438),(1278,131407076188334),(1279,1071980420332527792),(1280,1040455773166428295),(1281,1040440376714575934),(1285,968358042658701342),(1290,106114214838408),(1292,35738154885152),(1293,32989040254996),(1294,563017030140600349),(1296,117111746961556),(1297,720660063086346385),(1298,8389361724),(1299,7231560576637681737748),(1301,8389492796),(1303,76473265967258962538922144),(1304,53332488216601),(1305,35737819299878),(1306,720662262310830213),(1307,15168348324),(1308,74357940935341591244529842),(1309,53332153090118),(1310,292766963879583761),(1311,83569393803297),(1312,274854729019115366590001463342),(1313,8214613602077204696530230297436181),(1314,35737349390367),(1315,144296838723706290810587421937615168020501),(1319,32989040255012),(1321,756640475553005600),(1322,34088551882790),(1323,1139514621251829917),(1325,135252212474006),(1328,8389492828),(1329,35737819324454),(1330,436900846605951005),(1334,114905475416096),(1335,126458065649748),(1336,9003029011654390005852),(1337,67626139820052),(1340,436871705521209361),(1341,14362091615),(1342,4612100396326712680473),(1343,13893157000),(1344,1040449723704950919),(1346,81919790981188),(1349,53332153065504),(1350,382836208453320729),(1351,1139528367697231896),(1354,563009333223923732),(1355,77378373722800370482413725),(1356,563000536661000252),(1357,436895897662758932),(1358,382843355278901268),(1360,382835108740366361),(1364,463901000940642329),(1365,864776896871931929),(1366,9335151509363181977757),(1368,53332153114694),(1370,1139534415614607388),(1371,33551491928950896100589612),(1373,247720521641435143),(1374,15503482966),(1375,53332488675360),(1376,6715317457704702353462),(1377,292763115857379348),(1378,30240126844950),(1379,124259109470341),(1380,247727118711201797),(1381,1013431426018992285),(1384,120960574529669),(1388,292764215905927199),(1391,12886237208),(1392,1098996520874180756),(1393,562985690770677785),(1394,67076048298015),(1395,68725181423645),(1396,13825794191),(1397,14647097636781151133702),(1399,139102516387987),(1400,562997787881611284),(1403,1040384846075510839),(1404,562996688168656916),(1405,12886466733),(1408,212945636025492529259076435972),(1409,118210789040275),(1410,436884901674221593),(1413,74356280534697629862477956),(1414,8228238765904430227589),(1419,68725315657759),(1423,14905446628855839596585),(1424,1153045214095073440),(1425,87971467567237),(1426,423386197420032007),(1428,138552827412575),(1431,436884902143983641),(1433,50583239294995),(1438,62871448287302216013889668),(1439,391848905400557593),(1440,1035945576267300947),(1441,50583239565331),(1445,139101174259764),(1447,140753462108336),(1450,127008761372838),(1451,15503909030),(1453,1139516821281816738),(1454,1008885487811174433),(1455,1153045214430683343),(1462,8301827554674377588872),(1463,68725315739679),(1464,14295908500),(1465,16376414413),(1466,1153060609673781417),(1467,106115355779234),(1469,8523220012055220961367),(1474,9298194926832661831741),(1476,68725315715103),(1480,1153045214564942031),(1481,138553901154345),(1483,15101100168),(1488,14647012062339038109700),(1490,7382458423),(1491,53330005188633),(1492,119989023840504593755922457),(1493,2287643990609495269397),(1496,34088551653395),(1498,563009333559468052),(1499,1013427027301343385),(1501,53332421550112),(1502,436899197338517535),(1505,1153048512159940783),(1508,60479649538079),(1510,292756517445337105),(1511,144296838723706290810476723457673614475268),(1513,3691388975),(1516,6308716575),(1518,279253416822431769),(1531,9298127387684947132540),(1532,5387052824444715343895),(1535,382828510462550021),(1537,14942245541958624911366),(1541,876638),(1542,6308716599),(1543,6308765755),(1544,130857387704535),(1545,35738154885168),(1546,67076719501344),(1547,68723839295520),(1549,108312969494662),(1550,53332488224799),(1551,127008023158934),(1556,562985691710398496),(1557,12818792542),(1559,67076719501374),(1560,7382483003),(1562,292768063391260689),(1563,981902929958592674),(1564,32947139699609123953328172),(1568,1648373545019531342),(1570,981902380337037398),(1571,9445602263833748308143),(1572,12684599388),(1574,118211594346631),(1575,963887429252333654),(1577,16980394180),(1581,127008023117960),(1582,53331682910233),(1584,138546787393631),(1585,262463237744553761983627837444),(1587,14942340134597927993410),(1588,14610298741271156064322),(1589,563003286044188704),(1590,563003286043754525),(1591,9335061429123893952540),(1594,9297978721614351212598),(1598,127008492937366),(1601,74357461319984127709347974),(1602,13288743047),(1605,122060220588167),(1606,8523395679379461947524),(1608,139103322210492),(1609,8523364126693675565190),(1615,463906499438460975),(1620,563017030878896181),(1621,436900846606229533),(1622,32038674249289998237212676),(1626,8523265057398753345686),(1628,756673462713983016),(1629,15839436964),(1631,7932955736241568268438),(1634,92365487071272),(1636,68725986549789),(1637,68725651185693),(1638,68725986730013),(1640,1008926177124515936),(1642,87971199090823),(1643,74356059173766546995822742),(1648,14765695124),(1652,292749920375586836),(1658,140752589668512),(1659,52232909922324),(1660,140754468847821),(1661,391858252256043033),(1662,262474421489161483201370275844),(1664,9335047910074916995096),(1665,56825417187140972093513861),(1666,14430150804),(1668,13893140616),(1669,118211258417287),(1675,68725986992195),(1677,238707824627228694),(1678,436878302859436054),(1680,436884899660742676),(1684,562979092895604761),(1687,6510272579),(1688,15033098307),(1690,87971199082632),(1698,562985691240636452),(1699,108312164221061),(1702,123709958095008),(1703,15973802199),(1704,9445872423179762704404),(1706,1108009218089869462),(1709,1040449725516660871),(1710,1040449725516931225),(1712,124259579633797),(1714,127008694264004),(1716,9335178535360133562461),(1717,56628540252207),(1720,29140346839060),(1722,47834460635158),(1723,436884901674221599),(1725,16980394148),(1726,68726724976693),(1727,563003285574262839),(1728,122060220588179),(1729,67074706038837),(1730,16980385968),(1735,79171347292193),(1737,563003285440143392),(1738,981897982155882520),(1741,563017029805056045),(1743,9445872506202622533789),(1744,85764121763857),(1745,563000534513369133),(1750,954848886466486293),(1751,2072739),(1754,2535563671855448907461402873487413),(1757,4058720596511609569328),(1760,1648378493358686257),(1765,68726725238869),(1768,382841706011574301),(1770,68726859505751),(1771,2535603290773184135388505567641644),(1778,3468379737510098706453),(1779,391847256133115929),(1780,47834258989081),(1784,9445795941709147390145),(1787,105181121517887267174752284),(1788,563003285440184340),(1789,720662262310944901),(1791,633883637795466583818462560413),(1793,382835107062530056),(1795,8301994206003068993669),(1799,423386197419933721),(1800,436896997308817433),(1801,118209782268051),(1803,959354691829022867),(1804,51681207705638),(1805,91815529660471),(1806,35737349382169),(1807,120960574529683),(1809,4021867631414518071340),(1810,34088820334630),(1811,67077122302031),(1813,262474118076930293647676858374),(1814,105007723020320),(1816,563017029469773901),(1817,1139540463197888669),(1820,7181320242),(1821,16912310364),(1825,436896996973273119),(1827,292763115857453076),(1829,58337681351883070110957725),(1830,68175560081475),(1831,139103321694361),(1832,9334903781686459678748),(1834,8523364153084907806882),(1836,7822243730107432730708),(1837,141304223498304),(1840,161083554308100),(1842,126458870956128),(1843,1157564204669730870),(1847,869283249036984348),(1851,139103322210468),(1852,981897982156128310),(1855,391858251249393671),(1856,127008761110663),(1860,981897982156013608),(1864,68726859243551),(1865,14905446628856040955950),(1867,729663413110751364),(1873,13960323208),(1874,116554071703607),(1876,391842306719981593),(1877,16979255351),(1879,563017027993190445),(1880,8389378095),(1882,77380587606836831250038941),(1883,562985691240595485),(1887,633901773380108966464039813282),(1889,869299743725289634),(1890,382841706145816605),(1891,32040113311524172215820309),(1893,490930293742551044),(1904,67074571862063),(1908,88253540411941717050294276),(1913,7822243731756700311687),(1915,1824030971037630470),(1918,1139534415548121233),(1921,436896998315450393),(1923,9445872500151751557277),(1931,67074370428967),(1937,1679524),(1944,1035927981732978822),(1946,2535563671855448907461402672087084),(1947,1153045211007680665),(1952,5756068766866458976280),(1955,88253983147315782721110020),(1958,307041168638461097597651427356),(1961,436871705521192977),(1966,15503843494),(1970,9445872497402972487837),(1976,11342733336),(1978,25692699171557777468342276),(1980,9335151509363718848605),(1987,1008859098928291895),(1988,6198808653876867432469),(1989,8486204891529061244949),(1991,126454038077464),(1992,126455112728600)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2611605 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x34e68280cf01a5 0x18c434e82971cc9 0x15d406984ad0086 0x21440cb848f02fa) (w 0x47c23882a31272 0x1b40bf80931a0a 0x173a049c1f108aa 0x1b3c03f8b7311be)) (q (w 0x20245b881bb131a 0x1b740498013130e 0x482049c0c508aa 0x152436785311ac2) (w 0x115436e80930a8e 0x342400f4093818a 0x23342228b7300fe 0x2b442a786cf0a5e))) (q (q (w 0x115436e806d0a8e 0x140c27040d38126 0x14c428588cd088a 0x1d3a0bec45500da) (w 0x289a0bfc01f0a06 0x121428d87ff03ee 0x42422187f30fea 0x1b40be8b7101be)) (q (w 0x5fc2dd8587018a 0x24c06985c50b66 0x30c369410988aa 0x24c06985b30212) (w 0x2544253409388aa 0x1c4c367850b02fe 0x1b408e8a2116e2 0x115404989830dba)))) (q (q (q (w 0x25f428b81108187 0x12842538445090a 0x24c4c1806d0886 0x1c32069c0c308aa) (w 0x1154069817f0a1a 0x82a069c09311de 0x161c32280c309f2 0x12b4314870d0a36)) (q (w 0x25f44c1806d11de 0x34c29784550126 0x174434e82948213 0x1c3402e80670212) (w 0x260c03688ef095a 0x17622a809301a6 0x5e46d088891021 0x191406180c51f22))) (q (q (w 0x1c34314851b01be 0x1fc034852f16e2 0x34c256805d0916 0x24c4c1806d11de) (w 0x1c74052405d88aa 0x10d455540a588ea 0x3e44732860b03aa 0x1a743498699014a)) (q (w 0x28dc316823d069e 0x161c38684f900ba 0x14bc2568b7112fa 0x30c47780d30c8a) (w 0x1b7403680931306 0x142a02ec0c508aa 0x532052c5310a5e 0x4f47078e110ce2))))) (q (q (q (q (w 0x239a061c0f10bba 0x1d8442140d38ca6 0xe2c28941098e1e 0x44465c88b08223) (w 0x446094811f1172 0x1e6c2ab813d0805 0x2b652080ad0a4e 0x22cc45f829b10bd)) (q (w 0x44608888bb023b 0x162c1608c170951 0x7e4770841b0b32 0x1bac1d48a251952) (w 0x5f62f28bd8829b 0x44609481111161 0x109a04ec5bb0139 0xe6c34b417f87de))) (q (q (w 0x251c1fb885e832f 0x13240ea8a528377 0x1cac64884ed0732 0x230c45c811d1176) (w 0x44445b81bb0716 0x7c609488b08377 0x91c1a941bb8376 0x198a0fdc7d11182)) (q (w 0x7ea105c9b31e6a 0x187a0fdc5cd1b02 0xaf452742118e56 0x65466288ba850f) (w 0x1bf43c5428b8376 0x8ac1a0429d81ea 0x3d4316862f0892 0x4607a80108547)))) (q (q (q (w 0x3ec6e886b31aa1 0xaf639589808553 0xb064618e911161 0x20840fd8189115d) (w 0xea424e82030966 0x22fc1cc839f0f2a 0x246c46188b11166 0x186c0ea82c10d06)) (q (w 0xfdc45d82bd0a2e 0x174c2f285eb0be2 0x22c414588bd0376 0x22e20c4c85f0252) (w 0x6260dd81891226 0x6ee52a80530aa1 0x25e20fdc6ad1b45 0xd6a145c543096a))) (q (q (w 0x4740f842bd950a 0x44400788b6823b 0x1872160c11d1176 0x44445b88410f1e) (w 0x16bc74442d38df6 0x47445d81890b7e 0x147c0b0856685c3 0x33a429e88c30256)) (q (w 0x21ec4208f8905a6 0x22dc41081890b0e 0x22ec16088b90222 0x13443e842f3823a) (w 0x21ec2df88c90b9a 0x22e408e88bb0312 0x7c21a0c3370582 0x22e4373834105e6)))))) (q (q (q (q (q (w 0x15a474442f38582 0x230c09585bd0b5a 0x4a445882d319d2 0x6242c388411f12) (w 0x22e408888b71042 0xb4e08e88bb0582 0x22cc45f82ff10bd 0xb4c2e088c303e2)) (q (w 0x22ec0c482f3115e 0x20020f8c821023a 0x22dc2e088c30252 0x22ec0c485870222) (w 0xb4c0f88821023a 0x6242c38a248223 0x15a20f8c7951186 0x3a24169c50109aa))) (q (q (w 0x21ec2de85ad02c2 0x22ec088827b0312 0x58616088b9023a 0x4a60b0812903e1) (w 0x16bc1708c3705a5 0x44413d81290b7e 0x47445d82c11172 0x3742088c87b0312)) (q (w 0x274208ec5410d66 0x32405941298b7a 0x314064c54d0a72 0x6260048a8e82c3) (w 0x15820b0c161105e 0x1c6436086cb0c1e 0x207c1e041f18e2a 0x5c20b0c1610c2a)))) (q (q (q (w 0x25646d6848d00d2 0x6c29a803f167a 0x75410480150246 0x15a459080d10256) (w 0x19e41b6846b0a02 0x5840b5872f06be 0x8416b403f823e 0x540f881230e16)) (q (w 0x17dc5908b5f0c26 0xd7c23585010ad2 0xfc0b0816b0e5e 0x132c6d68a1a802b) (w 0xdb42de87190732 0x47c01f8e33002a 0x5606481610e5e 0x1cbc265845512fd))) (q (q (w 0x18aa01fc0150b72 0x2c3409040c98c8a 0x14c40a48b9111d6 0x191467080c90d96) (w 0x16e401f806d06a2 0x1cbc0b0816b002a 0x36b446e882c802b 0x3260ec817e807f)) (q (w 0x3461fe8f1714a9 0x48e038874101c1 0x20e20a4c30f06e5 0x5862a981890cca) (w 0x5c60048d05105d 0x1b240df82d10c5d 0x1b5c38c871b084a 0x18a4136417f8cf6))))) (q (q (q (q (w 0x384c16c86d50472 0x6cc00d833f0a6a 0x181a00dc6e7033e 0x6dc04c87f703ca) (w 0x1c1c21184250036 0x206c01b88310bca 0x161c33d86d7155a 0x101c5ad8a8f02fe)) (q (w 0x6e40f84051d86 0x27b204cc1b50511 0x2c2c0af856b09d6 0x108416c8245094e) (w 0x340406e80990556 0x367c54786e702fe 0x6c38a86cd0d96 0x2d6c36b8ec30cf6))) (q (q (w 0x10d204cc407103e 0x2640d88a97059a 0x2d6c0bf801b1b3e 0x3b0c33d86d7080e) (w 0x206200dc81f07ae 0x1794416801b14ca 0x5c440d80371062 0x20c418c86068037)) (q (w 0x1cb47b28587006e 0xdc41885e5080e 0x20ba04cc81f1036 0x10c4b9895f0372) (w 0x15146ca86350472 0x1b2436586f50b86 0x1b5c38a87190d82 0x26439681250cf6)))) (q (q (q (w 0x2d6c76183d70036 0x70a00dc407103e 0x1744168835001a 0x6e40d801b1072) (w 0x6e00d81911061 0x44440d8c350fed 0x1fcc478831d0106 0x174c28b8d811916)) (q (w 0x1bac007882f0e4e 0x20c40e1881a8087 0xf9441a800d0086 0x20b200dc01b104e) (w 0x6e00d804380ba 0xb8a041c90f0221 0x4f46ba409987e2 0xff406587b681bb))) (q (q (w 0x5c663a88e0824b 0x238a0bfcac111c1 0x62647288e1001e 0x21b208ec0fb0239) (w 0x1ba4393819f87ee 0x26ac47a872b1386 0x2362e0808c8363 0x174c4d588f50362)) (q (w 0xaa434588428367 0x141420d82fb0d4a 0x225c2e0849b109e 0x1cac33689ab11ea) (w 0x291443641b58732 0x26ac47a8a2f05f6 0x174c0d841b78cda 0x6dc62285110422))))))) (q (q (q (q (q (q (w 0x24740da89c30dea 0x8420d8c05d0e56 0x6ce0d885110366 0xc4c43681e3101d) (w 0x1bdc0d98c45145e 0x1cac44b89c30dea 0x6c433689ab11ea 0x26ac47a81b1011a)) (q (w 0x7541cc891a811b 0x21b44d588f5011a 0x6c602c882e811b 0x36120d9c84f03d2) (w 0x225c15481b30626 0x213c26189ab11ea 0x324424d8b750b82 0x119448e872b13d2))) (q (q (w 0x6f2046c66d011a 0x11041e583bd0336 0x884370896d118e 0x4420cdc117107e) (w 0x44c02441b3852e 0x194c0ca87f08093 0x22043988f370222 0x22043fa41b5841e)) (q (w 0x6de02c8049036a 0x312449785351051 0x247c0db8e6f0b42 0x10e40de85ab007a) (w 0x6d43fa81030676 0x6d602c80c50092 0x6de2be86cf0895 0x6f63718d5b08f6)))) (q (q (q (w 0x7403e88d91cc9 0x1640da8159037a 0x6fe11e8110837b 0x6d40de820f0179) (w 0x36c0cd40bd80b2 0x6d6266889e81b7 0x1b8c3a884710f21 0x40c19d8358837b)) (q (w 0x6f43f886df03cb 0x444329808700fa 0x22043c3887083d3 0x6f453787f10b2a) (w 0x444329807d01b6 0xd7c06dc1e90076 0x9920dec0bd00b2 0x56c106888d080e))) (q (q (w 0x21c03e80db02ce 0x36e05e8059037a 0x59c0ad83d71119 0x29b4243416780b2) (w 0x110c22084a303b6 0x1240cd8a0b004a 0x36c3ba816b036a 0x1640ac8155017a)) (q (w 0x66e55e8e968093 0x1b8c6418c9310fd 0x1240cd811308e2 0x36c0b3815502b2) (w 0x1d4c2b1404980b2 0x59a0dec47102cf 0x128c0de81b51372 0x222408981170206))))) (q (q (q (q (w 0x1dd402485810306 0x36c05e805902d6 0x1665a580a08093 0x2362024c049007a) (w 0x126024809113ca 0xd5a050c6f90715 0x238205ec6b90d9a 0x1b7c1ab40db9d4a)) (q (w 0x21bc44a88e482cf 0x31aa0edc049037b 0x235444441e983aa 0x88c5bb83250672) (w 0x7c4615842a83e3 0x1bac02481e90a0e 0x7a406280da83d3 0x154c0ed8a7b06a6))) (q (q (w 0x27a206dc0630092 0x2f406d803d0e5a 0x10bc19c8166817b 0xd4c05e820f0e62) (w 0x22841e785fe817b 0x132c024855302d2 0x18402b820f0796 0x335405e81810e62)) (q (w 0x20ea030c1db041e 0x36e51288950b36 0x36c4228cc910c5 0xf2c1cc804900c2) (w 0x18c05e84cb007a 0x263c329811080c3 0x214205ec16b099a 0x43c06f858515f2)))) (q (q (q (w 0x3c290838b00c2 0x1ec08840db8092 0xf4355886a80f7 0x2484447891f0bb6) (w 0x12406d89a1043e 0xf605e8061022e 0x442024c2930221 0x1d440cd4061942a)) (q (w 0xdf461840bd8aa6 0xfac18081aa81b7 0xbf41ef84170836 0x29e27180a682cf) (w 0x105c2fd82df114d 0x5e40b9841b009a 0x5220b4c0ed074e 0x207401c884304b2))) (q (q (w 0x8ec19b86db110a 0x163c2ce83f28073 0x21dc0078a250293 0x66e439886f10ce) (w 0x76e0f781d90ff5 0x944818bb71cb1 0x206a0f4c15302ae 0x20620f8c1eb03b2)) (q (w 0x20c20f8c1f108ba 0x84651f886f03be 0x40c01281d910d1 0x3c43641138226) (w 0x2043fd422190d6 0x7be41d886903de 0x78c01280810ff1 0x61c0a981ef03b2)))))) (q (q (q (q (q (w 0x7be0ea818119aa 0x83403b81db0f25 0x44c77981d1030a 0x1de0ea81ef022e) (w 0x44e407800f1019 0x75403b810f0301 0x9ac00781e8822f 0x44c0f1822083b7)) (q (w 0x56c0ed808102f6 0x10340b58adf022e 0x7540c380770342 0x21a203bc077021e) (w 0x2d72040c7f503ce 0x20443e81139b1e 0x1dc0ea815702a6 0x45e03b886e8103))) (q (q (w 0x44a0bdc10f13bd 0x75408b817b1446 0x288a08bc08100ee 0x79c0898851021e) (w 0x1dc040811703b2 0x21843f9407783aa 0x6c1ae815d02be 0x1b9c19b87170216)) (q (w 0x1dc2068161105e 0x234c207408183be 0xd7400d8afb0216 0x1b9c04088fd02be) (w 0x8440b08adf105e 0x68403b840d03be 0x2a04306843a8037 0x24f443485730103)))) (q (q (q (w 0xcdc43b894d1006 0x20619b80808227 0x1d1a08bc0d504d9 0xde443481070a6a) (w 0x3c436820d022e 0x21a408c8d02822f 0x10241c7811702ba 0x21b445281d5081a)) (q (w 0x18040cd8399001e 0x206c08983e50df6 0x2fa08bc01b00ee 0x57443480971046) (w 0x45c42b82f705da 0x7541f2819b0732 0x20437d88a50c02 0x206c089800f10da))) (q (q (w 0x21a205fc01b00ee 0x2fc1ae815d1192 0xcdc007886d0102 0x17443540818036) (w 0x20600d8081017f 0x21b4007809d10d5 0x20435b86c50dce 0x6e03b82110036)) (q (w 0x7c2040c1e31035 0x17ca00dc0770036 0x47c435407799ee 0x215c421890e813b) (w 0x183401c886902ba 0x130443686e70722 0xe619b887710ba 0x2612089c72b0251))))) (q (q (q (q (w 0x39e208bc8e30012 0x12c2094c5c90b6a 0x184a0aec5f50bee 0x19a4317869f13fa) (w 0x58630c858714c2 0x29f433486df0c5d 0x6bc2bd417b94c2 0x21a43ff83f7030f)) (q (w 0x940ea89af182e 0x161c2d0859d0c36 0x584398888702f6 0x36bc22887db02ba) (w 0x145c0da87f10fa6 0x10dc2238abd023e 0x154c22082af1836 0x1b6036844082c3))) (q (q (w 0x1fa4036800f0fa5 0x28455e416182c2 0x1b7a0bdc653113e 0x19a4317854301ea) (w 0x5ec0888f7114c2 0x112403687d30b2a 0x1f6c0b087f50882 0x1b62238c1b1af6)) (q (w 0x8a20b0c6e70b05 0x314a0bdc7db00da 0x66e3ed806d088e 0x15620d7c38b1c99) (w 0x840bd41d98716 0x76e6d789f882f7 0xe2a0f1c3110715 0x2b2c23141e98a0e)))) (q (q (q (w 0x846718838a83df 0x335a110c33706c1 0x1964711422994b6 0x8f603682a48477) (w 0x2902013c0270715 0x196461c42458cb6 0x9b61f886b084cb 0x3b1a144c3a90685)) (q (w 0x1bac77042938bba 0x4263888108852f 0xe2a002c22f0009 0x3cc016422f856e) (w 0x3ce18a8110805b 0x442152c3170221 0xc2c0884235846a 0xaae18f81108553))) (q (q (w 0x44215bc3210221 0xc3408842c18646 0x23e0478110859b 0x442048c0910221) (w 0x1fc0884085810a 0x96612c811080ff 0x44212dc25b0221 0x984088426384c6)) (q (w 0x8e611c811084c3 0x44211fc23f0221 0x97c08840898112 0xa3e147811084bf) (w 0x442146c28d0221 0x9c41244111852a 0x73660581cc8493 0xcc2138c6591bad)))))))) (q (q (q (q (q (q (q (w 0x38740b28295857e 0xb461f8813503be 0xb4e20c8295082d 0x18ca16bc58b0bb1) (w 0x334216cc6df037e 0xffc4c942df8386 0x254c16f87d285c3 0x10dc3e7886900ba)) (q (w 0x1284221819b00da 0x193216fc4a7095a 0x24424542ed84c2 0xbde06288f285e7) (w 0xc2e1008ec31c95 0x1f3c21b81c310d1 0xc360cd805d0fa6 0xb7c1128b570369))) (q (q (w 0xc343fa800f0fd2 0x6d602e87d302d6 0x2602176c6e505d9 0x161c12787d50e62) (w 0x2a542ca87f502ba 0x6d43f980f50cd2 0x88c318866f0336 0x1f4a0aec06d05be)) (q (w 0x5760ae822380ba 0xefa127c26106e1 0x332c0cd430d84b2 0x48401285490b0e) (w 0xc3e0da806d0ffa 0x1524076858709dd 0x1b40cd8121004a 0xc3c3ea81b50fe6)))) (q (q (q (w 0xcb414b823a804b 0xd1c1a682c5097e 0x152406f84ef0512 0x1f541d480250b76) (w 0x960cd806d061e 0x21a2090c2190429 0x1f3c0ae87e9055a 0x1fcc01287f50336)) (q (w 0x78c3fa4025836a 0x1fa40da87f3001e 0x9601287d302ba 0x2fe40da81770fe5) (w 0x32fa0aec1b50fe6 0x89415782b50812 0x64401283370886 0x1b40bb812b12a6))) (q (q (w 0x5743f581b50fe6 0x1a40368b9682bb 0x18f470c415d82ba 0x174c43483ff1326) (w 0x359467a87eb0fe2 0x1b40cd873100c6 0x78e0ae81d5004a 0x1fc4329808f091d)) (q (w 0x1ffc28e806d1aca 0x5740da87f303ea 0xb620aec1e30faa 0x1b6012844700da) (w 0x182c26c83270229 0x35432987f0822b 0x181a036c02500da 0x245c1cc81f9022a))))) (q (q (q (q (w 0x1dcc36f82df13aa 0x8f4111806d0fd6 0x1f3c21b815d0fea 0x66c01281b50fe6) (w 0x3c11787f480db 0x1b43f481b50fe6 0x81c5b641158446 0xd2204bc0970582)) (q (w 0x66e07881750056 0xdda0dac2610519 0xb3415281a7067a 0x1b9c0af807f0222) (w 0x17449f87050ca6 0x2e4a0f1c8ab1216 0x1c12111c25f04d2 0x88c02e81e308e6))) (q (q (w 0x1b6709806c83c7 0x224036403b8076 0x11ba036c05d0e0a 0xb0428d8515012e) (w 0x7e440b88591272 0x1b9c45581f5035a 0x1acc7ba409783aa 0x14fc25d844c835b)) (q (w 0x1e942928b330447 0x3d1c3b5876f0e6a 0x5cc016804d035a 0x23fc48c809702f2) (w 0xaca04bc0f500c2 0xd7c7098049047e 0x25c0df8048844b 0x194c03682251072)))) (q (q (q (w 0x249c3828b57127e 0x122036c8ab00ba 0xa840b440978122 0x1b20b4c0ed074e) (w 0x5a2036c26103c6 0x2ccc3a041e383d6 0xb340d342259806 0xc119423d854a)) (q (w 0x1d0c39f814f0ed6 0xd24749839b074a 0x441b28255068e 0x1d520a7c32b06c6) (w 0xea450d42a184be 0xabe048848c854b 0x4f467d86411589 0x3c22b42b38d5e))) (q (q (w 0xb160428e06856b 0x34d40c281570229 0xb660a98e1682af 0xb7e41c80091059) (w 0xc3e2a9857f08b5 0xddc1f286d10815 0x98417c812b06e2 0x1ec08a42f98dca)) (q (w 0xfdc171431182ae 0xc5601b88248627 0xc5e071832f0691 0x156028805502e9) (w 0x1fd42ba80cf0a91 0x140c03f808919a2 0x33e242848b0a1a 0xc66314823f158d)))))) (q (q (q (q (q (w 0x27c2148c2910491 0xc760ad8d5d04c2 0x29fa18fc4510f79 0xc8644d8cd1186e) (w 0xc8e0d98f310091 0xdc41bb89cd0221 0x15742f7886e864b 0x14842a9831b1272)) (q (w 0x11e2193c0c5123e 0x2e244374331837e 0xc6c49c837107ca 0xcf64998b7b0aa6) (w 0x17bc4a580c5123d 0x1dfc77b87f48683 0x32d41ba82bb067e 0xd0409581470282))) (q (q (w 0x23dc1f2833d04d2 0x2b945c48eb117b2 0x24d444d89090bde 0xc9c49986e50dd6) (w 0x21bc2a9831b1272 0xcc4d34141837a 0xe8c0024033806a 0x1a5a0a3c9a71436)) (q (w 0xf9c71241bd8746 0x242a134c301163e 0xc94024432784c2 0xdcc165828e864b) (w 0xfd43418992867b 0xd0e2ee899e8683 0x8821a7c62918a5 0x8861e483e104b2)))) (q (q (q (w 0x5ee00b801d02f5 0x16c0d382350365 0x3afc0ed405b84b6 0xdaa109c2130cda) (w 0x238211ac5bd0b5a 0xde4798015006e 0x42412dc89d1af5 0x5ee37d817b037e)) (q (w 0x7262fb86870391 0x4521a8c1bf0c61 0x37fa1a9c30304f6 0x16c14743578412) (w 0x7c00c811480b7 0xb1418840198046 0x6200fc20f05b2 0x2c842368623099e))) (q (q (w 0x1ec04280248047 0x2152162c33f004b 0x8320a9c1530206 0x24a20afc25f02be) (w 0x4fc3a4420d8282 0xfbc09a82d2827f 0x45216cc35f000e 0xb3402d81b3010a)) (q (w 0x79408783d50786 0x214a087c1bf0dbe 0x77c16c43118136 0xd762df801885b3) (w 0x8400b801d02b9 0xc5618a883882bb 0x195a1b0c2011469 0x3d1a1b1c32b1b46))))) (q (q (q (q (w 0x14fc2c980351cc2 0x8ec14443658a7a 0x2c8c0ab4289837a 0x368a0abc2030122) (w 0x3fc1f686050c06 0xa946a280310656 0x12342d7839481ff 0x146404789af040e)) (q (w 0x1b4415e415d82ba 0x1b7c318862f0892 0x6ca15ec669054b 0x11240d4436b80d2) (w 0xb340d941a99532 0x124033832286e3 0x21dc0f0883880cf 0x816155820486f3))) (q (q (w 0x23c102830d0221 0x23c0d942058556 0xe6415e430d8556 0x83c24a899a857b) (w 0xafc3da437d8122 0x35dc16e84170376 0x79e56c81e707de 0x2f216ec20d1061)) (q (w 0x11c404882f308b2 0x3b2a131cb5704c6 0x2ed2074c0e901fa 0x2c420c42f381ea) (w 0x12743d6833507ce 0x7e41af800709f6 0xe242a140b189fa 0xb6443b43898692)))) (q (q (q (w 0x269a16cc8ff1072 0xce451c438f84ea 0xccc29286b48723 0x14fc2c9844c8667) (w 0xe7e226853e872b 0xef632980d51265 0x1bfa164c2c90491 0x24fa163c703058e)) (q (w 0x269c1cc868f03b6 0x24ec52a8277149e 0x13740e943bf8ca6 0x2ea43bd41d38bc6) (w 0x300c0978d208783 0xf0e1af80070e82 0x106a05bc0b70ef5 0x621d6c301075a))) (q (q (w 0x7408a43c98b62 0x6ca00bc021002e 0x86044801d847e 0x1c422816911b5) (w 0x2b120b4c84503d6 0x4cc2fe43cf9742 0x7840bc817701c6 0x196c46b80408267)) (q (w 0xcc39c43d58cbe 0x228c00887590a86 0x2d0c195800d0376 0x8e611c81b28067) (w 0x1b5c33686290545 0x36e06d83b887af 0x586194816113e5 0xca655b82b11365))))))) (q (q (q (q (q (q (w 0xd221efc50f0475 0x621f3c3471e9a 0xfae336843f155a 0x24ca0ffc1ff1445) (w 0x165447f409b8136 0xfbe47983ed91ee 0xfd649f85951241 0x311a201c9db1059)) (q (w 0x3d0441642a98552 0xe8c1d9877a880b 0x1acc21987208767 0x3d429e85430dfe) (w 0x62203c0f514e6 0x69a204c5691aaa 0x5c52b41a7802e 0xf8600b83e08817))) (q (q (w 0x30da207c0171085 0x5c6464419802e 0x108e00b8ec28843 0x3ad2212c0171e0d) (w 0x5c0cc4427802e 0xb2e00b82ca8333 0x11ba217c0171ca9 0x5c0844435802e)) (q (w 0x10de00b89b88213 0x812087c017021d 0x5c1ab4205802e 0xc2e00b830a86af) (w 0x8f221cc0170d7d 0x5c02d423d802e 0x84e00b821280b7 0xcf2110c0170441)))) (q (q (q (w 0x11c41134017802e 0x351c11f8632844f 0x360408a86bd0d9e 0x1b9c2fb80ab0372) (w 0x21c14840ab82b6 0x357211fc31f1e46 0x11c4371815b036e 0x6040808024836f)) (q (w 0x11ac1574291830a 0x212440c433d8a06 0x9bc0d9443b807e 0x184449f426f851e) (w 0x3ac410a444191ce 0x110e2f385e9128e 0x111631482610c91 0xd5a223c4d7179d))) (q (q (w 0x109a1abc7311786 0xaa61e985c70552 0x1bac51287bf0e01 0x30340028344884f) (w 0xc92002c32b0286 0x1b941308377058a 0xb16398837c8287 0xd2208ec5a10239)) (q (w 0x20ca07bc34501ee 0x9043034377818a 0xdf62c587088483 0x38440cd842919f9) (w 0x17743e6832b027a 0x22403f81148853 0x115614b88b488a3 0xf3a061c0c304ad))))) (q (q (q (q (w 0xd7c003877b1c56 0x11760dd8e2a879f 0x298c1ea89a917a6 0x118e0fc8b3f07e2) (w 0x15440c68ba10ec5 0x30341fc83850bae 0x2e9c1af80070de6 0x38c0768a4f0062)) (q (w 0x11120c6c32b068e 0x116c49f43858dca 0x235c00a88fa888b 0x197c32d80411282) (w 0x11ae4d588f488cb 0x2da237c21b1201 0xdc49340b7837a 0x2554656834c806f))) (q (q (w 0x11ae235893088f3 0x1f820b4c16911b5 0x35f403284bf1486 0xc5400a883880cb) (w 0x28043688a80862b 0xadc030828f0076 0x2bbc08a403b84c2 0x1b603688ec88f7)) (q (w 0x265a23ec5f50031 0x125c620448584c2 0x912243c7af0a56 0x251c2c5847f05d2) (w 0x28c462e85771316 0x1a12244c6eb0bca 0xd5a247c7e718d2 0x41639886a7020a)))) (q (q (q (w 0x71e0e281c7128d 0x8544c980a7128d 0x24d2053c219037a 0x21ba1abc65b1baa) (w 0x12462068943029a 0x218c39686d90551 0xe8c0c642a990ee 0x124e1958a468747)) (q (w 0x125634184011325 0x251c3e5868100ed 0x1de10a877f1326 0x8561958c9f0c7d) (w 0x84a24cc11711d9 0xa1c60942138e5a 0x170c1e44287874a 0x239c6a788e28793))) (q (q (w 0x75c0a8449b870a 0x4015817902ea 0xd341a38233065e 0x26c429400181da) (w 0x179415841d7927e 0xcb41d083468563 0xe862358928865b 0x298a01bc037123d)) (q (w 0x45222ec3f108ba 0x238a18cc3191c3e 0x20ea235c8f500f2 0x239a154c8650552) (w 0x127e49f88f900f2 0x128647b803b11c9 0x181c06f8587137d 0x129e08f886e8947)))))) (q (q (q (q (q (w 0x44c67c86890815 0x10e448044a98e56 0x11c4581821b08a2 0x1146003890d120a) (w 0x12b624f839310e1 0xcbc18b80cd06c9 0xd96026802d1602 0x75c258c29b10e1)) (q (w 0x12b622884ad03c6 0x12d6562824b16ad 0x2a251c4a302e5 0xc9c47044c18b8e) (w 0x11dc1e489be898b 0xff41f3824b01be 0xaa41958551158a 0x174c68e84a303c2))) (q (q (w 0xaa660f87b90256 0x84e10983d711e5 0xff6479807911c1 0xb45188b431601) (w 0x34740bc804d0b2e 0xf9a23bc0ed03da 0x1c8c39482b10d5a 0x218c60885e50cfe)) (q (w 0x3944445812901f2 0x1e415b872d108a 0x4a6154821281f3 0x23b4154c39310ed) (w 0x12b409488ff0076 0x118c1cd818c8253 0x4ac2e984a2831b 0x21dc231cc1f0f72)))) (q (q (q (w 0x256c1b281788947 0x21ac1b2c1f901ea 0xa6c0c684a3098f 0x12b4228812903f2) (w 0xe4c25382128253 0x84e0ca84a0831b 0x64c701418d831a 0x316c29f80690a3e)) (q (w 0x254c28b80f50892 0x63449c811f006e 0x174c501418d88e2 0xfc4531867d0496) (w 0x239421780ce8327 0x11c460f811f0f72 0x6642548018819f 0x247c42688e1129e))) (q (q (w 0x64c03680cf07ae 0x4a4238818d03c6 0x1d2067c451095a 0x380c562819b03ee) (w 0x15ac199812b12b6 0x38e43dc851f1246 0xcac23885d3126a 0x10460584650dc6)) (q (w 0x33c32f865d1276 0x254235407588a2 0xc6204ac0751262 0x21b2067c6291d02) (w 0x114404a81298536 0x24a204ac075125a 0x1d44988095011a 0x126459482f880eb))))) (q (q (q (q (w 0x2562a984450262 0x286a03ac075061e 0x214a098c9a70586 0x3d4076892113ea) (w 0x1aa40eb418d81be 0x35c424f83a50bf6 0x64e49f818d0262 0x21ac29689c91075)) (q (w 0x37c07a80ed0726 0x218a0fbc0750262 0x1a421c88e503c2 0x4ac08f817302ea) (w 0x10bc42242c3983e 0x37c0768ae11392 0xc3e29686d90586 0x27dc18cc44912f5))) (q (q (w 0xec41a6822b098a 0xdce21183728667 0x98417686d110ca 0x11c437182bb10c6) (w 0x3e607c88da8763 0x58433f83e70e51 0x4ac07c82610bf2 0xec40f085e502e6)) (q (w 0x11c4199829f0532 0x145c01140f98326 0x2114719872f0412 0x23da0b0c8e511b6) (w 0x1b441b98299832a 0x3e40b0826105da 0x11c437182bb0666 0x3d426240f98326)))) (q (q (q (w 0x3e60c9847101f2 0x33dc2d387a30f81 0x19fc39184bb089a 0x1ab4118811b13ee) (w 0xd340fc84c50936 0x78c0c98ac3068e 0xe9414f855308a2 0x8c607a886a82c3)) (q (w 0x3e41d2816502c2 0x1d40c98471061e 0xaa403640f983ee 0x1b603a819301f2) (w 0x3e6222857f0ced 0x594436416180da 0x5842bf846b074a 0x1d6036844500ea))) (q (q (w 0x1b403a80951261 0x269c13b82f080db 0xd7c003893b031a 0x307c09584b480eb) (w 0x269c11583c6812b 0x1d404a83930462 0x1e24518407580da 0x1d424f409590e2)) (q (w 0x894066839482c3 0x1d0c3d2804d02a2 0x1c40b981791242 0x7e414d809501c2) (w 0x6340b081e303ae 0x1d4020806d121a 0x14c14140958aa6 0x219403c886280a7))))))))) (q (q (q (q (q (q (q (q (w 0x586231815183c2 0x346c0c6cc6f0a8d 0x58447284a7085e 0x307c08f86d90256) (w 0x8ac18c41618a5a 0x64e07a878b0a86 0x13fc26d82b10ef5 0x5f462e8ba903af)) (q (w 0x164c2c4886303c2 0x238407a8f530326 0x64e23785530082 0x2ef45d484b703ad) (w 0x7840be8c5d0bca 0x23cc07a8f5310ca 0x154c020819300f2 0x13dc1b6419388de))) (q (q (w 0x236c472872f046e 0x1e414c41d781ea 0x5840c9803703ae 0x75e0fc84628327) (w 0x23940f1842f0319 0x47c36c81d71212 0x6362a980410a5a 0x12dc303839f1bed)) (q (w 0x1ad4378871f0c12 0x33413e81a3165e 0x134091832f062e 0x1c40f1817302f2) (w 0x3843e287a502ce 0x220c1f5407183f2 0x8c403841678dae 0x11bc2a980410536)))) (q (q (q (w 0x2540368193031a 0x81c77e407180ea 0x213448f880d156a 0x361405d862283af) (w 0x724395899b046a 0x11c442887f90a32 0x77c17e83c08177 0x145c39585a88393)) (q (w 0x2ec0e4886f0ff6 0x78c5e6819703ae 0x63423785530082 0x5dc02981228177) (w 0x1cc0fa8305147a 0x2ec07a80e303ae 0x63423781e300e2 0x10403680950326))) (q (q (w 0xff2029c0750aa6 0x75a038c16107ae 0x6342b886a901ea 0xe941808e470bf6) (w 0x1d4036809500e2 0x13e44b8405380a6 0x21dc53c8c5d102e 0x47c0958bf71272)) (q (w 0xaa44768471183e 0x63c20081d280e3 0x12dc3b1877b0f62 0x4b45d4817d177a) (w 0x11dc43b8c6106f2 0x249c15489411232 0x24e203ac55300e2 0xaa447680750322))))) (q (q (q (q (w 0x14c47f806d127e 0x19fc630872280eb 0x64435689391a9e 0x23fc03a822d0692) (w 0x249c07a82a911da 0x14c036893f00e2 0x391c0e4887680eb 0x249c07a807505aa)) (q (w 0x24644a0893f00e2 0x3e4029c06d00a6 0x11142bf846a80e3 0x4a203ac07100a6) (w 0x2ee4828095925a 0x4545e683e3101d 0x17b42e086d90a9e 0x241449681e3109e))) (q (q (w 0x1b3c22580a481f3 0x3e406f874b089e 0x72443640a58dca 0x247407a82d51c8e) (w 0x1d405d8929014a 0x2414036807111c6 0x14c222857f125a 0x14c02e870480db)) (q (w 0xe3c3d9405380da 0x318a036c13d158a 0x4c409c812f1592 0x3b468e81ed065a) (w 0x2a038c35f000e 0x6e41e4407584ba 0x14b468e800b0256 0xf4c0ed400b8dce)))) (q (q (q (w 0x255c1cc81da814b 0x3e642688470177 0x36c091c63d14a9 0x3d44ab813107ce) (w 0x1c407c80a511e6 0x14c02e832b0d2a 0x248c05d88fa80e3 0x3de2038c05d00e2)) (q (w 0xd1c1c482a30732 0x1340d686d70cda 0x5444ad8179005a 0x1c402e83fd01ea) (w 0x2ee0ec804080e3 0xa1c20b839b0429 0x1c1ea83f113f6 0x7e406dcac906be))) (q (q (w 0x130403a40f98aa6 0x1f7423d412983c6 0x1c0058c4d00ea 0x3e405d852d0252) (w 0x131a005c05300e2 0x154c005846f0536 0x14c03880f90176 0x7e407580da8017)) (q (w 0x11bc1b2891c80eb 0x2a2c4ba824081b7 0xa6c06d838b0bba 0x7e402e846f03c6) (w 0x2c029807100ea 0x1c402980750176 0x1c60ec892c8017 0x2e005865300a5)))))) (q (q (q (q (q (w 0x3d40d68ee91541 0x27a414089c280eb 0x1b5c33682a30d92 0x88a06dc0f51cb6) (w 0x1cd43d28225019a 0x3d403a876b0ede 0x17406d803680eb 0x286c05d81e2819b)) (q (w 0x36e00580cd074e 0x36a075c05d123d 0xb3421240db81da 0x47c42680f99b0a) (w 0x2c075872b01b6 0xb4026807481b7 0x13607a817302f2 0x145c11b82350c45))) (q (q (w 0x7540ef886f0e56 0x33406d80f5009a 0x1cac07c40758016 0x23400481f30f26) (w 0x2c06680750636 0x241408f89008013 0x1d60d7821b1212 0x2c03a86530011)) (q (w 0x174493400980a6 0xde4026400b8012 0x194c00489190016 0x644476407580a6) (w 0x33649c88ff0552 0x33402681df10ed 0x1d400586531232 0x2b12004c00900a6)))) (q (q (q (w 0xf3c05b8ba1009e 0x2e50d83b3037a 0x4ac6278c1f10e1 0x1144439800b0336) (w 0x1bac068832b0432 0x13e4d3822b0012 0x14e32c82f31245 0x14c1d987bb0ca9)) (q (w 0x1bac50d80d1009e 0xb0c436404f8012 0x13e027807590e2 0xa742a180350e41) (w 0x13c435859505e6 0x21b201ac0090432 0x1ad4312887116aa 0x1f94562824b090e))) (q (q (w 0x1ddc153877b0272 0xcac0718873079e 0x1bac06883a30196 0x2401a80f501e2) (w 0x219401d8862806b 0x122401a887110da 0x48201ac00908a2 0x3794545403b837a)) (q (w 0x2b2027c5dd0956 0xec027824506fa 0x15bc6ea89470aee 0xd5c15680c30bba) (w 0x1bac30080351a5e 0x34bc22840358012 0xd42068943029a 0x2e840b940358012))))) (q (q (q (q (w 0x2b61af80071592 0x1c2498651017d 0xcac34a895d06be 0x257443983a30196) (w 0x8640358744817f 0xca4099849d09fe 0x31740be82d70b32 0x1ae0f08a310bca)) (q (w 0x150c291855f04c9 0x21ac6fc859505e6 0x1bac71382310432 0xd402e846f0012) (w 0x389c02e846f00d6 0xd405f80410dd6 0x162c512406b8012 0x1d1439d849d0766))) (q (q (w 0x15dc214803b01e2 0x53415687cd128e 0x389c1ab856f0bba 0x180437583431a5e) (w 0x2fe4b2819a8077 0x1aa061c1fb1b35 0xd600480350076 0x1bac005c0d10015)) (q (w 0x2b24005406b8432 0x21aa005c2190dd6 0x11440058075009a 0x1dc4000400b8012) (w 0x19ac3ef87e30eae 0x24a413c88f48003 0x174c6a684a080eb 0x16441f982e91316)))) (q (q (q (w 0x289405384bf0b0e 0x11441da864b1456 0x139a066c07510e2 0x36d423f80b509ca) (w 0x7f4183848706c6 0x68c3b487830d6a 0xc015802f0fde 0x1dfc3bd873f054e)) (q (w 0x269c068806b0356 0x1bac228832b1436 0x75406681bd0432 0x2c43880750426) (w 0x21b2001c0350012 0xbe437800b813a 0xba035c09d10dd 0xe00180f5006a))) (q (q (w 0x289451585a30001 0x610c83b5015e 0x219415b87310861 0xfcc0ea83e510de) (w 0xe642c7859d015a 0x1a544ab83630ef6 0x1ac0de82190656 0x1df2017c07510ce)) (q (w 0x1cc442388db0332 0x21bc28b8cf50c36 0x262c2e9804d03aa 0x1ac01780770d06) (w 0x8640de88670002 0x1ac03a400180ea 0x24001800101ea 0x93c0c44001806a))))))) (q (q (q (q (q (q (w 0x5d40958cbb1242 0xf943b682330056 0x8ac37582710f62 0x1ccc23740038cd2) (w 0x19a42578003121a 0x28ac359822b0b46 0xed420f8d29144a 0x6f412b84430aa6)) (q (w 0x33a001c00f0432 0x21c4431883b0b76 0xc007886b04ae 0x644431400390de) (w 0xbe437802b90ca 0x3d42a9805d08ad 0xd4004802f0006 0x66c22340038002))) (q (q (w 0xacc6b580cb07f2 0xcac0e78de7027a 0x6440c4402f8dd6 0x3c02e804d91e6) (w 0xc017855310de 0x21cc01a80090002 0x239423883268003 0x108a001c9331252)) (q (w 0xaac04782050472 0x27fa017c8531026 0x65447a406b856e 0x414422407591f2) (w 0xadc473863715ce 0xc28b80750322 0x401a80090726 0x2a742ce844c8007)))) (q (q (q (w 0xb40d9822b0f16 0x5e203ac0f500d2 0x1d403bc175038e 0x8640de81ab0f4e) (w 0x125415b80eb01ea 0x47c479407591ee 0x2b631b819111ea 0x2e5c22482331539)) (q (w 0x1dc07a8069005a 0x12540de877b0eda 0xe4c05680f50432 0xd4004800300ea) (w 0xb8402040038002 0x400480030cb6 0xb65b881888007 0x23e2017c2f9005d))) (q (q (w 0x774016802f070a 0x15402880df02ee 0x1f643bf874108ce 0x302c05480bf0cfe) (w 0x10f429483fb0802 0x22544da86b30a3e 0x1bac6f48b890bde 0xc75481370aa6)) (q (w 0x601a80090002 0x117c2aa813b08d1 0xe24b85e70a4e 0xea4512858719c1) (w 0x3c5b7886b01be 0x1f1c00185a4805b 0x65c10c81ab0f56 0x10344a1800f005a))))) (q (q (q (q (w 0x289451584bf052e 0x2dbc248402f8752 0x1a40da40519212 0xbec486822b02f2) (w 0x78c69481eb02d2 0xbc0d080ed15c6 0x10344a18b3f00a2 0xbe00480350002)) (q (w 0xd040cb82190475 0xea45128a2b097e 0x144016886e80a3 0x401a802f16de) (w 0xea40b2402d8012 0x3d4005c00b005f 0x1460048001005a 0x24028802f10dd))) (q (q (w 0x11e2028c001006a 0x72c10c8041052e 0xb400583a912ae 0x2e004800100a2) (w 0xd4005816510dd 0x600480010752 0x167410c82970511 0x2e1d480f509de)) (q (w 0x2e005802f10d5 0x2c573864b0159 0xbe05988f4805b 0x2402e800b0055) (w 0x2dc13a82f08057 0x3445468873006b 0x86c10c802b028a 0x174375886b01ea)))) (q (q (q (w 0x2b2015c0090002 0x23e2028c3930016 0x1d63298055832a 0x824311846d06b9) (w 0x6443988845046e 0xe4c07a851700ea 0xb4017802b00a2 0x17400480010016)) (q (w 0x1d7c01a8a8c8017 0xae07a8219028a 0x1bac6c18035134d 0xcac21980cb0ebe) (w 0x13fc0398132805b 0x165410c8406806b 0x174437886b01ea 0x14600580090002))) (q (q (w 0x11bc49a802b123d 0x1dec1bd802c8057 0x32c01583a300a6 0x24ca015c46f0ebe) (w 0xb633f8ab71a9e 0xb44c980d91315 0x6f4203858f0b3a 0x24a448f80f50432)) (q (w 0x174015804108de 0x162c23f8034805b 0x28c42f28c5d0b32 0x104028802d006b) (w 0x402e846f0056 0x1152005c0090016 0xae05c82190752 0x1acc22f84af084d)))))) (q (q (q (q (q (w 0x19407083df02da 0x78c25f802b1486 0xea45128ca9052e 0x11bc30086eb009a) (w 0x154c00784571246 0x2c000800900ba 0x15bc01d80a6805b 0xd5c036802b10de)) (q (w 0x13607a80ea8057 0x123c12287a90005 0x177401d804f0aee 0x134375856f1baa) (w 0x3aa001c3570056 0xc6f480350a42 0x2c0168d3106ae 0x2892000c0010012))) (q (q (w 0x11f2001c001080a 0x23c0ae831f0bee 0x2426987f68013 0x47c001881b07ee) (w 0x2c84252400b8002 0x209c015c7310412 0x145c08f80030016 0xac40c40038002)) (q (w 0xc1d483b5104e 0x20b2001c0010a2e 0x3440d805d0386 0xc418800b906a) (w 0xe000882f0002 0x209c40d83f70829 0x44c00c402b8002 0x13b42e0840b16be)))) (q (q (q (w 0xe9c015402d8e56 0xbec166802d1032 0x20e418a8d85104e 0x165c08d402b8002) (w 0x20c2016c82d007e 0x20bc001802b0a96 0x299402140358002 0x29400085e51032)) (q (w 0x20e401a88271036 0x20bc001802b1062 0x76c41340358002 0x20d4006829a8077) (w 0xec000802b1062 0x20e401a83991036 0xe000882f0006 0xae000802d1031))) (q (q (w 0x1632016c9c71a9d 0x154c418803580ba 0xb9201dc0010006 0x177424288251096) (w 0xfe00080030076 0x10c026c0e50715 0x401f88330bba 0xb7a001c0030076)) (q (w 0x6547c7403b8716 0x265201fc0010006 0xfc41840438332 0x441880350002) (w 0x2e000800b006b 0xfe41a829b1035 0x209c0008035001a 0x4005883900f2))))) (q (q (q (q (w 0x20cc1cc8166809f 0x10ec1f8881504e6 0x146000800300ba 0x76c1cc83d30055) (w 0x13c4128051104e 0x20bc02e800b1072 0xe0a005c001006a 0x1bac32984af10f2)) (q (w 0x20b401385210bba 0x4005803b00ba 0x2e5a000c0350006 0xc94106826b008e) (w 0x984048831d012e 0x62001c0010dca 0x2ac3738d5504fe 0xc499892b02b6))) (q (q (w 0x145c75140038002 0xba005c0910812 0x234498402b8132 0x238c0158035841a) (w 0x340628263041a 0xae001800102d6 0x2122023c1ef02dd 0x1b0402388531f16)) (q (w 0x55400c84090bea 0xc7c490848d11f2 0xb1413d8353067a 0x406280910a2e) (w 0xac499892b11ce 0xd8408a40038006 0xa440aa8159004a 0x340cf82e2804b)))) (q (q (q (w 0x2015c00102d6 0xc0c72c4025804a 0x13e0c480010286 0x80c3c980c910d5) (w 0x14600785530002 0xfc404f82e30e09 0x24c027816b001a 0x154c0008141001e)) (q (w 0x2c5c43540538006 0x13c029803700cb 0x50400785530126 0x21c201bc0030002) (w 0x154c01b844516de 0x2c5c438404f8006 0x13c47c801f11ce 0x50401b8453088a))) (q (q (w 0xe00080030aa6 0x40b580e701fd 0xa00fc0031c86 0x2c94339403783ce) (w 0xd14018800102d6 0x10aa018c32b068e 0x26741f28399056e 0x177407389470062)) (q (w 0x92027c001112a 0x84434840538402 0x23cc47a8521004e 0x5ac00686eb0132) (w 0x36ea036c9430002 0xa3422e82fb05ce 0x44019822b032e 0x2bdc125891d0baa)))))))) (q (q (q (q (q (q (w 0xdc1f882871466 0x1b438280710f3e 0xc000816b0122 0x98c19580930c72) (w 0x52c43640118002 0x10b44ce872d199a 0xe641f283ff0856 0x8ac1258a4f14aa)) (q (w 0xd7c15b81b30222 0xce00080910002 0x4600886390006 0x4201bc5730e09) (w 0x2382008c00104c6 0x4417c88db050a 0x18e400185dd0126 0x1b401588f480db))) (q (q (w 0xa6c2b9402b8c72 0x1c1405d879f00db 0x40b5800d0056 0x24c31c80030022) (w 0x24413080608057 0x15b44a540738002 0x5ac00681c30b0a 0x1c1403bc5dd0002)) (q (w 0x26144708ab111d2 0x18e40018073011f 0x25e01580110126 0xac04b807311c5) (w 0x4600082630022 0x24fc47c893b003d 0x1d9c045401f8022 0x49471380d7039a)))) (q (q (q (w 0x32c35d8031181a 0x5ac006801f162e 0x1bac3938dd50002 0x26447c401f8bba) (w 0x40b5800d11ce 0x13400f88e08057 0x28744a185770056 0x1bec04980110bba)) (q (w 0x3c032401f8dd6 0x13610681890063 0x7e0008093003e 0xfc42ee85df1c31) (w 0x2e5c15c82ae80cb 0xc6c028872b0a2e 0x111424c879f00ca 0x24c008801f0e0a))) (q (q (w 0x298200fc0010122 0x25a473f853b01d2 0x239c4908b4107ea 0x14637d80930022) (w 0x13e2ee80e5009d 0x14402780e511c1 0x13400f80930bba 0x15ca00fc0930002)) (q (w 0x7c3828499112a 0xed41a5401f8126 0x248403b8ab0809b 0x23ca028c93b009f) (w 0x21aa032c5dd01ca 0x1941d489cb0316 0xd7c049801100a2 0x21aa028c6eb003e))))) (q (q (q (q (w 0x3c1bf806596de 0x40498051041a 0x5ac006806c80a3 0x1e7c038800100e7) (w 0x1de04980510e0a 0x55c3c989670ae5 0x1c143cf80770636 0x400f809300a2)) (q (w 0x24ec027800280a3 0x7c1af80930022 0x754063880c8007 0x2dcc63684110146) (w 0x8a4330884d0d6e 0x8e472c84230616 0x24403082590042 0x7c2ee82b70126))) (q (q (w 0x177407280510002 0x64400f40038006 0x4001820d00a2 0xc03c87048007) (w 0xe049801f00a2 0xfcc61481c113f5 0x16742c786810416 0x3406587031326)) (q (w 0xa143758d6b0656 0xfc41d4800102d6 0x2474008892b125a 0x21b200fc0030126) (w 0xbc10680218386 0x40b5800d003e 0x24c001892d123a 0x2b9c0ab884e803f)))) (q (q (q (w 0x24a400f88e30002 0x1bac48e83a90316 0x132027c0030126 0x8ac185884f01f6) (w 0x1840d9823904b2 0x23d43638091056e 0x400f88e3009e 0x7e0018093123a)) (q (w 0x5ac006806d0069 0x24c3828003125a 0x1e7a026c001003e 0x7c1d087050066) (w 0xe0498003009a 0x1e7c00180790931 0x24c00f8705009a 0xabc08084368007))) (q (q (w 0x80c28b81811bf6 0x7e001800110b2 0x5ac00683d50535 0xce00185530002) (w 0x21ac34a83d5029d 0xcac000816b0126 0xc2a9803307e2 0xce008803310e2)) (q (w 0x24e400f815506a5 0x4fa00fc0010006 0xa1c4fd81bb0732 0x19b418f8321155a) (w 0x5ac00688510dae 0x24400183f10656 0x1064157404d8002 0x1cac28b831f09da)))))) (q (q (q (q (q (w 0xc048801f009a 0x1364b380010066 0x7c4378e4f1075 0x3b14075401f8002) (w 0x13c4d2809c809f 0x13400f83a70006 0xa6c431401f8066 0x23a40b5800d0067)) (q (w 0x399c276404d8002 0xcf473c804d11ca 0x7c4768091063e 0x2f2200fc0030002) (w 0x23e443283ff0246 0x396c276404d8022 0xc7c00c804d11ee 0x236c47f8091067a))) (q (q (w 0x7e0018001003e 0xac1f8863d1325 0xae00f801114c6 0x47436080471089) (w 0x55415784490aca 0x9ec28b8b970bea 0xa1429988e506a6 0xc7c19e88e11cf2)) (q (w 0x40158091018a 0x2192015c01f0006 0x23ec0b5800d0386 0x1df430d404d8002) (w 0x23dc4f085170bea 0xf6c3338847009a 0x24419e82f7063e 0x400f802b11b6)))) (q (q (q (w 0x9441d401f8006 0x960018001133a 0x24415b8e1b0221 0xae2f283ff0002) (w 0x13600180530001 0x1cb410e84830221 0xac43b866d056e 0x7c00080110122)) (q (w 0x33344ae80248023 0x3aa008c01f0022 0x24416281b30eba 0xb1442882b70002) (w 0x7c0088001009a 0x5fc35088628023 0x7c062804d108a 0x2392012c0110002))) (q (q (w 0x7c0008025058a 0x10dc15040118022 0x5ac080810d07a2 0x56c048818306be) (w 0x7e00880030002 0x2ba400e82390181 0xc7c19e82c10a36 0xc943a6801f042e)) (q (w 0x1b9c000815b0122 0x2a00ec0110006 0x44373800102b6 0x8e2005c01d0006) (w 0xc9412c822901e6 0x440ad86e70122 0xe00580030002 0xa6a005c07d0001))))) (q (q (w 0x24cc008c8711276 0x13ac2be86e3003b 0x342398563091a 0x564001865302d6) (w 0xdda00fc00b0002 0x194c0b5852d1ab6 0x9600081590006 0x9441e8203003d)) (q (w 0x56400581850306 0x194c22040258002 0x3400e402b8006 0x122a00ec00102d6) (w 0x74238804d88b2 0x2027c0030ca6 0x55408a804f06a6 0x14601280010306)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1245237),(1,434216),(2,2150168177010813150064239018582039),(3,1491011),(4,1013428124195627048),(5,9195020341),(6,548888),(7,15100207189),(8,1035883995898331201),(10,139103321989175),(11,74355911599816155940028456),(12,14631420108),(13,100609676443681),(14,1035951066443161653),(15,1008924523091206197),(16,64682143512835980821962818),(17,9445800442560465469600),(18,118206560215093),(19,6107619413),(20,17593863946245),(21,1135033562148905013),(22,1040449717932580895),(23,1013427578130317376),(24,1013426472780226615),(25,6715092277721521725494),(26,963854441219096662),(27,117661972267038),(28,100613635866654),(29,83571205922840),(30,12953264180),(31,684600474103980056),(32,7181353014),(33,8818579618856948916401),(35,5071159541033579993124540886704262),(36,91270472073256),(37,8781713155605828911156),(38,13288669317),(39,8265109693717480480821),(40,968355292872450101),(42,1013428126544085056),(43,123709957873817),(44,16980123700),(45,6862981519123384008744),(46,213),(47,963854438668697652),(49,12953509940),(50,954831846318440513),(51,8486398590298805567528),(53,1071980420332527656),(56,14362312811),(57,76472454251936083744661569),(58,1013428126543773737),(60,16980123831),(61,84121834545192),(63,9195020328),(64,684582879703007249),(65,103366374359080),(66,84121834528808),(68,9195003944),(70,139103322161238),(71,64685353588578378030956597),(72,10268778536),(73,1744949),(74,963823652343136321),(77,1139537160098857056),(80,53332153114692),(88,17614238560736589261707130940143378449),(94,8523364120095464931460),(97,68725651185709),(101,68723168157741),(105,126456051449897),(106,15503646772),(110,391859901523484697),(119,382823012703084566),(123,262463237560104336745761579014),(129,84122639949876),(131,86321663205428),(132,9335047911177784369204),(133,138546787024920),(135,86321930862632),(138,9798992004),(139,139102583701558),(140,86321663090740),(143,15101255893),(147,9335034403677772824780),(162,382836208453361669),(163,2535563670040953260794049395326994),(164,2535563672762438456116796822372382),(169,74357940782199408543555636),(175,968374534258720808),(177,68010010372108977739857972),(179,1139537713747689629),(184,9298113876332685008950),(189,77380587503247444964442152),(190,6510043167),(195,20771276710515322281933079696868843537),(196,963886880704430134),(197,563017030140862524),(200,15101075639),(202,15503990999),(206,292768064666312729),(210,3579060210200840708116),(211,12483674284),(212,738659064540209212),(216,117653515960344),(217,96768030212136),(219,1040454673654800537),(223,11073388584),(225,4612163453319907917855),(228,2150145887743429941189075506815001),(232,91819959591047),(242,1098968479300739124),(244,53332153114656),(248,85772108046369),(255,707149264204234897),(262,123159664861280),(271,689132665597231156),(272,9076667382909312073768),(275,127008694263941),(279,53332153114649),(282,1139534415615680718),(286,12483698728),(287,1035940624505151529),(289,11611185204),(290,33551455035463848864268334),(291,11074052148),(292,774709854475821097),(294,17613609726801645236845384620470099972),(297,17614218290706688381977924330357768212),(300,100617059360808),(301,140754468438180),(303,100616522227752),(305,127008022667304),(306,4021795574921199894572),(307,7821982483390122090521),(308,122105418783585388707782694),(310,436884902009823257),(311,8486322025807276703784),(317,123709487784071),(325,262471096758663081733174534164),(327,96768164659240),(329,3911146640624740147221),(330,17613609744134922034277388468646780950),(333,477434891244937247),(338,8707709969686982205492),(346,1013427578130325559),(347,12953460776),(350,6051022999119355945012),(352,11879456808),(355,68727664771117),(356,797227852612673577),(357,12819341489),(358,11879702568),(360,3911007016939650539545),(361,262463238002880242657853120534),(364,9298023787849275228215),(366,123159664394264),(370,1040383196808011798),(373,37783433282891796420665426),(382,35737282355232),(383,37782842869974101360107545),(385,15100747909),(390,106113879121960),(392,1139537164662259740),(393,4612145421877625921567),(401,8486322019207656554536),(408,100615246479400),(410,123615801299356177861386248),(411,12282388532),(412,12550823988),(413,12013690932),(423,16980435140),(424,129755525840936),(425,123709487784082),(426,1098981675118133300),(427,123153691795543),(428,1098976176620339252),(429,9002857882567748780084),(437,96768029425673),(439,47833118138393),(440,96218274398248),(443,126458132217880),(447,1013427578131185728),(451,7822284264151601283133),(453,8322211925),(454,1139508573870653492),(456,74357940935341591244529716),(459,134155922341997),(469,15435374622),(470,562985690569449504),(475,32038858784290777862602780),(476,307041168638452088749129302044),(477,307041168527758110209454997532),(478,1008906928287809577),(479,69520355453893686310903849),(481,1002760751408522934170427637764),(482,139100906020916),(483,16980435108),(485,106115556941876),(486,1139533865390080096),(490,7181353025),(492,139100905775156),(494,5756068777312087449624),(496,106115557081140),(500,562985691508899871),(502,9298167925025503092800),(503,9298167936027263213632),(513,9298113859840010592280),(516,1108009217821343894),(519,139100905914420),(521,2150098845114873774626535595196422),(526,1013427574103777304),(528,1040453574142902404),(538,8302003221452083880068),(539,118210855846020),(543,16376455373),(546,126458199507046),(549,135255434215631),(553,1035951623716372582),(555,117661971939383),(557,139103657705574),(576,139103656788055),(588,117659959001142),(591,1035896090861764662),(600,8485979711548498133057),(609,140754468438203),(623,55011880739619910873260086),(635,16980435149),(667,74357940935342691024519315),(680,34088551882774),(695,68725987008559),(699,563017030140936269),(702,9076807008792956420246),(706,53332153114644),(741,292766964349378577),(764,130857387475110),(776,562985691240636457),(807,123314344747336099095494722),(826,1139514613868953628),(838,9334917227613350330392),(848,53332488216605),(861,51682885427219),(879,2007092),(887,68726725025851),(898,138552828133500),(912,59928014585860),(914,1098968478964416563),(923,30239120154649),(925,1787965337157812228),(936,127008022667411),(943,30240126918697),(953,32040113270980228684161049),(957,1783483730447679532),(959,1819512527466643500),(966,139103321694260),(969,1013427578130890780),(974,104465886683271),(975,1139528367697559616),(976,2535563669436859294874308742217753),(984,14610298737421724516418),(985,391843405828882440),(996,2150173131189928875084353894891550),(1027,105562780213273),(1029,1153060604707446836),(1041,103363288014900),(1060,292764215905853460),(1069,2535563669437339004807910449528836),(1082,124807187562548),(1084,563017029335531597),(1087,124805576818740),(1089,15503909071),(1095,127008693756039),(1100,1139516820879081524),(1124,97867072053300),(1127,604171564736004140367616573464),(1128,100615582687284),(1131,67077591801911),(1144,15100608645),(1150,5608481308422950846488),(1155,6715299443305790054424),(1165,35738154696735),(1170,7382507579),(1179,1098981673708707892),(1187,8389378110),(1188,68725785419807),(1200,391843407506776071),(1211,130306355986516),(1224,15503564852),(1225,8389509182),(1228,68725785501751),(1236,35737819283488),(1240,140754468700348),(1241,262470492037476332793191841836),(1250,138004212793406),(1269,6510305342),(1271,16980492513),(1292,35738154885152),(1297,720660063086346385),(1305,35737819299878),(1309,53332153090118),(1322,34088551882790),(1328,8389492828),(1336,9003029011654390005852),(1349,53332153065504),(1357,436895897662758932),(1364,463901000940642329),(1365,864776896871931929),(1366,9335151509363181977757),(1373,247720521641435143),(1375,53332488675360),(1397,14647097636781151133702),(1400,562997787881611284),(1403,1040384846075510839),(1404,562996688168656916),(1410,436884901674221593),(1419,68725315657759),(1423,14905446628855839596585),(1447,140753462108336),(1463,68725315739679),(1474,9298194926832661831741),(1481,138553901154345),(1490,7382458423),(1491,53330005188633),(1492,119989023840504593755922457),(1493,2287643990609495269397),(1496,34088551653395),(1501,53332421550112),(1513,3691388975),(1518,279253416822431769),(1535,382828510462550021),(1537,14942245541958624911366),(1542,6308716599),(1543,6308765755),(1546,67076719501344),(1547,68723839295520),(1549,108312969494662),(1550,53332488224799),(1559,67076719501374),(1562,292768063391260689),(1572,12684599388),(1587,14942340134597927993410),(1588,14610298741271156064322),(1589,563003286044188704),(1598,127008492937366),(1602,13288743047),(1621,436900846606229533),(1640,1008926177124515936),(1658,140752589668512),(1669,118211258417287),(1675,68725986992195),(1703,15973802199),(1716,9335178535360133562461),(1725,16980394148),(1727,563003285574262839),(1730,16980385968),(1737,563003285440143392),(1738,981897982155882520),(1760,1648378493358686257),(1765,68726725238869),(1770,68726859505751),(1784,9445795941709147390145),(1806,35737349382169),(1814,105007723020320),(1821,16912310364),(1851,139103322210468),(1856,127008761110663),(1877,16979255351),(1879,563017027993190445),(1883,562985691240595485),(1890,382841706145816605),(1921,436896998315450393),(1937,1679524),(1966,15503843494),(1987,1008859098928291895),(1991,126454038077464)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2611605 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x21c08a87510039 0x14e00186530002 0x24840158ec50621 0x21c08a875111ce) (w 0xc3298001023e 0x146028802500a6 0x18604387510229 0x14c00e804f0179)) (q (w 0x400180250ca6 0x1b611380bc809f 0xac04d884910a5 0xae001865311ce) (w 0xac036c06100d9 0x94000804f0c02 0x72012c05101be 0x15f200ec0030ca6))) (q (q (w 0x11c463e848d09d6 0x7600f8053003a 0x8fa005c00b1a15 0xc204800b00da) (w 0x74000815b0dce 0x94000815b0dce 0x6dc01688da8017 0x194c47c800110ca)) (q (w 0x2c001807511ee 0x15f427a8d4e8017 0x1b8c00981590842 0xefc490401388e2) (w 0x239c438837707fe 0xc329800102d6 0x184026401d8016 0x1d442388013022a)))) (q (q (q (w 0x76000801d0027 0x8c6f8888f00d9 0x15c39885170bee 0x70c490401f841e) (w 0x10424f88711266 0x741af8093036e 0x5ac0068653003e 0x10342a980030002)) (q (w 0x7601b800b8016 0x7e00580350001 0x4106892d00e5 0x154415d824c8047) (w 0x5f422c824914aa 0xd3c1e3814507fe 0x5ac006891d003a 0x194c22280710002))) (q (q (w 0xc00580930e0a 0x3dc15d83b8803b 0x104c22c8249000a 0x1aec60682e507e2) (w 0x2bdc4b0834f078e 0x343af801d0bba 0x1114038800102d6 0x24c38280030ca6)) (q (w 0x3612002c32b0016 0x83418183c70592 0x1c142228499000a 0xc329800b0002) (w 0x8448e40058126 0x40b5800d125a 0x860058093003b 0x51c3bd8aeb10d5))))) (q (q (q (q (w 0xcac4b086bb181a 0x2c5c065875f0bba 0x5ac0068357011e 0x24c00186010002) (w 0x8600280210016 0x6243088031005d 0x40028021041a 0x1604980030016)) (q (w 0x1403c80230f3d 0x8600580930c02 0xcfc37a85370e35 0x92460d8127059e) (w 0xd3c1e3844b08b2 0x13dc36b838b12ee 0x3a0437280930e0a 0x2c22280050c52))) (q (q (w 0x7a011c0030ca6 0x2c38280230042 0x24c00e801f8126 0x714435401d8016) (w 0x156c29382451516 0x19fc32384611476 0x18a437289470aee 0x1bac2ee856f1baa)) (q (w 0x40b5800d1242 0xc00f80050ca6 0x2982010c01d0126 0x28406180fd0e42) (w 0x7401085950b0a 0x34189401d803e 0x7c0c8837f02d6 0x400e820d000a)))) (q (q (q (w 0xc329800b0126 0x192001c00b10da 0x6441bf8003001e 0x400f801d041a) (w 0x6002800b0126 0x160d380038722 0x2c141f8829504d9 0x39da005c1f9027a)) (q (w 0x130a00ec001037e 0x6c200fc001078a 0x21d431740218002 0x1c92011c3990cd2) (w 0x92c3d9836701be 0xadc0d9828f00d2 0x409e81bf0dbe 0xae25c8264804b))) (q (q (w 0xa3c02482cb0f39 0x35a4152402d84be 0x2982018c0010dbe 0xde0d48035857a) (w 0x40c4168a9b11f9 0x114166805b022a 0x112420783c501be 0x35ec1a8887510fe)) (q (w 0x40df805d0cda 0x321410b81d0808b 0x24403380490646 0x408781bf04c6) (w 0x45404283228093 0x18042068048809b 0x298401181a8809f 0x1b7c027882d0806)))))) (q (q (q (q (q (w 0x11408581bf00ba 0xda011c0010042 0x194c00840378002 0x8c00386010026) (w 0x4400380948023 0x44003803e8023 0x401e80488023 0x402c868c8047)) (q (w 0x2064350881a807f 0x6cc03f88cf0796 0x8c2018827056e 0x180402e86df007e) (w 0x62a011c001037e 0x23cc1f78035806a 0x4375860100ba 0x8e0118020807f))) (q (q (w 0x4c022c65311f1 0x1260008601007a 0x10fc6ca86890009 0x18a437188831a9e) (w 0x90c7c780010dbe 0x29841cc8669054a 0x12441684030316 0x402e810b0dd6)) (q (w 0x12402c8826809f 0x8e0118001009e 0x8c000805f105d 0xdc420740118022) (w 0x35ec026887500f6 0x6fc36f81e5078e 0x35fc26f40238002 0x43c011810b0bba)))) (q (q (q (w 0x1202024c0010022 0x1c141f8865315ee 0x13e02e85531afe 0x1484375802705d5) (w 0x238424c811702e2 0x1242a9805d009e 0x9e00889070022 0x154c3cf81bf007d)) (q (w 0x17401e88f30716 0x11241cb403f8002 0x14ec53088f90093 0x148436f803f0ca6) (w 0x180447983ed0716 0x1742a9803d0f3e 0xf7455f403f8002 0x6cc03f88cf0796))) (q (q (w 0x1b7c0df82b7061a 0x1744168595104e 0x124419404f8002 0x13c329853b14c2) (w 0xec2ca85210dbe 0xfc000805d105a 0xc2008c0270022 0x19b46bd83d90d92)) (q (w 0x2a013c001037e 0x692005cf031246 0x2c47088e90526 0x1400c400b800e) (w 0x166a7843f0d12 0x2e941288c151b81 0x105c58f82690702 0x7e41f883d51352))))) (q (q (q (q (w 0x23a4019403b8fda 0x1745d3886a8067 0xcd40378308807f 0x319c327873b0f0a) (w 0xe046068c1518d2 0xafc2ca85930776 0x1e1418440498002 0x178414580b11806)) (q (w 0x4e402486070c16 0x2ec43b98bd3057e 0x26a45dd82d3082e 0xfc0fc83f107aa) (w 0x2ffc1e1803a8093 0x7e401f80491576 0x174003800b0066 0x175c015400b8022))) (q (q (w 0xae60a86070c16 0x21dc02c8027108d 0x2c01f85950b2e 0xd2019c0010022) (w 0x211a01ac0010dd6 0x16401388fb0ee6 0x6fc019803510ee 0x2e9c003800b007e)) (q (w 0x21da019c0010022 0xee2ca8035974e 0x19d44d8872d10c9 0x2e9c2c385970076) (w 0x4008800b007e 0xd601a80108077 0x21e42a186b31755 0x27ac6178265097a)))) (q (q (q (w 0xb1c53083b70056 0x1dcc01a86eb0316 0x44003803f1c76 0x11201ac0010076) (w 0x1dcc33a884702ce 0xfc11788fb11ea 0xcc00880070016 0xd402c8001006a)) (q (w 0x208c08a40118002 0xce00083cb126e 0x1c47681c310c5 0x17400888e111d2) (w 0x2c00888db00b2 0x21d4538400b8002 0x6cc03f80328023 0x40df86df056e))) (q (q (w 0x436f80108067 0xd600080588023 0x43a008c3990021 0x402e882d0ca6) (w 0xb042e5880c8077 0x1ec1c381b305f6 0x8c0f2804d0216 0x23cc31c86df037e)) (q (w 0xec426882d007a 0xee329800100ba 0x7c0d3868913dd 0x44c8810b0e56) (w 0x654032891c807f 0x23cc01d8921007e 0x174416891f007a 0x5ea01dc0010016))))))) (q (q (q (q (q (q (w 0x1cac00e82350a0a 0x400580231062 0xfe00083548047 0xd6a024c00106b1) (w 0x4081404f8002 0x14e000833a80a3 0xcda02bc0010dbd 0x419c40598002)) (q (w 0x17e000824680b7 0x202a030c00107c1 0x420740658002 0x1a6000889880cf) (w 0x2322036c0010775 0x43c6406f8002 0x1ce00088d080e3 0xe3203ac00111f9))) (q (q (w 0x406a40778002 0x12e000804a80f3 0x18a03ec0010215 0x44c840638002) (w 0x21e0008106810b 0x462045c001043d 0x40b1408f8002 0x24e00081088123)) (q (w 0xf204ac001037d 0x401c403d8002 0x6e000801a8073 0x43a04bc00103c9) (w 0x404140998002 0x26e00083308107 0x57a04ec00102a5 0x4110409f8002)))) (q (q (q (w 0x600083bc8143 0x15c04b827b0099 0x8c01040a3812a 0x8e01d838b00fa) (w 0x14c0288077034d 0x27bc1a9801f05de 0x8a029c72b1b0a 0x16840d440238ca6)) (q (w 0x1e4a03bc09510a2 0x1dc051802115e2 0xfc024839901be 0x1ec0d9823d00b6) (w 0x15c04c8097009a 0x25431c800b00ba 0x10dc03f848c8093 0x6840478075010e))) (q (q (w 0xe640408416809b 0x1fdc0268091009e 0x25400485171e46 0x136005883100ae) (w 0x20641d781f11431 0x8c02483f1009a 0xbd45a7404d8076 0x1cc415b828f04de)) (q (w 0x18e40268827009f 0x8c0248831012a 0x20c420e800b0076 0x8c01d800b0092) (w 0xb6c0d340238ca6 0x4c16e40038006 0x8c00589331062 0x126029807c8027))))) (q (q (q (q (w 0x2140258689034d 0x1340248832809b 0x19b4395808d003e 0xd4a024c07d0716) (w 0x13602b8095012e 0x7fc4388c351025 0x204a029c15500a2 0x286418281d51446)) (q (w 0x14c4298b851d6e 0x6541a9805102aa 0x12402683f10df6 0x15401d80230026) (w 0x84009803d0046 0xf6009803b001e 0x642ce80031365 0x138c5308dcb0dde))) (q (q (w 0x3abc4cc86690cde 0xfc44c9867f0096 0x214314800700ae 0xe37188830dd6) (w 0x20cc0078195105d 0x4c011803b007a 0x6741cc80308027 0x9c6bd88510d92)) (q (w 0xfc4336891f012a 0x66005865300ba 0x2c00c803511ed 0x16742c787c88033) (w 0x235c04a84e3006e 0x1c17f86531332 0x24e4375891f126a 0x17400985530032)))) (q (q (q (w 0x4438140238016 0x25401988510b42 0x23dc329805d123e 0x6449c86eb0046) (w 0x23da008c00b0026 0x94375863b11ae 0x24a4382865301ba 0x247c0098011079a)) (q (w 0x12008c05d0016 0x220c042862900ae 0x2c00889330dc6 0x147c38928800b) (w 0x16005805d123e 0xfa008c07105b1 0x15c42c819d0732 0x4404a8f230122))) (q (q (w 0x8d2008c16b081a 0x1cac00e825b0126 0x154c28b83d50022 0x24a008c3f1012a) (w 0x7412d82350a0a 0x4a00cc0950e56 0xda008c0050022 0x264c32d82d10292)) (q (w 0x2c003805d04ce 0x16740c3401d87e2 0x154c00e80128047 0x69a008c011012a) (w 0x27bc6c2806505de 0x24fc00fc72b003e 0xeaa012c653032a 0x264c32d82d10006)))))) (q (q (q (q (q (w 0xfc4003805d04ce 0x4c0028011004a 0x46755808c8007 0x3d7423a80470229) (w 0x94a012c5f9138a 0xda4359816d10f2 0x10fc012824b1466 0x7ac3c9865308a6)) (q (w 0x7402f80950f42 0x115c007800b00ae 0x1c32d82ff0cfe 0x138c2e986eb1d5e) (w 0x4438289931332 0x4c002805d07e2 0xbd414740038006 0x4615b806b04de))) (q (q (w 0x2442d88070051 0x3bc359884710f2 0x23ec432813517ba 0x2ec400c88ff0dd6) (w 0x1cda00ec05d11e6 0x1a04432801d04aa 0xffc00c88ff1326 0x145c00888f910ca)) (q (w 0xc04a8007032a 0x23fa008c013000a 0x2aa443b401d803e 0x65400e8015127e) (w 0x8242e98cf4802b 0x1cc407788531292 0x248443888f9026a 0x540ca805d0ca6)))) (q (q (q (w 0x4c0088003000a 0x17415a802e8023 0xe00280030022 0x2094005804d11c9) (w 0x65406940058006 0xc47280050023 0xfa401140058016 0x218c403880507ee)) (q (w 0x1c0ca800911ce 0x1401b85a1108a 0x644768095081a 0x174470800b11ca) (w 0xfa40e440058006 0x1bac1fb81df1d5e 0x163298004800f 0x2394002819511cd))) (q (q (w 0x13a002c0030016 0x1bac2d08a710c52 0x6401988ed108a 0x1446d8057012a) (w 0xc470800b11ca 0x2c472801100ba 0xc02e81890006 0xb404540038016)) (q (w 0x20c04a805d105a 0x5a002c0030136 0x141c580210dce 0x16403e806704b2) (w 0x260018083012a 0x2e0338259002d 0x5cc0958e2d06e9 0x37c041839900b2))))) (q (q (q (q (w 0x46001801b0136 0x4e00480030dce 0x1c146bd86c30021 0x25402e80090026) (w 0x1cc04b81148013 0x46001809500ae 0x16840018c490105 0x26c04f801100ea)) (q (w 0x4e00480050006 0xb40088af900e9 0x1400980210a42 0x26c06f8083012a) (w 0x23c2002c0090006 0x2679184350112 0x106c17d836b02f1 0x37c0418399012a))) (q (q (w 0x14001801b0136 0x1bc0438114800b 0x4e001809b00b2 0xadc0308259051d) (w 0x25402e88f3002b 0x5e00280030106 0x164050800b11fd 0x140018083012a)) (q (w 0x1c1403488f48017 0x1741c5800b0dce 0x5c00280950006 0x168460e88648017) (w 0x2aac00b800b108e 0x284413801311ee 0x27c00880830dce 0x22005c0050006)))) (q (q (q (w 0xc04a800b0a2e 0x209c55581e88013 0x4c00a88f511ee 0x20c04a802d0022) (w 0x2400b80050006 0x17400a837e8017 0x140018083012a 0x194c002c00b0012)) (q (w 0x1e402e89210013 0x12c4499400b8006 0x154c020800d0012 0x26001807906be) (w 0x3649c89190535 0x17940be8cab00d9 0x334428486a28023 0x1a043d840138966))) (q (q (w 0x17ac55680131266 0x249460788510cfe 0x2ea40e4866d073a 0x3400889091022) (w 0x30d41cc82fb0602 0x15c1fb891b1c3a 0xbf41af85530082 0xc00d800b00f2)) (q (w 0xc0048039000a 0xc03c8b928013 0x10c6c2400d800a 0x34001807913de) (w 0xac53040098012 0x3668b86eb0b2a 0x4600280010005 0x345c6c98c6718d5)))))))) (q (q (q (w 0x305c17e877f0022 0x154c020801b075a 0x14001800b06be 0x20cc04e83528023) (w 0x1403c80570ca6 0x4420680030dce 0x24345d488708023 0xeb417e877b0ca6)) (q (w 0x2c0088c1700f2 0x154c02080050036 0x26004800306be 0x174382865308b5) (w 0x24001800500f2 0x245b780208023 0x10400340138022 0x14009800306be))) (q (q (w 0x561b7891c800f 0x4c00a8905000d 0x445b7805d0012 0x1c004886c800f) (w 0xeb40068000800f 0xe2c00280030036 0x2c00780070016 0x18c0014001800e)) (w 0xc0008079008a 0xa 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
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
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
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
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  intro h28 h44 h52 h58 h59 h60 h63 h64 h79 h92 h100 h108 h114 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
  have u127 := (R u63 Z3211 63)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2611605 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3900,(R u1 Z3 1),(R u1 Z3 1)⟩,Z815,(R u63 Z1573 63),Z2435⟩,⟨⟨Z178,Z3985,Z178,Z178⟩,(R u52 Z1008 52),(R u100 Z1848 100),(R u63 Z2823 63)⟩,⟨⟨Z486,Z4081,Z486,Z486⟩,Z1193,(R u100 Z2042 100),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R (R Z614 u92 92) u108 108),(R u21 Z1456 21),(R u101 Z2320 101),Z3525⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3922,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 (R u1 Z849 1) 21),Z1640,(R Z2486 u108 108)⟩,⟨⟨(R Z297 u69 69),Z4005,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u21 Z1049 21),(R u101 Z1890 101),(R u120 (R Z2907 u116 116) 120)⟩,⟨⟨Z506,Z4117,Z506,Z506⟩,(R u120 Z1226 120),(R u57 Z2067 57),(R u63 Z3231 63)⟩,⟨Z671,Z1506,Z2348,Z3633⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3943,(R u65 Z68 65),(R u65 Z68 65)⟩,Z926,(R u101 (R u65 Z1692 65) 101),Z2610⟩,⟨⟨Z402,Z4029,Z402,Z402⟩,(R u21 Z1080 21),(R u37 Z1915 37),(R u121 Z2935 121)⟩,⟨⟨Z525,Z4158,Z525,Z525⟩,Z1288,(R (R Z2142 u58 58) u170 170),Z3325⟩,⟨Z725,Z1530,Z2371,Z3745⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3964 u79 79),(R u65 Z126 65),(R u65 Z126 65)⟩,Z971,Z1765,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z460,Z4054,Z460,Z460⟩,(R u21 Z1132 21),(R u37 Z1970 37),(R u121 Z2982 121)⟩,⟨(R Z559 u79 79),Z1353,(R Z2217 u108 108),Z3430⟩,⟨Z784,Z1550,(R u63 Z2390 63),Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3904,(R u1 Z10 1),(R u1 Z10 1)⟩,Z819,(R (R Z1603 u79 79) u127 127),(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨(R u100 Z183 100),Z3989,(R u100 Z183 100),(R u100 Z183 100)⟩,Z1021,(R (R u100 Z1867 100) u116 116),(R u120 Z2839 120)⟩,⟨⟨Z492,Z4085,Z492,Z492⟩,(R Z1205 u56 56),(R u120 Z2047 120),Z3192⟩,⟨Z618,(R u85 Z1478 85),Z2330,Z3560⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3926,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 (R u65 Z875 65) 85),Z1647,(R u121 (R u114 Z2516 114) 121)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4013,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u85 Z1060 85),(R u101 Z1895 101),(R u120 (R Z2911 u116 116) 120)⟩,⟨⟨Z511,Z4124,Z511,Z511⟩,Z1235,(R u57 Z2080 57),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩,⟨(R Z692 u142 142),Z1513,Z2354,Z3645⟩⟩,⟨⟨⟨Z87,Z3947,Z87,Z87⟩,Z930,Z1712,(R Z2642 u116 116)⟩,⟨⟨(R u1 Z408 1),Z4036,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1103 85),(R u101 Z1936 101),(R u121 Z2939 121)⟩,⟨Z531,(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2165 u108 108),Z3351⟩,⟨Z734,Z1537,Z2375,Z3752⟩⟩,⟨⟨⟨Z141,(R Z3968 u79 79),Z141,Z141⟩,Z982,(R Z1788 u36 36),Z2753⟩,⟨⟨Z469,Z4059,Z469,Z469⟩,(R u21 Z1144 21),(R u101 Z1985 101),Z3105⟩,⟨(R Z564 u79 79),(R (R (R Z1366 u28 28) u59 59) u155 155),(R Z2221 u108 108),Z3473⟩,⟨Z788,Z1556,Z2395,Z3822⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3909,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z823,Z1609,Z2470⟩,⟨⟨(R u100 Z187 100),Z3995,(R u100 Z187 100),(R u100 Z187 100)⟩,(R Z1038 u116 116),(R u37 Z1874 37),(R u120 Z2887 120)⟩,⟨⟨Z498,Z4091,Z498,Z498⟩,(R u120 Z1217 120),(R u120 Z2051 120),Z3204⟩,⟨Z651,(R u85 Z1488 85),Z2339,Z3602⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3931,(R u1 Z43 1),(R u1 Z43 1)⟩,Z900,Z1656,(R (R u114 Z2590 114) u116 116)⟩,⟨⟨Z372,Z4019,Z372,Z372⟩,(R u85 Z1066 85),(R u101 (R Z1904 u69 69) 101),(R u57 Z2927 57)⟩,⟨⟨Z516,Z4131,Z516,Z516⟩,(R u57 Z1248 57),(R u121 Z2100 121),(R u120 Z3310 120)⟩,⟨Z701,Z1517,Z2361,Z3665⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3952,(R u1 Z92 1),(R u1 Z92 1)⟩,Z945,(R u114 (R u100 Z1750 100) 114),Z2646⟩,⟨⟨(R u65 Z437 65),Z4041,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1108 85),(R u101 Z1941 101),(R u121 Z2943 121)⟩,⟨Z538,Z1334,(R Z2169 u108 108),Z3415⟩,⟨(R Z747 u143 143),Z1541,Z2380,Z3769⟩⟩,⟨⟨⟨Z155,(R Z3974 u79 79),Z155,Z155⟩,Z989,(R u100 Z1799 100),(R u120 (R u114 Z2792 114) 120)⟩,⟨⟨Z473,Z4066,Z473,Z473⟩,(R u85 Z1166 85),(R u101 Z1996 101),(R u63 (R u57 Z3117 57) 63)⟩,⟨(R (R Z586 u28 28) u140 140),(R Z1388 u92 92),(R u37 Z2287 37),Z3496⟩,⟨Z792,(R u63 Z1560 63),(R u63 Z2402 63),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3918,(R u65 Z23 65),(R u65 Z23 65)⟩,Z830,(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2482 u108 108)⟩,⟨⟨Z287,Z3999,Z287,Z287⟩,(R u21 Z1044 21),(R u37 Z1882 37),(R u120 Z2899 120)⟩,⟨⟨Z502,Z4099,Z502,Z502⟩,Z1222,(R u100 Z2055 100),Z3208⟩,⟨(R (R Z666 u69 69) u79 79),Z1500,Z2343,Z3611⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3938,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u114 Z922 114),(R u37 (R u1 Z1666 1) 37),Z2594⟩,⟨⟨Z395,Z4024,Z395,Z395⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1908 37),(R u121 Z2931 121)⟩,⟨⟨Z520,Z4139,Z520,Z520⟩,(R u121 Z1268 121),Z2117,Z3319⟩,⟨Z719,Z1524,Z2367,Z3689⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3959,(R u65 Z116 65),(R u65 Z116 65)⟩,Z967,(R u114 (R u100 Z1754 100) 114),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R u65 Z447 65),Z4048,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1128,(R u37 Z1960 37),(R u121 Z2978 121)⟩,⟨Z547,(R Z1338 u92 92),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3424⟩,⟨Z780,Z1545,Z2386,Z3794⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3981,(R u100 Z174 100),(R u100 Z174 100)⟩,Z995,Z1809,(R u114 Z2796 114)⟩,⟨⟨Z477,Z4072,Z477,Z477⟩,(R u85 Z1170 85),Z2011,(R u121 Z3150 121)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R Z1392 u92 92),(R u101 Z2310 101),Z3519⟩,⟨Z796,(R u63 Z1566 63),(R (R Z2431 u79 79) u127 127),Z3896⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3901,(R u1 Z5 1),(R u1 Z5 1)⟩,Z816,Z1574,Z2439⟩,⟨⟨(R u100 Z180 100),Z3986,(R u100 Z180 100),(R u100 Z180 100)⟩,(R (R Z1010 u28 28) u148 148),(R u100 Z1857 100),(R u63 Z2824 63)⟩,⟨⟨Z488,Z4082,Z488,Z488⟩,Z1196,(R u120 (R u100 Z2043 100) 120),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R (R Z615 u92 92) u108 108),(R u21 Z1458 21),(R u101 Z2322 101),Z3545⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3923,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 (R u65 Z862 65) 85),Z1641,(R Z2487 u108 108)⟩,⟨⟨(R Z298 u69 69),Z4006,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1050 21),(R u101 Z1891 101),(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨Z507,Z4118,Z507,Z507⟩,(R u120 Z1227 120),(R u57 Z2070 57),(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191)⟩,⟨Z683,Z1507,Z2349,Z3635⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3944,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u114 Z927 114),(R u101 (R u65 Z1698 65) 101),Z2613⟩,⟨⟨Z403,Z4032,Z403,Z403⟩,(R u21 Z1081 21),(R u101 Z1932 101),(R u121 Z2936 121)⟩,⟨⟨Z528,Z4159,Z528,Z528⟩,Z1305,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3326⟩,⟨Z727,Z1532,Z2372,Z3746⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3965 u79 79),(R u65 Z128 65),(R u65 Z128 65)⟩,Z972,Z1782,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z462,Z4055,Z462,Z462⟩,(R u21 Z1133 21),(R u37 Z1972 37),(R u121 Z3039 121)⟩,⟨(R Z560 u79 79),(R (R (R Z1363 u28 28) u59 59) u155 155),(R Z2218 u108 108),Z3445⟩,⟨Z785,Z1551,Z2391,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3905,(R u1 Z11 1),(R u1 Z11 1)⟩,Z820,(R (R Z1605 u79 79) u127 127),(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨Z184,Z3990,Z184,Z184⟩,Z1027,(R (R (R u100 Z1868 100) u108 108) u116 116),(R u120 Z2842 120)⟩,⟨⟨Z495,Z4086,Z495,Z495⟩,Z1213,(R u100 Z2048 100),Z3194⟩,⟨(R Z639 u5 5),(R u85 Z1481 85),Z2332,Z3561⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3927,(R u1 Z38 1),(R u1 Z38 1)⟩,Z883,(R Z1653 u92 92),(R u114 Z2573 114)⟩,⟨⟨Z359,Z4014,Z359,Z359⟩,(R u85 Z1062 85),(R u101 Z1896 101),(R u57 Z2924 57)⟩,⟨⟨Z512,Z4126,Z512,Z512⟩,(R u57 Z1239 57),Z2086,(R u120 Z3304 120)⟩,⟨(R Z693 u142 142),Z1514,Z2356,Z3651⟩⟩,⟨⟨⟨Z88,Z3948,Z88,Z88⟩,Z936,Z1730,(R Z2643 u116 116)⟩,⟨⟨(R u1 Z414 1),Z4037,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u85 Z1104 85),(R u101 Z1937 101),(R u121 Z2940 121)⟩,⟨Z532,(R (R Z1313 u58 58) u154 154),(R Z2166 u108 108),Z3375⟩,⟨Z742,Z1538,Z2376,Z3755⟩⟩,⟨⟨⟨Z146,(R Z3970 u79 79),Z146,Z146⟩,Z983,(R u100 Z1796 100),(R (R Z2776 u50 50) u56 56)⟩,⟨⟨Z470,Z4060,Z470,Z470⟩,(R u85 Z1156 85),(R u101 Z1986 101),(R u63 (R u57 Z3106 57) 63)⟩,⟨Z565,Z1379,Z2222,Z3488⟩,⟨Z789,(R u63 Z1557 63),(R u63 Z2398 63),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3911,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z824 u79 79),(R (R Z1627 u28 28) u160 160),Z2471⟩,⟨⟨Z188,Z3996,Z188,Z188⟩,(R (R Z1039 u92 92) u116 116),(R u37 Z1875 37),(R u120 Z2888 120)⟩,⟨⟨Z499,Z4092,Z499,Z499⟩,(R u120 Z1218 120),Z2052,Z3205⟩,⟨Z654,(R u85 Z1490 85),Z2340,Z3603⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3933,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z906 u50 50),(R Z1657 u92 92),(R (R u114 Z2591 114) u116 116)⟩,⟨⟨(R Z375 u136 136),Z4020,(R Z375 u136 136),(R Z375 u136 136)⟩,(R u85 Z1068 85),Z1905,(R u57 Z2928 57)⟩,⟨⟨Z517,Z4134,Z517,Z517⟩,(R u57 Z1251 57),(R u121 Z2102 121),(R (R Z3313 u124 124) u127 127)⟩,⟨Z706,Z1518,Z2362,Z3666⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3954,(R u1 Z102 1),(R u1 Z102 1)⟩,Z954,(R u100 Z1751 100),(R u60 (R u52 Z2656 52) 60)⟩,⟨⟨(R u65 Z440 65),Z4043,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u85 Z1109 85),Z1957,(R u121 Z2944 121)⟩,⟨Z541,(R Z1335 u92 92),Z2170,Z3418⟩,⟨(R Z748 u143 143),Z1542,Z2382,Z3773⟩⟩,⟨⟨⟨Z158,(R Z3975 u79 79),Z158,Z158⟩,Z990,(R u100 Z1800 100),(R u120 Z2793 120)⟩,⟨⟨Z474,Z4068,Z474,Z474⟩,(R u85 Z1167 85),(R u101 Z1997 101),(R u63 (R u57 Z3118 57) 63)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R Z1389 u92 92),(R Z2299 u173 173),Z3500⟩,⟨Z793,Z1561,Z2404,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3919 u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 (R u1 Z836 1) 21),(R (R (R Z1632 u28 28) u64 64) u160 160),(R Z2483 u108 108)⟩,⟨⟨Z288,Z4000,Z288,Z288⟩,(R u21 Z1045 21),(R u37 Z1885 37),(R u120 Z2900 120)⟩,⟨⟨Z503,Z4100,Z503,Z503⟩,(R u120 Z1223 120),(R u120 (R u100 Z2056 100) 120),Z3209⟩,⟨(R (R Z668 u69 69) u79 79),Z1501,Z2345,Z3612⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3940 u79 79),(R u65 Z64 65),(R u65 Z64 65)⟩,Z923,(R u37 (R u1 Z1672 1) 37),(R u52 Z2600 52)⟩,⟨⟨Z396,Z4025,Z396,Z396⟩,Z1076,(R u37 Z1910 37),(R u121 Z2932 121)⟩,⟨⟨Z521,Z4148,Z521,Z521⟩,(R u121 Z1271 121),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3321⟩,⟨Z720,Z1525,Z2368,Z3701⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3961 u79 79),(R u65 Z117 65),(R u65 Z117 65)⟩,Z968,(R u114 Z1755 114),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u65 Z449 65),Z4050,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1129,(R u37 Z1961 37),(R u121 Z2979 121)⟩,⟨Z548,Z1339,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3425⟩,⟨Z781,Z1546,Z2387,Z3795⟩⟩,⟨⟨⟨Z175,Z3982,Z175,Z175⟩,(R u52 Z996 52),Z1811,(R u114 Z2797 114)⟩,⟨⟨Z478,Z4073,Z478,Z478⟩,Z1182,Z2020,Z3158⟩,⟨Z596,Z1393,(R u101 Z2311 101),Z3521⟩,⟨Z797,(R u63 Z1569 63),(R (R Z2432 u79 79) u127 127),(R Z3897 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3902,(R u1 Z6 1),(R u1 Z6 1)⟩,Z817,Z1580,(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨Z181,Z3987,Z181,Z181⟩,Z1016,(R (R (R u100 Z1865 100) u108 108) u116 116),(R Z2829 u56 56)⟩,⟨⟨Z489,Z4083,Z489,Z489⟩,Z1199,(R u120 Z2045 120),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R (R Z616 u92 92) u108 108),(R Z1470 u157 157),Z2325,Z3550⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3924,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 (R u65 Z868 65) 85),Z1642,Z2488⟩,⟨⟨Z300,Z4007,Z300,Z300⟩,(R u21 Z1053 21),(R u101 Z1892 101),(R u120 Z2909 120)⟩,⟨⟨Z508,Z4119,Z508,Z508⟩,(R u120 Z1228 120),(R u57 Z2074 57),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191)⟩,⟨Z684,Z1511,Z2351,Z3639⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3945,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u114 Z928 114),(R u101 (R u65 Z1703 65) 101),(R (R Z2620 u59 59) u179 179)⟩,⟨⟨Z404,Z4034,Z404,Z404⟩,(R u21 Z1083 21),(R u101 Z1933 101),(R u121 Z2937 121)⟩,⟨Z529,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2161,Z3327⟩,⟨Z730,Z1533,Z2373,Z3747⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3966 u79 79),(R u65 Z129 65),(R u65 Z129 65)⟩,Z979,Z1783,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z463,Z4056,Z463,Z463⟩,(R u21 Z1140 21),(R u37 Z1973 37),(R u121 Z3040 121)⟩,⟨(R Z561 u79 79),(R (R (R Z1364 u28 28) u59 59) u155 155),(R Z2219 u108 108),Z3446⟩,⟨Z786,Z1553,(R u63 Z2392 63),Z3820⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3907,(R u1 Z15 1),(R u1 Z15 1)⟩,Z821,Z1606,Z2463⟩,⟨⟨(R u100 Z185 100),Z3991,(R u100 Z185 100),(R u100 Z185 100)⟩,(R Z1036 u92 92),(R (R (R u100 Z1869 100) u108 108) u116 116),Z2851⟩,⟨⟨Z496,Z4089,Z496,Z496⟩,(R u120 Z1215 120),(R u120 (R u100 Z2049 100) 120),Z3199⟩,⟨(R Z640 u5 5),(R u85 Z1482 85),Z2333,Z3598⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3929,(R u1 Z39 1),(R u1 Z39 1)⟩,Z894,(R Z1654 u92 92),(R (R u114 Z2588 114) u116 116)⟩,⟨⟨Z363,Z4017,Z363,Z363⟩,(R u85 Z1064 85),(R u101 Z1898 101),(R u57 Z2925 57)⟩,⟨⟨Z513,Z4127,Z513,Z513⟩,(R u57 Z1242 57),(R u121 Z2093 121),(R u120 Z3305 120)⟩,⟨Z699,Z1515,Z2358,Z3661⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3950,(R u1 Z90 1),(R u1 Z90 1)⟩,Z941,(R (R Z1735 u36 36) u50 50),(R Z2644 u116 116)⟩,⟨⟨(R u1 Z421 1),Z4039,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u85 Z1106 85),(R u101 Z1938 101),(R u121 Z2941 121)⟩,⟨Z533,(R (R (R Z1314 u28 28) u58 58) u154 154),(R Z2167 u108 108),Z3384⟩,⟨Z743,Z1539,Z2377,Z3756⟩⟩,⟨⟨⟨Z149,(R Z3971 u79 79),Z149,Z149⟩,Z985,(R u100 Z1797 100),(R u120 (R u114 Z2790 114) 120)⟩,⟨⟨Z471,Z4063,Z471,Z471⟩,(R u85 Z1157 85),(R u101 Z1987 101),(R u57 Z3111 57)⟩,⟨Z566,Z1384,Z2276,Z3491⟩,⟨Z790,Z1558,(R u63 Z2399 63),Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3913,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z825 u79 79),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2476⟩,⟨⟨(R Z270 u5 5),Z3997,(R Z270 u5 5),(R Z270 u5 5)⟩,(R (R Z1040 u92 92) u116 116),(R u37 Z1878 37),(R u120 Z2894 120)⟩,⟨⟨Z500,Z4093,Z500,Z500⟩,Z1219,(R u120 Z2053 120),Z3206⟩,⟨Z663,(R u85 Z1493 85),Z2341,Z3606⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3934,(R u1 Z45 1),(R u1 Z45 1)⟩,Z920,(R Z1658 u92 92),(R u114 Z2592 114)⟩,⟨⟨(R Z376 u136 136),Z4021,(R Z376 u136 136),(R Z376 u136 136)⟩,(R u85 Z1069 85),(R u37 Z1906 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z518,Z4135,Z518,Z518⟩,Z1256,(R u121 Z2106 121),Z3317⟩,⟨Z712,Z1519,Z2365,Z3668⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3955,(R u1 Z103 1),(R u1 Z103 1)⟩,Z956,(R u114 (R u100 Z1752 100) 114),(R (R u52 (R (R Z2670 u36 36) u50 50) 52) u56 56)⟩,⟨⟨(R u65 Z441 65),Z4044,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u85 Z1111 85),Z1958,(R u121 Z2945 121)⟩,⟨Z542,(R Z1336 u92 92),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3420⟩,⟨Z777,Z1543,Z2383,Z3774⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z3976 u79 79),(R Z164 u36 36),(R Z164 u36 36)⟩,Z992,(R u100 Z1801 100),(R u120 Z2794 120)⟩,⟨⟨Z475,Z4069,Z475,Z475⟩,(R u85 Z1168 85),(R u101 Z1998 101),(R u121 Z3137 121)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R Z1390 u92 92),(R u101 Z2304 101),Z3505⟩,⟨Z794,(R u63 Z1562 63),Z2409,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3920,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 (R u1 Z842 1) 21),Z1634,(R Z2484 u108 108)⟩,⟨⟨Z291,Z4003,Z291,Z291⟩,(R u21 Z1046 21),(R u37 (R Z1888 u5 5) 37),(R u120 Z2901 120)⟩,⟨⟨Z504,Z4114,Z504,Z504⟩,(R u120 Z1224 120),(R u120 Z2057 120),Z3210⟩,⟨(R Z669 u69 69),Z1503,Z2346,Z3613⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3941,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u114 Z924 114),(R u37 (R u1 Z1677 1) 37),(R u52 Z2601 52)⟩,⟨⟨Z399,Z4027,Z399,Z399⟩,(R u21 Z1077 21),(R u37 Z1911 37),(R u121 Z2933 121)⟩,⟨⟨Z522,Z4149,Z522,Z522⟩,(R u121 Z1274 121),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3322⟩,⟨Z722,Z1527,Z2369,Z3703⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3962 u79 79),(R u65 Z118 65),(R u65 Z118 65)⟩,Z969,(R u114 Z1757 114),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z455,Z4051,Z455,Z455⟩,(R u21 Z1130 21),(R u37 Z1962 37),(R u121 (R u114 Z2980 114) 121)⟩,⟨Z554,(R Z1340 u92 92),Z2211,Z3427⟩,⟨Z782,Z1547,(R u63 Z2388 63),Z3800⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3983,(R u100 Z176 100),(R u100 Z176 100)⟩,Z1001,Z1817,Z2799⟩,⟨⟨Z479,Z4074,Z479,Z479⟩,Z1187,Z2026,Z3178⟩,⟨(R Z612 u92 92),(R u21 Z1449 21),(R u101 Z2313 101),Z3522⟩,⟨Z801,(R u63 Z1571 63),(R (R Z2433 u79 79) u127 127),Z3898⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3903,(R u1 Z7 1),(R u1 Z7 1)⟩,Z818,Z1584,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨(R u100 Z182 100),Z3988,(R u100 Z182 100),(R u100 Z182 100)⟩,Z1018,(R (R u100 Z1866 100) u108 108),(R u120 Z2838 120)⟩,⟨⟨Z491,Z4084,Z491,Z491⟩,(R Z1204 u56 56),Z2046,Z3187⟩,⟨(R (R Z617 u92 92) u108 108),(R u85 Z1475 85),Z2329,Z3559⟩⟩,⟨⟨⟨Z35,Z3925,Z35,Z35⟩,(R u85 (R u65 Z873 65) 85),Z1646,(R Z2511 u50 50)⟩,⟨⟨(R Z323 u5 5),Z4008,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1894 101),(R u120 (R Z2910 u116 116) 120)⟩,⟨⟨Z510,Z4122,Z510,Z510⟩,Z1229,(R u57 Z2076 57),(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191)⟩,⟨Z690,Z1512,Z2353,Z3641⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3946,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u114 Z929 114),(R u101 (R u65 Z1704 65) 101),(R Z2641 u116 116)⟩,⟨⟨Z405,Z4035,Z405,Z405⟩,(R u21 Z1085 21),(R u101 Z1934 101),(R u121 Z2938 121)⟩,⟨Z530,(R (R (R Z1311 u28 28) u58 58) u154 154),(R Z2164 u108 108),Z3328⟩,⟨Z731,Z1536,Z2374,Z3749⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3967 u79 79),(R u65 Z130 65),(R u65 Z130 65)⟩,Z980,Z1785,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z465,Z4058,Z465,Z465⟩,(R u21 Z1142 21),(R u37 Z1974 37),(R u121 Z3041 121)⟩,⟨(R Z563 u79 79),(R (R (R Z1365 u28 28) u59 59) u155 155),(R Z2220 u108 108),Z3447⟩,⟨Z787,Z1554,(R u63 Z2394 63),Z3821⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3908,(R u1 Z16 1),(R u1 Z16 1)⟩,Z822,Z1608,Z2465⟩,⟨⟨(R u100 Z186 100),Z3992,(R u100 Z186 100),(R u100 Z186 100)⟩,(R (R Z1037 u92 92) u116 116),(R (R (R u100 Z1870 100) u108 108) u116 116),(R Z2858 u127 127)⟩,⟨⟨Z497,Z4090,Z497,Z497⟩,Z1216,(R u100 Z2050 100),Z3200⟩,⟨(R Z643 u5 5),(R u85 Z1487 85),Z2335,Z3601⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3930,(R u1 Z41 1),(R u1 Z41 1)⟩,Z897,(R Z1655 u92 92),(R (R u114 Z2589 114) u116 116)⟩,⟨⟨Z366,Z4018,Z366,Z366⟩,(R u85 Z1065 85),(R u101 Z1901 101),(R u57 Z2926 57)⟩,⟨⟨Z515,Z4128,Z515,Z515⟩,(R u57 Z1245 57),(R u121 Z2096 121),Z3306⟩,⟨Z700,Z1516,Z2359,Z3663⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3951,(R u1 Z91 1),(R u1 Z91 1)⟩,Z944,(R u100 Z1749 100),(R Z2645 u116 116)⟩,⟨⟨(R u65 Z434 65),Z4040,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1107 85),(R u101 Z1939 101),(R u121 Z2942 121)⟩,⟨Z534,Z1331,Z2168,Z3412⟩,⟨(R Z745 u143 143),Z1540,Z2379,Z3767⟩⟩,⟨⟨⟨Z152,(R Z3972 u79 79),Z152,Z152⟩,Z988,(R u100 Z1798 100),(R u120 (R u114 Z2791 114) 120)⟩,⟨⟨Z472,Z4065,Z472,Z472⟩,(R u85 Z1159 85),(R u101 Z1995 101),(R u57 Z3112 57)⟩,⟨Z567,Z1387,(R u37 Z2278 37),Z3495⟩,⟨Z791,Z1559,(R u63 Z2401 63),Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3916,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z827 u79 79),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2477⟩,⟨⟨Z284,Z3998,Z284,Z284⟩,(R (R Z1041 u92 92) u116 116),(R u37 Z1879 37),(R u120 Z2895 120)⟩,⟨⟨Z501,Z4094,Z501,Z501⟩,(R u120 Z1221 120),(R u120 (R u100 Z2054 100) 120),Z3207⟩,⟨(R (R Z665 u69 69) u79 79),Z1496,Z2342,Z3608⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3935,(R u65 Z62 65),(R u65 Z62 65)⟩,Z921,Z1659,(R (R u114 Z2593 114) u116 116)⟩,⟨⟨(R Z377 u136 136),Z4023,(R Z377 u136 136),(R Z377 u136 136)⟩,(R u85 Z1073 85),(R u37 Z1907 37),(R u121 Z2930 121)⟩,⟨⟨Z519,Z4136,Z519,Z519⟩,(R u121 Z1265 121),(R u121 Z2109 121),Z3318⟩,⟨Z718,Z1521,Z2366,Z3670⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3956,(R u1 Z104 1),(R u1 Z104 1)⟩,Z959,(R u100 Z1753 100),Z2700⟩,⟨⟨(R u65 Z443 65),Z4045,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1112 85),(R u37 Z1959 37),(R u121 (R u114 Z2977 114) 121)⟩,⟨Z546,(R Z1337 u92 92),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3422⟩,⟨Z778,Z1544,(R u63 Z2385 63),Z3793⟩⟩,⟨⟨⟨Z172,(R Z3979 u79 79),Z172,Z172⟩,(R u52 Z993 52),Z1808,(R u120 Z2795 120)⟩,⟨⟨Z476,Z4070,Z476,Z476⟩,(R u85 Z1169 85),Z2009,(R u121 Z3138 121)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R Z1391 u92 92),(R u101 Z2307 101),Z3517⟩,⟨Z795,(R u63 Z1563 63),Z2413,Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3921,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 (R u1 Z847 1) 21),Z1635,Z2485⟩,⟨⟨(R Z296 u69 69),Z4004,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1048 21),(R u101 Z1889 101),(R u120 (R Z2906 u116 116) 120)⟩,⟨⟨Z505,Z4115,Z505,Z505⟩,Z1225,Z2064,(R u63 Z3227 63)⟩,⟨(R (R Z670 u69 69) u79 79),Z1504,Z2347,Z3632⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3942,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u114 Z925 114),(R u37 (R u1 Z1678 1) 37),(R u52 Z2604 52)⟩,⟨⟨Z400,Z4028,Z400,Z400⟩,(R u21 Z1078 21),(R u37 Z1913 37),(R u121 Z2934 121)⟩,⟨⟨Z524,Z4152,Z524,Z524⟩,(R u121 Z1277 121),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3323⟩,⟨Z723,Z1529,Z2370,Z3742⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3963 u79 79),(R u65 Z125 65),(R u65 Z125 65)⟩,Z970,(R u114 Z1758 114),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z459,Z4052,Z459,Z459⟩,(R u21 Z1131 21),(R u37 Z1969 37),(R u121 (R u114 Z2981 114) 121)⟩,⟨Z558,Z1341,Z2214,Z3428⟩,⟨Z783,Z1548,Z2389,Z3810⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3984,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u52 Z1005 52),(R u100 Z1845 100),Z2806⟩,⟨⟨Z481,Z4077,Z481,Z481⟩,Z1190,(R (R Z2034 u36 36) u56 56),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R Z613 u108 108),(R u21 Z1452 21),(R u101 Z2317 101),Z3524⟩,⟨Z814,(R u63 Z1572 63),(R (R Z2434 u79 79) u127 127),Z3899⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
