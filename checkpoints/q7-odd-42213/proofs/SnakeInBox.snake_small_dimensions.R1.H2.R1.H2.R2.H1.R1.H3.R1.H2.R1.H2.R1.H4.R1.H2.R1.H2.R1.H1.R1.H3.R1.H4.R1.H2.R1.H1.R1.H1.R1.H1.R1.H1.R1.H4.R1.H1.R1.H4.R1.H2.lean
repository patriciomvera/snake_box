import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1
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
private def s2675589 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 13087719478) (lf 155653) (lf 155653)) (lf 811043) (lf 745551) (lf 210014908956734)) (node (node (lf 11342651529) (lf 138553901154406) (lf 11342651529) (lf 11342651529)) (lf 7315267629) (lf 5704933395) (lf 3309873)) (node (lf 99516339658901) (lf 1499191) (lf 9298167940976408625308) (lf 3211625)) (node (lf 85837127537679366701088780) (lf 106115691372719) (lf 1958123) (lf 138548666662936))) (node (node (node (lf 4630814725) (lf 126456722931776) (lf 4630814725) (lf 4630814725)) (lf 8412526040113556504708) (lf 7315497029) (lf 3252619)) (node (lf 13892706439) (lf 11879702695) (lf 14899929286) (lf 3211583)) (node (lf 47832447000599) (lf 8254873627) (lf 14967038159) (lf 3449251)) (node (lf 14966841505) (lf 869299194305052832) (lf 16040911055) (lf 11275624488))) (node (node (node (lf 4765048839) (lf 2031683) (lf 4765048839) (lf 4765048839)) (lf 127005875298439) (lf 7449731143) (lf 3277079)) (node (lf 1812111379) (lf 11215908654132681342992) (lf 53332555817045) (lf 3260747)) (node (lf 14429642899) (lf 68723839311901) (lf 6913040483) (lf 83572547584016)) (node (lf 53328528777241) (lf 11953940561512599404548) (lf 679987) (lf 2031651))) (node (node (node (lf 9740061023700435124228) (lf 15772336214) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 483373) (lf 14027448465) (lf 3522845)) (node (lf 29138736029701) (lf 7084346957107568115856) (lf 105181121531399715726917660) (lf 3539287)) (node (lf 87971199107220) (lf 139101174472861) (lf 61029808136231) (lf 85772107743256)) (node (lf 12953329809) (lf 14430036103) (lf 1007707) (lf 138549740404776)))) (node (node (node (node (lf 1597573) (lf 125356540198966) (lf 1597573) (lf 1597573)) (lf 29140078370853) (lf 1794253) (lf 17249050849)) (node (node (lf 9887797121270329483268) (lf 16913358972) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 11879686309) (lf 51132995510293) (lf 3391797)) (node (lf 117110136316053) (lf 1396146124410372118) (lf 53332690001999) (lf 3178861)) (node (lf 103914386186381) (lf 12819292335) (lf 13429720636300764741676) (lf 105563585773596))) (node (node (node (lf 13221568645) (lf 138551351017536) (lf 13221568645) (lf 13221568645)) (lf 56628540153895) (lf 14027432133) (lf 3350935)) (node (lf 44531361882121) (lf 12819226791) (lf 122060220711062) (lf 3506497)) (node (lf 10256777027746147745798) (lf 1548349) (lf 1585320401457348688) (lf 3391869)) (node (lf 14966546575) (lf 1153027620231053472) (lf 17248936145) (lf 12885426211))) (node (node (node (lf 11208351879) (lf 117661971955796) (lf 11208351879) (lf 11208351879)) (lf 1384489) (lf 16040730831) (lf 3424537)) (node (lf 10134659219) (lf 12953460911) (lf 51133398294557) (lf 3211601)) (node (lf 14429905047) (lf 68723570745373) (lf 6778806309) (lf 98965710602256)) (node (lf 35736342700049) (lf 14295801989) (lf 2040021) (lf 98967321215016))) (node (node (node (lf 92919001325703) (lf 126458870415456) (lf 92919001325703) (lf 92919001325703)) (lf 1433773) (lf 15101206733) (lf 3227941)) (node (lf 46731190509573) (lf 3959873587) (lf 121510733455517) (lf 3211615)) (node (lf 1269787) (lf 9298023808194401697964) (lf 15973802150) (lf 100065759117336)) (node (lf 106113677893785) (lf 127008023044231) (lf 1711436586065690716) (lf 13087703092)))) (node (node (node (node (lf 1597587) (lf 16644489270) (lf 1597587) (lf 1597587)) (lf 55528894275589) (lf 1794243) (lf 17249018049)) (node (lf 112710479093893) (lf 12684992653) (lf 12544200348022960848916) (lf 3359031)) (node (lf 117110136283269) (lf 12752183462) (lf 6376054863) (lf 3285391)) (node (lf 8117288054694580748428) (lf 11806208975238779502624) (lf 16980484269) (lf 117658213859356))) (node (node (node (lf 13221666949) (lf 14362894422) (lf 13221666949) (lf 13221666949)) (lf 88859811084653856798556166) (lf 14832738445) (lf 3547567)) (node (lf 114908697043081) (lf 8781505959783715618958) (lf 6376087635) (lf 3227973)) (node (lf 118207768879251) (lf 33539064504349) (lf 1585320401457250336) (lf 3539325)) (node (lf 855771900466610318) (lf 581699) (lf 140753462198480) (lf 14227767331))) (node (node (node (lf 13356032135) (lf 14227955796) (lf 13356032135) (lf 13356032135)) (lf 10920688686960707141640) (lf 14966972559) (lf 3195163)) (node (lf 1220629) (lf 11879686313) (lf 53332555767837) (lf 3391829)) (node (lf 10330320810210796666888) (lf 139101174472891) (lf 6778560549) (lf 13087408144)) (node (lf 10625612834976674545680) (lf 1630279) (lf 2072757) (lf 13087604776))) (node (node (node (lf 92918464454789) (lf 138553498501216) (lf 92918464454789) (lf 92918464454789)) (lf 1532079) (lf 123709085556881) (lf 3522857)) (node (lf 83418980732527781374738436) (lf 33538661834773) (lf 123709890928797) (lf 3440993)) (node (lf 1270064576834265106) (lf 35738356211759) (lf 24160026724) (lf 116558433779736)) (node (lf 123708011454621) (lf 13960265924) (lf 1711436585126035516) (lf 125356405981236)))) (node (node (node (node (lf 2483101701) (lf 116561118134336) (lf 2483101701) (lf 2483101701)) (lf 99517145063557) (lf 6241787981) (lf 3162371)) (node (lf 9731956871) (lf 7449485359) (lf 1540282755446358086) (lf 3522871)) (node (lf 30238247673875) (lf 1531963) (lf 123710025162959) (lf 3391859)) (node (lf 10805797015) (lf 1441187619047604256) (lf 7449927759) (lf 10469859356))) (node (node (node (lf 2617319431) (lf 15302418532) (lf 2617319431) (lf 2617319431)) (lf 100616656707719) (lf 5436465223) (lf 3244301)) (node (lf 7674638256168252850312) (lf 35737416605737) (lf 14967087323) (lf 3342663)) (node (lf 100615582834823) (lf 35738221977629) (lf 1153045214564941984) (lf 3441023)) (node (lf 999903581619536014) (lf 1630403) (lf 140753327751344) (lf 15033720928))) (node (node (node (lf 22541666164743) (lf 123159664394326) (lf 22541666164743) (lf 22541666164743)) (lf 92919873962120) (lf 53331750395921) (lf 3375389)) (node (lf 46731190509587) (lf 106114751733905) (lf 68725718556749) (lf 3359063)) (node (lf 1261025489527668744) (lf 106115557138589) (lf 7449927751) (lf 126453501706256)) (node (lf 15100813469) (lf 14430101703) (lf 2097401) (lf 125355600674856))) (node (node (node (lf 11342520453) (lf 16644866148) (lf 11342520453) (lf 11342520453)) (lf 1417261) (lf 1712273) (lf 3309867)) (node (lf 99516339626131) (lf 1387137825643986964) (lf 121510330736797) (lf 3195235)) (node (lf 120407060603027) (lf 4228309039) (lf 909419) (lf 126454038577176)) (node (lf 123708011454609) (lf 13960265864) (lf 16980484285) (lf 16644472884))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 116560447045686) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1351843) (lf 12175328519692063703106) (lf 210014103650366)) (node (node (lf 15944059559941) (lf 2031723) (lf 15944059559941) (lf 15944059559941)) (lf 4094009381) (lf 6107619411) (lf 3227955)) (node (lf 117108525703317) (lf 34638307680295) (lf 1826911) (lf 3228009)) (node (lf 85837127663781805736280084) (lf 12953575607) (lf 1941613) (lf 10940022812))) (node (node (node (lf 9463472261) (lf 12885778496) (lf 9463472261) (lf 9463472261)) (lf 1368103) (lf 5167947789) (lf 3260675)) (node (lf 13892968591) (lf 12819243183) (lf 122060220711062) (lf 3375425)) (node (lf 47832446984211) (lf 94905178124558541550665754) (lf 1008928926708973774) (lf 3187075)) (node (lf 10403111055) (lf 1153027620231151792) (lf 16040911023) (lf 12080021539))) (node (node (node (lf 10134560903) (lf 2031811) (lf 10134560903) (lf 10134560903)) (lf 6715398561535624495238) (lf 7449862223) (lf 3326231)) (node (lf 1812127763) (lf 106114751783081) (lf 68725987057755) (lf 3293515)) (node (lf 118209782145171) (lf 33538661785629) (lf 106993846205060452603936802) (lf 85771570872336)) (node (lf 35736342732817) (lf 14295867589) (lf 1666398938913718322) (lf 2031779))) (node (node (node (lf 84122371432583) (lf 16644751446) (lf 84122371432583) (lf 84122371432583)) (lf 876591) (lf 15101206735) (lf 3244321)) (node (lf 46730922074117) (lf 3691421747) (lf 123709890978005) (lf 3391835)) (node (lf 84122707067016) (lf 103915996946589) (lf 13208364209366475784230) (lf 10939990040)) (node (lf 15100813457) (lf 15503777927) (lf 1007675) (lf 100067638165556)))) (node (node (node (node (lf 1335431) (lf 126456051843126) (lf 1335431) (lf 1335431)) (lf 29139809902597) (lf 1695939) (lf 17249050817)) (node (node (lf 86321394720901) (lf 16913465468) (lf 86321394720901) (lf 86321394720901)) (lf 11879686285) (lf 1531274456545771588) (lf 3424565)) (node (lf 99516339626117) (lf 1396149973036613654) (lf 6510338135) (lf 3244397)) (node (lf 121506572181645) (lf 864796144299327662) (lf 16980484325) (lf 10469531676))) (node (node (node (lf 10000375941) (lf 14227767363) (lf 10000375941) (lf 10000375941)) (lf 30239724199943) (lf 14832771277) (lf 3416479)) (node (lf 44533509398541) (lf 11745419407) (lf 1794139) (lf 3522881)) (node (lf 10256777044238822162438) (lf 35738222026805) (lf 12986944728738600452128) (lf 3416479)) (node (lf 12819030159) (lf 1153027620096835744) (lf 17248936113) (lf 12886237248))) (node (node (node (lf 13355835527) (lf 123159530176596) (lf 13355835527) (lf 13355835527)) (lf 26940786663461) (lf 14027448463) (lf 3490073)) (node (lf 10403094675) (lf 11879702673) (lf 68725718605853) (lf 3244369)) (node (lf 118209782145159) (lf 95507501207548606221221916) (lf 59930162520133) (lf 100065222246416)) (node (lf 53328528744465) (lf 15369543813) (lf 2039989) (lf 100066832859176))) (node (node (node (lf 10268778631) (lf 15033262176) (lf 10268778631) (lf 10268778631)) (lf 1532077) (lf 1712333) (lf 3211559)) (node (lf 46732801187861) (lf 3691405331) (lf 139103053766813) (lf 3318163)) (node (lf 1270046982634954770) (lf 1564735) (lf 130857387475110) (lf 105563317338136)) (node (lf 123705863938201) (lf 8486466157489704943750) (lf 1711436586065690684) (lf 116560312827956)))) (node (node (node (node (lf 873787397950718084) (lf 138550679928886) (lf 873787397950718084) (lf 873787397950718084)) (lf 88255274378863047984037892) (lf 1053962173398220994) (lf 141303956119745)) (node (lf 112711552966797) (lf 15906218125) (lf 1531274456545656852) (lf 3408183)) (node (lf 6641530511650192507012) (lf 12752183446) (lf 12913153249393756520526) (lf 3342703)) (node (lf 8117414157133615939732) (lf 1441187619047702576) (lf 15906480301) (lf 123155772080156))) (node (node (node (lf 13221798021) (lf 15033172035) (lf 13221798021) (lf 13221798021)) (lf 100617059377319) (lf 15906480269) (lf 3383707)) (node (lf 7674566190327676371080) (lf 1450033) (lf 6376087579) (lf 3293509)) (node (lf 10268893319) (lf 68723570860085) (lf 1585320401323032608) (lf 3359103)) (node (lf 999887088542466190) (lf 680003) (lf 140753462198448) (lf 14228414548))) (node (node (node (lf 7305658333200028598407) (lf 15772319828) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 97318121824393) (lf 8781650092566125265038) (lf 3244315)) (node (lf 29138736029715) (lf 106114751766673) (lf 68725987057741) (lf 3424597)) (node (lf 1261025489527685140) (lf 103916399665309) (lf 59930162274341) (lf 116557896908816)) (node (lf 10805813401) (lf 56630687948871) (lf 1876181) (lf 116559507521576))) (node (node (node (lf 9731907717) (lf 126459138850916) (lf 9731907717) (lf 9731907717)) (lf 1925295) (lf 14027432081) (lf 3162411)) (node (lf 86321931657363) (lf 11363464594523139899412) (lf 139103322218701) (lf 3490145)) (node (lf 10537361555) (lf 4362592311) (lf 197918938923048) (lf 117657945423896)) (node (lf 106113677861009) (lf 114362498449544) (lf 17249050845) (lf 126455917625396)))) (node (node (node (node (lf 4630585349) (lf 117660629778496) (lf 4630585349) (lf 4630585349)) (lf 99517413499013) (lf 7315529805) (lf 3187075)) (node (lf 11745239183) (lf 4228243495) (lf 1540282755446358038) (lf 3359035)) (node (lf 47830433718291) (lf 4228358203) (lf 15101321431) (lf 3506547)) (node (lf 12819112091) (lf 1441187618913386528) (lf 7449927727) (lf 15771861020))) (node (node (node (lf 4764803079) (lf 15436636262) (lf 4764803079) (lf 4764803079)) (lf 127005875314855) (lf 6376005711) (lf 3391763)) (node (lf 7674638256168252833928) (lf 35737416605713) (lf 14967070875) (lf 3162443)) (node (lf 118207768879239) (lf 68723839311925) (lf 9445746397716005126304) (lf 3473791)) (node (lf 1318945) (lf 1613893) (lf 1007699) (lf 15302156388))) (node (node (node (lf 13745036271621) (lf 125358687682646) (lf 13745036271621) (lf 13745036271621)) (lf 96768366002312) (lf 1513254010252525584) (lf 3391773)) (node (lf 46732801122323) (lf 12953460905) (lf 51132995575837) (lf 3408215)) (node (lf 84122774184073) (lf 139101174472885) (lf 7449927719) (lf 9664552976)) (node (lf 10805780625) (lf 15503843527) (lf 1024123) (lf 126455112319016))) (node (node (node (lf 92919001391241) (lf 138553766936676) (lf 92919001391241) (lf 92919001391241)) (lf 3288703013) (lf 15101206673) (lf 3326251)) (node (lf 117108525670547) (lf 11363464594523139899412) (lf 139103053652125) (lf 3424615)) (node (lf 120409073885339) (lf 11732417495893935570990) (lf 876643) (lf 10201423896)) (node (lf 303139) (lf 13960249480) (lf 1153060608667254972) (lf 138550545711156))))) (node (node (node (node (node (lf 1106053) (lf 117659958689846) (lf 1106053) (lf 1106053)) (lf 1368227) (lf 1695949) (lf 1720442135247568958)) (node (node (lf 24740957921293) (lf 2031851) (lf 24740957921293) (lf 24740957921293)) (lf 7315234853) (lf 5839151123) (lf 3309875)) (node (lf 99516071190661) (lf 1396149973036711974) (lf 53332690034775) (lf 3309929)) (node (lf 85837127663781805736230924) (lf 12953575599) (lf 68726792429645) (lf 92369446043676))) (node (node (node (lf 10000343173) (lf 15772155968) (lf 10000343173) (lf 10000343173)) (lf 30239724216359) (lf 7315628109) (lf 3293443)) (node (lf 927837190414786694) (lf 11879702671) (lf 14899929238) (lf 3408193)) (node (lf 47832446984199) (lf 12819325083) (lf 1843297) (lf 3219847)) (node (lf 12819062935) (lf 1153027620231151776) (lf 16040714415) (lf 12080930868))) (node (node (node (lf 11208302727) (lf 16912449603) (lf 11208302727) (lf 11208302727)) (lf 8486285992611741450374) (lf 14027448519) (lf 3375385)) (node (lf 5570224147) (lf 11879702697) (lf 53332555816989) (lf 3342667)) (node (lf 12282159239) (lf 68723570810925) (lf 1876069) (lf 10939924496)) (node (lf 53328528777233) (lf 15369609413) (lf 2072825) (lf 16912449571))) (node (node (node (lf 92918464454791) (lf 138552827412566) (lf 92918464454791) (lf 92918464454791)) (lf 876603) (lf 123709085573265) (lf 3293473)) (node (lf 46732801155093) (lf 3959857203) (lf 139103322218715) (lf 3277149)) (node (lf 87971199107208) (lf 139100905906333) (lf 131407143297191) (lf 92369177608216)) (node (lf 15101075617) (lf 127008023109831) (lf 8255135803) (lf 105565196386356)))) (node (node (node (node (lf 1597575) (lf 12214689846) (lf 1597575) (lf 1597575)) (lf 55528894308389) (lf 1794255) (lf 141304224555201)) (node (lf 95118293082253) (lf 15906250925) (lf 1531274456545771540) (lf 3506485)) (node (lf 117108525670533) (lf 11437260579116744491030) (lf 6510338127) (lf 3309933)) (node (lf 121508719730829) (lf 1581121) (lf 15906676941) (lf 13087506460))) (node (node (node (lf 13221601413) (lf 14228676692) (lf 13221601413) (lf 13221601413)) (lf 56628540203047) (lf 14832738501) (lf 3449251)) (node (lf 44533509398537) (lf 16040452263) (lf 6376104027) (lf 3547567)) (node (lf 10268893331) (lf 35738222026781) (lf 1585320401457348640) (lf 3441021)) (node (lf 14966513807) (lf 1597507) (lf 16040730801) (lf 1335363))) (node (node (node (lf 11208417415) (lf 125358553464916) (lf 11208417415) (lf 11208417415)) (lf 3288670245) (lf 14966972615) (lf 3522841)) (node (lf 10403111059) (lf 106114751766697) (lf 53332555767885) (lf 3293521)) (node (lf 1253401) (lf 106115557187765) (lf 7315693637) (lf 105562780467216)) (node (lf 53330676293657) (lf 117111747289221) (lf 2072805) (lf 105564391079976))) (node (node (node (lf 11342520455) (lf 15772418144) (lf 11342520455) (lf 11342520455)) (lf 1925293) (lf 14027432081) (lf 3309863)) (node (lf 46732801122309) (lf 92484965266054652776169490) (lf 123709890928845) (lf 3375457)) (node (lf 1270064574820999186) (lf 35738356244535) (lf 15503769766) (lf 10201096216)) (node (lf 106113677893777) (lf 13356277897) (lf 1711436586065559612) (lf 117659824472116)))) (node (node (node (node (lf 1089541) (lf 12885450816) (lf 1089541) (lf 1089541)) (lf 99517413531813) (lf 1679437) (lf 17248821441)) (node (lf 918828891648401540) (lf 3288719399) (lf 120960574849172) (lf 3424567)) (node (lf 7822230220957683957892) (lf 12282282134) (lf 123710025195735) (lf 3482023)) (node (lf 8117414157133615939724) (lf 1441187619047702560) (lf 9298226494919463764140) (lf 125354795368476))) (node (node (node (lf 1105927) (lf 15033983072) (lf 1105927) (lf 1105927)) (lf 96218610196615) (lf 8707854109071898083468) (lf 3178761)) (node (lf 7674638247921714299016) (lf 35737416622121) (lf 8255135771) (lf 3211591)) (node (lf 12282175639) (lf 68723570860061) (lf 1153045214564942032) (lf 3383707)) (node (lf 999903581619568790) (lf 811075) (lf 130857723101360) (lf 14362632278))) (node (node (node (lf 1122313) (lf 16644735060) (lf 1122313) (lf 1122313)) (lf 792726454291169416) (lf 1712209) (lf 3277083)) (node (lf 46730922074131) (lf 12953460909) (lf 53332555702301) (lf 3490133)) (node (lf 1261021641035644936) (lf 139100906021021) (lf 129757741613220) (lf 123154966773776)) (node (lf 10805813393) (lf 56630687883271) (lf 1876149) (lf 117659019165736))) (node (node (node (lf 92919001325701) (lf 15301697636) (lf 92919001325701) (lf 92919001325701)) (lf 1925307) (lf 1843409) (lf 3195179)) (node (lf 99516071190675) (lf 1387141674136125476) (lf 123709890863261) (lf 3514795)) (node (lf 12550643867) (lf 4362592303) (lf 24160026664) (lf 123155503644696)) (node (lf 123705863905425) (lf 114362498449544) (lf 17249050813) (lf 12080472116)))) (node (node (node (node (lf 2483200005) (lf 123158187999296) (lf 2483200005) (lf 2483200005)) (lf 6641602578041397330052) (lf 5436448781) (lf 3195139)) (node (lf 13892722831) (lf 7449468967) (lf 1540278906820018198) (lf 3391803)) (node (lf 30238247673863) (lf 4228341811) (lf 15101321423) (lf 3539315)) (node (lf 10805764239) (lf 106115557105825) (lf 7449731119) (lf 16644276252))) (node (node (node (lf 2617434119) (lf 1925187) (lf 2617434119) (lf 2617434119)) (lf 127004935774343) (lf 7449747535) (lf 3178773)) (node (lf 1204243) (lf 35737416572945) (lf 122060556427418) (lf 3195211)) (node (lf 118209782161559) (lf 35738221912093) (lf 1153045214564843680) (lf 3506559)) (node (lf 18143888220177) (lf 55531042086981) (lf 1007667) (lf 15436374118))) (node (node (node (lf 22541666164741) (lf 126458199326806) (lf 22541666164741) (lf 22541666164741)) (lf 96768365985928) (lf 15101206735) (lf 3440925)) (node (lf 29139004497941) (lf 11879653521) (lf 68725718556701) (lf 3424599)) (node (lf 720660063086346376) (lf 106115557073053) (lf 6912794663) (lf 16644177936)) (node (lf 12953329817) (lf 13893165191) (lf 8389615707) (lf 11275165736))) (node (node (node (lf 10268844169) (lf 15772467302) (lf 10268844169) (lf 10268844169)) (lf 4094042157) (lf 5839167571) (lf 3178801)) (node (lf 117110136283283) (lf 1387141674136010772) (lf 9298167940976811344076) (lf 3457383)) (node (lf 1286173) (lf 106115691405495) (lf 1007723) (lf 15771828248)) (node (lf 319523) (lf 647245) (lf 210014909087838) (lf 105565330604086))))) (node (node (node (node (node (lf 1335429) (lf 123157516910646) (lf 1335429) (lf 1335429)) (lf 1351717) (lf 1679555) (lf 17249050873)) (node (node (lf 42333143965709) (lf 16912449643) (lf 42333143965709) (lf 42333143965709)) (lf 7315365933) (lf 1744981) (lf 3375413)) (node (lf 117108257235077) (lf 1396149973036711958) (lf 6510338139) (lf 3342697)) (node (lf 121506572230805) (lf 12819325111) (lf 68726792429613) (lf 98966515908636))) (node (node (node (lf 11074084997) (lf 16644571200) (lf 11074084997) (lf 11074084997)) (lf 30239321546759) (lf 7315496973) (lf 3326211)) (node (lf 26939175837705) (lf 16040468655) (lf 14430027926) (lf 3440961)) (node (lf 10256632912558071889926) (lf 104466222637210) (lf 53332690051105) (lf 3375485)) (node (lf 12819062927) (lf 9445602264933595480224) (lf 1076488969238724782) (lf 12215148598))) (node (node (node (lf 13355786375) (lf 16913031292) (lf 13355786375) (lf 13355786375)) (lf 8486322024707295297670) (lf 14966989007) (lf 3408153)) (node (lf 82814444134824463330082835) (lf 106114751783057) (lf 68725718605909) (lf 3178833)) (node (lf 14429642887) (lf 68723570810909) (lf 7315693667) (lf 92368640737296)) (node (lf 53330676293661) (lf 13758931077) (lf 2040037) (lf 16912769148))) (node (node (node (lf 9731907719) (lf 125359358771296) (lf 9731907719) (lf 9731907719)) (lf 10994736881380318609442) (lf 14027448465) (lf 3178789)) (node (lf 29139004465157) (lf 3557187603) (lf 123709890977949) (lf 3342685)) (node (lf 87971199090824) (lf 7084401006900703232156) (lf 15973802182) (lf 98966247473176)) (node (lf 88521223381137) (lf 118211393151111) (lf 2072701) (lf 12080144436)))) (node (node (node (node (lf 1335443) (lf 15772074038) (lf 1335443) (lf 1335443)) (lf 55528894341157) (lf 1925327) (lf 17249018081)) (node (lf 112710479126669) (lf 15906218149) (lf 1531270608053633044) (lf 3522869)) (node (lf 117110136348821) (lf 104465886920854) (lf 6376087639) (lf 3211631)) (node (lf 6936696433977169445004) (lf 35738356260897) (lf 16980484301) (lf 116558702215196))) (node (node (node (lf 11074183301) (lf 14362001475) (lf 11074183301) (lf 11074183301)) (lf 56628540137479) (lf 15906480325) (lf 3514795)) (node (lf 97316511015053) (lf 16040583343) (lf 6241869851) (lf 3178821)) (node (lf 100615582834835) (lf 68723839311931) (lf 12986944728738600452128) (lf 3506557)) (node (lf 14966841487) (lf 565315) (lf 17248690353) (lf 1597603))) (node (node (node (lf 13355901063) (lf 126458065109076) (lf 13355901063) (lf 13355901063)) (lf 3288670217) (lf 16040714439) (lf 3162395)) (node (lf 84672462880915) (lf 97318390276241) (lf 68725987057749) (lf 3375445)) (node (lf 18143619768341) (lf 106115557187741) (lf 7315693605) (lf 9664225296)) (node (lf 53330676293649) (lf 8412670172895966150788) (lf 2072789) (lf 11274838056))) (node (node (node (lf 84122371432581) (lf 16644833376) (lf 84122371432581) (lf 84122371432581)) (lf 1433763) (lf 15101206733) (lf 3408169)) (node (lf 83417800140907063963435012) (lf 1482805) (lf 139103322218709) (lf 3408225)) (node (lf 1270064576834273307) (lf 4362592315) (lf 6913040425) (lf 13087473688)) (node (lf 123705863938193) (lf 14027366537) (lf 14020088513050138345532) (lf 123157382692916)))) (node (node (node (node (lf 872488965) (lf 13087801408) (lf 872488965) (lf 872488965)) (lf 95119098552453) (lf 5436448837) (lf 1157563659344150720)) (node (lf 918828892453707908) (lf 4228259887) (lf 1761367) (lf 3506487)) (node (lf 1237015) (lf 104465886920854) (lf 15101321435) (lf 3359091)) (node (lf 8117414157133615890572) (lf 11806208975238779502624) (lf 1957999) (lf 126454307012636))) (node (node (node (lf 1543577607) (lf 15301640259) (lf 1543577607) (lf 1543577607)) (lf 127005338443943) (lf 1695823) (lf 3178765)) (node (lf 7674638256168252850316) (lf 35737416622097) (lf 104576584825608357357961242) (lf 3227975)) (node (lf 14429659287) (lf 35738221977645) (lf 1013431976714698912) (lf 3408255)) (node (lf 999903581619568782) (lf 1614019) (lf 140753461969072) (lf 15033172003))) (node (node (node (lf 13745036271623) (lf 138552693194836) (lf 13745036271623) (lf 13745036271623)) (lf 96768366002340) (lf 53331750412305) (lf 3293467)) (node (lf 29139004465171) (lf 11879686289) (lf 68725987057693) (lf 3539285)) (node (lf 1261025489527685128) (lf 106115557138605) (lf 1892455) (lf 125353990062096)) (node (lf 12953329821) (lf 12027736546106338197510) (lf 1745077) (lf 123156577386536))) (node (node (node (lf 10268778629) (lf 15772450916) (lf 10268778629) (lf 10268778629)) (lf 1053944579064430754) (lf 15101206673) (lf 3244331)) (node (lf 117108257235091) (lf 1387141674136125460) (lf 139103322218653) (lf 3539297)) (node (lf 14698127515) (lf 4228341815) (lf 893035) (lf 125354526933016)) (node (lf 123708011454617) (lf 13289160840) (lf 16980484317) (lf 15772057652)))) (node (node (node (node (lf 4630683653) (lf 125357211287616) (lf 4630683653) (lf 4630683653)) (lf 8412490009117514285188) (lf 6241755205) (lf 3227907)) (node (lf 11745222791) (lf 7449600047) (lf 1540282755446259734) (lf 3178813)) (node (lf 47830433718279) (lf 4228341787) (lf 14967070935) (lf 3252619)) (node (lf 12819112087) (lf 141300197728433) (lf 13503516619794991923246) (lf 138548935098396))) (node (node (node (lf 4764917767) (lf 1925315) (lf 4764917767) (lf 4764917767)) (lf 127005875364007) (lf 6375989319) (lf 3211543)) (node (lf 1543675923) (lf 11215841098488869093392) (lf 1810525) (lf 3244363)) (node (lf 12282159251) (lf 68723839311917) (lf 1153045214430625952) (lf 3539327)) (node (lf 35736342732825) (lf 55531042021381) (lf 811091) (lf 1925283))) (node (node (node (lf 22541666230281) (lf 14362173526) (lf 22541666230281) (lf 22541666230281)) (lf 385069) (lf 1712335) (lf 3490077)) (node (lf 46731190542357) (lf 12953460881) (lf 68725718491165) (lf 3490135)) (node (lf 720660063086346376) (lf 139101174472877) (lf 61029808365639) (lf 138548129792016)) (node (lf 15100813465) (lf 15503909063) (lf 8389615675) (lf 16644374568))) (node (node (node (lf 11342585993) (lf 16644882534) (lf 11342585993) (lf 11342585993)) (lf 3288702989) (lf 6107603027) (lf 3211569)) (node (lf 86321931657349) (lf 103366241058964) (lf 9298167940976811344028) (lf 3539303)) (node (lf 33537319477269) (lf 12953575611) (lf 1941739) (lf 16644243480)) (node (lf 417827) (lf 745549) (lf 210014909087806) (lf 12214362166))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x22361e985090931 0x1bc632487210de1 0x39426781530a5a 0x86c1b182fe911f) (w 0x86417f48918216 0x176c30048938216 0x225e23e849a912b 0x22662f485bb0915)) (q (w 0x114a44dc5bb0c01 0xa9c28e81b9009e 0x1dc009489d8546 0x1b6424f489f80d6) (w 0x22860ab86450c66 0xb8c451c0e505ed 0x229e39a86d8914b 0x1914454c7350d21))) (q (q (w 0x22ae1718153060e 0x1cac39448ad81ca 0x17a4458c6ef115f 0x134c45ac52d1167) (w 0x89418248b78b0a 0x19dc109826706f2 0x187c30d86210cce 0x54a45cc0030c32)) (q (w 0x229c32248bb8242 0xc1a45fc49b117b 0x230e30088c18b7a 0x18b431787390d2e) (w 0x126a462c6dd0dbe 0xb8c18348c78b82 0x232e23e848c9193 0x1c9c466c7350e65)))) (q (q (q (w 0x23462f68601119f 0x234e09681330025 0x235628c83d90945 0x180a46bc0dd05ed) (w 0x213246cc6330e66 0x222a46dc8570b16 0x237e2e588dd8ba2 0x9da470c1df02c9)) (q (w 0x592471c37f070a 0x1cac32d48e583ba 0x1b6439a86ce8cb7 0x21bc0f2882691cf) (w 0x1a2c390865c91d3 0xbce179818511d7 0x1af2476c72b0d49 0x11d429a48ef8e4a))) (q (q (w 0x23ce39a86ec91e3 0x23de29888f58e66 0x1c5e31987170b85 0x1a8c31987330c01) (w 0x23ee390868a91f3 0x5940ef88e51039 0x23fe454868691fb 0x1bbc480c72b0da1)) (q (w 0x23ce47986d89207 0x236437649058932 0x241e11d856c91b3 0x1bd4379490987be) (w 0x1a22485c6a90de7 0xc840b8490d91da 0x1a2417c4321896a 0xf7c25344b58c56))))) (q (q (q (q (w 0x24462ed85fc921f 0x1974489c7210da5 0xbe248ac1850922 0x245e36a862f0d1a) (w 0x1cf248cc5bb0bf9 0x176c2ff491b8c5e 0x247e1f084a2923b 0x176c490c3730c01)) (q (w 0x249639a86a29247 0x1942493c47507f1 0x1a8c1cc46518e4a 0x17fc494c7330c66) (w 0x49e31f81269257 0x12be25984af0a5d 0x6c2297c8a90d45 0x23ec17e463f83a6))) (q (q (w 0x4243c7492d8d4e 0xb3413b492f8f0e 0x24ce1e184949263 0xeaa49ac3730731) (w 0x11d429f493785b6 0x24ee17182f89273 0x24f63e981090f91 0x172c49fc5c50ff5)) (q (w 0x1fe408488549283 0x197e317865e9287 0x25162e285cf10a9 0x100c33c86eb0d85) (w 0x17143fc494784ce 0xf8400949498ba2 0x253610a82fe9297 0x19ea4a7c36b0625)))) (q (q (q (w 0x129a33dc2670c52 0x226c24c495187c2 0xe0c11c830e92a7 0x255e0e9815e92ab) (w 0x24bc08081030fd5 0xfdc21483f8925f 0x190e314864292b3 0x4a4adc72b0d11)) (q (w 0x17ea421c7c31086 0x1a324aec4fb0b1e 0x123a4afc6d50dea 0x258e1718961922e) (w 0xf0c27c80fb0929 0x2496492873292cb 0x1b52494c9290c05 0xee44a549678dea))) (q (q (w 0x80c10282589297 0x25ae0f5815e92d3 0x18024b6c51b0945 0x16f4300496f8bc2) (w 0x32e06581b092e3 0x123a4b9c4f30a69 0x19e413349758b82 0x25de11e825a8cf3)) (q (w 0x104a227c44f0b4d 0x14fc22684b9085a 0x5e425e49798a7a 0x164416885b892f7) (w 0x25fe44d849a92fb 0x4dc3da883111a5 0x260e26b81849303 0x234e41687b311a5)))))) (q (q (q (q (q (w 0x261610283150f4d 0x4a4c3c19b019d 0x96a4c4c139025e 0x14bc1ca498b85b6) (w 0x263e47d872c931b 0x135c1a385ed05ee 0x17b24c8c5db01ba 0x265617e8993931e)) (q (w 0x1a944cbc3730729 0xb8c17b86890c56 0x266e26b85ec9333 0x57a4cec4f91265) (w 0x176c2f6499f80fa 0xacc0dd839a9343 0x26962ed85ea9347 0x17b418288a90e4d))) (q (q (w 0x23424d3c5db06e6 0xdcc18249a98bb6 0x26b631986911357 0x17b426786111031) (w 0xaa415083a0935f 0x3fc07980129363 0xdcc4c683049367 0x23b64768728931b)) (q (w 0x7a43c749b5872a 0x26c619483471362 0x227c4dbc0ff02cd 0x227a4c4c12f1312) (w 0x26240b2816101e6 0x12ee25d8522913f 0x26260dc81b1089a 0x1cc24d6c9ad0d45)))) (q (q (q (w 0x12624dcc5ed0c62 0x18cc36c89bb8a16 0x26fe2e082f6937b 0x167c20188ef0e1d) (w 0x1ce436f89528e1f 0x1a5434b862d0c5e 0x254e1b9850b060a 0x1ce44e0c7210db9)) (q (w 0x170449089c38932 0x254e28589530b7a 0x1ce434ac7210d29 0x271e3008305138b) (w 0x19dc4e4c71f0c3d 0x272435f49cb8006 0x14a24e4c4030006 0x1ca42f648b39166))) (q (q (w 0x22c42f649cd8c56 0xbd24e8c533139f 0x1c7c35f49d385c6 0x26f64de86ce93ab) (w 0x12f24ebc07104b9 0xc124ecc17709d6 0xd9413b49db85c6 0x23d4300435586aa)) (q (w 0x6cc192838a93bb 0x18a431349df8372 0x18a645387268c4f 0x1a5c4f0c6f50dbd) (w 0x17b41c7889493c7 0x1bb439387390a5a 0x1b6436e86330c5a 0x133c2ed847d0932))))) (q (q (q (q (w 0x306060816a93cb 0x276a0b5c3df0ee5 0x3ac24649e786e6 0x152c2e149e989a2) (w 0x17a4246848b05e2 0x1ddc26785db0bda 0x1b3c2e285c70f02 0x1c6436c86330e4e)) (q (w 0x142c24c86db0c56 0x17243b8847d07a2 0x27ac2e5876693d7 0x22c6458853293d7) (w 0x5aa4f6c37d0749 0x1c9c2f6416b93d6 0x14b4485839493d7 0x2416482852c93df))) (q (q (w 0x17b24f8c329074d 0x24341ca49f3936a 0x14b24fbc2f713eb 0xa342d849f9939e) (w 0x23cc296428d8b6e 0x16c4146859493f7 0x27f647685ea851b 0xc224ffc33b0736)) (q (w 0xb8c24f8a0193c6 0x1e2a501c50b0242 0x19323c5c74f03aa 0xd74471464d8c62) (w 0x28160eb83ab0752 0x1e1a503c3df1009 0x244c3964a0981be 0x17b42dd848c9417)))) (q (q (q (w 0x18bc39686d5141b 0x18be345868d0c5a 0x187e310861f0005 0x170431686d30919) (w 0x18bc2f682f70e5a 0x11f44de848c8c43 0x1b562e0848c8d17 0x6d24dec4550b61)) (q (w 0x15342f44a0f82ea 0x1b3c393848b1423 0x11f44dd86d90c66 0x1fc41ef85db0fda) (w 0x133c1e885cb0b8e 0x285602f81569427 0x285e072833b0c41 0x16d250cc67b0e25))) (q (q (w 0x287622a8a1b8b06 0x19c250fc4210bd1 0x18c434c46718c62 0x8de11b82768d33) (w 0x24ea510c6110fc9 0x5d413b493b81ca 0x18c6318868e9447 0x99a347c6110ff9)) (q (w 0x18bc17b49cb9396 0x394513c5bd144b 0x1f2450bca170676 0x19dc1334a298f9a) (w 0x17a4505848c8cef 0x1afe35f84029457 0x9da516c34d04ed 0x17c21a9c36306a6))))))) (q (q (q (q (q (q (w 0x16ec2f64a2f91da 0x1b44394848b1463 0x5dc25e46d18c56 0x1a2439586469467) (w 0x28de07282f8946b 0x2482504c0e51411 0x1ccc4d58a398b7a 0xe6251dc6330d22)) (q (w 0x24043234a3d8d4e 0xa520c48f147f 0x6d230cc61b0c32 0x83443d461b82e6) (w 0xe82521c5c71282 0x13443454a458706 0x29264538686948f 0x1272525c3d11375))) (q (q (w 0x11f409088bb117a 0x1b7c48d85fc949b 0x293e23e89ba9237 0x13442964a5187a2) (w 0x29560e0852c94a7 0xb8c52bca010939 0x18441d24a598242 0x6ec0e688290706)) (q (w 0xdac285860094b7 0x296c0a981170626 0x28dc17e85bd0652 0x18b432286870e72) (w 0x39436c86dd0c66 0x8ec3f08a431376 0x11f44a08a591026 0x5ac11183d110ca)))) (q (q (q (w 0x394345462d87be 0x142c4f24a59899e 0x296e08b849e93cb 0x284e1e88a591425) (w 0x1fb450b86111035 0x284e2e584cf1426 0x29662468a3f02a5 0xf7c3168a130bb1)) (q (w 0x1ca44d0462d82d6 0x284e4cb86a50c56 0x192252ec3bb0915 0x297e35386498e42) (w 0x142c4824a6182a6 0x18b62e2862c94c7 0xa7c2cf836f1431 0xbe2532c5fd0c02))) (q (q (w 0xc22533c159146a 0xf7c4244a6985c6 0x12742e0830894d7 0x29be2e0849c94db) (w 0x29b634886d914d9 0x5624dcc9b90d55 0x253c44a4a7181c2 0x17ac1598a1c94e7)) (q (w 0x1bb4393839b0a62 0x45c5394a1d8d46 0x18cc36c8733093e 0xcec2ed850b143a) (w 0x200c3088819039a 0x159411183d11406 0x17642e587eb02d6 0x5ae2e2862d10ae))))) (q (q (q (q (w 0x18ce31986910611 0x5ae316816b14d5 0xc241b581171311 0x5cc0c9462d860a) (w 0xbdc2de85ec8d23 0x18ac34487290e67 0x1a2635283948c57 0x286a327c7230c9d)) (q (w 0x23cc2984a038566 0x17240b548f3893e 0x286e16b80b682d7 0x33a50ec50b0fa9) (w 0x29ce07d8a6b82e6 0x1cca53ac3411425 0x14ca53bc72f0d1a 0x29ee1cc8a799216))) (q (q (w 0x27a43cf81d3113d 0x293c36c87350d9e 0x215c432847d040a 0xee41e883df0b8a) (w 0x227e0b585c91282 0x20a253ec1770325 0x27a44f3879f03d2 0x1cd437a86cf0d2e)) (q (w 0x11f452786d90dbe 0x2a060ed816494ff 0x26cc0b081170611 0x1b3c34b89e90f3e) (w 0x1b6436f87350dea 0x219423e8a4f14fe 0x204c42b82e307be 0x250444f85c50b92)))) (q (q (q (w 0xee41e882050446 0x58244fc16b00a2 0x2a0e4d98a7f83a6 0x28961a380eb1449) (w 0x298c06881bb02c1 0x88c52b81170d16 0x11f426782e307a2 0x59c03b8980950b)) (q (w 0x1e444d981d31506 0x8142678a85144a 0x227c0b580510772 0x204121498185c6) (w 0x18b408b82ab11ca 0x1cac39a869314da 0x81411187290e4e 0x18b60ee805107a2))) (q (q (w 0x90c4d9825302cd 0xd1c4d883a10f1e 0x77431689af0652 0x254c4e3881906d6) (w 0xee41e882050446 0x176c171852500a2 0x26042e488490a16 0x18b61ef889f02d6)) (q (w 0x200c34789e5140d 0x172444f83d10c5a 0x584068848c8c5b 0xdac28181a11136) (w 0x1e4407586208d1f 0x1cdc369868f094a 0x1ca4396872b0e42 0xcec26789e50bda)))))) (q (q (q (q (q (w 0x135c0e389f28d1f 0x2a0c347833b0f1e 0x291c40d468f86d6 0x20643c480eb07be) (w 0x2a0c2e483d10d1e 0xc4c1c185db0772 0x27d417a468f826a 0x814347862c8da7)) (q (w 0x5ae44f816b00a2 0x170c2cf82011431 0xccc178843d053e 0x17f444a8577050e) (w 0x1c6c2f485ed0a52 0x1bd439386ed0e72 0x1b7436f87350e42 0x11f4527868b0db2))) (q (q (w 0xbc628584cf0bb6 0x18b620188ef0dd1 0x59a052c2ab0149 0xaf41cd468f8102) (w 0x1b761a387888db3 0x279236fc9e30939 0x1fac44f86e987a2 0x5ac1ef87ed0b92)) (q (w 0x28b20b5c16b1442 0x172c0b5472986ae 0x23fc17b416b8bb2 0xe64297830a913f) (w 0x254e28d853691df 0xe6a4c0ca610735 0x28924d7c341037e 0x4d418949b189ba)))) (q (q (q (w 0xd1c26e86209367 0x27d650585ec93c7 0xea41d282c70e51 0x37c26e88ca940f) (w 0x27d64fa848c9433 0x26c05c4a2189ba 0x28b626e848c944b 0x210a523c143094d)) (q (w 0x239c2464a6d8286 0xd7413b48e7912e 0x14418a434f869e 0x166c4a3435d809e) (w 0xaa41224a838b32 0x2a1e0228164950b 0xc54189835d1509 0xd3a542c13d094e))) (q (q (w 0x2a261d483ab0702 0xb2413b834f13d9 0x14fa4f6ca8905aa 0x2a2e2798a8988d2) (w 0x1244546ca0b0bdd 0x238a547c3bd0b0a 0x2a461d283ab05aa 0x14f237ec7150df9)) (q (w 0x4f44c247158a36 0x146429e4a85950a 0x13d429f4a9388c6 0x2a5e03b89b6952b) (w 0x2a66281836b1129 0x2a6e0b2802502c1 0xea254ec60f0bb1 0xd5c39488e30542))))) (q (q (q (q (w 0xeac16988e2953f 0x26c1584aa1874a 0x1ca454f88e3058e 0xc4a54fcaa106ae) (w 0x2a961b58aa3822e 0xc9a553c23f0621 0x9c17f4aa982ea 0xe7c5124aab804a)) (q (w 0x2ab650585e8873f 0xc52313c6270005 0x26c0dc4aaf8482 0x2ace04c80b89563) (w 0xc5255ac4dd0bd9 0x1aaa55bc3130552 0x11ec05d46ab8d5a 0x2aee04e84529573))) (q (q (w 0x2af60f288e30751 0x1bea55fc04d0621 0xd4413b46fb8e42 0x3ac516472186be) (w 0x239e23e88e69583 0x249a561c13502c1 0x27543584ac587c6 0xeaa4eac3c10806)) (q (w 0x292563c35705aa 0x16042d340498092 0xfae1dc83ea814b 0x90a1e7c3b7079d) (w 0x8141234243840a 0x9161028244848f 0x87a2cac57f0b29 0x80c10e421f8406)))) (q (q (q (w 0x8861018220843b 0x290a227c581089d 0x15dc2c445a78b8a 0x7f60fe82308b13) (w 0xf02118c1ff05d9 0xec41eb42ed875e 0xf5e2bc859e8783 0x84a2a1c57b0a85)) (q (w 0x5144aa421383f6 0x255603689768b3f 0x278a4bbc3b712f1 0x784550497981d6) (w 0x290e26c8a8e93c7 0x2a7a541c5791505 0xa9444e4a8f83c2 0x22761808a84854b))) (q (q (w 0xa45cc1fb1171 0x187400146258c4a 0xe31180028c3b 0x99a063c63b018d) (w 0x19d413346238ce6 0x18ee341823084cf 0xc8a118c6850461 0x1a7419146738d36)) (q (w 0x19d635d84028647 0x100a341c6bd0805 0x1b0c20146858d82 0x100e36284028d37) (w 0x150a25bc6e3096d 0x1c642e145438df2 0x1aee38e85c28d3b 0x19ca2e1c71b0b85)))))))) (q (q (q (q (q (q (q (w 0x1cac06346738e6a 0xc8e3958322818f 0x1a7225bc72b096d 0x1bd4325469d8e56) (w 0x198635686608c97 0x19d2311c7230c45 0x1c9430e46758e46 0x99e39282668c3b)) (q (w 0x150a341c7250d05 0x1c7c33445438e4a 0x1ab638f86b08cd3 0x1c0a358c71f0d6d) (w 0x1c7c31d46b78e3e 0xe38880028c77 0x195a342c7110d09 0x1bac33246578dd6))) (q (q (w 0x1ace37586b28ccb 0x189235ec6eb0d99 0x1bac34d46258dd6 0x1b0641f80128d37) (w 0x4a205c40b0025 0xeb400943b7876e 0xee61dc8012875b 0x4a203c4070025)) (q (w 0x1f4400944118822 0x1b1641c80128d87 0x4a366c82d0025 0x211c00946e3902e) (w 0x1bd641880128dd7 0x4a37cc8010025 0x1dbc00947039076 0x1c6641a80128e23)))) (q (q (q (w 0x4a38dc7e90025 0x1e34009471d8ea2 0x4600884128027 0x104a38fc7af0825) (w 0x3420940098012 0x104e3df871e801b 0xeb2360c7bf0d81 0x8042a143ad8f5a)) (q (w 0x150e3d086c28403 0x1b32361c7bb0d89 0x1eac37146c58f66 0x1b8e3e386ea8d9b) (w 0x1be2375c7b50de9 0x1ef438146f58f4e 0x1c0e3b187108df3 0x1c6a388c7b90e31))) (q (q (w 0x1d1438e47198f4a 0x4e3c180128e37 0x1e7a38ec06b1589 0x272a38fc3390676) (w 0x82c173c2e705ca 0x210a391c2fd05ee 0x2214004800d0022 0x11d41e583fa8e4b)) (q (w 0x4e409783b68e57 0x4e409788428e6b 0x1d4634c83068e8b 0xa24110476f8e7e) (w 0x1e0e11e895504b2 0x1e3607b81070a85 0x4e439a83b907ed 0xd043c34735825e))))) (q (q (q (q (w 0x118c29a47a78676 0xefc04189148f5b 0x4e409785428f5f 0x1efe46288968f7b) (w 0x27223e8c3810751 0x124a3f4c48108fe 0x25d417b4801947e 0x188240bc95b1202)) (q (w 0xb1c13b4621944e 0x46430f42d385a6 0x20c61b583a0905b 0x276241ac50712dd) (w 0x50406748398a3e 0x3e441fc1731077 0x2214169875c908f 0xc32049558f86))) (q (q (w 0x23d4296496f8256 0x1304283883512eb 0x272e1758306906b 0xe0c18949d98232) (w 0x2044542c149144f 0x2a86283852c953f 0x226c2464ac58982 0x1bbc3768901119a)) (q (w 0x13145504ac98a5a 0x2b2e144821e9543 0x2b363a681d50f11 0x2b3e290851f0e49) (w 0xc22568c5bd0609 0x1cc05d4ad3844e 0x19c5594ad58116 0x2b5e23080ba9567)))) (q (q (q (w 0x247a416c11d1059 0x2334461491f828e 0x230e37b86ed0d32 0x221a56cc4cf0a65) (w 0x2b6e2bb857d0bd6 0x17a21a5c69f0695 0x51c4a8469f8afa 0x2b7e29084a295bb)) (q (w 0xcd4570c5df0bd9 0x2b54559884295c7 0x5040a3884295cb 0x29b60a58a6c95cf) (w 0x2ba614b82990bfd 0x2bae1d983af0915 0x2bb614b82990c05 0x2ba2577c149094d))) (q (q (w 0x2b4614b829515a2 0xb0616086230cf9 0x2bc622d86750d8d 0x19da579c3df0941) (w 0x1a7a18ec31d0c76 0x18ec34e469f8aee 0x9f613e85f08c77 0x562570c32f15c1)) (q (w 0x1fa257ac05d01c6 0x2bac2468493077a 0x2be61ef856c95ef 0x2bee2be85790bf9) (w 0xdbc57ec5e30c01 0x2c062eb885695ff 0xfd2581c3df0acd 0x10f42fe4b0588f2)))))) (q (q (q (q (q (w 0xe52583c50d0a62 0xcc1db4b0986de 0x354062848c9617 0x4400686c2818b) (w 0xa0413e4b0d8012 0x2c062e88b0084fb 0x2c2a587c64b02a5 0x52418b4b0b8406)) (q (w 0x1b2e365845a9623 0xf3a589c5e30bfd 0xf942294b1595aa 0x148404e84670b42) (w 0x2c6600883b8962f 0x2c6e34d870d0b11 0xfe21ebc71307ad 0x1bc40ab471388aa))) (q (q (w 0x129c28181170a5a 0x11e43ab4b1d8942 0x2c261978b08963f 0x2c8615a82b90cf1) (w 0x2c8e2d1823f0ad1 0x2b92592c6ab1611 0xb5c5114b2783aa 0x1f0c0ea8ae5036a)) (q (w 0x23b45844a23910a 0xca44d04b0995c2 0x133c2eb88549653 0x140c0a484a89657) (w 0x11e43ae4b2d87be 0x2cbe15982bd0b72 0xfd4567842d032d 0x11e40458a2303aa)))) (q (q (q (w 0x15402f810b0eba 0x8fc12082511086 0x52442383170446 0x1e74597839906d6) (w 0xca41a085830a9e 0x176c4d086170bd2 0x1bbc3558671115e 0x2044596852d0dee)) (q (w 0xf7c41385e70a4a 0x21e4595856f10fe 0xf7c1278b1c8a9f 0x26f2127c56f10fe) (w 0x14cc338c5970b06 0x22bc37985ff0bd2 0x1a8c35286a9119a 0x93c1cc49bd8bb6))) (q (q (w 0x153c30b8373137a 0x179c43185251656 0x129a127c82710f2 0xe522a7c3e10296) (w 0x23e41ca46178d56 0x26f657f894691f3 0x288e32486a70729 0x1c9257fca5f02b1)) (q (w 0x2bd227dc4fb09d6 0x93c46f4b2d8c9a 0x2b9c56784a2849f 0x233451c8306965f) (w 0x2be443f4a399152 0x26404d82430ade 0xb7c23c81e10172 0x92402a805f0eba))))) (q (q (q (q (w 0x237a598c30110f2 0xf7c58e4b2b9656 0x2cc4595856f10fe 0x93c4318879153e) (w 0x2ec0ce80b4849f 0x6761ef83f8816b 0x2c7622f846b0e49 0x2b92595c56f10fd)) (q (w 0x1d7442382df08f2 0x7340e5879d104e 0x218c12781bb0382 0x26d64da89a0849f) (w 0xe624bac9751129 0x176c4fc4ae595fe 0x135c1a089f29663 0x27f64fe839493e7))) (q (q (w 0x2cce28685070d35 0x2cd628685070d7d 0x2cde26880df1591 0x14b259cc73f0c05) (w 0xabc394490b9216 0x7844f18a8f140e 0x2a3e267852c940f 0x133459dc4590a65)) (q (w 0x2cfe26b852c967b 0x2d0616a82c904ed 0x1bc60ac86f10a61 0x2c625a1c4cf1025) (w 0xc1a58cc3d907c2 0xfea5a2c6a31152 0x2d262368b47878e 0xe6a517ca2f0735)))) (q (q (q (w 0x148425048ed91da 0xf3c1fb4b4b87b2 0xdcc51c4b4d92b2 0x159c15682429473) (w 0x192451e42438ada 0x28f60398b48855b 0x2d26033847907f1 0x2d3e1fc802907e1)) (q (w 0x12325a8c3cf07e1 0x2d562968b539206 0xfca127c5cb049d 0x11b41f94b578086) (w 0x17f2039c073078e 0x2d6629688f591ea 0x2d6e165809b016d 0x1c32516c0df1459))) (q (q (w 0x1ace2c482ed0d66 0x24042c283bd1131 0x8b41824899915e 0x8bc1844b5d86e2) (w 0x19e433b8625105a 0x2e401180b696bf 0x2d8e15d839a96c3 0x2d961df80e30925)) (q (w 0x13fa5b3c33b0bd5 0x176227fc5010812 0x8c04b45018c22 0x294a011c0b70172) (w 0x117429e4b69838e 0x1a7439b4b6b8a3a 0x1dc082816696db 0x4b4099854296df))))))) (q (q (q (q (q (q (w 0x2dce39e860296e3 0x126a5bac13d02c1 0x126a5bbc6ed114e 0x2ddc2964b798b76) (w 0x2dee09e84a496ef 0x27362ed89cd0e6d 0x26a626b83471351 0x6c25bec06f02cd)) (q (w 0x1bc3de4b7f8136 0x2e0609e84a68f7b 0x24043778a1d0a59 0x2e1609981649707) (w 0x150a5c3c06303b6 0x59a5c4cb6f025a 0x2dda5c5c1610086 0x5825c6c9f90b76))) (q (q (w 0x1abc1764b8f826e 0x22c42f846af8c32 0x87e10f82fe9163 0x2e4607980ff0a85) (w 0x2e4e2b3816b0ad1 0x150a5cac3891365 0x3f42a14b9781f2 0x2afc18940fd8222)) (q (w 0x2afe4ee852c8223 0x16e25ccc1690305 0xd1c4684b9b88ea 0x2e5a468c5db09ba) (w 0x120c5bb4b978216 0x2e7e2618505173b 0xcfc13ec27d0735 0x2e8e23a853c9743)))) (q (q (q (w 0x12c625684b10919 0xbda5d2c1210939 0xdcc1834ba785c6 0xbdc587868c9753) (w 0x2eae2ed869c961f 0x1344400c80102a5 0x26da5d6c0df0382 0x4dc2524baf80ea)) (q (w 0x2bae2678aea9763 0x54a5d5c2e31755 0x183c29c4bb3839a 0x14d63078534976b) (w 0x2ede06f84d10925 0x2ee628583731189 0xbda5b4c50b16d1 0xf2424a4bbb92be))) (q (q (w 0x71c4cb4bbd821a 0x14da5dfc339132f 0x11ec29d4bc183c6 0x2f1630488f09787) (w 0x159a5e3c4750a6d 0x1bc0af43db87b6 0x1c5c4f54bc981fe 0xed41d982e30676)) (q (w 0x2f2e07582f693d7 0x2d425e6c1dd02c1 0x7645e34b51969e 0x1d443704bcf8a36) (w 0x129422684a68ea3 0x2f460ed899e889b 0x2f4e38b868705ed 0x2f563528901176d))))) (q (q (q (q (w 0x27ae40a85db13d5 0xe525ebc7311341 0xaf41cc4bd9968a 0x2f761ef895897b7) (w 0x1a72309c6130bb1 0x1342534bdf85c6 0x2f8e0a384a897c3 0x123a5f2c1d90a71)) (q (w 0x2f9e1d783b301ca 0x248a5f4ca9d1065 0x238c1d04beb8a16 0x2fbe1a382f697db) (w 0x14a25f8c06b02bd 0x140c4914bf388aa 0xa9615280b897eb 0x247a5fbc0a10371))) (q (q (w 0xb8c5f74bf98a36 0x2e160358b8497df 0x1caa5fdc4690a6d 0x147429b472b80ee) (w 0x2ffe04083f897fb 0x484600c2e31751 0x183c2ec88409807 0x176c4bc4c059082)) (q (w 0x301e19d82f492f3 0x15b259cc6991671 0x90e1ef824317c2 0x27aa47bc8f70c05) (w 0x211426785d90c22 0x1f9c60288330b8a 0x20aa3ffc7ff0b96 0x17623ffc7ff0b92)))) (q (q (q (w 0x23c05d49eb8c0e 0x16da602c47317c3 0x2102604c5a508be 0x81c2aa47ff8ffe) (w 0x30360e383949817 0xfea607c51f0949 0x11d41fd4c1188d6 0x305603581649827)) (q (w 0x279440a4c178272 0x17642e28611108a 0x30661d885c91056 0x4f41894c1b9082) (w 0xfea60fc7ff183b 0x240404086ef17e6 0x5ac57584cf048a 0x129c422850306ba))) (q (q (w 0x1ffc09e85c5094a 0x20bc4208c1f0552 0x4f418a882b1836 0xd7660d882f0ffe) (w 0xd761ae85c91081 0x2bae09a808111c1 0xfea1aec35d17d1 0x2fce23a8be98102)) (q (w 0xc521aec35d1081 0xc40b14c1b8476 0x11c5c040298052 0xfb40d08164983f) (w 0x4f45238313094a 0xfb44a883ac87db 0xd743ff813d0052 0xd7460c882e86bb)))))) (q (q (q (q (q (w 0x21042ec860f1066 0xeb6040816486bb 0xe520bcc179019d 0x10bc1e743ed8676) (w 0x22ea417c3f1169e 0x231c1844c1981ca 0x3cc07f86c49843 0x13d404781909847)) (q (w 0x269c29389c6984b 0x309e1b985db131a 0x100a161c2c31261 0x251a498c425095a) (w 0x22d2614c37706f2 0x2aea45ac4cf0bb6 0x176c5ac446188c2 0x3b43134abb899e))) (q (q (w 0x133c3684c2b81b6 0x48446383068da3 0xc3a616c8a71152 0xbda617c049026a) (w 0x4cc4ab42e785ce 0x176c1a3899a92af 0x30c61a285ec9337 0x19a40928ad30425)) (q (w 0x2b4e33c86770c4a 0x301a619c4390781 0x5820fdc1fb03fe 0xd044fc41ff83be) (w 0x288c0a94c0789ae 0x17c15e8ae49447 0x30d61b589b295cb 0x30de11c81390629)))) (q (q (q (w 0x2e261cc5cb0f81 0x126a61dc47b03ea 0x17c0ac49199232 0x307e60f8164987b) (w 0xe92500ca010935 0x27142ff4c3f83ba 0x17f2621c3731883 0x1ea2622c5db0a16)) (q (w 0x133c46547a98a02 0x2fb60ee8bec9197 0x1e8a623c1bd02b1 0x572624cc3903f6) (w 0x142c2944c4b8102 0x10e42dd89ba989b 0x257c2464c4f960e 0x2e6c4d1853e98a3))) (q (q (w 0x160c3db84751347 0x26842f584bf099e 0x256c31886a50e62 0xcec2e487b103f6) (w 0x1f142ed8c390f46 0x18c462441fb8b8a 0x1edc26785ed0e62 0xcec2ed81fb0c1e)) (q (w 0x17242e287b10f8a 0x7ee3d48c390f46 0x26923d1c4cf0c41 0x4dc53f47a98676) (w 0x1ede098890e8f63 0x16cc2dc84490149 0x163c23785b88f8b 0x30e61b0895c934b))))) (q (q (q (q (w 0x1db20fdc1fb0f81 0xed4100435d86ba 0xed65f3835c8403 0x30923b6c60b1871) (w 0x15dc49847c183de 0x226626c88989263 0x27ca3c1c0050f05 0x72457249f3838e)) (q (w 0x1ebe07487ae95cb 0x1e0a59bc1c1166d 0xc45a6478380da 0x1fc3ae4be787ee) (w 0x1b44214c258fbe 0x13342014c398fbe 0x84417c4c498982 0x1abe0fd86ae98a7))) (q (q (w 0x1c3262ac95f05f9 0x229c61046bd8d7a 0x11dc29f4c219152 0x316623a853a98af) (w 0x54c45ec8bd112d 0x21de43b8b0c98b7 0x962586c11b0935 0x272262ec0690472)) (q (w 0x225c24c811b07a6 0x131c24549c983f6 0x7ec31386af0806 0x136450f848a98bf) (w 0x3ba50fc8af1202 0x3be0fd86190c7a 0x5825bec10516f9 0x59a630c13101ea)))) (q (q (q (w 0x4b43884c6383ee 0xcec6134c658266 0x4940774c2785c6 0x17b2633c1210246) (w 0x7245b14c69867e 0xb8c5a2839296c7 0xf40944b4586e6 0x6ca094c307060a)) (q (w 0x1ae41e04c6b83c6 0x143c288894698db 0xb944514c6f83f6 0x11c423280089147) (w 0x14c420c852c88e3 0x29960fd8a648833 0x1c8a541c1fb1505 0x7ec30c472383f6))) (q (q (w 0xe0fd80028c33 0x1fa230ec1fb0c39 0x7ec31347e983f6 0x187e0fd861e8c4f) (w 0x19e2312c1fb0c49 0x7ec33d467983f6 0x19de0fd86768cf7 0x99a311c1fb0c45)) (q (w 0x7ec57b426783f6 0x25be0fd896e95ef 0x251a4dec1fb1379 0x7ec18e494783f6) (w 0x2c860fd8b20863b 0x20b2160c1fb0581 0x7ec5af482d83f6 0x30a60fd8c2896bf))))))))) (q (q (q (q (q (q (q (q (w 0x30aa173c1fb05cd 0x7ec5694c2b83f6 0x1a411c825a83f7 0x31c6303885695a7) (w 0x31ce07980ff1085 0x7f263ac4190805 0x156c336c6250cda 0x31e6312867898ef)) (q (w 0x31ee57882bb128d 0x31f642d820d0fa9 0x16d263fc08104b9 0x185c39f4c81814a) (w 0xa3c14485b48c2f 0x18430c8634851f 0x14142608b5480c3 0x320e28586028c6b))) (q (q (w 0x16c2642c12118b5 0x100a643c58f08d6 0xfc21c8c898c4e 0x14a400f83bd017e) (w 0x12342458499112e 0x1cf448089c10de6 0x142c23e87370e72 0x2cfe0e38b3e9917)) (q (w 0x166c1bc8c4113b5 0x50c2524c41845a 0x323e2c585b8991b 0x95a648c20d05f1) (w 0x1e3a649c25b004e 0x8da64ac0e501ba 0x18740934237840a 0x9a41388366824f)))) (q (q (q (w 0x8f41f4856c86cf 0x3be05f80ee847b 0x325e28485050d7d 0x256c26e80eb0e65) (w 0xce45e54733915e 0xf2408384949933 0xb8c09083069937 0x1afc35883c0993b)) (q (w 0x4cc03588e4993f 0xfa61f48be29943 0x59a5f1c13d0629 0x2212651c1650192) (w 0x8a44ed4ca58bb2 0x32a62808884994f 0x318a655c64d02a9 0x7e429f4c63820e))) (q (q (w 0x32be0908c20995b 0x31b2658c121093d 0xf4452d4c6d8c4e 0x17045d24a5b862e) (w 0x3fc0ae4cb38612 0x32de091849a996b 0x2a1a65cc0f702c1 0x7c6334a87809a)) (q (w 0x12c4ef4cbb8916 0x2ee424f404b809e 0x4d45404cbd8a16 0x3cc1dc4cbf80fa) (w 0x33060f3815f01fe 0x21b42c08b931109 0x330c54e88849987 0x238609a88e09987))))) (q (q (q (q (w 0x251a662c07f07f5 0xcdc33d4cc7853e 0xac0c94cc98656 0x1b0425f879b032a) (w 0x67c0d28a1709ba 0x1fdc429813f028a 0xc4418a888906d2 0x9b42e285cb0b92)) (q (w 0xe4a0cfc82504ea 0xcec45281a5921a 0x17142e588890fee 0x9d665488250566) (w 0x214a1b4c60f10d9 0xdcc13a86c18b92 0x2214412819f101e 0x30ac498419f9952))) (q (q (w 0x17ac4d0822f0b32 0x276c2ff892105ee 0x22a4466895b115e 0xb8c1c986a30d4a) (w 0x9d619d85db06e6 0x1fda3cdc1350629 0x17142e5888904ea 0x32a441282b3107a)) (q (w 0x1e6c4078cc310fa 0x67c3be85c910a6 0x1f41fc419f910a 0x20f62678a168f37) (w 0xe6243ec4790b61 0x94c1224931839a 0x172c4424253808a 0x209415989349997)))) (q (q (q (w 0x88c4d649359952 0xb8c6548825033e 0x2a1a4d6cccb0fee 0x91c4d689350376) (w 0x67c66182730602 0xc4c0d084a4926b 0x330c129813d02ca 0x24d4407819f04e6)) (q (w 0x94c5f38162935b 0x26b41f585c904e6 0x171c2078cc30472 0x221449a880f033e) (w 0x94e49a880f026a 0x103e429883d06d1 0x32942e285c91112 0x332c3fb82530efa))) (q (q (w 0x94e4428ca9104a 0x181c436883d1111 0x22144128ca50c1e 0x2e1c170480f9952) (w 0x9cc129826d048a 0x1df46548cc3033e 0x172c3fb419f901e 0x22143608885033e)) (q (w 0x231c3b78602833f 0x142c09083731772 0x6ec5c7886084a7 0x1884299850b01a2) (w 0x1cbc37984cf0a52 0x172442984cf1342 0x16040cf85b508aa 0x27ac444833b0afe)))))) (q (q (q (q (q (w 0x172c3fb8501104a 0x9b61148c26833f 0x67e2ec819f06d1 0x32f44638561138d) (w 0xdcc129850b1772 0x103c3fb42738242 0x20942ec85cb0b92 0x1df44f588890a02)) (q (w 0x130c541419f833e 0xda6081816085c3 0x1dba207c90b0735 0x248c2bfc8c5118e) (w 0xbd22c0c3730242 0x142c65846c1841a 0x1df60a484a48edf 0x1fde28685990bf9))) (q (q (w 0x1c22407c4f112a5 0x4fc53948258c46 0x2186062896e90a7 0x187a436c4d90bd1) (w 0x189a444c677044e 0xfb2462c11b023e 0x135c52a43ed839a 0xec01c8cb29217)) (q (w 0x99c335403b8242 0xdbc33c493583fa 0xe0c1d449ad86ea 0x29ce23e8a1e94ab) (w 0x32d24abc06312ad 0x134c59d4a8780ea 0x2e3e092861e9677 0xe4c4ed824b05e9)))) (q (q (q (w 0x92e35586990c62 0x4a609480030c81 0xda2320c457128d 0x73c5ed436983d2) (w 0x3296076861e97b7 0x5520cfc19f1109 0x189a442c059023e 0x11044884ca9824a)) (q (w 0x1382658c5110932 0xf02342c6850dca 0x1ae437384e10802 0x56408f88c5037e) (w 0xf441fb805502aa 0x1b96619849889c3 0x17aa373c50f0805 0x23146244cb38b0e))) (q (q (w 0x330e1b985fe997b 0x55421f801b13a9 0x5d40d84ccb893a 0x225c2588cca999b) (w 0x11f4246848f083e 0x83419c82fc8963 0x8c631282309997 0xbf2667c8cd15f5)) (q (w 0x32ca668c337041e 0x182449c4cb3867e 0x11d41f84cd383be 0x335e120856c99ab) (w 0x15ee2be857b0e2d 0x3366104833705f9 0x180422085e10805 0xe0c1d245e18c06))))) (q (q (q (q (w 0x2bf61bb8afc99b7 0x83417182091171 0x337e04c805299bb 0x33862f1831b0c01) (w 0x24e2671c4390a61 0x131c35f4ce583d6 0x179438b4ce789b2 0x107c35745e58cee)) (q (w 0x3392674c48d091e 0x4e43714ce589ee 0x272e09189ca99d7 0x25da13bc19f04ed) (w 0x67c4714977833e 0x28160cf8a0491c7 0xd4a1aac19f06a9 0x67c3944353833e))) (q (q (w 0xd3e0cf834e8e53 0x2a42146c19f0519 0x67c4f14a91833e 0x2af60cf8abc93c7) (w 0x22390c19f0e41 0x67c1694009833e 0x360cf800c85a7 0x281a008c19f0021)) (q (w 0x67c5a04a07833e 0x27b60cf89ec9683 0xb0a58cc19f1631 0x67c23842c3833e) (w 0x2fb60cf8bec88e3 0x49a0cfc19f046d 0x1b8a11bc35d017e 0x2438c4ced825a)))) (q (q (q (w 0x33c60a2830e99df 0x1bd21a5c6230695 0x1d0a679c0090022 0x2b3656681e103ae) (w 0x33be008800d19dd 0x33d647182c30741 0x33de00480110a85 0xb0a67cc2c30751)) (q (w 0x33ee1d583a506fa 0xd4439082c30fa1 0xcec2f842c399f6 0x33ee2de82f48fa3) (w 0x33f619583370cf1 0x1a3a67fc3410f09 0x3943f74d0183d6 0x33ec2f64d038eea))) (q (q (w 0x1d84075876699f7 0x3943bb4d059412 0x77c3c94d078fe2 0x74c3c24d0983a6) (w 0x343616e825a9a17 0x1c42687c05702ad 0x9da688c0f301fe 0xe1c13b4d1382ea)) (q (w 0x45c4734d158712 0x8de07682369a2f 0x204a25bc5dd096d 0x83c17a4ceb99d6) (w 0x3467b4d19866e 0x33ce0068cf299ef 0x100a1bec37d04ed 0x2b1420c88c50872))))))) (q (q (q (q (q (q (w 0x142c0a780e30a62 0x5d467a4d1b8762 0x25268ec19319eb 0x63c1d0843105b2) (w 0x33d667a88e31a3a 0x30fc1d582cd11c5 0xdf61c0837c987f 0x2e260b08b8b1711)) (q (w 0x1c425c5c29d03f9 0xbd268ec13f028a 0x118c29d4d1f850a 0x18544f64d218c12) (w 0x3454507827693db 0x2ba65748392941f 0xd544d282a7190d 0xa0e14182129a47))) (q (q (w 0x2e2e4ed8b8b0c05 0x2b0426e83471519 0x7fe09a81fe951b 0x34960a2813f1085) (w 0x349e3ce80df0efd 0x1bcc44b8d1b0931 0xd2a68dc47d13c2 0x107c342434b850e)) (q (w 0x2da42688b528d0b 0xd045104b5388fa 0x21c48a4a218bb6 0x343226dc4db077a) (w 0x4cc4214b6980fe 0x253467a4d29825a 0x15a2449c3591126 0x139c392494d8b46)))) (q (q (q (w 0x123c51f88ba99eb 0x3e45354a3f88fa 0x34b628e87249a57 0x2962690c51d1a41) (w 0x1dfc3ce8d27037e 0x142c5dc88969a5f 0x12c2699c1211a63 0x1a5c480864b13c2)) (q (w 0x4b437a4d358d26 0x34e609686c29a6f 0x34ee080835305fd 0x101422283cf07f5) (w 0x88c12c4d3d969a 0x32ae65586e09a7f 0x178c1748b6d1625 0x2c4e2678a588bc7))) (q (q (w 0x34fa5b6c58718dd 0xec0aa4d3f840e 0xab615681568077 0x155267ac4f519e9) (w 0x258a6a0c58d078a 0xdd45744d438422 0x334410882e715d3 0x1cdc36b863105fa)) (q (w 0x351624788170d4a 0xfaa676c13319d9 0x351e1fb83fb088a 0x32726a4c5970ad5) (w 0x12c26a5c1211a6a 0x1a34453864b12ce 0x191c0aa44b18d0e 0x353e68a83129a9b))))) (q (q (q (q (w 0x225a69bc1331a6d 0x133c28589a10c52 0x354e0758b529aa3 0xb8c4f4895f1931) (w 0x355e0e98a869aab 0x24ea6acc2a1048d 0x34d425883091a7e 0xc2617180e51082)) (q (w 0x12c626c84c7128d 0x1c92412c8250b11 0x233c5f54d3f88c6 0x1b9429448cf9342) (w 0x123448185288dcb 0x357623585b89ab7 0xdbc1ba82bb18dd 0x2606511898118b6))) (q (q (w 0x326257fcaff0729 0x5dc0c84d5f92b6 0x358e28588e69ac3 0x140c44b4d658242) (w 0xf541e98c889acf 0x35a61e88d489913 0x210a6afcd5f0d25 0x312c54380f3186e)) (q (w 0x123a543c13503a6 0x240417c8ce90042 0x193c3334ce992b6 0xcac10984c102de) (w 0x409180c7066e 0x33a417b82f9091a 0x3554171895b1202 0x352443f400188fa)))) (q (q (q (w 0x5be1df8d42818f 0x1792327c751112d 0x34643728541045a 0x18c445386ef060a) (w 0x1b5c36789010d32 0x15845c545e585c6 0x229c4668a4f0c06 0x1a6430e89e70cd6)) (q (w 0x258c36b86cf0422 0x4941b9847d091e 0x1232372cd310246 0xefc65e45e58bca) (w 0x1d4623e848f091a 0x1bbc6298cbd0a59 0x1d4436b89010c62 0x209a4b1c1cd01ca))) (q (q (w 0xf443894b8b8c16 0x564527853100aa 0x240432688a70dde 0x1c92389c6d70d9e) (w 0x1c9265ec4e509e6 0x2a2c29c8b6b09ca 0x8bc1ea8a569a87 0x3556545886e9a93)) (q (w 0x35ae5b585170e49 0x35b66a981d30f39 0xd7c1a888e319f1 0x350a61fc1dd187e) (w 0x33e6437877f03be 0x77c67c8d551ad5 0x326267cc86f0efe 0x13dc3ce80eb18a2)))))) (q (q (q (q (q (w 0x35b46254d43897e 0x1c94691895c9897 0x1f0c6908c590a2e 0xe42691c1d909ee) (w 0x228c4d6867b056e 0x192c4ad86a919a2 0x6fc19c80e50c8e 0x56402d88c49aab)) (q (w 0x100c34d8d5502a6 0xce4072847d09b6 0x35ae2878511037e 0x2743308b9918d5) (w 0x123439281170dae 0x12fc27284f31a5e 0x35ac3ae81e31786 0x534420847d0a06))) (q (q (w 0x1e740df833901ca 0x345411d83169733 0xd9c643897d014a 0x1c94237858f0bf6) (w 0x1f0c62c8d210a2e 0x6d44be8d1486cf 0x118c330818302d2 0x123439286d70a3a)) (q (w 0xd9c25f84e509e6 0x5a63ce87c308fa 0x23146aa805b14e1 0xce426d84030d36) (w 0xd9e23e80e5037e 0x61405389ad0721 0x18c4330815919a2 0x1b5c31286ab0c9a)))) (q (q (q (w 0xce4072848d0f5e 0x345418b40a7837e 0x136e6a9879c8723 0x1a12176c6ad05d9) (w 0x293452c84ab087e 0x11740e48725147e 0x2f0c29d875d08d2 0x21042f3847d0a06)) (q (w 0x21bc0ec817d0242 0x1b8431888a48d0b 0x321444b864f071e 0xe3e09082e301ca) (w 0x6fc64c8a351831 0x350c342464f85c6 0xb8c072847d10de 0x1a16327879d071e))) (q (q (w 0x256c33d83371149 0x191c624836d06e2 0xdc628488ad14b2 0x2292356c1cd1766) (w 0x10fc4ad8c290686 0x22b452c8647083e 0x6f460c8a3f149a 0x1c942558a330f3a)) (q (w 0x14ec3ae846908ba 0x394420847d1786 0x21bc0f285030242 0xb641b589f0883f) (w 0x18c43ae8c9d114a 0x1e7436b81bd0d32 0x12fc27b8a59091a 0x39423e81e5083e))))) (q (q (q (q (w 0xfaa20fc12110de 0x1c8441785a50b46 0x16e41d185b70b16 0x1bbc295845505b6) (w 0x1e744f484d11202 0x121c2cf838303ae 0xb0c0dd847d092e 0x100a29dc50b0f86)) (q (w 0xef435a8c490bca 0x1b9430e86270c3e 0xdcc285847d02de 0x167e6988123024a) (w 0x1ab22dccc8b0bc1 0x39418087ff08fa 0x33721c7c121071e 0x4946a445e58416))) (q (q (w 0x1ab648b848c8c3b 0x6d235ac96713d1 0xf4452b47af91c6 0x20be2b485670446) (w 0x245e075891713d1 0x30f24f8c1cb1429 0x83449d4a158396 0x32743498d3512b6)) (q (w 0x225a519c0e50242 0x165c5c94a3f9956 0x17962f282f8949b 0x123a5d9caa904ed) (w 0x240449d8bc38aa2 0x225c37086db0c62 0x3066072847d0242 0x16c22dbc5a10b6d)))) (q (q (q (w 0x17dc3928b1d0b42 0x2aa45a044eb89d6 0x314462945f7874e 0x27c13b4c5181da) (w 0x4941138a00813f 0x7a43e18a909403 0x245c3ce83610efe 0x27ac23e820d05c6)) (q (w 0x31ae0ee8cda922f 0xc4c07584d11a2d 0xd7c1b0837d0f3a 0x204428587c318d6) (w 0x321e03b8cb498d7 0x31b41fe84010b71 0x2fc22dcc0ed1856 0x1f7a5f8c8431a52))) (q (q (w 0x1f0c3bf8917187e 0x27ac3bf8c6b13d6 0x30fe2e68878922f 0x245e30589eb122e) (w 0x245c437860d19f1 0x267c3ae491793d6 0x322e035884298d7 0x27ac48b85d10ff1)) (q (w 0x32ae1af88e2922f 0x25a21bec37d0621 0x1bbc29449698102 0x336e2b78c3e996b) (w 0x28523d0c9690f41 0x27a43ae86d70c9a 0x75c3ce88e903c2 0x204266ec0e508fa)))))))) (q (q (q (q (q (q (q (w 0xe941b58a330706 0x245c420888319ba 0x142c20f4d1793d6 0x154184441f9106) (w 0x48420f8c19147e 0xb0a184c88301ca 0xc24408853b11d2 0xb0e48b89eb0f86)) (q (w 0x25244f58d170fbe 0x22945918810883f 0x6f40ac864712b6 0x238c1d4895500be) (w 0xd7c194887f19ba 0x28243e1872106a2 0xd6c3fc83610f3a 0x6f648b89eb083e))) (q (q (w 0x67c184837d1021 0xd6c3fc81bd0fbe 0x245c20f835f06a2 0x67e4f5887f0f86) (w 0x6f618b823f1765 0x336a0cfc60b033d 0x23743fc423f93d6 0x8fc3ef85e70586)) (q (w 0x67e0cf860b13d6 0xa0e49d82831149 0x209a161ca3505f9 0xbf20cfc19f13d6) (w 0x1b6c31888170aa2 0x117c2db43098dc2 0x107e2f089ba86fb 0x19e20decd150379)))) (q (q (q (w 0xbd468c822519c2 0x1a64318873d13ce 0x16e44dd86e113c2 0x83462886250d5a) (w 0xb8c2858a0106e6 0x14ee698812308fa 0x2bec1da8ce30ea1 0x23344b386f31376)) (q (w 0x316c343868d114e 0x11f410680e505fa 0x2e621dac1cd0a16 0x138424c850317ca) (w 0xef425f83b510de 0x123c24683bb077e 0x1a34453864b12ce 0x11f407282fd0d0e))) (q (q (w 0x210444185570bce 0x2892270c20d033e 0x167449445b78596 0x189459089ad0cf2) (w 0x46c3a8848f077e 0xcdc1958713023e 0x3941da81cd18b6 0x142c420888308fa)) (q (w 0x5dc0498724876b 0x107a2dcc193032e 0x189c34388a7119a 0xb8c23e816f05f2) (w 0x142c1b987bf0246 0x107e03b8c8a82df 0x3440c9815d02e6 0x1ab626681d302de))))) (q (q (q (q (w 0xf6a46ec17b0979 0xe1c19343db8b42 0x17ec2c8827702f6 0x1e744ae84eb0e4a) (w 0x1f0c4a4819f1aa6 0x5ee59183db0b8a 0x164413b851711b9 0x13dc4ae85fb0e4a)) (q (w 0x33e2193c5c50f86 0xc9c3ce833909c2 0x67c591817b10de 0x5ee2e283db1292) (w 0x5bc39280d114f9 0x12fc266895d03a6 0x354c29d8a010f3a 0x28cc3bf8cf90a16))) (q (q (w 0x5ec40882e306e6 0x2104441855708fa 0xf6c4a4820d033e 0xa842d9417b8b8a) (w 0x1e741aa85a3129a 0x17e42708cf91aa6 0x1f0c0cf817b0652 0x31ca0bdc5c51292)) (q (w 0x74c0de85b9155e 0x1e741ed87c3026a 0x21bc1da877f1aa6 0x45c35641bd90f2) (w 0xb8c698853b1402 0x1e743bf81bd1022 0x21bc2858d53076a 0x5ec30485f30bea)))) (q (q (q (w 0x220c4208879041a 0x11f42ab85c51292 0x7345aa417b833e 0x23fc65341bd81ca) (w 0xc9e17183731932 0x25c21dac56f0fe5 0x2cac43c43db924a 0x1e4a0bdc17b0b8a)) (q (w 0x17340bd44e1837e 0x13ae0e98ac282f7 0x223227bc2231ad1 0x11f44b182f71492) (w 0xc244e4453b81ca 0x14ec2de8d45077e 0x2e0c246453b8c6a 0x17ce2e287de8b67))) (q (q (w 0xdbc541417b82f6 0x22822fac6010bfa 0x34540dc45f987a2 0x23fe09a81648d5b) (w 0x5be1fe855102dd 0x55a2a8c6471429 0xb944a3491780b2 0x255668a89b2929b)) (q (w 0xbf24aec20905e9 0xf6c4fb4963834a 0x272608b8c6a87b7 0x23344ad897105ed) (w 0x28261c986a30d4a 0x34da512c1031845 0x18244d24a33826a 0x28fe3048ce4934b)))))) (q (q (q (q (q (w 0x1fa2407c1d9101d 0xebc35747e98766 0x49e1ae81268d5f 0x31b2077c35d01dd) (w 0x7c44f64ac38762 0x8de072823693db 0x327a1d7c3af13a9 0xec464449d58762)) (q (w 0x18d624186349647 0x17822f1c3770bc5 0x2bec53245e18762 0x2e0e3f48c5e94cb) (w 0x224a399c3470e65 0x2bec2f0489383ae 0x2bee2b788088bc3 0x1f5a5d9c56f10cd))) (q (q (w 0x133429d4be5953a 0x316c08f847d037a 0x1b920dec50b039a 0xc043ff859f02de) (w 0x5be69881250a16 0x24046748bc305f1 0x14ee37086db0c62 0x4d460b8d1102c1)) (q (w 0xdac4b1459f83a6 0x6f60de887e8dcb 0x14ec4d6873d12e1 0xdd45b9496393c2) (w 0x142c527826713c2 0x15a41e887010b2e 0x155c11d89070aea 0x258a5b9c2491106)))) (q (q (q (w 0x1d441df888d0c4a 0x316c247811b023e 0x210423e850b0e26 0x2dcc43f81cd1106) (w 0xe3c40883370656 0x1c4e4f5819f1106 0xc240de8a4b120d 0x2044420847d0e26)) (q (w 0x21e40cf8883071e 0x1dfc43789eb0b9a 0x13241b341bd93d6 0x5a40f1875d014e) (w 0x45c08d811f07a6 0x2e641848c5b0932 0x20441c6884108fa 0x21fc29288830d0a))) (q (q (w 0x348c3ce8339037e 0x1dfc0cf817b0c12 0x6f461f89eb0ff2 0x29e4f587f902f6) (w 0x1e7408b81bf18b5 0x8ec69183911732 0x182434288110f86 0x14943bf8883033e)) (q (w 0x173443c80a713d6 0x6f423a860912fa 0x29e4f587f902f6 0x136a0b4c5171a59) (w 0x67c3fc886f150e 0x2bac053817b13d6 0x5ba0dec17b014e 0x21bc441817b0492))))) (q (q (q (q (w 0x1fe40cf81bd1022 0x1574063416f93d6 0x279c30183d10446 0x14ec34987371376) (w 0xb8c420847d0002 0x48c092850b06e6 0x27ac0cf82491a62 0x5ec3fc886f02de)) (q (w 0x64f581bd1022 0x46a18cd3014d 0x67c23e87f905c6 0x17444f581bd1022) (w 0x34545588a0e8003 0x31e0df8152814f 0x210a0b7c6330c89 0x82c17c41bd806a))) (q (q (w 0xd9e1ed83948613 0xe3e0e381cd0ec1 0xab602f81c90559 0xdcc2cd8b3916b9) (w 0x49e1ea81268723 0x1dfc06881171895 0x20421edc86f01ca 0x1b8454386991802)) (q (w 0x11f428583db0936 0x1e74437817b033e 0x1fe4072877f01d6 0x67e2e889eb0002) (w 0x1dfc0758d010f39 0x3440bd819f01ca 0x17444f587f90002 0x5ee22e8bfc8003)))) (q (q (q (w 0x229c4dd83d10ad9 0xf6e2ac8498833f 0x1b1222ec0011289 0x83453344c98b92) (w 0x14ee45f815289b7 0x14ea2aecb0714c9 0xb9a29dc4850236 0x174666882fd0422)) (q (w 0xc52319c9ad0729 0x313c2984685840a 0x1d462208cc68e27 0x2ca45fc6851a9d) (w 0x68e0bb81a308e2 0x11c628e809d0371 0x2740dc84470171 0x246e48d849892c7))) (q (q (w 0x15aa4bec5c91031 0x17f41b5859714b6 0x142c0cf85bb1136 0x241a0cfc8cd114e) (w 0x7640d145fd8772 0xcf433c41a38116 0xd0c33c489b865a 0xb9417b49078662)) (q (w 0x127c6b48918941f 0x19b2525c8a7119a 0x13dc48c4a5b890a 0x1a42533c76f1842) (w 0x3ec421469181f6 0x126c1bc8a5a950f 0x1ffc4538c2d1842 0xe6a52dc1210602))))))) (q (q (q (q (q (q (w 0x9ee19b82fd04f6 0x48445388cd14cd 0x344c0db4a678a16 0x111e22484470562) (w 0x127a1a8c3511681 0xecc24c40418082 0x26b449843b18762 0x245e08f89168767)) (q (w 0x7ee106820903f5 0x484610804114b5 0x27144bf4041914e 0x142c1b98c011772) (w 0xe541b78b2092ff 0xb8c0fd4a5b8736 0x420fdc3010ffe 0x120c24d4ab192f6))) (q (q (w 0x186431e80f08907 0x121465b40f186ba 0xde411289da8c7b 0x2c860978c1a95d7) (w 0x3259cc0990165 0x24e2224c4290892 0x77c5b9c60909de 0xf5e33d83d69733)) (q (w 0x314a0d2c1a50d81 0x28d45d34bc381ce 0x231c17b4a3582a6 0x191c322895b114e) (w 0x2ff62b78878918f 0x374463c8c702a5 0x6c425d81b89833 0x26ea25dc09b12c6)))) (q (q (q (w 0xb0c0ac49638b82 0x32606481128587 0xe62089c89f1939 0x8a44fc375056a) (w 0x2772011c0b70522 0x9da148c52d06d6 0x70445d49bb8596 0x308606882fc93bb)) (q (w 0x2312611c07d07f5 0x18f46544c2d80ba 0x229c38943b18762 0xfc4ea463d919a) (w 0x2e3a389c4990936 0x34c3134b8f8246 0x28c1584c3f81c2 0xf5431240a38b4a))) (q (q (w 0x79449c42b18cf2 0x117c23580088b4b 0x47c1ea849e9897 0x12162428b0c989f) (w 0x2e2a586c0bf01e1 0x15bc40f4b8b8c0e 0x317e090897e98a3 0x31ae15f86230cf9)) (q (w 0x4841398bb916f1 0x73c3a142738a16 0x24343604743838e 0x24360e383390736) (w 0xbd25bcc3730f95 0x19ac10882670656 0x49468c81fd0cda 0x18c44ed89cb060e))))) (q (q (q (q (w 0x208a0fec2e30d32 0x172c3fa8b670c22 0x15dc3018737115e 0x30741b585790afa) (w 0x1292108c5c5110e 0x176409e82110a06 0x220a108c80d1106 0x333c393466b953a)) (q (w 0xdac0a483128cdb 0x2ee62e588829397 0x2142636c9bf0919 0x1404411883d0b92) (w 0x32242e288869913 0x322e07281529913 0x2ee43fa8c891105 0x8443bd866b10d6))) (q (q (w 0xd1c4fc421190be 0x217e0e0866b89ae 0x101423580a5051d 0x135c5094bb984d2) (w 0x2222644c341038e 0x160c5b34889844a 0x339c26580f0993f 0x3c61ae861f0d7e)) (q (w 0x2682654c60f10e1 0x233439889230a4e 0x9da65bc6870c62 0x6cc61d832505ae) (w 0x118c2db8471013a 0x266c42b432583ea 0x12f400844719096 0x34f40d0819b0d8a)))) (q (q (q (w 0x20460d82171772 0x2b4c63f85c7075a 0x5f42e282d109fe 0xc4c3d981351a9e) (w 0x20447f81d30f1e 0x17ba0cdca9d026a 0x3ac26e82f7131e 0xd345a041a1868e)) (q (w 0x13fe5638a91157a 0x17be0758bbb1581 0x30023d9c4e511e1 0x23fe40882e31abe) (w 0x1eca157c2af0715 0xd7c2fd438b8a2a 0xf64250435f8b22 0x1eb628c87ac8f67))) (q (q (w 0x17ea3d9c5190f65 0xac04a439d873a 0x3352015c1950326 0x4400483b71632) (w 0xe744d24095801a 0x2542798a8b0b1e 0x2a4a1cec4130c1a 0xe2c1ce45fb83ca)) (q (w 0x6c249439d8c1a 0x1bdc32680e302b2 0xeda4d2c6ef1202 0x2bda545c14b0286) (w 0x2d940a98159006e 0x1dc096871a957b 0xd144ae4ac780fa 0xdc00d87e892bb)))))) (q (q (q (q (q (w 0x54c0ac8493091a 0x2bc615b8af095a7 0x1cc42e28a9d08e1 0x289c40c8ccb0c62) (w 0x306c3e985cb0fd6 0x28943c785c7109a 0x4d406883150482 0x74c4f9878e8483)) (q (w 0x4d44d9816106d6 0x176c12085011032 0x2a7442585c510ae 0x11c62e288568483) (w 0x66c0e98c170489 0xdac15489a90f1e 0x1fac2858313062a 0x4d454e884b08e2))) (q (q (w 0x2272513c5cb0482 0x66c51388490482 0x9060e486d88337 0x10a620284291901) (w 0x17f2089c2e30225 0x8ec12c8c5d00ea 0x8142b645fd9642 0x1b4a2b6c7b507be)) (q (w 0x83419d86c1196e 0x1b0a44ec37305c6 0x28cc3424a278ade 0x2c003800f0dea) (w 0x150c44e87c68d0b 0x2a744b486070f72 0x2c003800f0bb2 0x172c38c86cd0d0a)))) (q (q (q (w 0x3c003800b0f86 0x150c2e387ba8a87 0x144a2a1c7630f86 0x13d45fd45138c5a) (w 0x36c076812889eb 0x36c652462d85c6 0x1d8e240848c8d0b 0x2a2244ec98f1335)) (q (w 0x14042a1496989da 0x2c003800f1086 0x29265248ba49467 0x1c52544c4f10929) (w 0x10ac29c4bbb83ca 0x14e6271853897f7 0xc5a61ec1c91879 0x29a62ec1490706))) (q (q (w 0x4dc4b64c7f8292 0xb8c19d8bd892db 0x3540718624994b 0x331e28c891e996f) (w 0x32b2667c515123d 0x1baa656c61508f6 0x2ce2669c12f0272 0x2924452406780ce)) (q (w 0x17044fa4a4988fa 0x18be31782fb0b7a 0x33ea36cc1cf0db1 0x17ba4fac95b115e) (w 0x137c4a345ef868e 0x29a61148a6899ab 0x1b4a56bc1ed15ad 0x13a40044cdd8676))))) (q (q (q (q (w 0x16545cd4ce189f2 0x3741a382fc99c7 0x33a621f89d499cb 0x19fc08f8d0f057d) (w 0xa5c33c82670c4a 0x116a67cc39b072a 0x33ee299852d0876 0x34061a081c30735)) (q (w 0x14d268bc5150949 0x40c544446388c6 0x12ec1508cde8a6b 0x14da25dc0991312) (w 0x1704546498989e2 0x3744fb4a898b7a 0x17fa546c2e3037e 0x233407889230886))) (q (q (w 0x1a8c00e80d7007a 0x33744fb8bd909be 0xb8c4c68a13072a 0xd041b98a8d0bb6) (w 0x2a360688cca81e3 0x357266ec07d1825 0x142c5984cdf8b26 0x2c641ec80089663)) (q (w 0x180461a87e29633 0x248a490c5db1242 0x24e24e6c7a7139a 0x15bc3f84d218c1e) (w 0x11cc5ad4d238b8e 0x34be2e387f09a5b 0x2d524ebc2d913ad 0x14a269bc4cf08fa)))) (q (q (q (w 0x350e26789cf939e 0x22226a2c34f074d 0x14043fc4d4985d2 0x35561948b309aa7) (w 0xd3a2bfc57f1129 0x28140eb8a910592 0x142c090857e8593 0x357622b8528940b)) (q (w 0x6d21f7c3ef0929 0x3ba6afc14903ae 0x22344a340ef807e 0x7345d887669ad3) (w 0x2a0c2e08a1e9ad7 0x176c1b98cc3060e 0x294c2868abc9adb 0x14846774a5389a2))) (q (q (w 0x50438c4cef8a3e 0x78404d80229adf 0x4dc5e84023858e 0x23064608cc2858f) (w 0x2461e380910869 0x31fa6b8c0631671 0x50c18a4c7f83aa 0x7cc16f80ba9ae7)) (q (w 0x25ae081896a83e7 0x35ba6bac5c90ff1 0x1e9c3f24d6f828e 0x25a23d3c1e103aa) (w 0x13a46b049698c2a 0x35de1b98bda9ac3 0x27a2335c5db0cd5 0x18c407589bf937e)))))))))) (q (q (q (q (q (q (w 0x35e637789010dee 0x18f26bdc13711c9 0x11b4033463d8a16 0xb4c1bf8ccc80cf) (w 0x1240d8446d83aa 0x301a18bc175062e 0x1ec6864c07838e 0xf8e1f18cd6999b)) (q (w 0x335e3b880010ee5 0x218a686c47d0bdd 0x12da6bec8550002 0x340225bc47f098e) (w 0xedc1fb4d01857a 0xf0c6084d7f8772 0xa5c20d89469b03 0x2b841cd83950be2))) (q (q (w 0xc6c1a545f19742 0x2e8606e8c468697 0x311e20284090a45 0xcfc1c982810bd5) (w 0x225414f89109b07 0x315662a848e9b0b 0x361e27184ed0e49 0x11f409086df0615)) (q (w 0x36260ba81b68dbf 0x1df2669c13d19a5 0x147c5d8477d8a36 0x2b1e0218ac69b17) (w 0x357a60fc139183d 0x15dc1a54d5f8706 0xf5e2bc83d68697 0x13fa053c1d5014d)))) (q (q (q (w 0x104c04a44ff8c2a 0x104e2178428812b 0xc92156c2bd0559 0x98c57843258a3a) (w 0x10a6225844684c7 0x18b2131c26318f5 0x1a7c2f8444786ba 0x1e0407287fa8897)) (q (w 0x27d42c18c0a8be3 0x22bc1dd84890fa2 0x7dc5d144898676 0x342429b462d8c2a) (w 0x2a242f7469f8a4a 0x18b425c89389513 0x244225cc61503ee 0xcfc5b143db87b6))) (q (q (w 0x8c42bd840295e3 0x47c08d8121118a 0x15dc2be826516ce 0x17b2118c8c50806) (w 0x315a132c5dd095a 0x164c21a457b8c1e 0x4845bb40938126 0xd1c46b457d839a)) (q (w 0x4c409d871091af 0x302e08282fe9747 0x330a033c08f00cd 0x185e0df83730c2e) (w 0x4845d28ce90935 0x1740718d4c98af 0x2b0e4ea8ac314e6 0x22bc5398d83128d))))) (q (q (q (q (w 0x2e9437086db0d56 0x89411482271586 0x160418585110a1e 0x89e090847d06e6) (w 0x2b0e02e80e302a9 0x16f41818d831111 0x1c52181c2eb05d2 0xc2a38ac51b17f6)) (q (w 0x1ffc1b983070606 0x145c29c43038602 0x222669e83ea8a73 0x1bf434c873b1181) (w 0x330a37ec3730dfe 0x1e6a37fc5690b2e 0x32a239dc75f07a2 0x2d42460c5d90a4a))) (q (q (w 0x304a216c3f1085a 0x13c45de497792ee 0x5dc27384bc97f7 0x32a62b0891898f7) (w 0x21ea674c6ab1aed 0x27044464d098b8e 0x23dc64182630e72 0x306c4408a831252)) (q (w 0x21c42858845110e 0x18f26a6c47d1182 0x3636322864d0dee 0x278439e894f1905) (w 0x14c421c843d149e 0x253c47b443d8a16 0x229c52784390882 0x10f6285843d0dda)))) (q (q (q (w 0x3422641c8c11115 0x363e44587e10ade 0x16f44668c350c01 0x364624789610d9e) (w 0x142c62d81170879 0x1b8221ecc8310e2 0x100c38988c5165a 0x18d462d84cd087a)) (q (w 0x211444381cd16aa 0x320c438850b08fa 0xfc44e08a50965b 0x364430183bb0e72) (w 0x169c2d48597186a 0x1e042ec8b931282 0x142c445847d165a 0x169e64188711102))) (q (q (w 0x27045ed873b149d 0x180c39f87390d56 0x2e4c2d48597186a 0x21c4285888b0bb2) (w 0x237c2f8473b9906 0x22043f085a70e76 0x20a22d3c8131b1e 0x222c2d3873b8a02)) (q (w 0x2946280888a8b4f 0x233431385e1149d 0x1a1c1df83bd114e 0x142c23e8c9112c2) (w 0x22a457545e1841a 0x35dc36986a319fa 0x2f44312875f039e 0x8342f080d101da)))))) (q (q (q (q (w 0x48c2e587fb05c6 0x1e043df8117024a 0x29444148d3306e6 0x1f844458845110e) (w 0x169c64188710a16 0x178665385708b4f 0x169c43d85c71115 0x229c1d888968b4f)) (q (w 0x32444b08687077e 0xb8c23e8a011856 0x45c1d643b1841a 0x169c641887112fe) (w 0x1efe1d685a68da7 0x2ddc2688baf0f3d 0x1efc08b812f19d6 0x20a428586d31026))) (q (q (w 0x320c438847d0c22 0x176444585a70f02 0x74c3cf412f9116 0x58c0688b530da7) (w 0x1e046418871022e 0x2ddc26886d28f7f 0x20428088290f7e 0x21c423e812f0a16)) (q (w 0x1e042d3888b1906 0x6ec54b8cec825f 0x20a44eb875e8da7 0x4540e381c5005e) (w 0xeb465186d30f3e 0x4bc0dd80810d1e 0x21c42d382ef0f02 0x321208ac4871906)))) (q (q (q (w 0x11f409088bb06e2 0x3532097c1cd01ca 0x1a6c4d683670656 0x13346a7843d04f2) (w 0x18d462d8b55022e 0x73409788130a16 0x11f43e38845110e 0x169c4458c8310e2)) (q (w 0x222c39d811501ca 0x4be4448b4c822b 0x45644581151281 0xdc609d81310dc5) (w 0x222a21ec5ad1605 0x4ec60a45ad8b96 0x54c61681588c6b 0x354c58487e48d1f))) (q (w 0xcfc2c38a2e8da7 0x35d43f5473b8572 0xa4c21985948f7f 0x10ce2858d848527) (w 0x2cac11f196d 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,16979255381),(1,1805979735667294212),(4,119860593524869),(6,119860593524871),(8,119860593524883),(9,702641815212294172),(17,62871669760841434258440337),(20,108312164221061),(21,544755279439118145865691381904),(29,6937351691901245574964989965533191),(32,1022569303526504009374862876676),(36,113260906021007),(37,67102725657544451289251975),(48,19948751844240868136501252),(51,923325895078453383),(57,112713230590085),(72,8707854109071897763973),(73,8117504253867792375965),(74,1013429777355882700),(79,837764099563708551),(81,932349588282925222),(82,131407076245678),(83,67102135271651103778979985),(90,7674638251220450508936),(96,1270046982634954773),(98,12544200348019135275027),(99,10330469431197724491796),(100,6641530511650326749316),(101,7010483406423381401742),(119,21460351885657318893985796),(120,37782842865465004040388637),(126,7859128219301800099880),(136,12752183431),(137,26296424243129542303227924),(138,138546787311701),(147,255041944849045820856086970372),(148,51509329287318229683920247373133037572),(151,69521647307025666718875780),(180,136354543165644),(181,1121523314164293729),(183,1265541735216627734),(188,986374640124461203),(189,123709823770784),(205,1121512867729973332),(206,127008023117960),(207,15238051037014467027031),(208,37783433354946639397535773),(209,68007870329103000978653317),(210,250083535267882063511752671273),(222,136349240819719),(249,7674714813513627435144),(253,421967749017621098016838501415330152333316),(254,4828255632155160073100154185134072239816556584),(255,123707340300436),(256,216060880781411),(264,7181353014),(265,10773348923201055662084),(270,810742502202318980),(271,68915708509051679579209860),(272,1026919682631049348),(275,28317988185936561297284965195761011038804464836626),(280,37729248325347791434723999827214144285145443786756),(283,3136189716049103593478),(286,127008022798471),(287,16979386409),(288,11806208974137992618001),(289,127008022905000),(290,1035923583082487942),(291,1035927981531652230),(293,1072075721353374567144484126761),(295,8412530502476195242009),(297,4058720593213074628633),(305,2150158271677774314969489882955825),(306,1711436584253612092),(307,1769972931565568044),(310,37782732329121247551463465),(313,3800466176181140906009),(314,309516142797443911269879291952),(315,102266259734690),(317,96725429056282854917668884),(318,940931148534558564588571697184),(321,6247705145133938837241673724141572),(326,9445868003702574022860),(327,130855843766437),(328,7047205728644210851872),(329,138554371768461),(338,4564057206446336809721012212007047),(342,2398355975300804952081),(343,1076465876877131958),(344,17614360247762339142214889415664353284),(352,32038895664264827462058000),(353,18135842811238431282331656),(355,118207768854673),(356,140750441693341),(361,869296994543485073),(368,2535576054278599099717986134999084),(371,51177427936563469212387987540404125700),(374,1787984032748314628),(376,37782695435645196773670965),(377,1866130252360779871084523250941964),(385,63144820938417279697267733924419911684),(388,11363433067675876753413),(395,510088727061914898414886371472),(398,262462330902642123870004674578),(400,155039394127890),(401,126035017979635242799349786),(402,68009715035036669172654216),(403,31132976094333447778410525),(421,32945590051500394952376348),(423,869298643609600157),(424,1139516821281841314),(425,851279847053607069),(426,1139514621251829917),(430,548888),(431,1153060607593291949),(435,28412155116929533650141204),(436,959372834039341206),(440,9298127371192272715900),(446,140752992198832),(453,1153060607929049303),(455,702645111263600673),(456,3800452653286959759407),(462,9335065929424517562561),(463,636364051456599911014700556424),(470,92919471218838),(471,32040223973969267557703684),(472,8295755620194435727464822368280617),(473,1000352269719303060980098236441),(474,1035926877120135209),(475,887298196832829572),(476,896305396087570564),(480,1468229558850871302),(487,1026937276964839556),(491,4095636594410358423596),(493,115465033909150088096833618),(497,15503646855),(500,127008492937351),(501,1035945575865442438),(502,96718677692073663508422681),(503,990909030036832393),(513,15053020595190753755202),(515,923326993851793540),(517,932334193106534532),(519,29319919527907518755242016),(520,986377388634980484),(521,1035940627458949294),(524,1585320401457225760),(527,136349710696585),(532,4239536171769933726358021562695837),(534,1026942225304125638),(537,1720443783642538031),(542,127008023126193),(547,6287759928510736227634058669236230),(548,1076480171736342663),(549,517282369375186869726752533728843304239136),(550,14430101654),(551,131407076188334),(558,2072663),(560,1071978770998018193),(561,1121520017173348559),(566,58337201673477412225163406),(568,136903425753172),(577,1540282755714834454),(578,1540282755445891091),(580,1032511208379248949119349596181),(599,12986944727088527310875),(600,2535563671855448907461402672087084),(602,1878030185027371028),(603,15385147559110341468186),(604,123709756547225),(605,4543789646985221830500938738106503),(612,1121476580557750356),(621,250079908047615781915729231880),(624,8264843959344669401113),(629,100615851286676),(634,1013431975707672733),(635,127001042673703),(637,1139547059999326365),(639,1013416031178473632),(640,2040001),(649,262472306053458114634320543810),(663,2629943),(666,1013427027301343385),(668,1153045214363558048),(669,3468379716618840866835),(673,12886237208),(679,14429905031),(680,15348127941031868137489),(686,7748752015258596080599450815660064),(694,15503482966),(701,1121520017038639249),(702,240188780772717484930513690649),(703,4612109404625277739030),(704,4612109404625479065625),(708,1639370194458083372),(714,122406949352292283289100309),(719,1008906932382277728),(722,140752589652161),(723,1134999473396310101),(726,16912916604),(729,4340851632354503067912448912916500),(731,936844940499099784),(732,614084758006532751171349880980),(737,1927607717301207090),(744,51177428023221085793878941840464576518),(752,108814761197036376934490153),(753,495449840583925815),(754,3457034751261902909926668778704163414525231110),(759,4612068869479248314397),(760,9297969744653746610197),(761,16979918888),(762,7748182557097831983063236356874284),(763,77378373754336013234471069),(764,60147527905544420282515464),(765,1153045214095073473),(766,8523220013705361375385),(777,16711950529),(779,36876296074709370749034521),(780,1751936540138848260),(781,8191210140627708854419),(782,3800421137435417001991),(783,1787965337157812228),(784,4612100396326377136148),(785,1751958533056086060),(786,1823994134176776196),(787,1842008532686258180),(788,3121495),(789,15385147558008749203476),(790,123709957873817),(791,37782326446705681499455508),(792,3547445),(793,122113314174702019414425632),(794,118208238657671),(797,8458747765989792588135969497448466),(798,15238595925285077114912),(799,7010469897823791005838),(800,17614238560735380151424580822902341649),(801,3350807),(804,3449113),(805,3514649),(806,3547417),(807,26297272815874931079487513),(808,3219739),(811,3318043),(813,3416349),(815,3514653),(816,3547421),(818,3318049),(820,3252517),(821,4612122919271846379549),(822,25569353822),(824,140744938332241),(825,124826092160020613624643610),(826,14352044320389790793794),(827,1783483730447679532),(828,1819512527466643500),(829,1842030525603495980),(833,14499618272979467206722),(834,14647097636781151133702),(836,1873533183275270176),(837,3579082729299831734292),(839,1012719580152844817852717539348),(840,8117526762517664342163),(842,3449143),(844,3547447),(845,14942340130748496445506),(846,1878068121400131634),(847,8302034753246813429788),(853,3547457),(854,67102135271651103980306574),(855,3689691126247949647876),(856,3252551),(857,4021840609817492029444),(858,15827743311141397766173),(859,3252585),(861,1945622115810689074),(862,2990417),(863,14610298737421724516418),(864,11363649245956354228265),(865,1026900988382969956),(866,954843394345042004),(869,1783469987894755344),(870,864771401797632064),(872,15385147560759206117436),(873,6641390867070354620448),(874,1531274456545517588),(876,11806353092076122742801),(878,7084252354570109820981),(879,26297272838396777641328665),(881,1134987379439861884),(882,57728606233573243255816212),(883,123314344738325600836091970),(884,7342367144621975969857),(885,963850593599782998),(888,29319919473846178935898120),(889,3514721),(890,819735405523927094),(892,1035908187637710950),(893,3449191),(894,1616852743728062486),(895,14094352895095672938551),(897,684627416702812184),(903,274854729019115366590001463342),(904,1008886589873487968),(905,6936846558568276579038940627583052),(906,1153045214095057056),(907,1860053722890649650),(908,810728206269186100),(909,657604719426961424),(910,127008693756039),(911,1134992872366907445),(912,1139516821281816738),(913,51177427936563469212387987541813526534),(914,136354073264332),(916,869298644079460514),(917,125909182128261),(921,1878069769794920477),(922,6752237998240103989380),(925,37782658519626953905217568),(929,702640713217089569),(930,1116993323170717828),(936,2251609936497299083896645445173292),(945,1531274456545263635),(950,139101979811997),(951,12618009843414642122777),(958,15101255863),(961,1040456870329131143),(965,88515182559248),(966,7859069664260307075112),(973,114362498097297),(976,10939998248),(977,4612122914324513988628),(979,6641553025798427353140),(980,1711436585125814325),(982,1153045214430683343),(983,67102504206532578171371670),(984,118208037331092),(985,15101255887),(987,127008022667411),(990,55314555042511816999641128),(991,12080283700),(992,8301958157414907936913),(994,1153051262415405230),(1000,14020088505352482988085),(1012,32039670540121858879045636),(1019,1720442134777831503),(1023,1491011),(1024,27808430103891370167156756),(1031,1013428127954239645),(1035,15384967400829514850324),(1042,32947139744644019507281964),(1046,14647012062339038109700),(1047,71939609054690740957233174),(1048,869298093987987519),(1050,436899197338763296),(1052,139102919516317),(1053,118207835963539),(1054,4612122914324849532953),(1055,118208037290131),(1057,136349240836228),(1059,118209647976595),(1065,117110270566547),(1071,37783433305411991298613273),(1072,56494056015493839418056447216622551044),(1078,14020088513050138288205),(1083,1026940575633997924),(1086,140753462198417),(1090,10330568516986596392967),(1094,12618036870511105556559),(1095,309514329740841444447195701270),(1096,99517413433477),(1097,7121258456904046452884),(1098,210015110283326),(1099,1540282755446382614),(1100,1878069770868924493),(1101,14905446628856040898589),(1102,1391681010844213277),(1103,1441187618040913952),(1104,28412966809682178847457288),(1105,11363577188362718978073),(1106,11363577188362450542617),(1107,3383639),(1108,3383607),(1109,18740379584583234373206036),(1110,25691961310803128658108438),(1111,3416445),(1112,37782916796576829731733536),(1113,37783433354953239219109968),(1114,4612172460519766794272),(1115,37783433323428041827393568),(1116,3456759802112509794809503356636015011421011972),(1118,1265563178176782358),(1119,12282331286),(1120,138555177050236),(1121,1589822349669490710),(1122,15089828501747556081668),(1123,232759023736076107084845989908),(1124,1396149973036736534),(1125,12544348973408069525524),(1126,3383679),(1127,37782510945686460199043127),(1128,4612109403525766094877),(1129,954847243776589908),(1130,123709488226454),(1131,11363757328498918924313),(1132,194071185047614),(1133,1067469668241670228),(1134,999920078253678749),(1135,1482876),(1136,123707340300424),(1137,106115691282594),(1138,106113140965512),(1139,3468402264857574031380),(1140,136350247157824),(1141,2531613),(1142,1715907196182986784),(1143,19647332212727234408218646),(1144,140752589668572),(1145,29319919505397767626555414),(1146,194071990485086),(1147,4058720597062372016160),(1148,4501428928088392564768),(1149,3449141),(1150,689133215487361088),(1151,74960115813791545119973398),(1152,3416405),(1153,2892117),(1154,29319919527919614859722784),(1155,14905446626656480772125),(1156,127008022913193),(1157,12987070831177568067609),(1158,250093206785087918140614320157),(1159,15503909014),(1160,210015110414430),(1161,3449173),(1162,1866192158128120523177374324523020),(1163,10330568516987066195975),(1164,14094852763866106617878),(1165,4501501001627026997318),(1166,210015110414398),(1167,14899929223),(1168,115459057290183090396209204),(1169,1720443783441031223),(1170,3137857),(1171,15101116552),(1172,4058707070319363227680),(1173,4501500985682430394400),(1174,1445688469291827220),(1175,689132662241525788),(1176,11806353092076257017881),(1177,120960574922900),(1178,262474118076930293647676858374),(1179,1153027620096778400),(1180,140752589652128),(1181,11363577185613537116185),(1182,6198795141428650868776),(1183,136901278269492),(1185,1116976830227316788),(1186,2072660),(1187,262470492037476332793191841836),(1188,2072628),(1189,968383332164452484),(1190,2150158270771006118239079124811820),(1191,12282150975),(1192,14429634695),(1193,1013430876867526816),(1194,100616857993369),(1195,707149264069992583),(1196,13758939272),(1197,3416373),(1198,11363757328498919055401),(1199,2793781),(1201,1540284404713701427),(1202,117111746961555),(1203,3514709),(1204,1013427027905618080),(1205,8301994186211859808392),(1206,123709488152729),(1207,25994340335139282386731012),(1208,210013029646387),(1209,9445872500154973159629),(1210,4612122919274463871008),(1211,9445746390018014052488),(1212,68725181423645),(1213,999920078253432979),(1214,136902083248192),(1215,3579060199205053571094),(1216,1182057927910400594859019443361271211098275857),(1217,703187724824897537175839735820),(1218,10939973686),(1219,860276049581342867),(1220,8302034749398522790045),(1221,106114214838408),(1222,2398346975799809458208),(1223,3121461),(1224,4612122896731656658969),(1225,1391681012522254396),(1226,37783433282875301464145940),(1227,11806353092076122857501),(1228,2398346975800010735636),(1229,1711436584387518493),(1230,117111746961556),(1231,720660063086346385),(1232,208915598639164),(1233,792359005102975345869925654588),(1234,13023815693936053395461),(1235,37782326356633689086378022),(1236,4612122919272450531357),(1237,1396151622304153638),(1238,1819512527936544812),(1239,11806479192864883712025),(1240,562996686222671901),(1241,12752183449),(1242,4612100385331395133472),(1243,720662262310830213),(1244,1445724208050700348),(1245,837766849014022289),(1246,63472786966907651102848931733105393708),(1247,841892317581220102634742194196),(1248,3449175),(1249,1724930340168548422),(1250,3137847),(1251,4501428926438655279142),(1252,9150305720622888706064),(1253,14429904959),(1254,54407417829810946884247607),(1255,37783433305411993916276796),(1256,37783433305410893599178784),(1257,1387141674270367780),(1258,32040297760945562395926534),(1260,1396149973036507155),(1261,1396149973036736550),(1262,84628386433217747979804692),(1263,67102467358087024095707278),(1264,3514711),(1265,1153027620096721041),(1266,4612122915425703477313),(1267,1396151622304178214),(1268,12544222866021097578525),(1269,2072825),(1270,1013416031312691357),(1271,29319919527907518889558048),(1272,10330613552982870114321),(1273,4612235510912603635741),(1274,15385147558008749203492),(1275,19647332235247982129446932),(1276,37783433305411993916112928),(1277,1544788004811014176),(1278,37783433354935644885319712),(1279,37783433354935644281241632),(1280,28412966863738020437499911),(1281,130855843242033),(1282,4612122915424159850521),(1283,1153027619626958993),(1284,28412155116929533650272276),(1285,3121493),(1286,114860497212360430753120276),(1287,1387141674538803220),(1288,14020088513049668583493),(1289,4612100385331260874784),(1290,10330613552982870097937),(1291,4612100396326712680473),(1292,12544348967910376710169),(1293,7674624745369370738828),(1294,963862685744357416),(1295,15385147574503101579341),(1296,4612068869480053448724),(1297,19647332235236435579551764),(1298,707149264137011284),(1299,8412372896833289904169),(1300,475423382946137693177195593753),(1301,37783433354950489835978772),(1302,12544348966810663755801),(1304,1711436584052219964),(1305,1335320),(1306,18135916674775919785852948),(1307,11363577184513824161817),(1308,1860038327513047062),(1309,1860038327513047078),(1310,13758505093),(1311,139103321694361),(1312,1265558230038773780),(1313,309521885785468468857410125844),(1314,869298094457880736),(1315,118210789040275),(1316,26297272838395678129823769),(1317,15238051027663786270742),(1318,136904700715105),(1319,1540284404713824326),(1321,479174070493839378320782074830749304037396),(1322,1153027619761291424),(1323,26297162157928486757777430),(1324,27808430166941764950343700),(1325,122113314174702019414401056),(1326,1531332181376016466),(1327,2629913),(1328,1445673074249875476),(1329,3579082729299630407712),(1330,115456917238169915588354092),(1331,15238050989730165088281),(1332,11437445226701668032534),(1333,86321730322579),(1334,1117010917370028164),(1335,1540278906014556182),(1336,10330415389651463372805),(1337,15385147574503235821645),(1338,4612100385330925142045),(1339,15790975927630359339028),(1340,1445708812874547232),(1341,29319845686888028522807328),(1342,8117553784115428565140),(1343,86321931665556),(1344,84122707042440),(1345,33551491928950896100589612),(1346,14429986999),(1347,9150544413602230616196),(1348,4612172453921891459101),(1349,7932987261437885997188),(1350,93092785694959711948185629),(1351,12987070831177568526368),(1352,1153027620096721056),(1353,1153045214095073440),(1354,9445746390018416705693),(1355,87971467567237),(1356,210021687746685),(1357,87971199107205),(1358,2040033),(1359,136353871831094),(1360,1585320401255530525),(1361,12752183319),(1362,12281438231),(1363,127006345191599),(1364,104466222637213),(1365,103366240837765),(1366,1535796200598241372),(1367,127005875159175),(1368,8191345273908451582099),(1369,936845490254913671),(1370,14020088513048594579485),(1371,12282355862),(1372,8301827554674377588872),(1373,4612181467719021535264),(1374,56497869158021764166160151371535556628),(1375,4501442454832206561312),(1376,12544348966810663952413),(1377,10330559509787341668357),(1378,1585320401255964704),(1379,84122774085648),(1380,29319919527918514005606420),(1381,1026918033095172228),(1382,88514981232656),(1383,136354408882380),(1384,1720545485649223727),(1385,56497869158019043824780075127055523860),(1386,7674638256169058181253),(1387,62569032400989367489888392),(1388,12987070831176964505632),(1389,208924121587772),(1390,1761415),(1391,118211393142934),(1392,1711436584052072507),(1393,1711436584052023325),(1394,2398355975300804935697),(1395,136353871487108),(1396,14094753691269427855407),(1397,1396146124611772457),(1398,210013029539887),(1399,14430027959),(1400,11806479192864682352657),(1401,15503966423),(1402,10330559509787811454981),(1403,6896281739058667973788143892611076),(1404,15503909030),(1405,1026920777511256105),(1406,210013029621815),(1407,19647332235236435579535368),(1408,12147720276),(1409,15973802199),(1410,108864805675144),(1411,14094897806459651350560),(1413,108312969494662),(1414,25388475337674377253666820),(1415,18135842874288826065534996),(1416,118210252169382),(1417,309514329408786528776199782420),(1418,4624914339080907636745215457599633),(1419,127008023109777),(1420,981902929958592674),(1421,269902968788186869195566759980),(1422,16644784337),(1423,125358352138256),(1424,1040432130579177619),(1425,262474421489161483201370275844),(1426,1950127362490720288),(1427,9150521906049991196817),(1428,208919893876828),(1429,136354877710377),(1431,1117010918779699332),(1432,4612122918174616682528),(1433,14942340134597927993410),(1434,14610298741271156064322),(1435,3579091735398031007769),(1436,7674566190327542120583),(1437,12987070831176427241489),(1438,12986944723789791100945),(1439,12987070831177568362525),(1440,106115355779234),(1441,9297978721614351212598),(1442,2398346975800010866710),(1443,114362967720069),(1444,13288743047),(1445,1761487),(1446,1026937276561686660),(1447,13960265861),(1448,1026937277233332422),(1450,29319919527918515347783700),(1451,936857587298787463),(1452,4501501003276764282912),(1453,936844940499099788),(1454,11437445232199360462895),(1455,3456759802610970293228846808983953707041439748),(1456,7674638256168252850309),(1457,11806208974138261053457),(1458,12544240884268098854917),(1459,14020088513050138124341),(1460,11342758033),(1461,140752589545632),(1462,20771398479259925756917312190813782062),(1463,99516540985477),(1464,756688860172288040),(1465,139103322153120),(1466,968374535937269908),(1467,29319919527919614859411478),(1468,819747495520755752),(1469,122060220588185),(1470,815239503753126021),(1471,7010550965915685666961),(1472,118210789040281),(1473,462804790350093481308189430282135533568004),(1474,10738671751),(1475,10268844167),(1476,6678478047391455019048),(1477,17249050688),(1478,309514329740872988338164072470),(1479,14647106643980540108804),(1480,6198813158030546354216),(1481,136905171460193),(1482,12282355865),(1483,6678478045741919027240),(1484,139103322153113),(1485,140753327890608),(1486,29319919527921814218211350),(1487,4612122917624860639254),(1488,10330415388002196004872),(1489,8265109703064537825376),(1490,12617964804669589348377),(1491,1387141674270367764),(1492,1396151622304153622),(1493,15385147561308760498229),(1494,3579051193653321211926),(1495,761196308493181061),(1496,14899929241),(1497,1026943867255783465),(1498,1121520017173348512),(1499,12544222866020157857817),(1500,126457595928741),(1501,1153045214095081665),(1502,120960574529669),(1503,11806353092075787296797),(1504,1013431976714698897),(1505,11363649242107862032389),(1506,139103322226908),(1507,123709958095008),(1508,5903665252851260727429),(1509,11363577188362316300317),(1510,106113140965524),(1511,123709823836317),(1512,84122707067025),(1513,36875853429412795251048468),(1514,11843246591219194896409),(1515,237502900961340),(1516,19647332235249081641074710),(1518,127008023093384),(1519,15385134050509878386741),(1520,62871706577752443885592712),(1521,118209782268057),(1522,136900472733736),(1523,1026937276561793160),(1524,114362364010649),(1525,14093875475599671697463),(1526,7121289985950399873177),(1527,11363757329598631878676),(1528,9150305720622889713796),(1529,123708212846745),(1530,1720497661591167031),(1531,8191286718314249896071),(1532,15101255815),(1533,123709353599109),(1534,136354743509033),(1535,114362498228377),(1536,1396151622304178198),(1537,11437373174605322559513),(1538,7563957791726800871560),(1539,4612235510914549817373),(1540,140751381332143),(1541,846776246755074181),(1542,11806353092076257116189),(1543,14698602646),(1544,13758922888),(1545,15101100168),(1547,100616052613255),(1548,232759023736076107085114449942),(1549,127005875314838),(1550,118210252169369),(1551,968374535937269895),(1552,1387190602873348132),(1553,114362363879569),(1554,136348636086288),(1555,4612122903329062166566),(1556,262470492037476332793527459884),(1559,7600914342913118437519),(1560,14020088513049064284205),(1561,1468229559052197894),(1563,100616656593031),(1564,1116972981131706408),(1565,8301827550826086908040),(1566,10330469437794794242065),(1567,15089733919008555704326),(1568,549495783079452719),(1569,1400686561704026167),(1570,1720443784515035223),(1571,123160269340877),(1572,123314344747336099095494722),(1573,14631444613),(1574,1585320401323090000),(1575,12618036868861837647879),(1576,1026926275069476905),(1577,11363649242107861958661),(1578,25692699239116721896062996),(1579,56826647007790112698964401251512688646),(1580,1153045214564941984),(1581,28412966877236173258014740),(1582,118210453495974),(1583,3579060199205053571097),(1584,968373436425642131),(1585,8301994206003068993669),(1586,1008890439305035872),(1587,215421516141055859897210675204),(1588,14020088513049064382509),(1589,32038674262801896899411984),(1590,102770058275970783923052564),(1591,262472003526792244406432153644),(1592,1157562007659970644),(1593,1116979029519540358),(1594,8276094660117651752209828521984032),(1595,274842637694658682617046548484),(1596,262463237744553761983627837444),(1597,123709958086813),(1598,8412679160296561352741),(1599,67103315912816914985099409),(1600,8707899145068238733486),(1603,720662262310944901),(1604,563003284097785885),(1605,10330559516384881221654),(1606,122060220588179),(1607,1153060608197394608),(1608,11363649242107862130708),(1609,96768366002309),(1610,954848886466486293),(1611,119687567288493311217205314),(1612,11363577191111095369757),(1613,120960574496901),(1614,11437373172956055117849),(1615,14020592917858610585653),(1616,12953264263),(1617,87971199082632),(1618,37781330218940160975044630),(1620,945889556972060246200029601814),(1621,1139516821416157346),(1622,123709823656081),(1623,15237433991081509568537),(1624,14094852772111974023247),(1625,14020088513049668362285),(1626,1873550777609060432),(1627,14942245541958624911366),(1628,959354691829022867),(1629,462799306899207946952516221462738133770261),(1630,1139547060267884750),(1631,12282175633),(1632,492749102924242514252317917318),(1633,1720442135247331383),(1634,114362364010641),(1635,123709488226439),(1636,15089914069593136472110),(1637,93091014645392451370721300),(1638,92919873872017),(1639,123709756727431),(1640,11363649248705133256724),(1641,824242854582845526),(1642,20771337599841348607198328976205774877),(1643,1139528367697231896),(1644,11363487112520941248532),(1645,139104864755753),(1646,123708212715665),(1647,140751247114413),(1648,995412629462950021),(1649,77380550641293840585457836),(1650,11363757328497979400217),(1651,119688268305299409180672066),(1652,15975317252734145863697),(1655,1004420928095289396),(1656,104465886920839),(1657,981897982156128310),(1658,1117016417478754461),(1659,981897982156013608),(1660,239478005721006349672821270983615739864671376789094404),(1661,106397868775004646683181072),(1662,14905446628856040955950),(1663,6198808639032118452264),(1664,11806479192864413949969),(1665,8264952076524132671509),(1666,810733705034899477),(1667,8412526029114077519893),(1668,138555176222820),(1669,756693258352263196),(1670,4612077878327770497053),(1671,10330320810210796642311),(1672,8264848494286016135264),(1673,783720904035377307),(1674,105015642783906),(1675,123709756727446),(1676,11363649248705133297709),(1677,1062184593820167800035664404501),(1678,1008906931979452512),(1679,11363685274753373192237),(1680,136904298954912),(1681,1121495270174392361),(1682,136351724003460),(1683,1116978479696093205),(1684,136349710737540),(1685,99516339634323),(1686,923334141616988300),(1687,136901278072884),(1688,3579060210200840953878),(1689,3579060210200840953881),(1690,6308091860250353609142682482032660),(1691,37782510954693660795731988),(1692,8412404431376664789092),(1693,6678505071188846551193),(1694,1026937277165666436),(1695,1117016417277452492),(1696,15369609380),(1697,37783433305411993446514748),(1698,633883637795466583818462560413),(1699,1035945575193837702),(1700,2150098842696874520912291057254404),(1701,17614299400537759427590288122937810964),(1703,100616857993366),(1704,4612122915425703395350),(1705,12953485364),(1706,6973432263148120498208),(1707,761194658957279365),(1708,1035927981732978822),(1709,29319919527918515348176916),(1710,12986944728738600443921),(1711,8191322748762079862938),(1712,8080633258976881049740),(1713,3579082729299831341076),(1714,29319845718424220560728084),(1715,1540353673946374166),(1716,3813571725788089097428966604677465285943738412),(1717,67103315899264877906526241),(1718,38094646287240482913412447355259189148053502525462),(1719,968372886065676340),(1720,7674566194725924208775),(1721,118209782268051),(1722,14295662644),(1723,11806353092075787198481),(1724,13023838211936069525533),(1725,118210453250184),(1726,139104865665236),(1727,729663413110751364),(1728,14295867528),(1729,114859759342613973703311405),(1730,210015110283311),(1731,1117016417478811854),(1732,8191210155471317213326),(1733,14698602649),(1734,1265564827444174880)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2675589,get4 s2675589 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2675589 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1efa3e3c1cd15b1 0x142c2c047bf899e 0xcbc1748bd88ff7 0x229c53783069113) (w 0xf3424a48bb9152 0x1a6c3828574879b 0x258616b89ba9283 0x284a4ddc1d91529)) (q (w 0x8ec2b449d789ba 0xf2c03c83fa945f 0x29be03c8b4694a3 0x2a3a1d6c1d30759) (w 0x1bcc1d68767039a 0x140c30089cd0e7a 0x35bc3f584a5099e 0x1fbc2ed8d7506e6))) (q (q (w 0x354c3f2893f153a 0x256467784a0875b 0x2a562818abe939b 0x354c3f283730bb6) (w 0x24fc6ba87eb099e 0x2ec4584ca9d0fde 0x1a644668d6c965b 0x2d4e37b86ef0dda)) (q (w 0x251c37e822d0ac5 0x1e9c3a484591506 0xc42a08177031e 0xfec3f88b19005a) (w 0x1f1c22a8a5114de 0xca419f850d16a6 0x1b4c55f88350f0e 0x2cb43b389f3136a)))) (q (q (q (w 0x1fd43d284a5022e 0x1f941b985db0fce 0x35d43f584cf1aa6 0xf4454e87ef127e) (w 0x273458483df0fe6 0x29ba018c3ad00f2 0x35aa369c0091896 0xf6436980310a3e)) (q (w 0x1fbc6a987e5139a 0xc61d68079153a 0x1d9c3c381371aad 0x354c3f281cd038e) (w 0x24fa1d6ca9d0fde 0x1b4e54e87ef0f7e 0xc4c252836b1529 0x176c3698a9d0fde))) (q (q (w 0x1f8c1d68149127e 0x11fc31d43ad8062 0x16142cd8a830cee 0x2b842f48c690ac6) (w 0x1cdc39c88af0df6 0x140c1b585db0c02 0x32341e883130446 0x2f452381431ae6)) (q (w 0x153c3f987190a82 0x17243f887eb1212 0x1fd401887e30b8e 0x354c3f2893f0fce) (w 0x129a018c3ad0da6 0x14b40e68767026e 0x1fbc491873d0de6 0x354c3f2893f153a))))) (q (q (q (q (w 0x1f8a1d6c5030da6 0xed21d6c3ad15de 0x3045aa43b587be 0x2a0c32b847f096e) (w 0x1bbc197833f135a 0x27e46038abf1576 0x1f22060c5db0a5a 0xeb61d68031076a)) (q (w 0xed61f0807d1981 0x34ba25bcce90e7d 0x348c3e443ad875a 0x12841ef87f30062) (w 0x103427e4031875a 0x142c45a43ad880a 0x24fc2e387f10a9a 0x1fbc6a987e5039a))) (q (q (w 0x1fb42e487eb153a 0x240c54744fd8062 0x133c23e850b0916 0x73449f85c90fd6) (w 0x2a743f78d530fca 0x13f627e80310fda 0x26f44a38b250e7d 0xae44768cb28ac7)) (q (w 0x249444f463b867e 0x1aa4379863c8caf 0x11f424546d38d46 0x12dc5f546fb899e) (w 0x225c1df80ee896f 0x24044e0848b091a 0x1ce4267847d13ca 0x172449087eb0e6e)))) (q (q (q (w 0x13f43b38d530fca 0x1fb454e87ef0a16 0x3be697893f0062 0x71c0188b310fd9) (w 0x135c6a987e50682 0x2a743f7893f01de 0x18542d240318ff2 0x13f60468a1a81df)) (q (w 0x8722d2ccb314c9 0xf143958bb917e6 0x112c29946fd9a82 0x17a2225c4d70682) (w 0x14a626985290836 0x1c6616f84791565 0x112a395c4c30e1d 0xf7c5ff4749838e))) (q (q (w 0xe7e1cf87288ecf 0x2fba3c3c2df0741 0x1ca401847a581d6 0xd6e1ad80308e53) (w 0x1e9e6678cc70019 0x215a3dfcaed0581 0x6245ad47c989a2 0x1f8e04d81d5036e)) (q (w 0xe523f2c60912e5 0x4cc69c47e7839e 0x9dc25d86c28fd7 0x1eec31f817502e6) (w 0x12ee04687eb03aa 0x345440f8beb1011 0x21e23f6c7bb11c6 0x147443b47ef8b92)))))) (q (q (q (q (q (w 0x147c43b47f18a2e 0x2c422947f38a42 0xa9623282a48163 0x29f2023c0470161) (w 0x10a405c40b189d2 0x10a63618043009a 0x87e1ac8893043d 0x344683857d103e)) (q (w 0x11f43dd812111ce 0x534000887b099e 0x34410f8d068afb 0x2bc236421f8f76) (w 0x6245bf834e815f 0x2bc1d0846d83aa 0x140c0ea88e7022e 0x133c04687bb1a2a))) (q (q (w 0x1fc4433800110f6 0x1fcc42d87ef109a 0x20240a6821f011e 0x219c3f9885b0afa) (w 0x2134281808f0fe2 0x2be046808b0fde 0x207c0e68aa316ed 0x15f44048d15015e)) (q (w 0x140c045808d0f76 0x443d84cf08fa 0x1fc443387f310b6 0x2be3f7884d011e) (w 0x1ddc04687bb12a9 0x18c361421f815e 0x7540d884bb02e6 0x1fac04787f30fe2)))) (q (q (q (w 0x18e04580af0eee 0x6a436180f3019d 0x2bc3bb87eb0132 0xcec63340af8116) (w 0x87c40485ed112e 0x176c281817d106e 0x7c39c89c1115e 0x1cdc480848d0916)) (q (w 0x23405780630fda 0x11f4000887b099e 0x1fbc42687f110ce 0x7e04787f310b6) (w 0x18c00f88e3103d 0x7e04687bb015e 0x5cc169842910ed 0x6dc6c481b902ee))) (q (q (w 0x7c045808f03aa 0x18e3dd808d11c6 0x26c13b834f1551 0x2343dd88e300c6) (w 0x25ec0c68aa880c7 0x26443b82770d86 0x2343dd809d0136 0x2be00f808b011e)) (q (w 0x216c1528d3110cd 0x5140a380431012 0x9dc08b88770d86 0x36240dc817702e6) (w 0x7543dd80af036e 0x2134045808f011a 0x18c40f801f0fde 0x1ddc699885a815f))))) (q (q (q (q (w 0x14c43387eb028e 0x11c05c844508ca 0x9dc15782a90546 0x1eec68a8809103e) (w 0x1ac411683c0808f 0xc2c35f8ba518de 0x22bc50f89c11b06 0x1cdc39c86ab0d32)) (q (w 0x114c2cb85ff0e7e 0x176c2c084650a1e 0x11f4699887b10ce 0x51c3bb885b0002) (w 0x12c4ef81170fd6 0x10dc02382710632 0xdac40f883710ea 0xd43dd8d151012))) (q (q (w 0x219c2738536806b 0x7c0ea84771a66 0x18c40f8d3310ce 0x345440487ef109a) (w 0x21dc3dd808d015e 0x51c3bb885b011e 0x21dc0bb81b30fd6 0x22c04781d5006a)) (q (w 0x18c00f87ef109a 0x341a01ac08d015e 0x1f62023c8790b96 0x21d41138477198a) (w 0x443d85db106e 0xc1c1748d3310ce 0x1ddc42d80471a6a 0x6cc08b87eb0282)))) (q (q (q (w 0xd436180bd02e6 0x21340ea883710ea 0x22c04787ef079e 0xdac031881f003e) (w 0x2340578d151012 0x62c25e40358f76 0x69c43b86c3019e 0xd40d5809d0132)) (q (w 0x23c045801f015e 0x2d9c2218b1a803f 0x233439888950bfe 0xd3a01ac6870c62) (w 0x7540334047870a 0x14e27683cc8097 0x1c4a031c2eb1a91 0x2be28580679962))) (q (q (w 0x215a067c5cb0061 0xd2a0c5c865022a 0x15fc2f485ed0866 0x239c68d872f0e7a) (w 0x133c246418d8a16 0x6ae5088492834f 0x35920dbc0e50f45 0x2cd210fc0e5099e)) (q (w 0x263c6184227905a 0x18c4184427192ba 0x232c47386d7171e 0x11f450084cf0d0a) (w 0x106c2c442a385c6 0xa962678d5b1456 0x1624539841b1969 0x244c5c142af899e))))))) (q (q (q (q (q (q (w 0x744396845708b2 0xabc45a85e91166 0x1c2c15280db01da 0x9c450082a30cc6) (w 0x17bc1ae85db0a16 0x9c626782e308fa 0x30cc22088f51899 0x1ae42b782f10782)) (q (w 0xd7417183b11402 0x142c2ed84cf08fa 0xa9607288e68547 0x2c4c32385c10969) (w 0xf5a157c0e51916 0x142c69b42d39506 0xa7c01f8c788633 0x3b455f83450666))) (q (q (w 0x2cc455d8b7701b6 0x142c18c8a630bb6 0x33921a5c4cf08fa 0x145c63d43b1913a) (w 0x10a621086b28783 0x11161a384dd1325 0x6c2229c4ed1265 0xfea228c1b508a2)) (q (w 0xf7c5a74025804a 0x12d60a488d488cb 0x337a25dc05f1741 0x1dc60942d585aa) (w 0xee41f843c7878e 0x114021830e8afb 0x50c545857c8aff 0x145447841438296)))) (q (q (q (w 0x175e2eb80308afb 0x1622142c28505f9 0x17be20d845b0d7a 0x1e3a10dc21b1815) (w 0xb82331c4cf09ae 0x1a841bd42e189a6 0x2334622437b84ce 0x1ac64e189108d43)) (q (w 0x1a8646586a10d9d 0xbd2359c83d0ed1 0x1ce431889c112c6 0x228a35ccc450e7e) (w 0x33f452d46bd8656 0x66c3b846c3913e 0x14b44fa86ee8e17 0x1eee2ed89fe8f47))) (q (q (w 0x2d9a3f6c0e51195 0x230443845bd8b7a 0x1fc600088588fdf 0x14b23f9c98f16cd) (w 0x298449847f591b2 0x20de4fd849e8ff3 0x176c45a814f1455 0x1ef40b3414f899e)) (q (w 0x16f417b47bd82c2 0x259c318872f0b7b 0x285a43bc33b0dae 0xe045534893897e) (w 0x93e12780308703 0xb94195836f0349 0x228e0e2866a913b 0x2d2423c8b4f0e21))))) (q (q (q (q (w 0x256c35282410eaa 0x1fbc523833b05fa 0x83407285c507be 0x1dd409e890e9167) (w 0x172442548b39166 0x171c43388071166 0x39449682409167 0xc4c07586e49183)) (q (w 0xaf42cf81350f26 0x169c19d88c10eea 0x212c2cfc0010492 0x1b9623c87550b92) (w 0x328a46cc1350051 0x1ee446c8d7f03b6 0x1d5403e83fb00fa 0x1b943ba859f07c6))) (q (q (w 0x201c2e38867041a 0x167e45988591096 0x18c4398854d0f51 0x167c07282fd18aa) (w 0x42d3847d0676 0x22cc42c82491096 0x15362e38867041a 0x26bc5b385971405)) (q (w 0x15362e4854c8b3f 0x15342d3c5011039 0x72452189808a9b 0x21ac41987751a06) (w 0x11f419d85db05de 0x28bc2d48be88dcb 0x17f459085d91616 0x1e0c42587550dca)))) (q (q (q (w 0x8ec17785c916d2 0x45c42c85c50fde 0x171c43389091836 0x15343eb87b9100e) (w 0x25da2a6c0cf0b4e 0x2a742a645a788ea 0x12fc2c189a28a9b 0x1a9439889a116ce)) (q (w 0x176c23a895b0c62 0x22dc39545fd8676 0x3114219863d0a5a 0x1c9c46685db0a16) (w 0x33ca372c72f0de6 0x1bd2395c45f08d6 0x119425380430282 0xf7c28f872b033a))) (q (q (w 0x20141ef84a1100a 0x1cbc65885a48deb 0x1b3c4b388a7119a 0x176c267847d0916) (w 0x1724401448b8a16 0xfc41dd848b0b4b 0x1cac2e388090aae 0x153428087fd0dea)) (q (w 0xf444f285a48e57 0x1bd428087fd0e56 0x2334033472b8a9a 0x115462686ed114e) (w 0x122c1e883bd16a2 0x200c267847d13ca 0x17242858809101a 0x155c39584ab0812)))))) (q (q (q (q (q (w 0x153428087fd0b8e 0x171440940678dea 0x358c40d406780ce 0x1026267883d01ca) (w 0x20f407286a11035 0x1bbc39b855c8917 0x356c338814e8abb 0x39423e84090916)) (q (w 0x53e2858497099e 0xf962d083e50ad5 0x2e4a204c29f07ad 0x153c3668b4f0b52) (w 0x19c2a683df148e 0xc2338c5d90c22 0x2e4c2e585970916 0x19c430388290a9a))) (q (q (w 0x17242ec86111032 0x240452e83f08d43 0x3114178873707a2 0x165c2d4803108fa) (w 0x19c45c985cb1036 0x17240cd84cf0aae 0x153403386a10ed6 0x176430886071052)) (q (w 0x1a864e589b48ce3 0x1bd61f689251129 0x245c67c472b8a16 0x1ea607080d30c4a) (w 0x56446380370ba1 0x158c3698d8d0f52 0x1cac1ba836f135a 0x32cc261855d12b6)))) (q (q (q (w 0x73445b86e513f2 0x2144415884d0a16 0xcec2ed88490e16 0x8de01f82368abb) (w 0x334c0b089871365 0x243a2b1c7730dd6 0x31f417e46e58286 0x1bac2b18b2101a2)) (q (w 0x18c44668c450ee6 0x133c2f687310e4e 0x19c42e385db0676 0x165c2e5803107c6) (w 0x150c37285c90e16 0x15345c985a90c22 0x1b940c580670bb2 0x16a42e4860700ce))) (q (q (w 0x18442a1854d1726 0x4d43b943e38bb2 0xf440b582f1062a 0xf8c2328b4f0316) (w 0x181c03385570e16 0x16a42e580310b92 0x5ae2ec854d1726 0xf8e0c5848b0ab9)) (q (w 0x243c232856d0285 0x16a40b583e3092e 0x17245c980310b2e 0x171c2ab86710b96) (w 0x184430380670a9a 0xec62b40678bb2 0x131c45488a70c96 0x285c343868d09b2))))) (q (q (q (q (w 0x11f409080e5114a 0xee00081150676 0x50e00088cb0229 0x251a0b5c2650895) (w 0x14142414265863e 0xf8e3798a76863f 0xf360048ce10799 0x192c45786a904f9)) (q (w 0x222213ec33f0c8e 0x11241fc444b86da 0x1dc2224c3f70ad6 0xa540fe44838b92) (w 0x233437f454d8726 0x26844d387270446 0x28943d8455d8bb6 0x1574307884b0cc6))) (q (q (w 0x19c1718849047a 0x158e19d84830b92 0x333435587e70ea5 0x309c5f582230e7e) (w 0xdcc19d860f1096 0x120c2e480670ac6 0x11c22b1c0cf0bb2 0x20622b1c5630b92)) (q (w 0x17242b1856b8a02 0x1cdc57481fc8ac7 0x1ffc5ef86bb0d4a 0xcec23e82e30602) (w 0x274a0fec3730bb6 0x7f42a485470fe6 0x248a0fec33b0bb6 0x339c5ef85110e6e)))) (q (q (q (w 0x1c0435b855d0402 0xb8c19d81fd0ae6 0x92418087ff0aae 0x176c23e806710d6) (w 0x2a7442c881d019e 0x216a0fec5010ac6 0x17143f742018b8e 0x15720fec1fd0a8f)) (q (w 0xc4171881b0676 0x62c26780670b96 0x2ffa2a4c4870b8a 0x15242d482f107a2) (w 0x176401885c50316 0x121c2ab85cb1726 0x15260fe85010ac6 0x111a2b6c33b119d))) (q (q (w 0x279c17c803d807a 0xdcc34c86311802 0x32ec465444785c6 0x1cdc19d89011a62) (w 0xc043ff8beb119e 0x5f42b9c4cf08fa 0x1dcc280876b00ce 0x121c2a48cd70f02)) (q (w 0x233a338c1fd0ac6 0x19c43b086bb8682 0x335c3b98781099e 0x14040fe85490ed6) (w 0x7f62b1848700ce 0x45c30189c51801 0xdcc25084a70a06 0x15262e287808943)))))))) (q (q (q (q (q (q (q (w 0x2ed2338c563099e 0x26344e381bb0a06 0x176c1b98af90446 0x17143f7833b097e) (w 0xb8c338877503fa 0x19c603385cb0062 0xc419d82e30ab9 0x157633880670b96)) (q (w 0x1cc434c803d1801 0xcec1b98c271342 0xc1c01e83048ce3 0x15742a4403d85c6) (w 0x2ebc5d184a4860b 0x271c3c981bb0a06 0xcec4d885db131a 0x2e4c2b487ef0446))) (q (q (w 0x19c1b985c505c6 0x180c223873e8a93 0xee409884a50a06 0x159412b8c93040e) (w 0x15242cb85ab0942 0x176411e83730c1e 0x19c2e58031060a 0x150c0fe84970ac6)) (q (w 0x14043b5423d871a 0x16a43b34305847a 0x7f41828b930bb2 0xc1654e881c83fb) (w 0x7f628081fd047a 0x212a11ec3010485 0x2a743ba44478fe2 0xc1c031830a8943)))) (q (q (q (w 0x25b2031c3010ffe 0xdcc182430787be 0x92a2a4c50100ce 0x6942c4424b85c6) (w 0x1c3c386825f056a 0x12b421284430d36 0x6962f589230bfe 0x92c398873f1342)) (q (w 0x155c2e5803105c6 0x21ac2a483010ffe 0x176c03381fd0fae 0x33a12fc501103a) (w 0x140440e825f0676 0x2b6c0d2425f8a8e 0x92c398873f1342 0xb8c18087ff0bb6))) (q (q (w 0x12cc33941a58676 0x12b622183d70e1e 0x97a2a4c5570349 0xa8c138425f953a) (w 0x20a401885c91032 0x19c40d85c50b96 0x208c0fe87cd04be 0x8f603381fd047a)) (q (w 0x8f2138c13715bd 0x15cc3b8423d8a02 0x97c03381c70b92 0x15cc12f42a3847a) (w 0x133c53a8067047a 0x120c033823d04be 0x35c2151c7730546 0x1ba41fc448383b6))))) (q (q (q (q (w 0x213411e825f00fa 0x57a2aec2a30b8e 0xf243f583b701ee 0x76e0ed8c2300fa) (w 0x76a2b1c3730349 0x171c11e838d0a86 0x76e15184830aba 0x171c00f8c890f29)) (q (w 0x8f412f806703b6 0x1f6425b8756803f 0x7f4033801f0b8e 0x1f6200fc23d04be) (w 0x19c11e81fd096e 0x171c00f8b1f04be 0x179c2a4401f8402 0x8f403381fd0faa))) (q (q (w 0x8f41b9806683b7 0x8040ed80ce8403 0x1f74355854c83b7 0x2fac61381a50e7e) (w 0xcec2f383010ffe 0x97c0fe80670aae 0x8040ed801f047a 0x179c2b1401f819e)) (q (w 0x6a4079883a83b7 0x129424180b7080e 0x33dc5e48473011e 0x1e141f28d8b026e) (w 0x69411187650e8e 0xe342a18557184e 0x6ec606801f0bce 0xe4c1598395039e)))) (q (q (q (w 0x172c018833b04be 0x19c0fe823d0402 0x105414e84ac816f 0x33dc44a85ff1a32) (w 0xf946c588cd12b6 0x1f743b286a30d4a 0x309c0d280b70446 0xc4171833b0bb6)) (q (w 0xc043ff85570b96 0x97c2f3806703fa 0x7e100801f047a 0xc40d285c70fb1) (w 0x19c0fe85570b96 0x7c100823d0bce 0xc04121818a803f 0x172400f806703fa))) (q (q (w 0x2b0c181401f8b8a 0x1a8c39386450d32 0x4845d288bb0dc2 0x18a05bc47d06e6) (w 0x33fc3f040639586 0x10c0268448834b 0x1360d287cc8087 0x2e4059828b012d)) (q (w 0x14142628b9c812f 0x6962ed89f28167 0x27da0d4c1c114a5 0x79438a41fd8656) (w 0x21ac01d881c8403 0x206201dc84b10b2 0x19c245884904a6 0x33c2e2818b003e)))))) (q (q (q (q (q (w 0x94e41e8848847b 0xec12fca4d0479 0x159c2d48b508517 0xa8e2e385c90bb2) (w 0x7c03385570515 0x11f4417428b819e 0x2e4c42c884b0242 0x7c03380cf05c6)) (q (w 0xa6c01c89348607 0x18c446481551922 0xccc37086990c9a 0x292424e8a57068a) (w 0x212c09080e508fa 0xb8c42c886b10ce 0x165c1c6823c8073 0xe410f856b0606))) (q (q (w 0xf441ef85c50316 0x19c00f80cf0b8e 0x140440d423d8aae 0x8f4424883d0537) (w 0xf441ef818b0072 0x33c2ab85c90546 0x171c2e2801f00ce 0x1e40a084068073)) (q (w 0x2be44878bdd040a 0xbbc2e487830516 0x140401c85c7019e 0x176c6218c008073) (w 0x90c2e4803a840b 0x7c03383010aae 0x7e2808039019e 0x140412185c904bd)))) (q (q (q (w 0x19c1808039003e 0x1cc46c1401f953a 0x256c31880350d4a 0x1ffc45284d9098e) (w 0xdcc2ed833b0602 0xd1468f85ea806b 0xa9c1348ce28073 0x11d45a8828d089e)) (q (w 0x19e0a084a48077 0x329211ec8930a6d 0x23341ed424386e6 0xa2e367825f914e) (w 0xc2146c96116c1 0xdfc55442a386b2 0x6ec54b42a786b2 0xd6634c89da8607))) (q (q (w 0x34449e89dd0ec9 0xf6e09b8bcc86ff 0x2f821f2c1031339 0x11420f6c1ed05be) (w 0x8b4185444982e6 0x185423a8bba895b 0x9c61ec8270896f 0xd461d483510749)) (q (w 0x2b4a1d2cb651059 0x1344eb454981ca 0x15362f387cd0f0a 0xcec2aec10f0061) (w 0x158e3e685e7009a 0x1f92231c51908c5 0x2e444cf451988de 0x1d1c239808f0906))))) (q (q (q (q (w 0x6ec0e381cf0f0a 0x120e09b85010f9a 0x26d41b589b316f1 0x133c41e87650906) (w 0x1f3419d85c90fa6 0x120e06787e10a02 0x30c01b801700c1 0x260c0c1815302b2)) (q (w 0x242a030c64d0cc2 0x159635486f3143a 0x251c37b85091215 0xdfc059864d04fa) (w 0x4443e5812106da 0xe541cd836b052e 0x1e141c784d70aca 0x24f408780fd0eca))) (q (q (w 0x1f343ee87cf0ac6 0xc424387d50a02 0x325c00b861e8223 0x242c4c1811f0236) (w 0x1bbc32f815302b2 0x3743158a770c8e 0x2234118427d89ae 0xbf426185c10032)) (q (w 0x256c457862b05ee 0xcec35186a5114e 0xb9414b8d688463 0x130c1f6839b0b82) (w 0x229c35482f704f6 0x1914325895b0c56 0xdb60e6833b0c8e 0x1414284827f04c9)))) (q (q (q (w 0x2cfc4c18183052e 0x1bbc32f83950736 0x135c3158a770d4a 0x122436842658676) (w 0x1cc5b88bd084ff 0x101400f895707d6 0x73c3a381c70f0a 0x1ce24185010f9a)) (q (w 0x2e240e9804d1661 0x1f4c3f084cf0a02 0x1cc24187d50b92 0x1874342437f8062) (w 0x2ddc3e58c9705c6 0x1f743e78117026a 0x1884685816108fa 0x1f341bf833b12f2))) (q (q (w 0x7c3ed84150a02 0x17243e987e1099e 0x1ce03984830faa 0x1d941bfc5cb1451) (w 0x1f84267850100e6 0x2a3a039c5c90fa6 0x240437781cd143a 0x1f5428087cd0286)) (q (w 0x1226080803087db 0x1f54267847d0b65 0xcec310450581a2 0x1e1408080310a13) (w 0xfb43b28505038e 0x1f4c267807301a2 0x1f343f084830b92 0x5ac59f40738a02))))))) (q (q (q (q (q (q (w 0x4043c2804d038e 0x1cbc44685090062 0x259c35588a70dde 0x50c36b86cf1202) (w 0x1f843e7847d099e 0x14043e6801f0fb6 0x10740c2416b81a2 0x29dc377865f0a66)) (q (w 0x135c0e382650c56 0x24f42b181030f0a 0x1f743e7816b0fa6 0x34428087cd0fc2) (w 0x113428f8cf682d7 0x1e3448f813b04cb 0x9c467b44838fa6 0x15343e545059b16))) (q (q (w 0x71c26786a10a9b 0x13428087cd0f0a 0x14240188101009b 0x5ac3ea8483099e) (w 0x1cc28087cd0fc2 0x2e5c2a6410181a2 0x1320b5c1470292 0x148425183e7172e)) (q (w 0xc40b58c0f19ee 0x73403987e1107a 0x14043e681010eca 0x5ae13284a4809b) (w 0x3f43e582430061 0x5ac08b81470292 0x1f4c28087cd039a 0x1d9403987e1009a)))) (q (q (q (w 0x184398404d8202 0x1a9437787491676 0x135c13e862b07fe 0x10740884061839a) (w 0x135c03081850a66 0x1f340e687dd0f9e 0xfb43e985630faa 0x191c32d850101a2)) (q (w 0x18aa030c64d0dee 0x3f6323836d09a6 0x43c1fe80610f09 0x1f3c07e80310222) (w 0x1f3400f87db0fba 0xfb43e985630faa 0xa42030c50101a2 0x176c088831309a6))) (q (q (w 0xa043f9827a821f 0xf4c00c86b88223 0x26b44a382e10c4a 0x134c118839b0222) (w 0x2cc41b783750986 0x28742ed810f0e56 0x48408f811b0f96 0x1840a98159022e)) (q (w 0x1f541f687d30ac6 0x7c3ed87dd0f9e 0x14043e681cd01a2 0x1f840808765009a) (w 0x1404267837e809b 0x184282876480c3 0x17243e987e100e6 0x9ec4a682f680c3))))) (q (q (q (q (w 0x1ce1ca839b052e 0x4062ee84c313f1 0x133c087c5c90fa5 0x1f2c2b681118fc2) (w 0x1ef43f080610faa 0x6ec0e68765009a 0x14043e681cf0e8e 0x5845be8b7082d7)) (q (w 0x6ec026816b0062 0x7343b281cf0e8e 0x22c2026c5010f9a 0x1bba0b5c58508b2) (w 0x176c060852d14e6 0x1f6c3ee87cf143a 0x1f5428087cd003e 0x1f840308111009a))) (q (q (w 0x18619d8a12809b 0x14a026c04d021d 0x182c1af4053820e 0x6fc06e827a8183) (w 0x23c5ad8354821f 0x1b5c3988a0c8223 0x8c433081848463 0xd8c018423189ba)) (q (w 0x85610a803084cb 0xc213ec8910061 0xd5c0184281869a 0x42608480308523) (w 0xc2170c2ff0061 0x3e4018410b8216 0x3d607a803081f3 0xc2082c1050061)))) (q (q (q (w 0x86401842f78baa 0x876177821c8433 0xc2110c2ef0441 0xd4c01842ff91be) (w 0xd4e5558030869b 0xc21abc8470061 0x281c018435f9602 0xdb65b7803086c7)) (q (w 0x340a1bfcc610061 0xbbc68243e785de 0xff6695803087db 0xc2241cd3b0061) (w 0xbbc06444c389fe 0x13fe17785f08193 0xc2177c2ef0df9 0xe7c01845058b5a))) (q (q (w 0x86e10d8030873f 0x28da018c2a70061 0x6c00c848f0b82 0x153623980ba854f) (w 0x158e42a801f109d 0x251a2b2c2e31795 0x110c28945699132 0x176c2ff88950887)) (q (w 0x23c1e284348a27 0x15b610482fc886b 0x1e72184c0e10611 0x8c39445a983e2) (w 0x16b65de8a868047 0x16f22d9c1f706d9 0x101a2dec95b115e 0x210a2e5cbbd01f6)))))) (q (q (q (q (q (w 0x2d5c25345d58b92 0x28cc1dc45dd87c2 0x17ae0a68c9b01ee 0x326c07b8a33080d) (w 0x9406445f1829a 0x248c0778826804b 0xb8c46b8687119a 0x1dfc40885ad0f3a)) (q (w 0x17242e7877d1116 0xf0c2ee85f10bae 0x922d6c45308d2 0x16b428184a5101e) (w 0x114c2eb85dd0be2 0x22012c4690786 0x12940648199097a 0x175c5e380250f66))) (q (q (w 0x56c1fb41998a36 0x1e9c2f583b7094e 0x28cc07b8c9b004a 0x11d4407415b829a) (w 0x17520adc15b0332 0x56c3d384950792 0x33425e415b804a 0x56c0088515094a)) (q (w 0x252012c0250f66 0x9427184ed0f66 0x13942798b18804b 0x3360008114812b) (w 0x31b208ac3471569 0x57a0adc95b1202 0x1622035c06b0276 0xcec2f68b67084a)))) (q (q (q (w 0x171c2b7885a8333 0x218a234c8630faa 0x11a6234885d003e 0x182c1a88cab1521) (w 0x125654e886286a3 0x12f626786710a11 0x5342e48849019e 0x206c431849510b2)) (q (w 0x21944f5886289c7 0x27ac43244e389c6 0xb4420983ce89cb 0x4d45ca8d4f0052) (w 0x17240408c371a8e 0x201400f87b50b8e 0x218c308886309c6 0x9fa209c8630bb2))) (q (q (w 0x9fe26785090676 0x130a209c41308d1 0xd1c59841e583ca 0x130e0908a3488d3) (w 0x32bc3b78ca90081 0x2334453850b0242 0xd1c06e84c28083 0x98c1cd44e38382)) (q (w 0x13ce26b8b3089db 0x222a234c4d708d1 0x142c48c45159322 0x26222d6c8cd114e) (w 0x23222eac1d908ea 0x51c5fb45dd9062 0x17cc0268be4828f 0x146c478404d8fbe))))) (q (q (q (q (w 0x42c0cb45eb8c12 0x39401e45f18116 0x17ce19c8998807b 0x2b4a2ffcbd5132d) (w 0x33230ec493082e 0x154c4fa45738ae6 0x133c19d87d10da2 0x111464c4553915e)) (q (w 0x259c24885c10b76 0x18342fd444594ee 0x17ec100839c8bf7 0x184c6be42018c1a) (w 0x13bc07742018402 0x2dcc6be42018402 0x32541f68770873b 0x1c4032884287db))) (q (q (w 0x11e41474065809a 0x46408e8618851f 0x18365a188028bf7 0x7c44584cf0ac5) (w 0x1f243cf46138aae 0x12431f465b8cc6 0xb0a024c1d308a2 0x89a31fc0e100ba)) (q (w 0x198e51183bd077e 0x1112338c0e5161d 0x104c3b9444581d6 0x1a862868d5c8ce7) (w 0xfca1edc10507b5 0x97402643f39896 0xf6e1ed841284bb 0x210a10dc2910435)))) (q (q (q (w 0x1ae60ee863506fe 0x1b96098813b1085 0xf6e20983db0d71 0xf6a209c2df17d9) (w 0x89447743db819e 0x1ae637d80cc844b 0x358c0dd81c51391 0xf5a374c4cf0632)) (q (w 0xc6c220829f0562 0x2d644828b31050e 0x11f426788b5157e 0xe7a143c50b0bb6) (w 0x1154209899f158e 0x5fc3ae8d4306c6 0x220c0ee8287038a 0x142c2ed88410f86))) (q (q (w 0x36637480d901d2 0xa346238d290371 0xa8c1ed84970046 0x1f0c394809b0502) (w 0x135c6aa402383ba 0xa8c1ed879d038a 0x273a0bfc35b1116 0x5fc3ae802308aa)) (q (w 0x1e7447185db09ae 0xd6c15182911116 0x142c29287c30652 0x34a44cf402387b6) (w 0x3440a1894282ff 0x180439b890102fe 0xe842ed821b06d6 0x182c16f888b17da))))))))) (q (q (q (q (q (q (q (q (w 0xd8c1ed850b03ba 0x35f20bfc0230f86 0xa061ed84970bae 0x2d02148c1dd17e1) (w 0x2fb406c879d0062 0xf6c17082030436 0x175c42a82810a0a 0x3a4143403190de)) (q (w 0xff43ce81c50dd2 0xc41488d29017a 0x175c3ae850510aa 0x220c437817f0502) (w 0x14041ed814d06ba 0xbdc2d98aca8063 0x7dc30a83ab126e 0x34a2018c2e10062))) (q (q (w 0x7dc0b085b30a02 0x1404011886e81b3 0x2152011c0d90062 0x28cc0f240318e16) (w 0x71418c40d9829a 0x210c0ee87190eba 0x414068886f0f3a 0x140401180f50912)) (q (w 0x250c1ed80cd01b2 0x132011c0230a02 0x964026406980d2 0x3a64c5804c81b3) (w 0xe6c1b782b90cf5 0x5fe44f8cc9072a 0x144a00ec01d1619 0x71c00941c5919a)))) (q (q (q (w 0x13843ba40138e22 0x11f45104203871e 0x9660dd8c168437 0x102c20880cf0e49) (w 0x150c08280f5080e 0xe3412c81ff029a 0x966022831483ff 0x1d0c3aa81c30f25)) (q (w 0x1bc0138ab70906 0x150c0dd810502ba 0x4d40ff838d029a 0x9645358710804f) (w 0x1d52037c48902ba 0x1bc3c981c3133e 0x7fc0dd8135004e 0x216410d85048503))) (q (q (w 0x4a10dc84b088e 0x1d5414080f5170e 0x6ec03787930386 0x1be013813503fe) (w 0x11f4285828b0285 0x24bc06886350f22 0x14142448aaf0f2e 0x122407a80131292)) (q (w 0x9c09a81ff0376 0x1f43a14013838e 0x1bc00981bb02ba 0x29ac38d41ff826a) (w 0x5740ff899f04b2 0x6ec03781cf0026 0x63a009c027026a 0x9e04583530346))))) (q (q (q (q (w 0x1be3a081cd0ea9 0x63e0e481cf0ee9 0x1dfa0d1c0cf10dd 0x68c0e681ff819e) (w 0x11dc5b041a38026 0x2a7469242598136 0xe2418882a104b2 0x9e085802684b3)) (q (w 0xd3401380cf1a49 0xa0654e87c2804f 0x68c0dd8259004e 0x96600981fe804f) (w 0x9640e48a9d0eb9 0x1d72013c1a3004e 0x4c0ff81c9019e 0x5a40478b3883ff))) (q (q (w 0x13f468a80a70afe 0x96623d87c30132 0x345413e83fd1085 0x33c3e182590626) (w 0x6ec0d1802703fe 0x1e740df877e804f 0x4c01380cf0347 0x9e242861e8027)) (q (w 0x7fe0b980f90325 0xeda143c0a50b61 0x9bc14342818502 0x33a137c3b7003e) (w 0x9bc30386e3107a 0xedc2808a330f56 0x11ac36282810e22 0x210c1e7842f080a)))) (q (q (q (w 0xedc2e487c284df 0x9be42185c704de 0xa0637185c51085 0x332143ca9d0e21) (w 0x63c037428b9432 0x63e4f280cc80df 0x332148c13f14d5 0xc64066429f8fda)) (q (w 0x43608683cc8543 0x3320f6c47303d9 0x2a3c06642b185e2 0xc6653980cc85e3) (w 0xa321a9cd370199 0x15dc412428d800e 0xd8e2bc870e86b7 0x11b21cfc5771635))) (q (q (w 0xcec2de43ab808e 0xf362858d1a876f 0x33218bc387062d 0x176c574434b8696) (w 0xf5e0eb85f6879f 0x352a0fdc20b03f5 0x7343fc43db81ca 0xa9e07182a687fb)) (q (w 0x1ad2202c3470889 0x176c08a872f08fa 0xb340264115819a 0xb3e167804c859b) (w 0x132168c2d10099 0x8540264217842e 0xb6616c804c842b 0x13216dc2db0099)))))) (q (q (q (q (q (w 0xb1402642dd85ba 0x1ee03d804c858b 0x13203fc07f0099 0x1d402640818102) (w 0x1c6038804c80eb 0x132036c06d0099 0x8cc02642198432 0x8d611a804c8467)) (q (w 0x13211dc23b0099 0x8e4026407980f2 0x95e12b804c8473 0x13212ac2550099) (w 0x924122404d84b6 0x876124821c848b 0x3f20d4c0df0351 0x238c1eb40fd8676))) (q (q (w 0x96e39885e88493 0x2c121ebc08107ed 0x174c40c440780fe 0xee41eb440b903e) (w 0x289a137c26f0f42 0x7c37c826f0b8e 0x1aec2b9426f9086 0x20f428086cc8773)) (q (w 0xa1c13787030502 0x73403042819086 0xa0614084c8850f 0x8ec18743d79086) (w 0xe84119834e8823 0x5241c18985061e 0xb6c1d444138602 0x72457886328753)))) (q (q (q (w 0x210c1eb80ce885f 0xb740f78ab88883 0x6417c41ef8116 0x362222c0e102aa) (w 0xb742a644478102 0x32dc3b1862488db 0x2b9c56784a488e7 0x120e2aa83c50796)) (q (w 0x5c42008af70d5d 0x30c01b80030caa 0x14ac22b80888007 0x1fa40018b3504c2) (w 0x259c5db89e90846 0x187c45286370d1a 0x56401b896f0c32 0x3946bc815b0c8e))) (q (q (w 0x23ac45240038186 0xdc001896f030a 0x3940ad864702b2 0x170448a40038186) (w 0x6400d801705e6 0x244c47d89be802f 0x5c00181830cba 0x3940ad864702b2)) (q (w 0x2af428686048007 0x2bac4ed8283053a 0x22a4466891311f6 0xde407286590cba) (w 0xb6c11182548187 0x1a54130caeb13b6 0x209c312890706f2 0x1812141c2070672))))) (q (q (q (q (w 0x108c2a48b350b3a 0x1a6413042f3976e 0xa0c39c82f30dae 0x3940ac8055040e) (w 0x189448383790c3e 0xbca130c339104e 0x1a1c34688cd12ce 0xa0c13082f88507)) (q (w 0x187c312890706f2 0x1cfc179426181ca 0xa0e34986991202 0x7c179c5c51101) (w 0xa0c4ed822d04c2 0x19dc1bc82e3068e 0x1812116c3310686 0x1a6446689db053a))) (q (q (w 0x12cc2a486d70d9e 0x6040b8840107fe 0x194c07280c3045a 0xcc41a1867706f2) (w 0x224054852a8187 0x14ca044c639166a 0x1bbc0c08089083a 0x123436b89010cc2)) (q (w 0x56406185bb0642 0x226329834301ca 0x16ec14e8b350c09 0x27a44ed88b9077a) (w 0x22a446682f9176e 0x191c322895b1202 0x19dc33383790112 0x474171882d0bf6)))) (q (q (q (w 0xd0c19880e50232 0x2a628088228113 0x171441440c39106 0x243c59541718a02) (w 0x2f0c4af8b648303 0x224001422d85c6 0x1bdc58340898382 0xd0c61485bb119a)) (q (w 0x29641de86450c9a 0x20046458671115a 0x37c171822d0112 0x140441040df8382) (w 0xb1413b4261803e 0x133c3e8428385a2 0x31cc1f08b80853b 0xb16040813d02c6))) (q (q (w 0xfe217cc33b174d 0xbb433b43218102 0x318a176ccd91996 0x4e4220433180ea) (w 0x110209ccca302ca 0xc5209cc1390afe 0xd0e11d8a4b022e 0x11021f0c0690881)) (q (w 0x2dd454d8c1f01e6 0x10066708bbc87ff 0x4b6099812d0881 0x3442141c2830b69) (w 0x23f2242c16312a2 0x2ee410e44b380d2 0x13861e28c108993 0xaa618982a90489))))))) (q (q (q (q (q (q (w 0x6be68a81af09f9 0x21c2154c2a90629 0x20744cc833b0b9e 0x86c3c945058a02) (w 0x36210dc0d10912 0x1102295c25d1ab2 0x6e40b98175013e 0x4d4295409f836a)) (q (w 0x146a380290066 0x16040801f092e 0x171c11c85c9025d 0xfe2014c081003e) (w 0xa429580510b5e 0x20400f80d904ba 0x88410d40338bb2 0x13c02681630512))) (q (q (w 0x2d3469e83eb00a2 0x204280881d003e 0x31940b1404f8066 0x34428240518212) (w 0x4cc5c281630376 0x9a4144804d048e 0x171c02780510442 0xcc040801f100e)) (q (w 0xc52019c497000a 0x1401987350052 0x1624b87b90102 0x7c43485c71765) (w 0x132002c86f000a 0xccc50740298476 0x127421f849a8067 0x146212835a809f)))) (q (q (q (w 0x247206cc2390629 0x952084c3750b36 0x312c5a3412f842e 0x1b411c80e88267) (w 0x9dc10a825c80db 0x3512022c235008a 0x11412b41f183e2 0x340048440808b)) (q (w 0x14e428e80098022 0xf5a006c9690a7a 0xc52008c06900ea 0x2162034c2390296) (w 0x274004414b800a 0x177c1748322842f 0x19fc328826702da 0x2c220416d857e))) (q (q (w 0x26da003c00f000e 0x11d44a9400b83d2 0xcc1ad83b6801f 0x22bc51881a68437) (w 0x249a0d3c4cf1202 0x8d604081f70b4e 0x201a0a5c14b0ee9 0xb3c05d42558d66)) (q (w 0x1c5a12bc1d5011a 0x4e2133c2eb0902 0x10841ad41399536 0x133c14e86d115c2) (w 0x92a134c33b115e 0x24410e424b8676 0x2b34047846c8513 0x9ba167c7890e9a))))) (q (q (q (q (w 0xcec36e426f820e 0xfbc2e580c885d7 0xfc402180790856 0xf0c1ef890f07ee) (w 0x85c05c4043800e 0xb7405cc1d5180a 0x1c0ee83508193 0x2e42338008842f)) (q (w 0x24a191c2dd180a 0x8cc39043c38776 0x1260ba804887af 0x221f5c1e90741) (w 0x6c429081891a5a 0xd941c4809b18fe 0x20e40ea814906aa 0x1484356409b800e))) (q (q (w 0x524233809d09fa 0x31220c4c00703aa 0x5fe286852702fe 0x1dfa0d8c2e503f9) (w 0x5920fec5c5058a 0xeba162c1d3026e 0x115c63542e58042 0x143447b83911252)) (q (w 0x18c413d435586e6 0x1aa403943658d56 0x1ce323864b12b6 0xdcc1ca852f0079) (w 0x1cfc14a8358807b 0x14342ce86031252 0x20e4191429586e6 0x6ec0e7875d00f6)))) (q (q (q (w 0xd5654183548647 0xc8e0e683230efd 0x205c17e8cd105c9 0x2e43ae42e592b6) (w 0x2d8c15980b9984a 0x332417286a50736 0x13342608c49128e 0x2c7407288411106)) (q (w 0x8e405e844086b3 0x332417286888723 0x13342608c49128e 0xadc05c43958362) (w 0x24205ccb1d0566 0xfd458c894b0b1e 0x1fa405e848f0776 0x15401b82a70256))) (q (q (w 0x256c480864902b2 0x24c41fe86a50d4e 0x125c41c8b1d0172 0x1c07283231106) (w 0x133425f8c490c86 0x7f418088411106 0x4ae41c80b8817b 0x15d201ec03d1331)) (q (w 0x33244a3870706aa 0x210444184cd0982 0xf4195833705c6 0x4ac1cc4355892e) (w 0x15d45ae88a90d46 0xd5414a869b0e0a 0x130440882e306e6 0xc8c4208883099a)))))) (q (q (q (q (q (w 0x115c19b8c6a86ab 0x166447b83671252 0xfbe0d883950a1a 0x2c7461280c90eb9) (w 0x25bc1c88b108193 0x15c02d864d1916 0x115c29886f10dee 0x1c942c780910192)) (q (w 0x2c741ac84370a1a 0x125c1b5836f1072 0xc0425f83231082 0xd661aa81fd01ca) (w 0x15d41b38cc90e0d 0xd641ca83ef0a1a 0x39419188411106 0x24a20fec35503fa))) (q (q (w 0x2f4286859d0256 0xc8c1aa81fd06ea 0x322c629882c817b 0x394171864d0c62) (w 0x192c1538a708257 0x1a5c313895b1202 0xa545ae8c490d26 0x22b41f78119023a)) (q (w 0x2f20fec2e306e6 0x251205ec9450b8a 0x171405e879d09a2 0x1bd40708226817b) (w 0xcec1b989990486 0x40c53f4227839a 0xa9e4298440852b 0x1dfc11388110a9e)))) (q (q (q (w 0x12fc5de8ae7052a 0x1e7426988411106 0x222c267885509ae 0xdac37a4295817a) (w 0x52425283130a06 0x20ac42882271006 0xd5604082c48647 0x172432d83230ee2)) (q (w 0xa5405e84cf09a6 0x164c22782828647 0xe241c38d1508d6 0x113460783130012) (w 0x1c00f8149094e 0xa0c0fe860c8507 0x7342e4885701ca 0x7c4408887108a))) (q (q (w 0x204162865a83fb 0xc8c0fe87810b92 0x60205ec0bd052a 0x174c5de887915ce) (w 0xa220c0c8550f3a 0x35042c680938126 0x11ac2b7884d078a 0x1eea0fec5210012)) (q (w 0x2443a98583057a 0x110458c8a3d1896 0x7f448f80670946 0x89c4018149181e) (w 0x196c2b188511056 0x6042f381cd0b92 0x2f426784d709a6 0x18320fec007097e))))) (q (q (q (q (w 0x17242b1803104da 0x133c26b818103fa 0xc605e84bf0bce 0xc40c0c5cf1115) (w 0x21fc2e98bfc83fb 0x6540b98440844f 0x163c047804b0122 0x11e441c81d50e4a)) (q (w 0x1bc41ba86408123 0x17c572889d066e 0x3940e682bd1182 0x4440044289841a) (w 0x2c7458b809103aa 0x1afa088c0071072 0x1bc42b884570d6e 0x4443ae805f0512))) (q (q (w 0x3940e688411106 0x30f43ae428990fe 0x5fc35386490222 0x130442088830512) (w 0x13443ce80e5099a 0x222c0fe885510fe 0x44625f80bd0062 0x24e1e280931a81)) (q (w 0xc4445823f0221 0x25144454111817a 0x4dc487417f8062 0x21fc088877f03fb) (w 0x163c0498bfc847f 0x20e41388b1d0012 0xc444580bd097e 0x13443ce81110efe)))) (q (q (q (w 0xbca049c23f02fe 0x446049801f0062 0x34220bfc13d07fd 0x24c088856f0b8a) (w 0x15f2018c0bd0062 0x2a7442540938c1e 0xc4088c5c9017b 0xa2652f8240847f)) (q (w 0x110464681af1621 0x28f40258b5b048a 0x6240ea8009011e 0x30f2025c00708f2) (w 0x303c02541af8512 0xd2025c01f0292 0x12c40340358ade 0xcec0d78755006a))) (q (q (w 0x7c434886b0fde 0x1a1a0eac77507ce 0x201c17c8373038a 0x20cc43584970506) (w 0x136426387ef07ce 0x8fc2e281d50fde 0x271428941c58062 0x20cc435837313ce)) (q (w 0x74c0bf88070452 0x5fe00f8869092e 0x75609e80810909 0x45c5d183030485) (w 0x7544038081090a 0x131c0e2817f03ab 0xc42e287ef09b2 0x11bc4dd417f847e)))))))) (q (q (q (q (q (q (w 0x118c30780930012 0x151a049c17f097e 0x44454e879309ba 0x2152049c0310126) (w 0x2f3c4374111804a 0x5fe04984bf0062 0x22047c08f0011 0x182428c838b0f5a)) (q (w 0x222c26e8110838b 0x5fc28d879d038a 0x12fc049803110de 0x45c09e88fe8063) (w 0xc42e4856a8127 0x207426788288223 0x1714088850102ff 0xd144a341118062))) (q (q (w 0x8fe1a2856c838b 0x9160eb8385074d 0x27e4718acf013d 0x6e408b816f1915) (w 0x5be17182230556 0x922046c08d013d 0x2e2c00380c106c2 0x2154268879d097e)) (q (w 0x444413886f0b9e 0x11c0da409f8062 0x75c0a081730d22 0x252c2514047800e) (w 0x11e0038bbd008e 0x2b3c4b28c391b01 0x11e5de8ae7008e 0x5cc34883ab0321)))) (q (q (q (w 0x30600381d701f6 0x21520c8c1d70825 0xc441384bf008e 0x222c26784d70f3a) (w 0xfa4595424990de 0x174c43c8bbd0882 0x133c42a84d70f3a 0x14840864289897e)) (q (w 0x2b74220410d8a3e 0x1e741248289021a 0x222c267885509ae 0x436088886f013e) (w 0x1e7408680fb107d 0x222c267885509ae 0x27e088886f013e 0x27b2086c1791631))) (q (q (w 0x13742d44111800e 0x9423a88550a7e 0x1854100888b097e 0x2a7404f8031104e) (w 0x2240a94031813e 0x27e37b89a50c9a 0x37c044847f14b1 0x22606e81c1045a)) (q (w 0x27e06e81c1013d 0x2b9c045807115ad 0xb640eb809d0372 0x22e0a084a880e3) (w 0x6440a482cd117d 0x147c02140df9022 0x2cba021caf3159e 0x323a0bccb1d169e))))) (q (q (q (q (w 0x224299887908aa 0x220c420809f0382 0x173c42a84970062 0xe345c5879d05b6) (w 0x27e171879d0a2a 0x1c18783d70745 0x21bc04f8a9e8323 0xdf43e2409f8efe)) (q (w 0xe9c39288e30b22 0xb6c0eb8839048a 0x1db41c68b8b06c2 0x2e9a0dcc007013e) (w 0x13a4004422d9326 0x2c640bc424589f2 0x1c02384f909d2 0x28e0b780a2808f))) (q (q (w 0xae0038d130055 0x1102097c079025d 0x91c0978ae70892 0xeb4051802b028e) (w 0xae56788550602 0x5410983bd1665 0x2b9c1578801111e 0x21044418031022e)) (q (w 0x1c94038802a8147 0xb6c56781b502ee 0x20b2015c04703ae 0x1c6447852d134a) (w 0x11543ae8c2504ad 0x20b44d28ad91676 0xac1b588e31156 0x28c0388b33082a)))) (q (q (q (w 0x19a433c83291082 0x21fc62083450cee 0x21bc2ed822d0666 0x2154441888b0062) (w 0x1eba015c007008e 0x147c0bb82570282 0x3246128479164e 0x1dfc01581cb0eba)) (q (w 0x75c0dc82db10de 0xe82015c007013e 0x12a2051c1d705b6 0x4be1ef88ab022e) (w 0x2b3c097836b0145 0xc42ed822d0652 0x2ccc03840a39116 0x4ba038c6770cf2))) (q (q (w 0x1c41bc89750a06 0x210444180a3082a 0x176c11683450666 0x2154445803110de) (w 0x2c9c28f808a8147 0x72c3ae80c908f2 0xac02183df0146 0x27c16d886f0efe)) (q (w 0xd1433b402b8372 0x11c42a40438666 0x27c3bf802b01ca 0x10341ec83f28057) (w 0x11e20080790792 0xae04f802b01bd 0x2182045c0dd0be5 0x27e37789a51202)))))) (q (q (q (q (q (w 0x22e41381cd0115 0x129444585030cd5 0x209c0e681490b9e 0xb9a045c08b1022) (w 0xdc00b863106ca 0x322c0ac86d7052e 0x10ec30e8c0d0736 0x14b429986a50c8e)) (q (w 0x22c42a8d7902b6 0x73442088830062 0x5e06e88270672 0x73401880610301) (w 0x25940864037904e 0x29b422084a701f6 0x11c01b88110a9e 0xde00380170f3a))) (q (q (w 0x14cc01084170fd1 0x1bdc49d848d0926 0x191c326895b1202 0x29e4498402181ca) (w 0x19dc35f80b908b2 0x840ac805b105a 0x20e408e850d0192 0x22b40d88ac9066e)) (q (w 0xc41b98999106a 0x3940e688411106 0xeca023c83d1116 0x1a8420b8b3304c6) (w 0x124c2968533158a 0x1aa437b827b0d7a 0x192c326895b1202 0x22e07281cd0c8e)))) (q (q (q (w 0x1aac1b28b330765 0x14cc36b8459015a 0x25bc04f80c50a5a 0x322c0ac805700b6) (w 0x125c41c80c90116 0x73442088830062 0x11c41e888b01ca 0x1e74413803710aa)) (q (w 0xac437877f002e 0xc3238c8a8057 0xe0e080e502b6 0x256c48086d51921) (w 0x173c1d8888a806f 0x1e742e98879041a 0x11e015886f0efe 0x204204fc00713c5))) (q (q (w 0x4642f240a38bba 0x204405182e3023a 0x2e63bf88411106 0x243c5a5840115cd) (w 0x174c43c856f10fe 0x1542023c0470056 0x27c43c875d006e 0x125c00183290b9a)) (q (w 0xc407288411106 0x25e44458b8b104e 0x2154015877f10de 0xe3400b409f808e) (w 0x5e3bf886f013e 0x27e00381d706a1 0x2b1420b850d073d 0x124c2f48a8f0a66))))) (q (q (q (w 0x193448088af0dee 0x232062c5db0c8e 0xb7c0f680bb15aa 0x45c3ae805508f2) (w 0x3946458a1502b2 0x312046c00703ae 0xc40468647006e 0x6dc1a280e51082)) (q (w 0x17041848428811b 0x22bc24684930bd2 0x2ee072895b1202 0x19dc1b586b70bc1) (w 0x220c4088aeb0742 0xa5c30140c5904e 0xa3c12885970582 0x88c02a8207043a))) (q (q (w 0x2b3c62e81ed1a82 0x1cdc0628d5f0a06 0x21e405d86930cde 0x176c3bf88830062) (w 0x75c56a809f1116 0x209c16f8b2702e6 0xe9205dc75d08f2 0x2bac346867712ce)) (w 0x220c40880a30172 0x39401b86931082 0xa38efe 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16979255381),(1,17614238565688651797882014635720417305),(2,123155570753623),(3,163),(4,14631420108),(5,869281050014056581),(6,9445746392767397372064),(7,123709823836320),(8,689131016530862120),(9,100609676443681),(11,9150593985084169560093),(14,25388807397082652425232390),(15,2040039),(16,382494994657700521282141181903808361603078),(17,12953264180),(18,15101255893),(19,983027757818548724374880436228),(20,1040432131048800296),(21,9150593985084169560104),(24,14429167669),(25,1387177408666705940),(26,20771337624601056345520557229577936921),(27,126034243351505879311917076),(28,114859316620756203868667949),(29,77380550650302690517221580),(30,25995041360974022699294752),(32,124825169935404168776982532),(33,14610384314609596538926),(34,56221544604673610776739880),(35,9150593985088264011829),(36,57430876266165912873386128),(37,9187446923243092582441),(38,96768164429864),(39,1540278906820091926),(40,4021840619162602684460),(41,1013427027905290373),(48,4612100385330925314080),(49,51513264173823492832552645276297535510),(50,1116972981668618280),(51,14899929235),(52,118209782013992),(53,968361891083747463),(54,106115154108456),(55,1008889889078911009),(56,93545788319236484161220138195121032702307923361267737),(57,382494994515688989014953727337641728540692),(58,84121834528808),(60,9195003944),(61,84122371432488),(63,9731907624),(64,10268778536),(68,144296507045546231587848150683543987789849),(69,46691283527551333164269837046146867217),(70,337595834902851479829370815757766422167577),(71,981897979001708685),(72,626472621396754305722191421585),(73,614083244893736679500568502301),(74,9335065932723656384674),(75,515044717463179285298995593348),(77,9335020879133048807569),(79,16980123805),(81,185593263361746836429540404942070432647119861730082857),(82,131407076245678),(83,67102135271651103778979985),(84,16710983744),(87,63477573692331231921579323170702901324),(88,8080633274370245238932),(89,3579078225696647258134),(90,7674638251220450508936),(91,2535563670042060142010111933882393),(93,22655672964656266381281706950226230290961748271120),(94,136903425523796),(96,66498779261061054690648209),(97,876608),(99,10330469431197724491796),(100,1117012564891729936),(101,7010483406423381401742),(102,8322211925),(103,2039860),(108,100615381377064),(116,106114013265960),(119,15101296833),(120,37782842865465004040388637),(122,84122639949876),(124,86321663205428),(126,382498151756759435198178190410558245904404),(128,4612122919274396745760),(130,84122639835188),(132,1720443784045010991),(133,86321663090740),(135,96725429056282854917644313),(136,123708011634845),(137,26296424243129542303227924),(138,436896998315434013),(147,255041944849045820856086970372),(148,51509329287318229683920247373133037572),(149,8783266313300879074537162529832985),(150,10268893316),(153,119860525858949),(156,7010586994712637522066),(161,1531277205459083284),(165,123159664394264),(167,633883333165579118374440837145),(180,136354543165644),(181,309515538777373061912037949457),(182,312047864740300751804156605257785244309436035540074512),(184,16711123008),(189,123709823770784),(191,9298167925025503092800),(192,16644743292),(196,968387731620339857),(197,138552828133500),(198,11419342031400631746601832842664817802642496626710),(199,436896998315573313),(200,633901771793504323041865416744),(204,940944446718709452740103675948),(205,1121512867729973332),(206,127008023117960),(207,15238051037014467027031),(208,37783433354946639397535773),(209,1116978479695929377),(210,563003284097843229),(211,15385147560759206051860),(212,7140250064340820585500926894383129),(213,940937193163791765516623454228),(215,2398346968101550194705),(219,4612122914324513988633),(222,136349240819719),(226,20771337592410081520240228794521526318),(234,4543792112890850575045875483451432),(237,4612145421327199019049),(242,123708011462708),(246,923344037020311688),(247,8301741978034516303912),(248,633893309312767016789217656989),(249,7674714813513627435144),(253,51509734987502575441508606129801043986),(254,15503909017),(255,8117414157133615882292),(256,16980385985),(257,1008892088639037473),(258,4612181450124217982998),(264,7181353014),(266,95118829191208),(267,16980123801),(268,90718635196456),(269,69292256571961900360634815544434196500),(270,774709854475821097),(271,37782510923167361879416857),(272,1026915284114505781),(274,160950945486661509220533534742),(275,136354878627881),(278,37783433282875301598502932),(280,37782068079683264107937804),(281,100617059360808),(282,1153045212618235944),(283,3136266277794537988117),(284,100616522227752),(285,127005875298344),(286,4564091869069114695291177919750169),(287,11363757328498583478292),(288,11806208974137992618001),(289,4611978782643293782038),(290,121510330744989),(293,130870831952070099880812585),(295,8412152194057900466201),(297,529902414494705247877689942041),(298,554652149333016023876988485685),(299,7674624743720103247912),(300,614086268315130932480848306311),(301,1945623766688956508),(302,96768030212136),(303,15237573611468668723282),(304,16710942784),(305,2150158271677774314969489882955825),(306,103915459944500),(307,15237560097920403300371),(308,8458074319959292453412463599534124),(310,37782732329121247551463465),(311,959350843269857414),(312,14430101657),(313,3800466176181140906009),(314,309516142797443911269879291952),(315,102266259734690),(317,96725429056282854917668884),(318,95118292983860),(319,126038965866614135877804085),(320,1121476580557750325),(321,136903627563048),(322,11363685274753373151252),(323,37782510945674364899991577),(325,1531271707766267929),(326,7674683292164526555269),(328,100615851245715),(329,138554371768461),(333,136903559659584),(334,114852565035850290759737397),(335,12544222867120810532889),(336,436896998315261972),(337,106115556941876),(338,28413151353713248545480726),(339,959367336481046660),(340,1035928529676582953),(342,2398355975300804952081),(344,3763572688035064102965),(353,18135842811238431282331656),(354,118208037331080),(355,118207768854673),(356,140750441693341),(359,61964532417498786050572304),(360,11879686184),(361,274849892430330135542183084076),(362,140751247253677),(365,12953460776),(366,11879456808),(368,103365100077108),(370,567608602120696844904411353793161001803796),(373,864776898751209525),(374,3434459052926356048874098329712725972570243076),(375,8486533721929878282293),(376,12986944728738264948768),(379,1876020),(380,11363757335096324431892),(383,1015860),(386,136902083346496),(387,127008694263961),(395,62266579616683673146015888),(396,1878068120661958733),(398,262462330902642123870004674578),(399,1540284404982276118),(400,114362498097192),(402,68009715035036669172654216),(403,31132976094333447778410525),(408,8301994206003068969000),(417,15238051037009635106856),(421,32040113279997874037760032),(422,851275997957562420),(423,869298643609600157),(425,3579091736499086163988),(426,118208037330984),(427,118208037281844),(429,4021840609816753848364),(430,548888),(431,8322187316),(433,33551455035463848864268334),(435,28412155116929533650141204),(436,959372834039341206),(438,87971198967860),(440,9298127371192272715900),(445,32038895686787773938122796),(447,968361891083739188),(448,127006546518191),(455,702645111263600673),(462,1139547060267827360),(468,1153027620230922280),(471,32040223973969267557703684),(474,64987105338097116107686033),(475,15385147566805177770004),(476,37782510945686461541261367),(480,15101288605),(481,8117504253866248740933),(483,123708816695429),(486,129661205300309603727384597),(487,14094753692918695297071),(493,2150183032292206961375767593132057),(496,689131016531509288),(497,13023964316573926596628),(498,117111746961561),(501,7121298999746992775321),(502,954848893110493205),(513,15053020595190753755202),(514,37782326446710080351412253),(515,108864805675048),(516,4095636594410694066220),(517,105559827841088),(519,29319919527907518755242016),(520,1040435979809374248),(524,1585320401457225760),(527,136349710696585),(534,1026942225304125638),(535,1000352270420319868178512683025),(537,1720443783642538031),(538,71335072956955161271705745),(542,127008023126193),(544,9798992004),(545,274854728797776962301364633666),(546,93097618525725993520513029),(547,91270472212520),(549,4611978784842451255318),(552,932349587209011350),(553,123709353992340),(558,2072663),(560,1071978770998018193),(562,127008023117957),(564,4612122915423555682333),(568,136903425753172),(569,1002834193910409017964586123268),(577,1117022465329651876),(580,86321931657268),(581,529896369865665727575628357657),(586,15101247574),(592,136899398991896),(598,11437445230550092996630),(599,12986944727088527310875),(600,2535563671855448907461402672087084),(601,5645379300722706219048),(602,123709488226487),(603,15101255873),(604,123709756547225),(605,10330415394599534272529),(606,309514329445693545866456375320),(609,26296350433634148407255060),(612,8486425602548572790825),(621,250079908047615781915729231880),(624,15369609352),(625,37782510923150869070585881),(626,136903559970902),(629,100615851286676),(630,435579043755362817560307727573784619073568),(633,4612122915424025444381),(634,1013431975707672733),(635,127001042673703),(637,1139547059999326365),(638,7674624745370176069774),(639,9297843628468399939605),(640,2040001),(644,4612100396326712680468),(660,114860939934234693262360653),(661,8486322019207656554536),(666,1013427027301343385),(669,3468379716618840866835),(675,16711123040),(681,126035128835760413234176053),(686,117108525670452),(690,11363577188362450542621),(692,567611759361745005446402918074190282473516),(697,3579060210200840953884),(701,1121520017038639249),(704,4612109404625479065625),(708,1639370194458083372),(714,122406949352292283289100309),(719,63144820685877512273553139284926767129),(722,136901412159542),(723,1153045213020946568),(726,1860047125753815062),(731,936844940499099784),(732,614084758006532751171349880980),(737,1927607717301207090),(744,51177428023221085793878941840464576518),(746,123709958037661),(747,1744948),(753,495449840583925815),(757,139103322210519),(759,4021840612566875078672),(760,66497856775238581174181940),(761,2398324456700952944660),(762,7748182557097831983063236356874284),(764,60147527905544420282515464),(766,11401240882760557010997),(767,240186059804080545189710766105),(777,1135034113918247005),(779,36876296074709370749034521),(781,8191210140627708854419),(782,56497869158019043824793587025449263124),(783,1787965337157812228),(784,4612100396326377136148),(785,1751958533056086060),(786,1823994134176776196),(787,1842008532686258180),(788,3121495),(789,15385147558008749203476),(790,123709957873817),(791,37782326446705681499455508),(792,3547445),(797,37783433323410446352719904),(798,15238595925285077114912),(799,18135842833758628912242693),(804,3449113),(805,3514649),(806,3547417),(807,26297272815874931079487513),(811,1724914394565255200),(815,3514653),(816,3547421),(817,79327843672023878054033827887398684921245696941826068),(818,3318049),(822,25569353822),(825,14362001432),(826,14352044320389790793794),(827,1783483730447679532),(828,1819512527466643500),(833,14499618272979467206722),(834,14647097636781151133702),(837,3579082729299831734292),(839,1012719580152844817852717539348),(840,8117526762517664342163),(844,3547447),(845,14942340130748496445506),(846,1878068121400131634),(847,8302034753246813429788),(853,3547457),(856,4612181466069284307014),(859,3252585),(860,1531277205459083332),(863,14610298737421724516418),(864,11363649245956354228265),(865,122113314174702018944639008),(869,1783469987894755344),(873,1445708812538994720),(876,11806353092076122742801),(879,26297272838396777641328665),(882,1117010915356762244),(883,123314344738325600836091970),(889,3514721),(890,37782510954681564624494617),(905,6936846558568276579038940627583052),(907,1860053722890649650),(910,127008693756039),(911,1134992872366907445),(912,1139516821281816738),(913,51177427936563469212387987541813526534),(914,136354073264332),(921,1878069769794920477),(925,37782658519626953905217568),(930,1116993323170717828),(936,2251609936497299083896645445173292),(958,15101255863),(963,869299194304921745),(965,88515182559248),(973,114362498097297),(977,309514329740872973494287368224),(978,11363757346091440709661),(987,127008022667411),(989,4612172442924828983328),(991,945818230016526465818733936656),(992,8301958157414907936913),(995,106390084249001693230407705),(1009,67103057689934427164221585),(1015,138555176222816),(1018,4058720597063177322528),(1019,1720442134777831503),(1021,4612122915424361177113),(1023,1491011),(1046,14647012062339038109700),(1050,436899197338763296),(1051,29319919527919614054105110),(1054,4612122914324849532953),(1055,118208037290131),(1057,136349240836228),(1065,117110270566547),(1071,37783433305411991298613273),(1078,14020088513050138288205),(1083,12581242467601325924372),(1086,140753462198417),(1090,10330568516986596392967),(1094,12618036870511105556559),(1098,210015110283326),(1099,1540282755446382614),(1100,1878069770868924493),(1101,14905446628856040898589),(1103,1441187618040913952),(1104,28412966809682178847457288),(1105,4612122919271846354961),(1106,11363577188362450542617),(1107,3383639),(1108,3383607),(1109,18740379584583234373206036),(1111,3416445),(1114,4612172460519766794272),(1115,37783433323428041827393568),(1117,15237402456538739040278),(1118,1265563178176782358),(1119,12282331286),(1121,1589822349669490710),(1122,15089828501747556081668),(1123,232759023736076107084845989908),(1126,3383679),(1127,37782510945686460199043127),(1128,4612109403525766094877),(1129,954847243776589908),(1130,123709488226454),(1131,11363757328498918924313),(1133,1067469668241670228),(1134,999920078253678749),(1136,123707340300424),(1137,106115691282594),(1138,106113140965512),(1139,3468402264857574031380),(1140,136350247157824),(1145,29319919505397767626555414),(1148,4501428928088392564768),(1152,3416405),(1157,12987070831177568067609),(1158,250093206785087918140614320157),(1160,210015110414430),(1161,3449173),(1163,10330568516987066195975),(1165,4501501001627026997318),(1166,210015110414398),(1167,14899929223),(1173,4501500985682430394400),(1180,140752589652128),(1184,32040297760945562395885608),(1186,2072660),(1187,262470492037476332793191841836),(1188,2072628),(1189,968383332164452484),(1191,12282150975),(1192,14429634695),(1196,13758939272),(1197,3416373),(1200,102266460979345),(1203,3514709),(1205,8301994186211859808392),(1208,210013029646387),(1210,4612122919274463871008),(1212,68725181423645),(1214,136902083248192),(1215,3579060199205053571094),(1220,8302034749398522790045),(1222,2398346975799809458208),(1226,37783433282875301464145940),(1227,11806353092076122857501),(1228,2398346975800010735636),(1229,1711436584387518493),(1232,208915598639164),(1234,13023815693936053395461),(1235,37782326356633689086378022),(1236,4612122919272450531357),(1237,1396151622304153638),(1238,1819512527936544812),(1242,4612100385331395133472),(1244,1445724208050700348),(1245,1153045213625295005),(1248,3449175),(1250,3137847),(1251,4501428926438655279142),(1253,14429904959),(1256,37783433305410893599178784),(1258,32040297760945562395926534),(1260,1396149973036507155),(1262,84628386433217747979804692),(1264,3514711),(1267,1396151622304178214),(1269,2072825),(1271,29319919527907518889558048),(1272,10330613552982870114321),(1278,37783433354935644885319712),(1280,28412966863738020437499911),(1282,4612122915424159850521),(1284,28412155116929533650272276),(1285,3121493),(1289,4612100385331260874784),(1290,10330613552982870097937),(1291,4612100396326712680473),(1296,4612068869480053448724),(1301,37783433354950489835978772),(1302,12544348966810663755801),(1307,11363577184513824161817),(1308,1860038327513047062),(1309,1860038327513047078),(1311,139103321694361),(1312,1265558230038773780),(1314,869298094457880736),(1319,1540284404713824326),(1322,1153027619761291424),(1324,27808430166941764950343700),(1331,15238050989730165088281),(1332,11437445226701668032534),(1333,86321730322579),(1339,15790975927630359339028),(1341,29319845686888028522807328),(1344,84122707042440),(1345,33551491928950896100589612),(1346,14429986999),(1348,4612172453921891459101),(1350,93092785694959711948185629),(1351,12987070831177568526368),(1353,1153045214095073440),(1355,87971467567237),(1356,210021687746685),(1357,87971199107205),(1358,2040033),(1359,136353871831094),(1360,1585320401255530525),(1362,12281438231),(1364,104466222637213),(1366,1535796200598241372),(1368,8191345273908451582099),(1373,4612181467719021535264),(1376,12544348966810663952413),(1380,29319919527918514005606420),(1383,136354408882380),(1384,1720545485649223727),(1386,7674638256169058181253),(1390,1761415),(1393,1711436584052023325),(1394,2398355975300804935697),(1397,1396146124611772457),(1402,10330559509787811454981),(1403,6896281739058667973788143892611076),(1405,1026920777511256105),(1406,210013029621815),(1407,19647332235236435579535368),(1409,15973802199),(1418,4624914339080907636745215457599633),(1420,981902929958592674),(1422,16644784337),(1425,262474421489161483201370275844),(1427,9150521906049991196817),(1428,208919893876828),(1431,1117010918779699332),(1432,4612122918174616682528),(1433,14942340134597927993410),(1434,14610298741271156064322),(1435,3579091735398031007769),(1438,12986944723789791100945),(1439,12987070831177568362525),(1440,106115355779234),(1442,2398346975800010866710),(1447,13960265861),(1450,29319919527918515347783700),(1452,4501501003276764282912),(1455,3456759802610970293228846808983953707041439748),(1458,12544240884268098854917),(1461,140752589545632),(1462,20771398479259925756917312190813782062),(1467,29319919527919614859411478),(1469,122060220588185),(1472,118210789040281),(1474,10738671751),(1475,10268844167),(1477,17249050688),(1478,309514329740872988338164072470),(1479,14647106643980540108804),(1484,139103322153113),(1485,140753327890608),(1487,4612122917624860639254),(1491,1387141674270367764),(1492,1396151622304153622),(1493,15385147561308760498229),(1494,3579051193653321211926),(1499,12544222866020157857817),(1500,126457595928741),(1503,11806353092075787296797),(1504,1013431976714698897),(1506,139103322226908),(1507,123709958095008),(1511,123709823836317),(1512,84122707067025),(1513,36875853429412795251048468),(1515,237502900961340),(1521,118209782268057),(1523,1026937276561793160),(1525,14093875475599671697463),(1530,1720497661591167031),(1532,15101255815),(1533,123709353599109),(1534,136354743509033),(1537,11437373174605322559513),(1539,4612235510914549817373),(1540,140751381332143),(1543,14698602646),(1545,15101100168),(1548,232759023736076107085114449942),(1550,118210252169369),(1552,1387190602873348132),(1554,136348636086288),(1556,262470492037476332793527459884),(1559,7600914342913118437519),(1565,8301827550826086908040),(1567,15089733919008555704326),(1568,549495783079452719),(1570,1720443784515035223),(1575,12618036868861837647879),(1576,1026926275069476905),(1577,11363649242107861958661),(1578,25692699239116721896062996),(1580,1153045214564941984),(1581,28412966877236173258014740),(1582,118210453495974),(1583,3579060199205053571097),(1591,262472003526792244406432153644),(1592,1157562007659970644),(1593,1116979029519540358),(1594,8276094660117651752209828521984032),(1595,274842637694658682617046548484),(1600,8707899145068238733486),(1603,720662262310944901),(1605,10330559516384881221654),(1614,11437373172956055117849),(1615,14020592917858610585653),(1616,12953264263),(1617,87971199082632),(1622,123709823656081),(1624,14094852772111974023247),(1625,14020088513049668362285),(1627,14942245541958624911366),(1628,959354691829022867),(1630,1139547060267884750),(1631,12282175633),(1633,1720442135247331383),(1637,93091014645392451370721300),(1642,20771337599841348607198328976205774877),(1645,139104864755753),(1646,123708212715665),(1650,11363757328497979400217),(1656,104465886920839),(1658,1117016417478754461),(1661,106397868775004646683181072),(1664,11806479192864413949969),(1670,4612077878327770497053),(1671,10330320810210796642311),(1674,105015642783906),(1675,123709756727446),(1678,1008906931979452512),(1680,136904298954912),(1682,136351724003460),(1683,1116978479696093205),(1684,136349710737540),(1695,1117016417277452492),(1696,15369609380),(1697,37783433305411993446514748),(1704,4612122915425703395350),(1709,29319919527918515348176916),(1711,8191322748762079862938),(1712,8080633258976881049740),(1713,3579082729299831341076),(1715,1540353673946374166),(1723,11806353092075787198481),(1725,118210453250184),(1726,139104865665236),(1728,14295867528),(1729,114859759342613973703311405),(1730,210015110283311),(1731,1117016417478811854),(1732,8191210155471317213326),(1733,14698602649),(1734,1265564827444174880)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2675589 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x88c02a87bf04a1 0x140c5678c5d03da 0x19bc39b80a31abe 0x5cc05d820d006e) (w 0x1d7423c82df164e 0xd14194808d0396 0x27c44581b70666 0xac441803103ae)) (q (w 0x11c42a80e510de 0x209c00b879d0efe 0x24627d8090811b 0x20443ae809b0312) (w 0x120a04dc999035e 0x12342e08a37040e 0x394018895b1202 0x2440c48810813f))) (q (q (w 0x285433b875d105a 0x191c44f8af51916 0xca442088830d4a 0x222c04d832b066e) (w 0x24607281cd107a 0xdc43c858b013d 0x20f444580e50122 0x5c3ce808d0062)) (q (w 0x21bc3bf804710aa 0x345c39240178056 0x345c004402b91aa 0x1c13b403791aa) (w 0x23600388e2808f 0xd3a048c0070699 0x1c390409b800e 0x28e0038b40813f)))) (q (q (q (w 0x345205cc0071631 0x1c05340bb800e 0x3160038324814f 0xed206fc00712c1) (w 0x1c16440fb800e 0x46600381e4821b 0x252a04ac0070129 0x1c0f8412f800e)) (q (w 0x1e00380448283 0x11630a81f914a9 0x51e00b84b7104d 0x146c5e280950859) (w 0x5c01284750b9a 0x26d44e58810812b 0x254445833900c2 0xc40a3879d0346))) (q (q (w 0x12d467a8bce80c3 0xcec2ed822d1022 0xc403080951116 0x9442a80e5028e) (w 0x17aa00bc77f002e 0xbc1104061997a 0x209c0408d7a805f 0x253c4b84095802e)) (q (w 0x56e0e385f2828f 0xb8c06b80e70251 0x8bc454815b01af 0xdcc4cb898d0d46) (w 0x5c0a68841092e 0x1e740e382e30672 0x18c406b82f881cf 0x269c398822f0d32))))) (q (q (q (q (w 0xb8c19c83731342 0x4a64bc888a81af 0x56e04a8cdb10fd 0x18c42e9856510a9) (w 0x266c2b7873110f2 0x20440ad888b068e 0x21bc04a887f0f3a 0x16d20adc827150a)) (q (w 0x22fc052859305a2 0x9c409b8be30466 0x350403b84c8814b 0x5de5fe816f89c2) (w 0x303c58e8725014a 0x4dc13880e71022 0x21bc0ad887f002e 0x2ff2052c01703fa))) (q (q (w 0x2a4c392823505de 0x5c0fb84b90c2a 0x182073c87f014a 0x1e7400b809311aa) (w 0x186052802510aa 0x20460983bb0809 0x21543ce80170062 0x18444580a5004a)) (q (w 0xdc177887882b7 0x1cc4318815b1996 0x24c030888b1342 0xc407388270672) (w 0x21543ce80eb002e 0x210a012c0a5004a 0x943db871d08ca 0x9600b80a508ea)))) (q (q (q (w 0x5940b080f30021 0x2cbc0b78878806f 0x321c079812f0ade 0x7a443f8095026e) (w 0x18600b8025104e 0x184035883f1085 0x209c0f48137190e 0x2cba030c017004a)) (q (w 0x321c079812f12b2 0x940e9813702c2 0xf64190406b802e 0x204035409388be) (w 0x2a5c097406b802e 0x11e40f38ca307f2 0x1a8c6bb875d00fa 0xb8c11489ab1152))) (q (q (w 0x1c9204ac017004a 0x4f41388c0f02ee 0x1ac04a8811002e 0x18643f886f00c2) (w 0x4dc28d84f50055 0x5c012806103d6 0xa00bc01703fa 0xd1403840038672)) (q (w 0x176c1168c410666 0xae0cd8802804b 0xdcc19d824b17ad 0x187c13386ce80c3) (w 0x1ae18087ff08e6 0x29a038c5c7002d 0x954409409585ae 0x285c05e40a59006)))))) (q (q (q (q (q (w 0x213c41e8880817b 0x56e2e4801681cf 0x94095858504b5 0x3104072822d0086) (w 0x2c541fd40258bb6 0x1fc16e8479059e 0x940dd81cb0e9a 0x20543fe80890f12)) (q (w 0x56c1418819103e 0x2084061803100e2 0x125c0b88501003e 0x171c6284025802e) (w 0x140400f8821004a 0x5c2808305002e 0x2e402a8132804b 0x19c25181590502))) (q (q (w 0x14346078021123e 0x2b2408b811d0a06 0x221c27f83731156 0xa1c2e281cd10ae) (w 0x8414180a48043 0x10e2e285250b92 0x19e3f785c90179 0x2852021c5c50086)) (q (w 0x1e7c025875f0116 0x211442b84ff0006 0x29424b82110086 0x14942e485c50042) (w 0xfb412689948007 0x9041cd87530096 0x26842ed87310d56 0x10c001883d0676)))) (q (q (q (w 0x171401080a5039a 0x212a001c5250b92 0xc0334021942e 0x5c2e28031004a) (w 0x82c21182ec8007 0xbf40198405030a 0x12c1f6838f0ec2 0x1da414186d90e82)) (q (w 0x125c2e48771097a 0x198431886ab0ef6 0x1c9c46681090e62 0x1e042ed833b0bda) (w 0x1dac00f87790b8a 0xc400184a10a02 0x76c4404003802e 0x2b7429540259016))) (q (q (w 0x1cc431882fb040e 0x1e2417580eb1336 0x2041aa82e30602 0x3cc07f812e8087) (w 0xdac28188d10f12 0x2e041898b7b02c6 0x206402187fd027a 0x204280801f02e2)) (q (w 0x12f444040438b92 0xb143c7404b909e 0xd7424b885701ae 0x71c01e4067829a) (w 0x19c162879f0e3e 0x125c00f814d0096 0x19c25e80810b92 0x53400f84970096))))) (q (q (q (q (w 0x10c2e480810b8a 0x17141418812807b 0x14ac5dc802e8097 0x362c56e81630012) (w 0x171c040801f026e 0x2a645bd402f8126 0x2334017813d0626 0x12c19d89a10e4e)) (q (w 0x3142017c043007a 0x9c46c5800902de 0x140400f8821005e 0x4f44a882a8807b) (w 0xf2c1b84043803e 0x11e43cd83fb01f6 0x21ec3af879f00fa 0x1a8c2b78d77177e))) (q (q (w 0x220411489e71152 0xf42e2801f00c2 0x834610404b805e 0x5bc3a58809058e) (w 0x1aac31880090db2 0x17b439882711b16 0x12c40985db0676 0x7c0178043007a)) (q (w 0x1404182402f8b8a 0x83c28185f4807b 0x18bc23f83bd16f6 0x3ac5608493100e) (w 0x1e4c466891301ae 0x26840ea87270e5a 0x21a4433884b0bb6 0x125c2e38a9d0b92)))) (q (q (q (w 0xcec0a6835d003e 0x171401787ef007a 0x171403087ee8097 0xbe025802f007a) (w 0xbc40585c715f5 0xc00f804b0086 0x21ba001c031002e 0x5e281850b0baa)) (q (w 0xdea017c1691781 0x143c46688951b0a 0x10e07e81528063 0x12e0e683391831) (w 0x55400d804f075d 0xedc24786470db6 0x136423e80e510ee 0x13e0668a17098e))) (q (q (w 0x19e16d8b8b0321 0x1c60eb809b0741 0x28c0ba8451062d 0x2260eb838305be) (w 0x19144ad8c530081 0xb8c06e89dd0c8e 0x22e00188631022 0x130c5cf88b70389)) (q (w 0x103421b80c90396 0x204409088831082 0x24e00188630efe 0x22dc1a28d8d128d) (w 0x4842618153173e 0xddc1bc850b0bb6 0x30459340a5940a 0x2940e5875d08f2))))))) (q (q (q (q (q (q (w 0x220c4208093048a 0x176c2e9887905b6 0x28141bb83790a16 0xc43185cf1116) (w 0x313a05ec8110efe 0x2d7c312869713c2 0x1c9c34380390cf2 0xb8c07080d30082)) (q (w 0xddc1bc850b0bb6 0xa4c6404041940a 0x309423c80b50b6e 0x29405e81cb0eba) (w 0xde41bb80410126 0x21042ed8a050a16 0x204400188631106 0x21e416d887f0efe))) (q (q (w 0x173c44581d70ba6 0x174c43c808b0f3a 0x332020c8270efe 0x2ff4020408b843e) (w 0x204404588550ba6 0x21fc00188630efe 0x185423a800c8083 0x31644538d66801b)) (q (w 0x30244528cf50d0e 0x4841d381410652 0x34343ce82db0c2a 0x218c006885505c6) (w 0x804445877f0006 0x15045d58692816b 0x2d41b583db193a 0x2104006885508fa)))) (q (q (q (w 0x20443bf88631106 0x2d6100888b0006 0x4344ad88d70f39 0x222c05a8a690d26) (w 0x21bc47482010c2a 0xb8c413887f0082 0x218c3bf88110242 0x11e459340418006)) (q (w 0x9143ae8691016b 0x29404983290396 0x1e744418841174e 0x21542e9887909c6) (w 0xde428585db0116 0xc4318a0506ee 0x343a049c8110efe 0x16dc04d40a58396))) (q (q (w 0x32461284790162 0x34c31280a50eba 0xe433c809301a2 0x1c9c3228687088a) (w 0x28141bc837714ce 0x220c42082db0bb6 0x22c42a812105c6 0x2044271879d03ae)) (q (w 0x218c3bf845d1116 0xca43c340938006 0x1a1c4f886c10eba 0x2814533836b0c8a) (w 0x174c0eb88790126 0x22c27188550f3a 0x1dfc408812105c6 0xc431845d1116))))) (q (q (q (q (w 0x3434086879c8127 0x23a430a800d10aa 0x1174445809310de 0x218c40882e30082) (w 0x3a2006c8270006 0x3494020c23300f2 0x209c1c18067013e 0x19c279888a80cf)) (q (w 0xc43183a30652 0x1e7441382db0706 0x182c234888a80cf 0x209c3ce81c100ce) (w 0xc431877f001a 0x1c4020844080cf 0xb6c1c1806710a6 0x106006882700da))) (q (q (w 0x215443181150f39 0x2ca41d040678006 0x259c397806703ae 0x215406684cf053e) (w 0xc43182db0082 0x209c00683830efe 0x19e05a875c8083 0x100a036c2270081)) (q (w 0x17bc2138183095e 0x15bc1a3868f030a 0x198426781c11512 0x193450a89010dde) (w 0x33436b8631047e 0x1b3c453888d01ca 0x2a0a038c47d053e 0x176c62284ab0a52)))) (q (q (q (w 0x11440da85030a46 0x2b545938d2502e6 0xb7c0f080710f3a 0x8fc019875d08f2) (w 0x2334377872f142a 0x24044b3864d0c62 0x33414f86d70d9e 0x104036885501ca)) (q (w 0xe0c441884110fe 0x1dfc2928827001a 0x3492020c00310c6 0xb6c208802900f2) (w 0xc405740298706 0xd142e088a7119a 0xb0c26d86450666 0x22dc02f820d142a))) (q (q (w 0x1b628585db0396 0x16842d185b9008d 0x2c740ba82930b6a 0x174c0588193032e) (w 0x1c61c0809a808f 0x10dc19983450811 0x914598897516b2 0x1b40688047097e)) (q (w 0x155c18088830396 0x174c43c802903ae 0x142c42f879d00e2 0x1dfc22e888b0bb6) (w 0x34020800310c6 0x1e744298067104e 0x342ed850b10be 0x218c3bf845d1116)))))) (q (q (q (q (q (w 0x17c2fc40478006 0x1d742b381170396 0x11c16f85ab0112 0x142c42f879d021a) (w 0x1dfc22e888b0bb6 0x104014800310c6 0x2752014c827001a 0xd1421c841b0062)) (q (w 0x28ac367803f0666 0xac415281b71ab6 0x184c072847d053e 0x176c285802910aa) (w 0x1042ab845d1116 0x1dfc00188631106 0x361a014c00d0602 0xc630a80ef16d6))) (q (q (w 0x2e6c16f84bb0eb9 0x2a2436b85830c9a 0x80444586150516 0x1dfc001886308fa) (w 0xfc088879c807f 0x18541d4803110aa 0xe0c014886f11d2 0xd8a006c827001a)) (q (w 0x363446685ad0866 0x73402140298c8a 0xf3c0878cd48063 0xcec28785111342) (w 0x1aa432288cd115e 0x256c06e80330c96 0x197c0c240338c8e 0x144435f84df14ee)))) (q (q (q (w 0x90a01fc33b0a1e 0xe40b640418242 0xa644ad88af01a6 0x2d1410286930226) (w 0xb8c0908c0306e6 0x14201cc5db0676 0xedc354827b0ba2 0x191c325895b0c56)) (q (w 0x7ba021c33b02b2 0x11e09f8d2500ca 0x10946c2820d0435 0xedc466823f05fa) (w 0x191c322895b0c56 0x145c05340518676 0x35f42778bc480bf 0x100c043803e80cb))) (q (q (w 0x143c02d88c50c3e 0x37401981590a22 0x361a01fc11b023e 0x78c0178097013a) (w 0x36041e4803f0eba 0x25e406388551826 0xcc0ac805508ea 0x142c43780651116)) (q (w 0x37442088830a06 0x1dfc00681a30f3a 0x35f2019c00310c6 0x5e431888b002e) (w 0x2bfc32382e51359 0x1ca01fc0e502b2 0x6c62a40658676 0x1940a988c50032))))) (q (q (q (q (w 0x11f4072833b007e 0x285c26c84030d36 0x262411e88548033 0x21bc23a850303b2) (w 0x218c01980170a16 0x5e006877f0006 0x30fc20184d302d5 0x2a84276401b80ae)) (q (w 0x1a9429884190c7a 0x1a1c346895b0de6 0xd9c1ba836f0ba2 0x174c43c80338672) (w 0x68c44188411afa 0x5c025811f01ba 0xc431800d0f3a 0xf8c59f403f8efe))) (q (q (w 0x5c01f888b09ae 0x1e7406e800d0672 0x173c6be403f8efe 0x2442032c0030097) (w 0x233435287310b3e 0x1744343895b0c62 0x25e442a85d310f2 0x21042ed836706ea)) (q (w 0xfc43784751106 0x231c08f80651116 0xce400b81a301ba 0xc431800d0f3a) (w 0xb74593403f8efe 0x19e22e888a80cb 0x192036c00310c6 0x32cc169406588f2)))) (q (q (q (w 0x1bcc39889110c7a 0x1a1c3468631119a 0xdd41b788b70ba2 0x220c42086f50bb6) (w 0x734463811f0202 0xc431833b002e 0x20f442a85d310f2 0x1c63bf806d001a)) (q (w 0x1a943dd895b0509 0x189433b842f0576 0x16e19d805b0c3e 0x11d4064825700bd) (w 0x9e445f405f8eba 0x17c02e861f0cee 0x47c021805500b6 0x2104463853b022e))) (q (q (w 0xfc00188631106 0x2664408807110de 0x1dfc1b3836f06ea 0x3400b806d0676) (w 0x3094023805e8087 0x2fec15340478eba 0x285c25f8bc680ab 0x76412c805510aa)) (q (w 0x204402181c90eba 0x5c00188630b02 0x1dfc01f807110de 0x10d202dc06d001a) (w 0xf0c45f405d8b1a 0x17443c820d18aa 0x285c25f805b02d2 0x96402a885508fa)))))))) (q (q (q (q (q (q (q (w 0x1d740ec84750676 0x218c2c08811008e 0x1dfc02181c90006 0x1c4437806d002e) (w 0x1c8a02dc00d007e 0xdd43708631047e 0xacc42a8a09112e 0x4fc0a28b2700aa)) (q (w 0x144442805b022e 0x21042c08811008e 0x11d419d803f1106 0xc431807110de) (w 0x7243ae806d002e 0x10e006877f0086 0x1bdc61f831f18e9 0x19346c683d5114e))) (q (q (w 0x11e0ab88a10c8a 0x1dfc02180e51289 0x1894351842e80a3 0xa411d80a5033e) (w 0x734441884110fe 0x6a014c7fb1022 0x2c8c02388f308ae 0x38444188410052)) (q (w 0x22dc19d810101a6 0x73400188630bb6 0x174c43c8017001a 0x1dfc02180e510aa) (w 0x10ba00dc0511116 0x231431284030da6 0x1943ae801b023e 0x34c07088831082)))) (q (q (q (w 0x7342ed88b70202 0x214c2e98879002e 0x1fec408803f0676 0x218c00680511116) (w 0x10c07288550006 0x363448b401b8efe 0x18ec4d689470c4a 0x22dc1ba836f0036)) (q (w 0xcec2ed86f50202 0x21040e680511116 0x38400b800d1106 0x21542e9887901a6) (w 0x218c3bf804301ca 0x5a44c4400d8006 0x21bc23a845303b2 0x2154068803f001a))) (q (q (w 0x363bf804301ca 0x23940b381071a51 0x35f4040801783ba 0x3200dc0031116) (w 0xa64458827042e 0x1e7201fc01710a9 0x228c021c85506d2 0xc4318d510a16)) (q (w 0x1dc3ae8d29001a 0x218c6a8803f00fa 0x210a023c00d0006 0x328403b8d291972) (w 0xa200bc1dd002e 0x572023c827008e 0x29ac00840518022 0x1e74081815d0023))))) (q (q (q (q (w 0x77426784d710aa 0x6c0064055801a 0x574068862e8037 0x340ee803f00aa) (w 0x6c16d825d040e 0x45c413800d0102 0x135c021401b808e 0x5c6be403f899e)) (q (w 0x10e001800d1116 0x48c57e81fb05e9 0x5c006405585c6 0x50c11b8a4e802f) (w 0x361402a801710aa 0x18c445388cd1226 0x1cc4393872d0d32 0x10c2ed803f0bda))) (q (q (w 0xc43188830a16 0x11c08b8827001a 0x2714575401b8036 0x124051403f8866) (w 0x4d418783a105be 0x271a021c1e90706 0xfac026836b0446 0x1e7419482db0102)) (q (w 0x34413801b068e 0x176c00188630a16 0x314a023c2e30052 0x1b5c22c835b0c62) (w 0x50c6ad8a2b171e 0x28040e886851ac6 0x215423e84cf0696 0x340a68841002e)))) (q (q (q (w 0x176c2858347104e 0x19e4332867705c6 0xc4318047007e 0xa41998883068a) (w 0x10c408403f8036 0xd1c3ce8329007e 0x34413801b0052 0xbd4092801c8037)) (q (w 0x15cc318897f05f2 0xcec5f589a90e7e 0x534171837300da 0x218c285801b001a) (w 0x3dc137401d8006 0x14201fc0990053 0x40c09a81d310a6 0x1e7445181808087))) (q (q (w 0x73c1a588550086 0x142c00d88831082 0x2044006800310c6 0x2a043ae4043803a) (w 0x7440881350086 0x1c4a021c00d0102 0x135426288a70ade 0x103c35186d30b82)) (q (w 0x142c15e86d9121a 0xca023c339038e 0x34407b8107037a 0x21e4023875d17a2) (w 0x71c08a88550ba6 0x218c28588831082 0x4d400d80430006 0xce00e8811001a)))))) (q (q (q (q (q (w 0x214c081841f02bd 0x10e0e9813510aa 0x133c6a882370a11 0x10c066818f0676) (w 0xc43180330f3a 0x6c00e8811001a 0xae410682688037 0x103c3d186ef052e)) (q (w 0xcec26782f113de 0xa40b0401d819a 0xcc40fb8d290966 0x6c006882710de) (w 0x209c10081288067 0xcc42a801b10de 0x1d400540338f3a 0x209c0fb80371a52))) (q (q (w 0xcc00d886f001a 0x30ec01f81608017 0xce0ef82dd00f6 0x6b404e8d870a6d) (w 0xb7403d8c3b0066 0x3c40e1875d08f6 0x220c0ef8b991116 0x6c437800b1022)) (q (w 0x34fc29b4033801a 0x14c01681691ac2 0x40c29a84f103d6 0x34a4008896a805b) (w 0x40c00d886f005a 0x46019879d001a 0x1a7a016c4dd0809 0x1a1c67a88cd17ea)))) (q (q (q (w 0x34463982f907ba 0x1e7400d886f001a 0x22bc64f85b48067 0x81434982b30b2e) (w 0x58408b8ba9168a 0x4442a802d0066 0x1824445833b0bb6 0x2c17181df0b4e)) (q (w 0xfec1dd83211022 0x21bc006808108ea 0x204470400b8036 0x34005801b10de) (w 0x61c05081b28017 0xb7c022401198e6 0x30bc06581388067 0xfe09a838302c2))) (q (q (w 0x42021ca8d10f1 0x582008c0ff1a52 0x2e1454b8c731a52 0x3400d886f03d6) (w 0x11e0e180f0808b 0x21e46a082d50439 0x1a344b384910a96 0x3ac3d281a117a6)) (q (w 0x21541e384bf08fa 0x185400b81691272 0xb8c02388270c5a 0x1d74431800b1106) (w 0x222c2ed879d068e 0x6c43781df073a 0x340200bc003001a 0x14dc41384bf1372))))) (q (q (q (q (w 0x114a023c4750c5a 0x1ccc42a85d30086 0x70c1cd86a512b6 0x147401f8827057a) (w 0x5c408804702d2 0xe7444583470bb6 0x34005800303be 0x1e743ae801b10de)) (q (w 0x107c1b5861a802f 0x4d4355815f0726 0x268400888110e62 0x33d415e833b00c2) (w 0x18b434f8827097e 0x7ac0be84750016 0x6c4378a3f1116 0x9d40ed4011801a))) (q (q (w 0x1c740bb887e807f 0x440b4800b18e6 0x6c43780170eba 0xa4420f4043801a) (w 0x2044021804782be 0x185441382bd007e 0xf944dd8d2910aa 0x21040088169078e)) (q (w 0x7ac23a875d0016 0x21bc00b8a3f1116 0x5a2008c00d0036 0x18b465681f30862) (w 0x215200bc07d08ee 0x2e1c0b383270052 0x2c00b882703b6 0x7d41ce888b00fa)))) (q (q (q (w 0x3400d886f0022 0x5e3ce88110006 0x215401683bb19b9 0x209c09a80c51b0e) (w 0x1e741ce888b0066 0x7d403e80170006 0x3400d886f0022 0x13746c088548053)) (q (w 0x138443c820d132a 0x57c0688029005e 0x1e741a38017026a 0x176c03e84770016) (w 0x440fa839d1116 0xc006801b10de 0x82c31f400b808a 0x46280881e801b))) (q (q (w 0x90c28781c90071 0x216200bc1210b02 0x39c434401b84a6 0xdc54b88d28053) (w 0x49c24c402d83a6 0xac3b8402f8936 0x2c001829a8057 0xe62e4800a8067)) (q (w 0x6a01fc0031092 0x2c2728033153a 0x6e01f84870006 0x25f2019c5d90015) (w 0xfe00580330c22 0x2072021c5010015 0x10c00d80cd029e 0x10e0058a9d007e))))))) (q (q (q (q (q (q (w 0x157c46681470e2d 0x122c36781170ffa 0x358c345808b0a16 0x207441085db091a) (w 0x10c307861102fe 0x4066847d01ca 0x2c00f8003007e 0x193c00b403f8036)) (q (w 0x33441e880710d6 0x1fba021c01b007e 0x1692022c81318be 0x183c02280430082) (w 0x2c00d80330c0e 0x5c4034041807e 0x1040e681bf10d6 0x183c303803f008a))) (q (q (w 0x5e005801b0066 0x181c00185c90315 0xa2020c00b0066 0x98a021c01f0b92) (w 0x1aac39e839b0fee 0x23cc24f86e113c2 0xc407080d31646 0x2cc426981010bb6)) (q (w 0x142c37a836f0676 0x21444158aa50063 0x20f428586f50072 0x5c02180410036) (w 0xfc01986070c1e 0xf4c35840458016 0x131c00c85110b32 0x1724425802108fa)))) (q (q (q (w 0x10c022883310d6 0xcc3078607007e 0x106020801b0016 0x2b5412b8d1d117d) (w 0x1bc16e847900fe 0x1040dd81cd0406 0xcc307803f029a 0x102a00bc00b002e)) (q (w 0x20843fe808b0ade 0x6c005801f0a02 0xce005803d002e 0x2c00f89eb0049) (w 0x200c2e98afa807b 0x7342858273003a 0x5c019803d0036 0x15bc2e988668083))) (q (q (w 0xcc020803d153a 0x82021c00b002e 0x21ac403884b006a 0x1042a38043153a) (w 0x5c0058033007a 0x189436986c28043 0x47c26988c50806 0x2cc4080800d0236)) (q (w 0x142c0e6833b0062 0xd1431186c6801b 0x6dc20d845b0666 0x356c0e5859b0b32) (w 0x133c24585db1456 0x33423e80e50696 0x30c41088151032 0x142c01c801f0006))))) (q (q (q (q (w 0xc600585010036 0x2144415800d08e1 0x7401c801f109e 0xc400b850b039a) (w 0x1e3a006c00b0036 0x8342fe8ce51376 0x171401d884d0316 0x212c23a860f0b8e)) (q (w 0x2c00b801f0006 0x7601f800d0072 0x1d64018c1d90af5 0x2c00f80290f2e) (w 0x11f451080010072 0xcec31084bf035e 0x7406680e5007e 0x246a014c0170036))) (q (q (w 0xce288859907a6 0x18c413c87310331 0x82c68e82fd014e 0x162200ac33b002a) (w 0x231462a804f0412 0x1c24201847d075e 0x188426384d90cea 0xd606680e50676)) (q (w 0xbf4281825f0d0d 0x1d5401a820b002a 0x15bc0d78a210f26 0xcc26c86750e12) (w 0x1884263847d0bb6 0x348406680e50676 0x8400580190376 0x188426384bf001a)))) (q (q (q (w 0xcc00b80e50676 0x3342ed803f0052 0x5600d801d08fa 0x21ac3cc80310eb5) (w 0x1d3c3c5857a8033 0x12fc00c80151066 0x2c51081af0c42 0x39423e800d002e)) (q (w 0x6c00e80cd0676 0x26a43c7400d807e 0xdcc2ec8c71005a 0x20643b8802b0a16) (w 0x19cc00585010072 0x1daa00ac003001a 0x2c00f877904da 0x165c43e4017801a))) (q (q (w 0x35dc30188db0ea6 0x1a64351873f0ade 0x9b44d58c711152 0xc339850b06e6) (w 0x34015822905c6 0x2064005801f109e 0x2c28080150072 0x3454e814a802b)) (q (w 0x2a00cc0030016 0x5400c401b953a 0x244c1dd86b8802b 0xf44037872d080e) (w 0x133c0c7834b1342 0xcec3bd835d0296 0x33400585010ed6 0xc0068673002a)))))) (q (q (q (q (q (w 0xba00cc00b153a 0x142436d80db01da 0x133c00b850b04fe 0x1ddc00f877908fa) (w 0x19cc00a80cd0032 0x2c280876b0006 0x3400d814b001a 0x282c14e40178006)) (q (w 0x3341de85850d72 0x5c2b78018803b 0x34005801f0ef2 0x2c2e38010802f) (w 0x59c0dd834a8023 0x34400b835d0102 0x19cc06684cf0a12 0x6600a8003001a))) (q (q (w 0x2c00c85c710e9 0x7c2e388728033 0x18a401740218016 0xcec23e850b1342) (w 0x133c28480ed01b6 0xc0068673019a 0x640308021002a 0x3433980cd099e)) (q (w 0x1400880150006 0xc0068673002e 0x45c06888e68023 0x1e240dd803702ce) (w 0x20428581150696 0x334267850106ba 0x2a400a80030ce6 0x6600b800b001a)))) (q (q (q (w 0x64130856f0021 0x19cc00b80050016 0x13aa00cc003001a 0xf443cb880b17ce) (w 0x2041588115119e 0x142678487003e 0xcec0088545002e 0x19cc00a80cd0032)) (q (w 0x860058003001a 0x14240e786850d95 0xcc1a583d51a86 0xd742ed818f0a16) (w 0x33419d84cf08fa 0x5c0028019003a 0x3433980150022 0x142c4d0866d0006))) (q (q (w 0x6419d84cf0042 0x540668017000a 0x76001800d0ce6 0x7c3ac8cbf0049) (w 0x19cc00a80010016 0x15bc00b8003001a 0x742a986a50db2 0x1400c80cd0676)) (q (w 0x19cc00a8011002e 0x600d8003001a 0x114c0bd83c10011 0x462001c1d909e2) (w 0x42eb40058002 0x110403a852a8013 0x3600082f68017 0x4606684cf0771))))) (q (q (q (q (w 0x63200ac681057d 0x42ed88830242 0x6600080ce802f 0x157c1ba831d0b85) (w 0x2aec06a83cd067e 0xa84598818f12ea 0x11f40e685db0a16 0x4132401b8002)) (q (w 0x7e000827c803b 0x1572010c00105c1 0x407a40258002 0xae00081048053) (w 0xbfa016c0011291 0x4048402f8002 0xce00083568063 0xc7201ac00106bd))) (q (q (w 0x412740378002 0xee000836c8073 0x3e201ec00106fd 0x4244403f8002) (w 0x10e00082a28083 0x17c2022c0010215 0x401140498002 0x13600082188047)) (q (w 0x4a027c00103fd 0x410a40138002 0x6000800680a3 0x582003c01910dd) (w 0xec09684410052 0xb4445403b970a 0x116022844080a7 0x110427380b9169d)))) (q (q (q (w 0x11d45fc800f09ea 0x3e0ec80330a36 0x14ca02aca210f39 0x191436786ed0c3a) (w 0x344020805480b7 0x156693805480bb 0x2f9a02fc00910a9 0x58c014802b025e)) (q (w 0x672014c00d0102 0x134005825d087a 0xa409d81310dca 0x7f443f400b8102) (w 0x21e4243800b0ade 0x2e02f800d0efe 0x14c41cc80ad02ad 0x28e446186a30c8a))) (q (q (w 0x15a2014c1cd06e6 0x1f1c53d86ef056e 0x133c017402b839a 0xe645688c7680c3) (w 0x1aac34c88cd1476 0x1bb44d280d5023a 0x1fd456480290dee 0xa60e683730a5a)) (q (w 0x1adc4958a830ae9 0xac22c8b3504c6 0x176c509833f065e 0x14341b981cd106a) (w 0x1943ae802f0052 0x220c3ff80610066 0x34408886f10f2 0x18944d28b3c8053))))))))) (q (q (q (q (q (q (w 0x734196889b128e 0x198c2ff402b89a2 0x1861b98b37039a 0x251c08e83bd1759) (w 0xae19e832d0056 0x240432486f30351 0x19635286a70d52 0x188c015867d057d)) (q (w 0xcf4032839915a2 0x23344ec8061065a 0x2cdc286805b1152 0xa43ce8d2709a2) (w 0x53401c81cd106a 0x21e443783730016 0x1ffc02f88111106 0x2ea005c827001a))) (q (q (w 0xcc1898441003e 0x58a014c0690292 0x4f40208a6b083e 0x694017402b8efe) (w 0x30741b5802b0f3a 0x52015c8270efe 0xe5c0848b330156 0x27443528737083a)) (q (w 0x176c1a081a70462 0x9e4016887f1116 0xc4c18a80bb0476 0x13444e58b370292) (w 0xe4014879d1a4e 0x21bc009802b029a 0xc0410888271082 0x218c006805f0016)))) (q (q (q (w 0x75c04683a08017 0x422040158086 0x541358051003e 0x6aa000c2db0066) (w 0x8c200ac901115e 0x112014c349010a 0x15c0a8402b807e 0x11e4035882d0eba)) (q (w 0x16d433c867716ca 0xddc1bc864d1202 0x160c2c385970b7e 0x2d544ba86f70dde) (w 0x210448588b51576 0x70443c85db1106 0x21fa019c00d09ae 0x24742cd85971606))) (q (q (w 0x220c4208c29128e 0x30a4115830c8083 0xd2441685c1128e 0x28b457b8ae3166a) (w 0x22bc44c81a716ca 0x1cfc39b86991202 0x116286850709ae 0xef42c28aad176d)) (q (w 0x20c416405789ae 0xcd42ad8231061a 0x30a4020891d05d2 0x1a4c3778cfb0052) (w 0x135c0e080150aea 0x1b2459a86b7008a 0x21e42ed80570d06 0x349c019850d0a0e))))) (q (q (q (q (w 0x1dfc16d879d10aa 0x3442088830046 0x21bc44580010012 0x218c4378039153e) (w 0x3400580230efe 0x17a000c019005a 0x2e00088270022 0x111a00ac0670001)) (q (w 0xdc34e4029809a 0x2fc377859b0b0e 0x2aec45a897516ee 0x11f426782a105e2) (w 0x142c2a0800910aa 0x4c43c88830bb6 0xb600688271022 0x8ec18a80290e89))) (q (q (w 0x1dfc408802d10fe 0xa60058001002a 0x21fa016c23919e1 0x2a3c00d86ed0686) (w 0x7340048855099e 0x5444188271022 0x4285800b0052 0x33401a400b8032)) (q (w 0x195c6c240158002 0x74c09a80468037 0x17460388110f3a 0x21543bf847d0022) (w 0x462ed80010a16 0x2ddc4ba85951359 0x11f4267873b0542 0x220c43c8855039a)))) (q (q (q (w 0x2441380111082 0x2c000850b002a 0x1dfa005c019001a 0xd243a840118046) (w 0x25d45ac88370636 0x135c0598b8d116e 0x562ed850b0382 0x215400a84cf002d)) (q (w 0x4843ff888310f2 0xd4a00ac00d0602 0x5e3ce8d270382 0x75c5228aa90145) (w 0x21541c180170086 0x14c00880151022 0xe34000850b0012 0x2c280800b0046))) (q (q (w 0x2e26f8b6c8003 0xa000c001000d 0x6443c4003804a 0x2a6c1f04007801a) (w 0x77c09b803d02ca 0xc1c43f400d8002 0x1c00080190ade 0x643bf400d801a)) (q (w 0x18a006c673001a 0x1a6432688af1b06 0x4639f87370d56 0x200ac58510d9) (w 0x132c221400f801e 0x284c30b88f909be 0x14940d1834106e6 0x220c2ed814d0002)))))) (q (q (q (q (q (w 0x1df4408879d1082 0x400784b7104e 0x125400c802f001a 0xec3bf400d8002) (w 0x3e000877f03be 0x284c4fe800b11f1 0x1e740d183410896 0xdcc4208883001a)) (q (w 0x2472005c0070bb6 0x233445d830b09ee 0x158448e40179152 0x22a446688bb0616) (w 0x156c2ac86de8033 0x31bc34c84ac8047 0x8c66185e30e7e 0x643938cb3002a))) (q (q (w 0x176c1b981210a82 0x342c0847d000e 0x1c9c00a89408033 0x143c00c887f002e) (w 0x4841b985810a22 0x176c4208883000e 0x340048855005e 0x1346924015801e)) (q (w 0xb401580210626 0xc41198310802f 0x3640154017802e 0x7400f80211a4a) (w 0x204400b80bb00a2 0x215423e8055002a 0x3c017814d0012 0x144134015801a)))) (q (q (q (w 0x560008015002f 0x68c00582b50449 0x1f04558400b86e6 0x33d4593803f02e6) (w 0x65446e808e8033 0xb2c06f803102ea 0x165c2308cf50032 0xf44661875d0a06)) (q (w 0x11d400882ad0b02 0x7640018855016e 0x12c44585db0016 0x5424b800106e6) (w 0x2044090814d1106 0x400b800d001e 0x225465886e68007 0x189c45388cd0632))) (q (q (w 0x35408f86a30d4a 0x2b94156839901c6 0x3342ed847d057a 0x2bd448b80268017) (w 0xcbc32689c10cee 0x225447c873f0e72 0x4606685db0036 0x13c6928095164d)) (q (w 0xe243f140178092 0xa3469240198062 0x13f405d80a71b12 0x6400b8cf5013a) (w 0x2c3ae80110a06 0x76400988411106 0x3340a6847d00aa 0x423a8005104e))))) (q (q (q (w 0x4645e81568017 0x18941df8a4115e9 0x11f408f811b196e 0x316c02c8cb6802f) (w 0x245c65b40118022 0x12c418c8a590c8e 0x5c008851118de 0x11f41ba836f135a)) (q (w 0x3406685db0c76 0x176c31d800b000e 0x4c0048855019a 0x3c0018005104e) (w 0x400a88831082 0x454e800d000e 0x0 0x0))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h44 h52 h58 h59 h60 h63 h64 h79 h92 h100 h108 h120 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2675589 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4052,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 (R u1 Z849 1) 21),(R u37 Z1879 37),(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨⟨(R u100 Z187 100),Z4152,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u21 Z1080 21),(R u57 Z2074 57),Z3550⟩,⟨Z497,Z1341,Z2381,Z3794⟩,⟨Z693,Z1584,(R u101 (R u85 Z2742 85) 101),Z3938⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4072,(R u1 Z45 1),(R u1 Z45 1)⟩,Z934,(R u37 Z1911 37),Z3322⟩,⟨(R u79 Z344 79),(R u85 Z1156 85),(R (R (R Z2217 u105 105) u108 108) u123 123),Z3608⟩,⟨Z522,(R u21 Z1467 21),(R u79 Z2426 79),Z3861⟩,⟨(R u79 Z760 79),(R Z1653 u92 92),(R u120 Z2838 120),Z3982⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4097 u60 60),(R u1 Z104 1),(R u1 Z104 1)⟩,Z982,(R u37 Z1970 37),Z3427⟩,⟨(R u1 Z411 1),(R Z1206 u56 56),Z2330,Z3666⟩,⟨(R u79 Z551 79),Z1516,(R u57 Z2490 57),Z3895⟩,⟨Z790,(R Z1735 u36 36),(R u57 Z2928 57),(R Z4011 u60 60)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4128,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u21 Z1046 21),(R u100 Z2044 100),Z3458⟩,⟨Z473,Z1229,Z2353,Z3724⟩,⟨(R (R Z614 u92 92) u108 108),Z1542,Z2613,Z3918⟩,⟨(R u79 Z811 79),(R u100 Z1800 100),(R u63 (R u57 Z3117 57) 63),Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4057,(R u65 Z23 65),(R u65 Z23 65)⟩,Z894,(R u101 Z1891 101),(R u120 Z3304 120)⟩,⟨⟨(R Z270 u5 5),Z4159,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1103 85),Z2135,Z3564⟩,⟨Z501,(R (R Z1365 u28 28) u59 59),Z2387,Z3810⟩,⟨Z705,(R u79 Z1596 79),(R Z2776 u56 56),Z3946⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4077,(R u65 Z65 65),(R u65 Z65 65)⟩,Z945,(R u101 Z1932 101),Z3328⟩,⟨Z366,(R u85 Z1166 85),(R (R Z2222 u105 105) u123 123),Z3618⟩,⟨(R Z534 u15 15),Z1500,(R (R Z2456 u44 44) u64 64),Z3874⟩,⟨(R u79 Z765 79),(R Z1657 u92 92),(R u120 Z2893 120),Z3987⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4114,(R u65 Z126 65),(R u65 Z126 65)⟩,Z989,(R u101 Z1987 101),Z3434⟩,⟨(R u65 Z434 65),(R u120 Z1217 120),Z2336,Z3690⟩,⟨(R u79 Z557 79),Z1520,(R u52 Z2545 52),Z3901⟩,⟨Z794,(R u100 Z1753 100),(R u122 (R u121 Z2975 121) 122),Z4017⟩⟩,⟨⟨⟨Z175,Z4134,Z175,Z175⟩,(R u85 Z1060 85),(R u100 Z2048 100),Z3491⟩,⟨Z477,(R u57 Z1248 57),Z2362,Z3752⟩,⟨Z618,Z1548,(R (R (R Z2642 u113 113) u116 116) u123 123),Z3924⟩,⟨Z815,Z1811,(R (R Z3179 u58 58) u64 64),Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4062 u60 60),(R u65 Z32 65),(R u65 Z32 65)⟩,Z903,(R u101 Z1898 101),(R u120 Z3308 120)⟩,⟨Z291,(R u85 Z1110 85),(R Z2142 u58 58),Z3572⟩,⟨Z505,(R (R (R Z1389 u89 89) u92 92) u123 123),(R u63 Z2399 63),Z3823⟩,⟨Z719,(R Z1627 u28 28),(R u120 Z2794 120),Z3951⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4084,(R u65 Z70 65),(R u65 Z70 65)⟩,Z959,(R u101 Z1940 101),Z3339⟩,⟨Z392,Z1180,(R u37 Z2287 37),Z3635⟩,⟨Z542,Z1506,(R (R Z2460 u44 44) u64 64),Z3879⟩,⟨(R u79 Z771 79),(R u37 (R u1 Z1672 1) 37),(R u120 (R Z2906 u116 116) 120),Z3995⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4118,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1010 u28 28),(R u101 Z1999 101),Z3443⟩,⟨Z459,(R u120 Z1221 120),Z2342,Z3708⟩,⟨(R Z587 u44 44),Z1530,(R u52 Z2557 52),Z3905⟩,⟨(R Z798 u15 15),Z1765,(R u122 (R u121 Z2979 121) 122),Z4021⟩⟩,⟨⟨⟨Z179,Z4139,Z179,Z179⟩,(R u85 Z1066 85),Z2052,Z3515⟩,⟨Z481,Z1294,Z2368,Z3760⟩,⟨(R (R Z644 u5 5) u15 15),Z1558,(R (R (R u52 (R Z2668 u36 36) 52) u56 56) u60 60),Z3929⟩,⟨Z819,(R (R (R u100 Z1865 100) u108 108) u116 116),(R (R Z3184 u58 58) u64 64),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4068,(R u1 Z38 1),(R u1 Z38 1)⟩,Z923,(R u37 Z1907 37),Z3317⟩,⟨(R u79 Z331 79),(R u21 Z1133 21),(R (R Z2191 u44 44) u59 59),Z3579⟩,⟨Z515,Z1447,Z2413,Z3835⟩,⟨(R u79 Z751 79),(R (R Z1631 u28 28) u64 64),(R u63 Z2823 63),Z3955⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4088,(R u1 Z91 1),(R u1 Z91 1)⟩,Z970,(R u37 Z1959 37),Z3375⟩,⟨Z404,Z1193,(R u101 Z2304 101),Z3651⟩,⟨Z546,Z1512,(R Z2484 u108 108),Z3883⟩,⟨(R u79 Z775 79),(R u101 (R u65 Z1698 65) 101),(R u120 (R Z2911 u116 116) 120),Z4000⟩⟩,⟨⟨⟨Z149,Z4124,Z149,Z149⟩,(R (R Z1039 u92 92) u116 116),Z2026,Z3451⟩,⟨Z466,Z1225,Z2346,Z3716⟩,⟨(R (R Z591 u28 28) u44 44),Z1538,(R u52 Z2600 52),Z3911⟩,⟨(R u79 Z807 79),(R u100 Z1796 100),(R (R (R (R Z3103 u92 92) u108 108) u116 116) u123 123),Z4026⟩⟩,⟨⟨⟨(R u100 Z183 100),(R Z4145 u60 60),(R u100 Z183 100),(R u100 Z183 100)⟩,Z1076,(R u120 (R u100 Z2056 100) 120),Z3524⟩,⟨Z491,(R (R Z1312 u28 28) u58 58),Z2373,Z3767⟩,⟨Z651,(R u63 Z1571 63),(R u37 (R u21 Z2716 21) 37),Z3933⟩,⟨Z823,(R (R (R u100 Z1869 100) u108 108) u116 116),(R u122 Z3202 122),(R Z4047 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4054,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 (R u65 Z862 65) 85),(R u37 (R Z1888 u5 5) 37),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨Z258,(R Z4156 u60 60),Z258,Z258⟩,(R u21 Z1081 21),(R u57 Z2076 57),Z3557⟩,⟨Z498,Z1352,Z2382,Z3795⟩,⟨Z694,(R u79 Z1585 79),Z2753,Z3942⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4073,(R u65 Z62 65),(R u65 Z62 65)⟩,Z936,(R u37 Z1912 37),Z3323⟩,⟨(R u79 Z346 79),(R u85 Z1157 85),(R (R Z2218 u105 105) u108 108),Z3614⟩,⟨Z528,Z1470,(R Z2429 u127 127),Z3866⟩,⟨(R u79 Z761 79),(R Z1654 u92 92),(R u120 Z2839 120),Z3983⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4098 u60 60),(R u65 Z116 65),(R u65 Z116 65)⟩,Z983,(R u37 Z1972 37),Z3430⟩,⟨(R u1 Z417 1),Z1213,Z2332,Z3668⟩,⟨Z554,Z1517,Z2511,Z3896⟩,⟨Z791,(R u100 Z1749 100),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z4012 u60 60)⟩⟩,⟨⟨⟨Z172,(R Z4130 u60 60),Z172,Z172⟩,(R u21 Z1052 21),(R u120 Z2045 120),Z3471⟩,⟨Z474,(R u57 Z1239 57),Z2356,Z3735⟩,⟨(R (R Z615 u92 92) u108 108),Z1543,(R Z2620 u59 59),Z3921⟩,⟨(R u79 Z812 79),(R u100 Z1801 100),(R u63 (R u57 Z3118 57) 63),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4058,(R u65 Z26 65),(R u65 Z26 65)⟩,Z897,(R u101 Z1894 101),(R u120 Z3305 120)⟩,⟨⟨Z284,(R Z4165 u60 60),Z284,Z284⟩,(R u85 Z1105 85),(R (R Z2138 u44 44) u58 58),Z3566⟩,⟨Z502,(R (R Z1366 u28 28) u59 59),(R u63 Z2388 63),Z3813⟩,⟨Z715,(R Z1601 u127 127),(R u120 Z2790 120),Z3947⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4081,(R u65 Z66 65),(R u65 Z66 65)⟩,Z953,(R u101 Z1933 101),Z3331⟩,⟨Z369,(R u85 Z1167 85),Z2276,Z3619⟩,⟨(R Z538 u15 15),Z1501,(R Z2457 u44 44),Z3875⟩,⟨(R u79 Z767 79),(R Z1658 u92 92),(R u120 Z2894 120),Z3988⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4115,(R u65 Z127 65),(R u65 Z127 65)⟩,Z990,(R u101 Z1988 101),Z3437⟩,⟨(R u65 Z437 65),(R u120 Z1218 120),Z2339,Z3691⟩,⟨Z558,Z1521,Z2547,Z3902⟩,⟨Z795,(R u100 Z1754 100),(R u122 (R u121 Z2976 121) 122),Z4018⟩⟩,⟨⟨⟨(R u100 Z176 100),Z4135,(R u100 Z176 100),(R u100 Z176 100)⟩,(R u85 Z1062 85),(R u120 (R u100 Z2049 100) 120),Z3500⟩,⟨Z478,(R u57 Z1251 57),Z2365,Z3756⟩,⟨(R (R Z639 u5 5) u15 15),Z1553,(R (R Z2643 u113 113) u116 116),Z3925⟩,⟨Z816,Z1817,(R (R Z3180 u58 58) u64 64),Z4039⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4063,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z906,(R u101 (R Z1904 u69 69) 101),Z3309⟩,⟨Z293,(R u85 Z1112 85),(R (R Z2143 u44 44) u58 58),Z3574⟩,⟨Z506,(R (R (R Z1390 u89 89) u92 92) u123 123),(R Z2404 u15 15),Z3825⟩,⟨Z720,(R (R Z1628 u28 28) u64 64),(R u120 Z2795 120),Z3952⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4085,(R u65 Z71 65),(R u65 Z71 65)⟩,Z967,(R u101 Z1941 101),Z3341⟩,⟨Z401,Z1182,(R u37 Z2291 37),Z3639⟩,⟨(R u79 Z543 79),Z1507,(R (R Z2461 u44 44) u64 64),Z3880⟩,⟨(R u79 Z772 79),(R u37 (R u1 Z1677 1) 37),(R u120 (R Z2907 u116 116) 120),Z3996⟩⟩,⟨⟨⟨Z139,Z4119,Z139,Z139⟩,Z1021,Z2009,Z3445⟩,⟨Z462,Z1222,Z2343,Z3710⟩,⟨(R (R Z588 u28 28) u44 44),Z1532,Z2560,Z3907⟩,⟨(R u79 Z804 79),Z1782,(R u122 (R u121 Z2980 121) 122),Z4023⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4141,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u85 Z1068 85),(R u120 Z2053 120),Z3517⟩,⟨Z486,(R Z1309 u28 28),Z2369,Z3762⟩,⟨(R u79 Z645 79),(R u63 Z1560 63),(R (R (R u52 Z2669 52) u56 56) u60 60),Z3930⟩,⟨Z820,(R (R u100 Z1866 100) u108 108),(R u122 Z3196 122),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4069,(R u1 Z39 1),(R u1 Z39 1)⟩,Z926,(R u37 Z1908 37),Z3318⟩,⟨(R u79 Z334 79),(R u21 Z1140 21),(R (R Z2193 u44 44) u59 59),Z3589⟩,⟨Z516,(R u21 Z1449 21),(R u79 Z2415 79),Z3840⟩,⟨(R u79 Z753 79),(R (R Z1632 u28 28) u64 64),(R u63 Z2824 63),Z3956⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4090,(R u1 Z92 1),(R u1 Z92 1)⟩,Z971,(R u37 Z1960 37),Z3403⟩,⟨Z405,Z1196,(R u101 Z2317 101),Z3661⟩,⟨Z547,Z1513,Z2485,Z3884⟩,⟨Z777,Z1712,(R u57 Z2924 57),Z4002⟩⟩,⟨⟨⟨Z152,Z4125,Z152,Z152⟩,(R (R Z1040 u92 92) u116 116),(R (R Z2034 u36 36) u56 56),Z3452⟩,⟨Z469,(R u120 Z1226 120),Z2347,Z3718⟩,⟨Z593,Z1539,(R u52 Z2601 52),Z3912⟩,⟨(R u79 Z808 79),(R u100 Z1797 100),(R u63 (R u57 Z3106 57) 63),Z4027⟩⟩,⟨⟨⟨Z184,Z4146,Z184,Z184⟩,(R u21 Z1077 21),(R u120 Z2057 120),Z3525⟩,⟨Z492,(R Z1313 u58 58),Z2375,Z3787⟩,⟨Z654,(R Z1574 u15 15),(R u37 (R u21 Z2719 21) 37),Z3934⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R (R u100 Z1870 100) u108 108) u116 116),(R Z3208 u125 125),Z4048⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4055,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 (R u65 Z868 65) 85),(R u101 Z1889 101),(R u63 (R Z3237 u59 59) 63)⟩,⟨⟨Z261,(R Z4157 u60 60),Z261,Z261⟩,(R u21 Z1083 21),(R u57 Z2080 57),Z3560⟩,⟨Z499,(R (R Z1363 u28 28) u59 59),Z2383,Z3799⟩,⟨Z697,(R u79 Z1587 79),Z2770,Z3943⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4074,(R u65 Z63 65),(R u65 Z63 65)⟩,Z941,(R u37 Z1913 37),Z3325⟩,⟨(R Z349 u69 69),(R u85 Z1158 85),(R (R (R Z2219 u105 105) u108 108) u123 123),Z3615⟩,⟨Z532,(R u85 Z1487 85),Z2435,Z3868⟩,⟨(R u79 Z762 79),(R Z1655 u92 92),(R u120 Z2842 120),Z3984⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4099,(R u65 Z117 65),(R u65 Z117 65)⟩,Z985,(R u101 Z1985 101),Z3432⟩,⟨(R u1 Z421 1),(R u120 Z1215 120),Z2333,Z3670⟩,⟨(R u79 Z555 79),Z1518,Z2541,Z3899⟩,⟨Z792,(R u100 Z1750 100),(R u122 (R u121 Z2973 121) 122),Z4013⟩⟩,⟨⟨⟨Z173,Z4131,Z173,Z173⟩,(R u21 Z1057 21),Z2046,Z3473⟩,⟨Z475,(R u57 Z1242 57),Z2358,Z3746⟩,⟨(R (R Z616 u92 92) u108 108),Z1546,Z2639,Z3922⟩,⟨(R u79 Z813 79),Z1808,(R u57 Z3124 57),Z4035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4059,(R u65 Z27 65),(R u65 Z27 65)⟩,Z898,(R u101 Z1895 101),Z3306⟩,⟨Z287,(R u85 Z1106 85),(R (R Z2140 u44 44) u58 58),Z3569⟩,⟨Z503,(R Z1367 u59 59),(R u63 Z2390 63),Z3816⟩,⟨Z717,Z1606,(R u120 Z2791 120),Z3948⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4082,(R u65 Z68 65),(R u65 Z68 65)⟩,Z954,(R u101 Z1936 101),Z3333⟩,⟨Z372,(R u85 Z1168 85),(R u37 Z2278 37),Z3620⟩,⟨(R u79 Z539 79),Z1503,(R (R Z2458 u44 44) u64 64),Z3876⟩,⟨(R u79 Z768 79),Z1659,(R u120 Z2895 120),Z3991⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4116,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u52 Z1002 52),(R u101 Z1995 101),Z3439⟩,⟨(R u65 Z443 65),Z1219,Z2340,Z3694⟩,⟨Z565,Z1527,(R u52 Z2553 52),Z3903⟩,⟨Z796,Z1756,(R u122 (R u121 Z2977 121) 122),Z4019⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4136,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u85 Z1064 85),(R u100 Z2050 100),Z3505⟩,⟨Z479,Z1256,Z2366,Z3758⟩,⟨(R (R Z640 u5 5) u15 15),Z1554,(R (R (R Z2644 u113 113) u116 116) u123 123),Z3926⟩,⟨Z817,(R u100 Z1848 100),(R (R Z3181 u58 58) u64 64),Z4040⟩⟩⟩,⟨⟨⟨⟨Z35,Z4065,Z35,Z35⟩,Z920,Z1905,(R u120 Z3310 120)⟩,⟨(R Z296 u69 69),(R u21 Z1130 21),(R (R Z2165 u105 105) u108 108),Z3575⟩,⟨Z510,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2409,Z3830⟩,⟨Z721,(R (R Z1629 u28 28) u64 64),Z2804,Z3953⟩⟩,⟨⟨⟨Z88,Z4086,Z88,Z88⟩,Z968,Z1957,Z3351⟩,⟨Z402,Z1187,(R u37 Z2296 37),Z3644⟩,⟨(R u79 Z544 79),Z1510,(R Z2482 u108 108),Z3881⟩,⟨(R u79 Z773 79),(R u37 (R u1 Z1678 1) 37),(R u120 (R Z2908 u116 116) 120),Z3998⟩⟩,⟨⟨⟨Z141,(R Z4121 u60 60),Z141,Z141⟩,(R Z1036 u92 92),Z2011,Z3446⟩,⟨Z463,(R u120 Z1223 120),Z2344,Z3713⟩,⟨(R (R Z589 u28 28) u44 44),Z1536,(R (R Z2590 u113 113) u116 116),Z3909⟩,⟨(R u79 Z805 79),Z1785,(R u122 (R u121 Z2981 121) 122),Z4024⟩⟩,⟨⟨⟨Z181,Z4142,Z181,Z181⟩,(R u85 Z1073 85),(R u120 (R u100 Z2054 100) 120),Z3519⟩,⟨Z488,(R (R Z1310 u28 28) u58 58),Z2370,Z3763⟩,⟨(R u79 Z647 79),(R u63 Z1562 63),(R (R (R u52 (R Z2672 u36 36) 52) u56 56) u60 60),Z3931⟩,⟨Z821,(R (R u100 Z1867 100) u116 116),(R u122 Z3197 122),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4070,(R u1 Z43 1),(R u1 Z43 1)⟩,Z930,(R u37 Z1909 37),Z3319⟩,⟨(R u79 Z335 79),(R u21 Z1142 21),(R (R Z2194 u44 44) u59 59),Z3591⟩,⟨Z520,(R u21 Z1458 21),(R u79 Z2417 79),Z3841⟩,⟨(R u79 Z755 79),Z1646,(R u63 Z2826 63),(R Z3958 u60 60)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4092,(R u1 Z102 1),(R u1 Z102 1)⟩,Z972,(R u37 Z1961 37),Z3412⟩,⟨Z406,Z1199,(R (R Z2325 u105 105) u125 125),Z3663⟩,⟨Z548,Z1514,(R Z2486 u108 108),Z3885⟩,⟨Z788,Z1729,(R u57 Z2925 57),Z4004⟩⟩,⟨⟨⟨Z155,Z4126,Z155,Z155⟩,(R (R Z1041 u92 92) u116 116),(R u100 Z2042 100),Z3454⟩,⟨Z471,(R u120 Z1227 120),Z2348,Z3719⟩,⟨(R Z612 u92 92),Z1540,(R u52 Z2604 52),(R Z3915 u60 60)⟩,⟨(R u79 Z809 79),(R u100 Z1798 100),(R u57 Z3111 57),Z4028⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4149,(R u100 Z185 100),(R u100 Z185 100)⟩,(R u21 Z1078 21),(R u57 Z2067 57),Z3545⟩,⟨Z495,(R (R Z1314 u28 28) u58 58),Z2376,Z3789⟩,⟨Z671,Z1580,(R u37 (R u21 Z2720 21) 37),Z3935⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1873 37),(R (R u63 (R Z3232 u59 59) 63) u64 64),Z4050⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4056,(R u65 Z22 65),(R u65 Z22 65)⟩,Z883,(R u101 Z1890 101),(R u120 Z3301 120)⟩,⟨⟨Z262,Z4158,Z262,Z262⟩,(R u21 Z1085 21),Z2117,Z3563⟩,⟨Z500,(R (R Z1364 u28 28) u59 59),(R u63 Z2385 63),Z3800⟩,⟨Z704,(R u79 Z1591 79),Z2771,Z3944⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4076 u60 60),(R u65 Z64 65),(R u65 Z64 65)⟩,Z944,(R u37 Z1915 37),Z3327⟩,⟨Z365,(R u85 Z1159 85),(R (R (R Z2220 u105 105) u108 108) u123 123),Z3616⟩,⟨(R Z533 u15 15),(R (R Z1496 u89 89) u125 125),Z2439,Z3873⟩,⟨(R u79 Z764 79),Z1656,(R Z2858 u127 127),Z3986⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4100,(R u65 Z118 65),(R u65 Z118 65)⟩,Z988,(R u101 Z1986 101),Z3433⟩,⟨Z429,Z1216,Z2335,Z3689⟩,⟨(R u79 Z556 79),Z1519,(R u52 Z2542 52),Z3900⟩,⟨Z793,(R u100 Z1751 100),(R u122 (R u121 Z2974 121) 122),Z4014⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4133,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u21 (R Z1059 u5 5) 21),(R u120 Z2047 120),Z3488⟩,⟨Z476,(R u57 Z1245 57),Z2359,Z3749⟩,⟨(R (R Z617 u92 92) u108 108),Z1547,(R (R (R Z2641 u113 113) u116 116) u123 123),Z3923⟩,⟨Z814,Z1809,Z3158,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4060,(R u65 Z31 65),(R u65 Z31 65)⟩,Z901,(R u101 Z1896 101),(R u120 Z3307 120)⟩,⟨Z288,(R u85 Z1109 85),(R (R Z2141 u44 44) u58 58),Z3570⟩,⟨Z504,(R (R Z1388 u89 89) u92 92),(R u63 Z2394 63),Z3820⟩,⟨Z718,Z1609,(R u120 Z2793 120),Z3950⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4083,(R u65 Z69 65),(R u65 Z69 65)⟩,Z956,(R u101 Z1937 101),Z3337⟩,⟨Z382,(R u85 Z1170 85),(R u37 Z2285 37),Z3632⟩,⟨Z541,Z1504,(R Z2459 u64 64),Z3878⟩,⟨(R u79 Z770 79),(R u37 (R u1 Z1666 1) 37),(R u120 Z2905 120),Z3992⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4117,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u52 Z1008 52),(R u101 Z1996 101),Z3441⟩,⟨(R (R Z455 u89 89) u105 105),Z1220,Z2341,Z3707⟩,⟨Z566,Z1529,(R u52 Z2554 52),Z3904⟩,⟨Z797,Z1763,(R u122 (R u121 Z2978 121) 122),Z4020⟩⟩,⟨⟨⟨Z178,(R Z4138 u60 60),Z178,Z178⟩,(R u85 Z1065 85),(R u120 Z2051 120),Z3509⟩,⟨Z480,Z1288,Z2367,Z3759⟩,⟨(R (R Z642 u5 5) u15 15),(R u63 Z1557 63),(R u52 Z2651 52),Z3927⟩,⟨Z818,(R u100 Z1857 100),(R Z3183 u58 58),Z4041⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4066,(R u1 Z36 1),(R u1 Z36 1)⟩,Z921,(R u37 Z1906 37),(R Z3313 u127 127)⟩,⟨(R Z298 u69 69),(R u21 Z1131 21),Z2170,Z3578⟩,⟨Z512,(R (R Z1393 u89 89) u123 123),(R u79 Z2412 79),Z3833⟩,⟨Z723,(R Z1630 u64 64),Z2806,Z3954⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4087,(R u1 Z90 1),(R u1 Z90 1)⟩,Z969,Z1958,Z3372⟩,⟨Z403,Z1190,Z2299,Z3645⟩,⟨(R u79 Z545 79),Z1511,(R Z2483 u108 108),Z3882⟩,⟨(R u79 Z774 79),(R u101 (R u65 Z1692 65) 101),(R u120 (R Z2910 u116 116) 120),Z3999⟩⟩,⟨⟨⟨Z146,Z4122,Z146,Z146⟩,(R (R Z1037 u92 92) u116 116),Z2020,Z3447⟩,⟨Z465,(R u120 Z1224 120),Z2345,Z3715⟩,⟨(R (R Z590 u28 28) u44 44),Z1537,Z2594,Z3910⟩,⟨(R u79 Z806 79),(R Z1788 u36 36),(R u122 (R u121 Z2982 121) 122),Z4025⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4143,(R u100 Z182 100),(R u100 Z182 100)⟩,(R u85 (R Z1075 u69 69) 85),(R u100 Z2055 100),Z3521⟩,⟨Z489,(R (R Z1311 u28 28) u58 58),Z2371,Z3764⟩,⟨(R u79 Z648 79),(R u63 Z1566 63),(R u37 (R u21 Z2710 21) 37),Z3932⟩,⟨Z822,(R (R (R u100 Z1868 100) u108 108) u116 116),(R u122 Z3201 122),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4071,(R u1 Z44 1),(R u1 Z44 1)⟩,Z932,(R u37 Z1910 37),Z3321⟩,⟨(R u79 Z343 79),(R u21 Z1144 21),(R (R Z2195 u44 44) u59 59),Z3598⟩,⟨Z521,(R u21 Z1461 21),(R u79 Z2421 79),Z3854⟩,⟨(R u79 Z756 79),Z1647,(R Z2829 u56 56),Z3959⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4094,(R u1 Z103 1),(R u1 Z103 1)⟩,Z980,(R u37 Z1969 37),Z3424⟩,⟨(R u1 Z408 1),(R Z1205 u56 56),Z2329,Z3665⟩,⟨(R u79 Z550 79),Z1515,(R Z2487 u108 108),Z3886⟩,⟨Z789,Z1732,(R u57 Z2926 57),Z4008⟩⟩,⟨⟨⟨Z158,Z4127,Z158,Z158⟩,(R u21 Z1044 21),(R u120 (R u100 Z2043 100) 120),Z3456⟩,⟨Z472,(R u120 Z1228 120),Z2349,Z3722⟩,⟨(R Z613 u108 108),Z1541,Z2606,Z3916⟩,⟨(R u79 Z810 79),(R u100 Z1799 100),(R u57 Z3112 57),(R Z4031 u60 60)⟩⟩,⟨⟨⟨(R u100 Z186 100),(R Z4151 u60 60),(R u100 Z186 100),(R u100 Z186 100)⟩,(R u21 Z1079 21),(R u57 Z2070 57),Z3546⟩,⟨Z496,(R (R Z1335 u89 89) u92 92),Z2378,Z3792⟩,⟨Z683,(R u79 Z1582 79),(R u101 (R u85 Z2736 85) 101),(R Z3937 u60 60)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1875 37),(R (R u63 (R Z3233 u59 59) 63) u64 64),Z4051⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
