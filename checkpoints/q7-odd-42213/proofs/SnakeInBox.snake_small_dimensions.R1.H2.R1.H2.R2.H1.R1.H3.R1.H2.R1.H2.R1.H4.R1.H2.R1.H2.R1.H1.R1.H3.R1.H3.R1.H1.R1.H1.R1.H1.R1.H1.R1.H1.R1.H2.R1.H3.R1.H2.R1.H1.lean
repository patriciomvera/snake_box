import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2570404 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244337) (lf 57349) (lf 57349)) (lf 25841275035655) (lf 12752224432) (lf 59930162520133)) (node (node (lf 7379454313395251101828) (lf 3252619) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 4094042157) (lf 1053962173398220994) (lf 1958123)) (node (node (lf 12147990677) (lf 15301640227) (lf 12147990677) (lf 12147990677)) (lf 12550840499) (lf 14698602707) (lf 16980582645)) (node (node (lf 3394471143134332141580) (lf 16912449603) (lf 3394471143134332141580) (lf 3394471143134332141580)) (lf 16845889723) (lf 51132995575837) (lf 1148555360443547838))) (node (node (node (lf 2483101701) (lf 3326271) (lf 2483101701) (lf 2483101701)) (lf 127005875298439) (lf 11953940561512599404548) (lf 57731273252903)) (node (node (lf 113810124972175) (lf 126453501706256) (lf 113810124972175) (lf 113810124972175)) (lf 12684992653) (lf 15906611405) (lf 139104127590573)) (node (node (lf 10256632915856606773254) (lf 126455112319016) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 103915996995733) (lf 51682885648454) (lf 16577781943)) (node (node (lf 34636696838159) (lf 125358553464916) (lf 34636696838159) (lf 34636696838159)) (lf 12685107357) (lf 9298167940976811278492) (lf 3227913))) (node (node (node (lf 1543577607) (lf 3244363) (lf 1543577607) (lf 1543577607)) (lf 3837138962656239321096) (lf 127007486189767) (lf 9076843046387410583718)) (node (node (lf 2951695242168969035784) (lf 126454307012636) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 11879702671) (lf 14027448463) (lf 16040960233)) (node (node (lf 118209782210711) (lf 15772057652) (lf 118209782210711) (lf 118209782210711)) (lf 279253966913945622) (lf 1745097) (lf 17114816731)) (node (node (lf 1297089471455674396) (lf 126458870415456) (lf 1297089471455674396) (lf 1297089471455674396)) (lf 69823216705591) (lf 105785658228184424664121374) (lf 3277079))) (node (node (node (lf 1122313) (lf 3342687) (lf 1122313) (lf 1122313)) (lf 483373) (lf 647245) (lf 16712016101)) (node (node (lf 1220629) (lf 125354929586206) (lf 1220629) (lf 1220629)) (lf 1450159) (lf 123709085556937) (lf 67076786634802)) (node (node (lf 102815008792731) (lf 139650191573046) (lf 102815008792731) (lf 102815008792731)) (lf 66524279136297) (lf 14832853147) (lf 1139548161054572732)) (node (node (lf 88255274414894044026257412) (lf 139653412798566) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 17114325175) (lf 53332690051153) (lf 3309861)))) (node (node (node (node (lf 286727) (lf 3326259) (lf 286727) (lf 286727)) (lf 56627600613383) (lf 565315) (lf 486445941139456068)) (node (node (lf 95118293082253) (lf 3277179) (lf 95118293082253) (lf 95118293082253)) (lf 7315234853) (lf 7315529805) (lf 68726792429645)) (node (node (lf 99516339626117) (lf 16643981347) (lf 99516339626117) (lf 99516339626117)) (lf 12550824083) (lf 51132995625029) (lf 16980549845)) (node (node (lf 990895282651873428) (lf 14228717652) (lf 990895282651873428) (lf 990895282651873428)) (lf 1548349) (lf 139103053766869) (lf 3162371))) (node (node (node (lf 2483200005) (lf 3227973) (lf 2483200005) (lf 2483200005)) (lf 1384489) (lf 125907571875973) (lf 61029808136231)) (node (node (lf 927837190414786694) (lf 86871887822876) (lf 927837190414786694) (lf 927837190414786694)) (lf 3288719399) (lf 5436465223) (lf 69826438291503)) (node (node (lf 14429642899) (lf 138549740404776) (lf 14429642899) (lf 14429642899)) (lf 1098981675319574676) (lf 14967038151) (lf 136905708437736)) (node (node (lf 2287540397372235497486) (lf 136353669906516) (lf 2287540397372235497486) (lf 2287540397372235497486)) (lf 12685058221) (lf 53332690034719) (lf 3326221))) (node (node (node (lf 4764852231) (lf 3178833) (lf 4764852231) (lf 4764852231)) (lf 97318121824421) (lf 127008023044231) (lf 66527500755045)) (node (node (lf 1204243) (lf 138548935098396) (lf 1204243) (lf 1204243)) (lf 16040452263) (lf 16040845519) (lf 130857723298000)) (node (node (lf 1237129) (lf 12214362166) (lf 1237129) (lf 1237129)) (lf 100617327796375) (lf 2040009) (lf 2072701)) (node (node (lf 319523) (lf 138553498501216) (lf 319523) (lf 319523)) (lf 69823216672799) (lf 123710025097375) (lf 3244315))) (node (node (node (lf 9731907719) (lf 3309923) (lf 9731907719) (lf 9731907719)) (lf 483363) (lf 876623) (lf 128108474212521)) (node (node (lf 29139004465157) (lf 136350046027806) (lf 29139004465157) (lf 29139004465157)) (lf 1450157) (lf 123709085524113) (lf 2007251)) (node (node (lf 981886983952629915) (lf 14228676692) (lf 981886983952629915) (lf 981886983952629915)) (lf 4094124059) (lf 1810525) (lf 2089087)) (node (node (lf 99517145063557) (lf 16913358972) (lf 99517145063557) (lf 99517145063557)) (lf 105015911309471) (lf 53332622934048) (lf 3227943)))) (node (node (node (node (lf 1204357) (lf 3277117) (lf 1204357) (lf 1204357)) (lf 100617059377319) (lf 1614019) (lf 9003074085041039229124)) (node (node (lf 112711552966797) (lf 92368640737296) (lf 112711552966797) (lf 112711552966797)) (lf 3984766962290204639244) (lf 7315628109) (lf 13429720636300764741676)) (node (node (lf 1237015) (lf 100066832859176) (lf 1237015) (lf 1237015)) (lf 29140480991253) (lf 50583239802900) (lf 16443416757)) (node (node (lf 34636831121435) (lf 15436677222) (lf 34636831121435) (lf 34636831121435)) (lf 33538661785629) (lf 123709890863261) (lf 3252619))) (node (node (node (lf 11074084997) (lf 3162439) (lf 11074084997) (lf 11074084997)) (lf 26940786663433) (lf 7822338331541218279556) (lf 495453140528185382)) (node (node (lf 44531361898505) (lf 100066027552796) (lf 44531361898505) (lf 44531361898505)) (lf 4228243495) (lf 7449731143) (lf 17114718439)) (node (node (lf 12282159239) (lf 13087703092) (lf 12282159239) (lf 12282159239)) (lf 1499191) (lf 122609976533143) (lf 8389615675)) (node (node (lf 999903581552459926) (lf 125358687682646) (lf 999903581552459926) (lf 999903581552459926)) (lf 16980091053) (lf 69825498701903) (lf 3326223))) (node (node (node (lf 11208302727) (lf 3342673) (lf 11208302727) (lf 11208302727)) (lf 128104984289445) (lf 13490512069) (lf 15638257893)) (node (node (lf 3422740499) (lf 98966650126366) (lf 3422740499) (lf 3422740499)) (lf 8781505959783715618958) (lf 53331750412305) (lf 130857454665904)) (node (node (lf 17044376608787) (lf 117659958689846) (lf 17044376608787) (lf 17044376608787)) (lf 855784546461073558) (lf 8255152219) (lf 68726792364093)) (node (node (lf 29140078370853) (lf 15772450916) (lf 29140078370853) (lf 29140078370853)) (lf 11732696719070832541726) (lf 140202699612319) (lf 3211553))) (node (node (node (lf 9731907717) (lf 3309933) (lf 9731907717) (lf 9731907717)) (lf 1532077) (lf 1679555) (lf 136904835670185)) (node (node (lf 10182836931262867980292) (lf 12080021539) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 1466419) (lf 1728595) (lf 2023635)) (node (node (lf 33537319477275) (lf 15033983072) (lf 33537319477275) (lf 33537319477275)) (lf 8254906427) (lf 68725718605909) (lf 69827176546398)) (node (node (lf 125906229502117) (lf 139654620758136) (lf 125906229502117) (lf 125906229502117)) (lf 140200551833775) (lf 123709958095056) (lf 3162411)))) (node (node (node (node (lf 1597587) (lf 3211583) (lf 1597587) (lf 1597587)) (lf 127005875314855) (lf 1613893) (lf 9003074083391570215076)) (node (node (lf 9961593105863934074886) (lf 13422952464) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 15906250925) (lf 15906513101) (lf 15906676909)) (node (node (lf 30238650327047) (lf 116559507521576) (lf 30238650327047) (lf 30238650327047)) (lf 252230719546621972) (lf 14832803989) (lf 17114783975)) (node (node (lf 52231030448159) (lf 16913072252) (lf 52231030448159) (lf 52231030448159)) (lf 11658617006051033448476) (lf 139103053717661) (lf 3326211))) (node (node (node (lf 11074183301) (lf 3293511) (lf 11074183301) (lf 11074183301)) (lf 57727112224777) (lf 56630687948871) (lf 135805189808295)) (node (node (lf 1771031555610981269512) (lf 116558702215196) (lf 1771031555610981269512) (lf 1771031555610981269512)) (lf 7449600047) (lf 7449731087) (lf 17114718383)) (node (node (lf 118208171532435) (lf 123157382692916) (lf 118208171532435) (lf 118208171532435)) (lf 34638307680279) (lf 1843415) (lf 114248139091603012690067514)) (node (node (lf 53328528793629) (lf 136353804124246) (lf 53328528793629) (lf 53328528793629)) (lf 139100905906333) (lf 52232909938719) (lf 3293461))) (node (node (node (lf 13355835527) (lf 3211615) (lf 13355835527) (lf 13355835527)) (lf 1044928033423917192) (lf 14027399365) (lf 15638257865)) (node (node (lf 14161191059) (lf 13423067166) (lf 14161191059) (lf 14161191059)) (lf 1369121227842879504) (lf 123709085573321) (lf 1007667)) (node (node (lf 10404369013426501156891) (lf 12214689846) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 1107989974220062870) (lf 8255135771) (lf 563017030879117372)) (node (node (lf 55528088969221) (lf 15435915366) (lf 55528088969221) (lf 55528088969221)) (lf 12819325087) (lf 140202699514015) (lf 3178789))) (node (node (node (lf 11342585993) (lf 3260783) (lf 11342585993) (lf 11342585993)) (lf 1925307) (lf 1794255) (lf 909419)) (node (node (lf 99516339626131) (lf 1638435) (lf 99516339626131) (lf 99516339626131)) (lf 3959873587) (lf 6107619411) (lf 2056371)) (node (node (lf 51129505521685) (lf 1597547) (lf 51129505521685) (lf 51129505521685)) (lf 12685107379) (lf 53332555767837) (lf 572024230268092478)) (node (lf 1026915284316102788) (lf 12819341489) (lf 15504023779) (lf 3309867))))) (node (node (node (node (node (lf 155653) (lf 3260721) (lf 155653) (lf 155653)) (lf 56628003282983) (lf 1556656) (lf 55531981545509)) (node (node (lf 1155085) (lf 3162491) (lf 1155085) (lf 1155085)) (lf 7315267629) (lf 1679437) (lf 1925347)) (node (node (lf 14295474325) (lf 15435874339) (lf 14295474325) (lf 14295474325)) (lf 12148170899) (lf 14430134419) (lf 16712114405)) (node (node (lf 103914386186389) (lf 16913031292) (lf 103914386186389) (lf 103914386186389)) (lf 12550824091) (lf 68725718556701) (lf 1148555359906676926))) (node (node (node (lf 4630585349) (lf 3350935) (lf 4630585349) (lf 4630585349)) (lf 819750800968704134) (lf 125907840344261) (lf 61029808365639)) (node (node (lf 113810124955783) (lf 15771762704) (lf 113810124955783) (lf 113810124955783)) (lf 15906349229) (lf 14832738445) (lf 9298226494919463764140)) (node (node (lf 10256777031044682629126) (lf 11275165736) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 103915996881045) (lf 51682885648406) (lf 16577650871)) (node (node (lf 52228882882575) (lf 126458065109076) (lf 52228882882575) (lf 52228882882575)) (lf 16980091067) (lf 1826911) (lf 3326217))) (node (node (node (lf 2617319431) (lf 3260747) (lf 2617319431) (lf 2617319431)) (lf 3837174991453258285064) (lf 127008023060679) (lf 9076870068535266164902)) (node (node (lf 97316511015049) (lf 10469859356) (lf 97316511015049) (lf 97316511015049)) (lf 16040468655) (lf 14966972615) (lf 16040960209)) (node (node (lf 118209782145159) (lf 136351522422836) (lf 118209782145159) (lf 118209782145159)) (lf 252231819058266134) (lf 2040021) (lf 17114816699)) (node (node (lf 1297089471455674384) (lf 15033262176) (lf 1297089471455674384) (lf 1297089471455674384)) (lf 69823216705567) (lf 105785658223678075989245982) (lf 3293463))) (node (node (node (lf 22541129293831) (lf 3162467) (lf 22541129293831) (lf 22541129293831)) (lf 385059) (lf 745549) (lf 15638241481)) (node (node (lf 29139004465171) (lf 126454441230366) (lf 29139004465171) (lf 29139004465171)) (lf 11879686313) (lf 14027432137) (lf 2023669)) (node (node (lf 120407194837147) (lf 1638467) (lf 120407194837147) (lf 120407194837147)) (lf 66524279119913) (lf 14967070875) (lf 1139548160517701820)) (node (node (lf 99517413531813) (lf 16643981419) (lf 99517413531813) (lf 99517413531813)) (lf 12819226783) (lf 53332690051105) (lf 3326245)))) (node (node (node (node (lf 548871) (lf 3178813) (lf 548871) (lf 548871)) (lf 56628540137479) (lf 581699) (lf 486445941139456036)) (node (node (lf 112710479126669) (lf 3342715) (lf 112710479126669) (lf 112710479126669)) (lf 4094009357) (lf 6241755205) (lf 68726792429613)) (node (node (lf 117110136348821) (lf 16912449571) (lf 117110136348821) (lf 117110136348821)) (lf 1482805) (lf 46734814781461) (lf 16980549813)) (node (node (lf 990895282651824268) (lf 14362935382) (lf 990895282651824268) (lf 990895282651824268)) (lf 33539064504349) (lf 121510733455517) (lf 3187075))) (node (node (node (lf 4630683653) (lf 3260741) (lf 4630683653) (lf 4630683653)) (lf 26940786663461) (lf 125908377247941) (lf 495453140528414790)) (node (node (lf 1187857) (lf 10469269532) (lf 1187857) (lf 1187857)) (lf 4228259887) (lf 6376005711) (lf 13503584176538450182222)) (node (node (lf 10671546503) (lf 139649252048936) (lf 10671546503) (lf 10671546503)) (lf 1098977826827436180) (lf 14967038103) (lf 2056315)) (node (node (lf 3468267126628559306766) (lf 138552693194836) (lf 3468267126628559306766) (lf 3468267126628559306766)) (lf 12685058205) (lf 53332690001999) (lf 3162383))) (node (node (node (lf 2617434119) (lf 3211601) (lf 2617434119) (lf 2617434119)) (lf 97318121824393) (lf 7896134315035445444742) (lf 57731273498665)) (node (node (lf 1543675923) (lf 139648446742556) (lf 1543675923) (lf 1543675923)) (lf 12819226767) (lf 14966972559) (lf 130857723297968)) (node (node (lf 1220745) (lf 13087719478) (lf 1220745) (lf 1220745)) (lf 105015642742935) (lf 1117015867253227720) (lf 68727732019293)) (node (node (lf 417827) (lf 139653010145376) (lf 417827) (lf 417827)) (lf 69823216607263) (lf 140202833862815) (lf 3277083))) (node (node (node (lf 11342520455) (lf 3342691) (lf 11342520455) (lf 11342520455)) (lf 876603) (lf 876635) (lf 16712016073)) (node (node (lf 46731190509573) (lf 138549069316126) (lf 46731190509573) (lf 46731190509573)) (lf 11879653521) (lf 14027399313) (lf 2007219)) (node (node (lf 981886983818403986) (lf 14362001475) (lf 981886983818403986) (lf 981886983818403986)) (lf 8254890043) (lf 53332555817045) (lf 69827243663455)) (node (node (lf 125906229469349) (lf 17046683755) (lf 125906229469349) (lf 125906229469349)) (lf 140200551866551) (lf 436900847076114464) (lf 3260711)))) (node (node (node (node (lf 1597573) (lf 3309885) (lf 1597573) (lf 1597573)) (lf 96218610196615) (lf 1630403) (lf 9003074085041039229092)) (node (node (lf 918828891648401540) (lf 98965710602256) (lf 918828891648401540) (lf 918828891648401540)) (lf 11879686309) (lf 6241755149) (lf 13429788191944845393964)) (node (node (lf 30238650327059) (lf 11274838056) (lf 30238650327059) (lf 30238650327059)) (lf 33538661720085) (lf 46734747664404) (lf 17114800375)) (node (node (lf 18144022421519) (lf 1638507) (lf 18144022421519) (lf 18144022421519)) (lf 68723570810925) (lf 139103322218653) (lf 3260675))) (node (node (node (lf 13221568645) (lf 3211591) (lf 13221568645) (lf 13221568645)) (lf 57727649128487) (lf 8412634141899923931268) (lf 131407277777063)) (node (node (lf 18143082815497) (lf 10469531676) (lf 18143082815497) (lf 18143082815497)) (lf 3154436111) (lf 5302181903) (lf 16040911055)) (node (node (lf 14429642887) (lf 13423247412) (lf 14429642887) (lf 14429642887)) (lf 31339772796951) (lf 9076798001593970114710) (lf 8523833435)) (node (node (lf 999903581552459918) (lf 126458199326806) (lf 999903581552459918) (lf 999903581552459918)) (lf 16980091037) (lf 53332689936415) (lf 3178773))) (node (node (node (lf 13355786375) (lf 3244381) (lf 13355786375) (lf 13355786375)) (lf 792726454291169416) (lf 14027399367) (lf 128108608659657)) (node (node (lf 3025491222364862709779) (lf 100066161770526) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 1450033) (lf 53331750395921) (lf 129757943038128)) (node (node (lf 32437673631771) (lf 123157516910646) (lf 32437673631771) (lf 32437673631771)) (lf 1107989974220161190) (lf 6241869851) (lf 68727664902236)) (node (node (lf 55528357437477) (lf 136354743648356) (lf 55528357437477) (lf 55528357437477)) (lf 11732696719070832476190) (lf 140202699579599) (lf 3244321))) (node (node (node (lf 110510650499205) (lf 3342701) (lf 110510650499205) (lf 110510650499205)) (lf 1925293) (lf 1794253) (lf 9150634525732254580904)) (node (node (lf 10182981046450943836164) (lf 12214255651) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 3691421747) (lf 5839167571) (lf 2023603)) (node (node (lf 33537051025429) (lf 15302418532) (lf 33537051025429) (lf 33537051025429)) (lf 8254873627) (lf 51133398294557) (lf 69827176546366)) (node (node (lf 125905692565637) (lf 139654889193596) (lf 125905692565637) (lf 125905692565637)) (lf 140200551833759) (lf 1859683) (lf 3195179)))) (node (node (node (node (lf 106662426886276) (lf 3244351) (lf 106662426886276) (lf 106662426886276)) (lf 127004935774343) (lf 55531042086981) (lf 9003074085041038983332)) (node (node (lf 9961593105864873598982) (lf 116557896908816) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 12684992677) (lf 14832738501) (lf 16980484301)) (node (node (lf 47830836371463) (lf 117659019165736) (lf 47830836371463) (lf 47830836371463)) (lf 270245118056103956) (lf 9003002017000365523092) (lf 17114783959)) (node (node (lf 17044242358287) (lf 17047289982) (lf 17044242358287) (lf 17044242358287)) (lf 11658900734477227884572) (lf 139103053652125) (lf 3350935))) (node (node (node (lf 13221666949) (lf 3342663) (lf 13221666949) (lf 13221666949)) (lf 57728186064937) (lf 56630687883271) (lf 9076870068535266394310)) (node (node (lf 2951623176328392572936) (lf 117658213859356) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 4058562945784431820814) (lf 4058707078566841466894) (lf 16040714415)) (node (node (lf 118209782145171) (lf 125356405981236) (lf 118209782145171) (lf 118209782145171)) (lf 30239992635415) (lf 1761481) (lf 17114833147)) (node (node (lf 53328528793617) (lf 138552827412566) (lf 53328528793617) (lf 53328528793617)) (lf 9298010295745849426076) (lf 69825364418639) (lf 3326229))) (node (node (node (lf 11208417415) (lf 3277151) (lf 11208417415) (lf 11208417415)) (lf 1044931881915957384) (lf 13490495625) (lf 15638257833)) (node (node (lf 14161207443) (lf 116558836432926) (lf 14161207443) (lf 14161207443)) (lf 11879702697) (lf 14027448521) (lf 811091)) (node (node (lf 10404369013426366930962) (lf 15772074038) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 9076653868811560468630) (lf 4501428942933745877018) (lf 68726725247036)) (node (node (lf 55528894341157) (lf 15772467302) (lf 55528894341157) (lf 55528894341157)) (lf 17114325179) (lf 9371954918371161194702) (lf 3195173))) (node (node (node (lf 13490069641) (lf 3285391) (lf 13490069641) (lf 13490069641)) (lf 128655344124076) (lf 1925327) (lf 876643)) (node (node (lf 117108525670547) (lf 14227767331) (lf 117108525670547) (lf 117108525670547)) (lf 3691405331) (lf 5839151123) (lf 1859763)) (node (node (lf 33537050976269) (lf 1925315) (lf 33537050976269) (lf 33537050976269)) (lf 12685107355) (lf 68725987057741) (lf 140203773386943)) (node (lf 1026919682631049348) (lf 12752224432) (lf 1053968771944571074) (lf 3326251))))) (node (node (node (node (node (lf 286725) (lf 3277107) (lf 286725) (lf 286725)) (lf 30239321546759) (lf 1540272) (lf 59930430971973)) (node (node (lf 9887797121271134789636) (lf 3187075) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 4094009381) (lf 5436448837) (lf 2056427)) (node (node (lf 12147925125) (lf 876579) (lf 12147925125) (lf 12147925125)) (lf 12550856883) (lf 8043744303020015894674) (lf 16712114357)) (node (node (lf 846763051944411276) (lf 17046683715) (lf 846763051944411276) (lf 846763051944411276)) (lf 16845856923) (lf 105181121531399715726917660) (lf 1148553160883421374))) (node (node (node (lf 1409392645) (lf 3178821) (lf 1409392645) (lf 1409392645)) (lf 1035923583082487942) (lf 112713432342661) (lf 61029808365607)) (node (node (lf 113811198828687) (lf 136349106503696) (lf 113811198828687) (lf 113811198828687)) (lf 15906218125) (lf 8707854109071898083468) (lf 1957999)) (node (node (lf 10671546515) (lf 15771959336) (lf 10671546515) (lf 10671546515)) (lf 846776247694688404) (lf 47834259308566) (lf 9372063017957162926262)) (node (node (lf 52231030431767) (lf 14227955796) (lf 52231030431767) (lf 52231030431767)) (lf 139100906021045) (lf 53332690034775) (lf 3178765))) (node (node (node (lf 4764803079) (lf 3293515) (lf 4764803079) (lf 4764803079)) (lf 3837174995301750325256) (lf 127007083520135) (lf 9076870067985174806694)) (node (node (lf 936845489248256136) (lf 15771861020) (lf 936845489248256136) (lf 936845489248256136)) (lf 12819226791) (lf 16040714439) (lf 16040960177)) (node (node (lf 7896026205551422750854) (lf 138550545711156) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 279253966913847318) (lf 1843401) (lf 16846119099)) (node (node (lf 1297089471455658000) (lf 15772418144) (lf 1297089471455658000) (lf 1297089471455658000)) (lf 34638307647519) (lf 140202833862875) (lf 3326231))) (node (node (node (lf 1188959098322862084) (lf 3195235) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 483375) (lf 876621) (lf 15638241449)) (node (node (lf 46731190509587) (lf 10604077086) (lf 46731190509587) (lf 46731190509587)) (lf 11879686313) (lf 15101206733) (lf 2056437)) (node (node (lf 102814874558611) (lf 1638595) (lf 102814874558611) (lf 102814874558611)) (lf 4228358203) (lf 16846119067) (lf 9335178535360133824700)) (node (node (lf 95119098552453) (lf 16644923512) (lf 95119098552453) (lf 95119098552453)) (lf 17114325167) (lf 53332622934096) (lf 3162407)))) (node (node (node (node (lf 9518817198302440767492) (lf 3195197) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 88859811084653856798556166) (lf 680003) (lf 468429893160960036)) (node (node (lf 95118293049477) (lf 85771570872336) (lf 95118293049477) (lf 95118293049477)) (lf 7315365933) (lf 7315497029) (lf 68726792233005)) (node (node (lf 117110136283269) (lf 17046683683) (lf 117110136283269) (lf 117110136283269)) (lf 33538661834789) (lf 51132995510293) (lf 16443547861)) (node (node (lf 1302559) (lf 15034024032) (lf 1302559) (lf 1302559)) (lf 68723570860085) (lf 139103053766813) (lf 3195139))) (node (node (node (lf 4630814725) (lf 3293509) (lf 4630814725) (lf 4630814725)) (lf 22542605918217) (lf 125907840311429) (lf 495453140528414758)) (node (node (lf 9346855575561) (lf 92369446043676) (lf 9346855575561) (lf 9346855575561)) (lf 3288719375) (lf 7449747535) (lf 13503516619794991923246)) (node (node (lf 12282224791) (lf 100067638165556) (lf 12282224791) (lf 12282224791)) (lf 9002857884217955877012) (lf 16577650887) (lf 8523849851)) (node (node (lf 855771350710796430) (lf 139652204838996) (lf 855771350710796430) (lf 855771350710796430)) (lf 16980091061) (lf 69825498701911) (lf 3211535))) (node (node (node (lf 4764917767) (lf 3244369) (lf 4764917767) (lf 4764917767)) (lf 128104984289447) (lf 8486430125394151096454) (lf 66527500754985)) (node (node (lf 3422724115) (lf 10603487262) (lf 3422724115) (lf 3422724115)) (lf 16040583343) (lf 16040714383) (lf 1071986469257216176)) (node (node (lf 10067542152) (lf 13423263798) (lf 10067542152) (lf 10067542152)) (lf 135802505322663) (lf 1794139) (lf 68727732019261)) (node (node (lf 811043) (lf 126459138850916) (lf 811043) (lf 811043)) (lf 11732412989545260630046) (lf 140202699612375) (lf 3326235))) (node (node (node (lf 13490004103) (lf 3178861) (lf 13490004103) (lf 13490004103)) (lf 10994736881380318609442) (lf 12175328519692063703106) (lf 16712016041)) (node (node (lf 46732801187861) (lf 139648580960286) (lf 46732801187861) (lf 46732801187861)) (lf 1450153) (lf 15101206673) (lf 2056439)) (node (node (lf 981886983952621714) (lf 14362894422) (lf 981886983952621714) (lf 981886983952621714)) (lf 4228341811) (lf 68725987057755) (lf 69827243532351)) (node (node (lf 125905424130181) (lf 17047576702) (lf 125905424130181) (lf 125905424130181)) (lf 140200551866527) (lf 53332622835744) (lf 3309863)))) (node (node (node (node (lf 1204359) (lf 3326269) (lf 1204359) (lf 1204359)) (lf 127005338443943) (lf 1728707) (lf 8707908163813707907236)) (node (node (lf 25840603766799) (lf 100065222246416) (lf 25840603766799) (lf 25840603766799)) (lf 12685025453) (lf 14027432133) (lf 16980484325)) (node (node (lf 47830836371475) (lf 13087604776) (lf 47830836371475) (lf 47830836371475)) (lf 270246767524986916) (lf 50583239688212) (lf 16712130791)) (node (node (lf 34636831121431) (lf 1925320) (lf 34636831121431) (lf 34636831121431)) (lf 68723570810909) (lf 139103053717709) (lf 3293443))) (node (node (node (lf 10000375941) (lf 3227975) (lf 10000375941) (lf 10000375941)) (lf 26940786647049) (lf 8412670172895966150788) (lf 128108608413863)) (node (node (lf 26940249612297) (lf 13087506460) (lf 26940249612297) (lf 26940249612297)) (lf 7449468967) (lf 7449862223) (lf 16040911023)) (node (node (lf 14429905047) (lf 116560312827956) (lf 14429905047) (lf 14429905047)) (lf 34638441930775) (lf 1761493) (lf 8523833403)) (node (node (lf 999903581552427150) (lf 14362173526) (lf 999903581552427150) (lf 999903581552427150)) (lf 139100905971885) (lf 69825498701855) (lf 3227925))) (node (node (node (lf 10134610055) (lf 3277149) (lf 10134610055) (lf 10134610055)) (lf 1044931881915957412) (lf 15638012103) (lf 128108608659625)) (node (node (lf 10134659219) (lf 10603749406) (lf 10134659219) (lf 10134659219)) (lf 26941189333009) (lf 1513262256791076940) (lf 1007715)) (node (node (lf 50031738740763) (lf 125356540198966) (lf 50031738740763) (lf 50031738740763)) (lf 1107989974220161174) (lf 6376087635) (lf 68727664902204)) (node (node (lf 29139809902597) (lf 138553766936676) (lf 29139809902597) (lf 29139809902597)) (lf 11732696719070564040734) (lf 122609976598687) (lf 3293473))) (node (node (node (lf 11342520453) (lf 3211631) (lf 11342520453) (lf 11342520453)) (lf 1532079) (lf 1925325) (lf 1925227)) (node (node (lf 10537312403) (lf 548899) (lf 10537312403) (lf 10537312403)) (lf 3959857203) (lf 6107603027) (lf 2056419)) (node (node (lf 51131384569883) (lf 15436636262) (lf 51131384569883) (lf 51131384569883)) (lf 4501284810151336230938) (lf 53332555767885) (lf 69827176415294)) (node (lf 125906229436549) (lf 140200551768223) (lf 6913040483) (lf 3244331)))) (node (node (node (node (lf 1089541) (lf 3277119) (lf 1089541) (lf 1089541)) (lf 100617059360903) (lf 55531042021381) (lf 1892455)) (node (node (lf 87420906365063) (lf 117657408552976) (lf 87420906365063) (lf 87420906365063)) (lf 11611185293) (lf 15906480325) (lf 16980484269)) (node (node (lf 47832447049751) (lf 123156577386536) (lf 47832447049751) (lf 47832447049751)) (lf 270246767524872212) (lf 1761367) (lf 17114783927)) (node (node (lf 34636696870935) (lf 117661971955796) (lf 34636696870935) (lf 34636696870935)) (lf 11658900734476825231388) (lf 9298167940976811344076) (lf 3178761))) (node (node (node (lf 13221798021) (lf 3162443) (lf 13221798021) (lf 13221798021)) (lf 2066251531580122365960) (lf 12027664488512300269574) (lf 9076870068535266394278)) (node (node (lf 2951695233922430500872) (lf 123155772080156) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 11879702695) (lf 14027448519) (lf 140203773452495)) (node (node (lf 100615985488007) (lf 126455917625396) (lf 100615985488007) (lf 100615985488007)) (lf 34638307581975) (lf 2040023) (lf 16980599003)) (node (node (lf 53328528777233) (lf 139652339056726) (lf 53328528777233) (lf 53328528777233)) (lf 1564735) (lf 52232641437727) (lf 3211543))) (node (node (node (lf 13355901063) (lf 3293535) (lf 13355901063) (lf 13355901063)) (lf 1044931881915941000) (lf 15638012041) (lf 136904835915945)) (node (node (lf 12013756563) (lf 117658348077086) (lf 12013756563) (lf 12013756563)) (lf 11879702697) (lf 15101206735) (lf 811059)) (node (node (lf 10404369013426501148690) (lf 136351656640566) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 31339772813353) (lf 14967087323) (lf 1139548161054703836)) (node (node (lf 55528894275589) (lf 136354877866086) (lf 55528894275589) (lf 55528894275589)) (lf 12819292335) (lf 8265145767599913156766) (lf 3227941))) (node (node (node (lf 110512261177481) (lf 3309935) (lf 110512261177481) (lf 110512261177481)) (lf 1417261) (lf 1794243) (lf 1007723)) (node (node (lf 117110136283283) (lf 14362001443) (lf 117110136283283) (lf 117110136283283)) (lf 92484965266054652776169490) (lf 14698586323) (lf 1728691)) (node (node (lf 51129237020685) (lf 16643981379) (lf 51129237020685) (lf 51129237020685)) (lf 16845873339) (lf 68725987057693) (lf 1148555360443678942)) (node (lf 1368103) (lf 12752224432) (lf 1876069) (lf 3178801))))) (node (node (node (node (node (lf 155655) (lf 3309875) (lf 155655) (lf 155655)) (lf 56628540153895) (lf 1597507) (lf 59930162274341)) (node (node (lf 86321394720901) (lf 3219847) (lf 86321394720901) (lf 86321394720901)) (lf 3020201997) (lf 6241787981) (lf 1941613)) (node (node (lf 14295670933) (lf 1925155) (lf 14295670933) (lf 14295670933)) (lf 12282388627) (lf 1744981) (lf 16980549861)) (node (node (lf 990878240020267148) (lf 17047249022) (lf 990878240020267148) (lf 990878240020267148)) (lf 9224227824150620029082) (lf 123709890977949) (lf 9408965512754617893054))) (node (node (node (lf 4630618117) (lf 3195205) (lf 4630618117) (lf 4630618117)) (lf 1035927981531652230) (lf 125908377215173) (lf 56631493189671)) (node (node (lf 927828394321764486) (lf 139647641436176) (lf 927828394321764486) (lf 927828394321764486)) (lf 1433647) (lf 1695823) (lf 69826438291535)) (node (node (lf 12282159251) (lf 136350717116456) (lf 12282159251) (lf 12282159251)) (lf 1098981675319574692) (lf 51682885550102) (lf 2039929)) (node (node (lf 52231030431759) (lf 15772319828) (lf 52231030431759) (lf 52231030431759)) (lf 139100906021021) (lf 69825498701915) (lf 3244301))) (node (node (node (lf 1543626759) (lf 3342667) (lf 1543626759) (lf 1543626759)) (lf 3837174995301750308872) (lf 127008023109831) (lf 1908841)) (node (node (lf 936845489248239752) (lf 136349911810076) (lf 936845489248239752) (lf 936845489248239752)) (lf 11745419407) (lf 13893165199) (lf 16040927409)) (node (node (lf 1237141) (lf 139650057355316) (lf 1237141) (lf 1237141)) (lf 279253416822489110) (lf 2040033) (lf 9372081034554964132026)) (node (node (lf 303139) (lf 136354475212896) (lf 303139) (lf 303139)) (lf 69823216672815) (lf 140202833862863) (lf 3162395))) (node (node (node (lf 1188972292462395396) (lf 3228003) (lf 1188972292462395396) (lf 1188972292462395396)) (lf 876591) (lf 745551) (lf 136904835899561)) (node (node (lf 46732801122323) (lf 15771877406) (lf 46732801122323) (lf 46732801122323)) (lf 11879686289) (lf 15101206729) (lf 2007267)) (node (node (lf 120409073901723) (lf 14227767363) (lf 120409073901723) (lf 120409073901723)) (lf 4094124083) (lf 9224371956933029675162) (lf 1139544861982818492)) (node (node (lf 125905692598437) (lf 16912449643) (lf 125905692598437) (lf 125905692598437)) (lf 17114325151) (lf 436900847076114464) (lf 3211559)))) (node (node (node (node (lf 1106053) (lf 3244349) (lf 1106053) (lf 1106053)) (lf 88859811120685952352403462) (lf 811075) (lf 486445941139210276)) (node (node (lf 112710479093893) (lf 86871082516496) (lf 112710479093893) (lf 112710479093893)) (lf 7315234829) (lf 5167947789) (lf 13429788191944845590604)) (node (node (lf 7822230220957683957892) (lf 98967321215016) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 33538661834773) (lf 50583239802948) (lf 16443547829)) (node (node (lf 18144022454295) (lf 15302459492) (lf 18144022454295) (lf 18144022454295)) (lf 68723570860061) (lf 139103322218709) (lf 3227907))) (node (node (node (lf 10000343173) (lf 3342661) (lf 10000343173) (lf 10000343173)) (lf 57727112241189) (lf 125908377182341) (lf 468430992672604198)) (node (node (lf 26939175854089) (lf 98966515908636) (lf 26939175854089) (lf 26939175854089)) (lf 7449485359) (lf 6375989319) (lf 13503584176538449985582)) (node (node (lf 14429708439) (lf 12080144436) (lf 14429708439) (lf 14429708439)) (lf 1098981675319459988) (lf 14430036119) (lf 8389615707)) (node (node (lf 999886538786652302) (lf 123159664394326) (lf 999886538786652302) (lf 999886538786652302)) (lf 12684992669) (lf 53332690001951) (lf 3244303))) (node (node (node (lf 4765048839) (lf 3293521) (lf 4765048839) (lf 4765048839)) (lf 97318121808009) (lf 114912455614661) (lf 66527500738601)) (node (node (lf 1812127763) (lf 92369580261406) (lf 1812127763) (lf 1812127763)) (lf 16040452239) (lf 1712209) (lf 130857723101360)) (node (node (lf 1269787) (lf 116560447045686) (lf 1269787) (lf 1269787)) (lf 135801968320663) (lf 6376104027) (lf 68727731888189)) (node (node (lf 1351717) (lf 15301697636) (lf 1351717) (lf 1351717)) (lf 11732696719070832541742) (lf 122610245099679) (lf 3178785))) (node (node (node (lf 110512261111943) (lf 3244397) (lf 110512261111943) (lf 110512261111943)) (lf 1433773) (lf 1695949) (lf 15638012073)) (node (node (lf 46732801122309) (lf 11274616867) (lf 46732801122309) (lf 46732801122309)) (lf 1450129) (lf 8265082710607389065360) (lf 2023651)) (node (node (lf 1286173) (lf 15033172035) (lf 1286173) (lf 1286173)) (lf 4228341787) (lf 53332555816989) (lf 69826438225983)) (node (node (lf 99517413499013) (lf 138555109113976) (lf 99517413499013) (lf 99517413499013)) (lf 105015642808479) (lf 53332488618016) (lf 3326247)))) (node (node (node (node (lf 1597575) (lf 3162431) (lf 1597575) (lf 1597575)) (lf 100616656707719) (lf 1859779) (lf 9003056068993060733092)) (node (node (lf 25840603750407) (lf 13087408144) (lf 25840603750407) (lf 25840603750407)) (lf 11879686285) (lf 14832771277) (lf 15906676941)) (node (node (lf 47832446984211) (lf 13423149096) (lf 47832446984211) (lf 47832446984211)) (lf 270246767524986900) (lf 14295916693) (lf 16712130743)) (node (node (lf 52229017165847) (lf 16644636792) (lf 52229017165847) (lf 52229017165847)) (lf 68723570745373) (lf 121510330736797) (lf 3318163))) (node (node (node (lf 11074117765) (lf 3260743) (lf 11074117765) (lf 11074117765)) (lf 57727649128485) (lf 1630279) (lf 131407143297191)) (node (node (lf 44533509398537) (lf 13423050780) (lf 44533509398537) (lf 44533509398537)) (lf 4228243471) (lf 6375989263) (lf 17114718415)) (node (node (lf 100615985488019) (lf 117659824472116) (lf 100615985488019) (lf 100615985488019)) (lf 34638307680295) (lf 16711950551) (lf 8255135803)) (node (node (lf 18144022470673) (lf 15772336214) (lf 18144022470673) (lf 18144022470673)) (lf 139100905971869) (lf 69825364451415) (lf 3277077))) (node (node (node (lf 11208351879) (lf 3342685) (lf 11208351879) (lf 11208351879)) (lf 8560081976655523119240) (lf 13490512009) (lf 16712016103)) (node (node (lf 10403094675) (lf 13087522846) (lf 10403094675) (lf 10403094675)) (lf 26941055115281) (lf 1513254010252525584) (lf 1007699)) (node (node (lf 10404368998033204142098) (lf 126456051843126) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1107986125593821334) (lf 8255168603) (lf 68727664771132)) (node (node (lf 55528894308389) (lf 139653278580836) (lf 55528894308389) (lf 55528894308389)) (lf 12819325111) (lf 140202699579551) (lf 3326241))) (node (node (node (lf 13490004101) (lf 3244399) (lf 13490004101) (lf 13490004101)) (lf 1925295) (lf 1695939) (lf 893035)) (node (node (lf 12147925139) (lf 1597475) (lf 12147925139) (lf 12147925139)) (lf 3557187603) (lf 5704933395) (lf 2056403)) (node (node (lf 33537319477269) (lf 1925187) (lf 33537319477269) (lf 33537319477269)) (lf 12819341499) (lf 68725987057749) (lf 69826371108926)) (node (lf 810742502202318980) (lf 9371806279240076607646) (lf 106993846205060452603936802) (lf 3260715)))) (node (node (node (node (lf 1409359877) (lf 3309887) (lf 1409359877) (lf 1409359877)) (lf 127005875364007) (lf 11953868503918561476612) (lf 61029942616135)) (node (node (lf 96217938927759) (lf 123154966773776) (lf 96217938927759) (lf 96217938927759)) (lf 15906218149) (lf 13758931085) (lf 15906480301)) (node (node (lf 47832446984199) (lf 125355600674856) (lf 47832446984199) (lf 47832446984199)) (lf 103915996995749) (lf 52232641372183) (lf 16577781975)) (node (node (lf 52231030431771) (lf 123159530176596) (lf 52231030431771) (lf 52231030431771)) (lf 12685107381) (lf 8265136760400524181660) (lf 3211529))) (node (node (node (lf 1105927) (lf 3195211) (lf 1105927) (lf 1105927)) (lf 3837174995301750325284) (lf 12027736546106338197510) (lf 8781695141208057757862)) (node (node (lf 2951695242168969052172) (lf 125354795368476) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 12819243183) (lf 14966989007) (lf 140203773452463)) (node (node (lf 118208171532423) (lf 12080472116) (lf 118208171532423) (lf 118208171532423)) (lf 279253966913945638) (lf 1843413) (lf 16980598971)) (node (node (lf 1297054836638056464) (lf 125359358771296) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 34638576148511) (lf 69825364418591) (lf 3227927))) (node (node (node (lf 13356032135) (lf 3318163) (lf 13356032135) (lf 13356032135)) (lf 385069) (lf 8560226109437932765320) (lf 128108608430249)) (node (node (lf 7748434236364146507923) (lf 123155906297886) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11879702673) (lf 14027448465) (lf 679987)) (node (node (lf 87421711769747) (lf 138550679928886) (lf 87421711769747) (lf 87421711769747)) (lf 66524279136309) (lf 16846135515) (lf 1139548161054703804)) (node (node (lf 88255274378863047984037892) (lf 138553901154406) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 12819292319) (lf 1843297) (lf 3260709))) (node (node (node (lf 13490266249) (lf 3342703) (lf 13490266249) (lf 13490266249)) (lf 3288703013) (lf 1925339) (lf 1941739)) (node (node (lf 10537312389) (lf 15033172003) (lf 10537312389) (lf 10537312389)) (lf 12282405043) (lf 14295916691) (lf 9224480056518695862450)) (node (node (lf 2213753419977885646860) (lf 16644595832) (lf 2213753419977885646860) (lf 2213753419977885646860)) (lf 12819325083) (lf 68725718556749) (lf 1148555360443678910)) (node (lf 30239724216359) (lf 1556668) (lf 57731139264581) (lf 3211569))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x148239cc67d0e71 0xd624fac4390b56 0xcba1a8c3510de6 0xd52192c3250dd6) (w 0x7a4192435985fe 0x1cb43ba41098212 0x148a4fcc3c913ef 0x1b5c28749fb89e6)) (q (w 0xf9413d49fd8ea6 0x1b5c3ba49ff87b6 0x1c3c38884349403 0x1d9c3728762886b) (w 0x1d9e1d583288ec7 0x186a501c5b513f1 0xcfa30ac6150dce 0x77c13683c703fe))) (q (q (w 0x1e2c3c887d90fea 0x186e00687890f1e 0x2a2502c24b07f5 0x1bec31e4a07859e) (w 0x1bdc3be4a098de6 0x1b641a04a0b8de2 0x1b7c2914a0d8eea 0x28461798340941f)) (q (w 0x1cec3ae4a13823a 0x13cc2884a158e12 0x3dc082801a942f 0x286e39687569433) (w 0x2876092812b0035 0x13cc50fc11d0a49 0x4742df85229443 0x1b8c1944a2389e6)))) (q (q (q (w 0xc1c182816a944b 0x1fae43d87ea944f 0x28a64a286951275 0x28ae4d586951341) (w 0x28b6382870b13dd 0x28be1ec83e304f5 0x2622518c5f50c55 0x26a2519c5430a92)) (q (w 0x28cc4cb8a358a82 0x15242a3898c946f 0x271c2a289969473 0x24d251eca391477) (w 0x29064998a3f8a82 0x1482521c73b0ec1 0x221c41f4a4589e6 0x29261f381ac948f))) (q (q (w 0x292e48c853f1239 0x29361d6870b1485 0x267a527c3f504f5 0x294e4c68a518a82) (w 0x29562a2853f1311 0x14ec4d74a5794a6 0x15144c54a59931a 0x296652c853914b7)) (q (w 0xd5252ec3f306a1 0x184252fc71d07e6 0xd7c18c4a618d2a 0x15641b9815c94c7) (w 0x1566391835482bb 0x1484532c6d70ee1 0x266c2a289ca94cf 0x23642a288de94d3))))) (q (q (q (q (w 0x29b639d875e94d7 0x78c0f589d104f5 0x25342a0894e94df 0x29ce32489be94e3) (w 0x22e253ac7bd0241 0x9ea53bc8af020e 0x15244a14a7985c6 0xacc19f4a7b9266)) (q (w 0xbb42024a7d856e 0x22dc2a288bc94ff 0x298e1798a629503 0x2a0e4c481071265) (w 0x2a1638287011289 0x26a22f5c5a30bd5 0x1d8a543c943020e 0x1e5c3e14a898d2a))) (q (q (w 0x1fe442f88448f2f 0x9ea3e1c26d08da 0xec43408a8b8d72 0xc0c1944a8d8746) (w 0x12e45334a8f81fa 0xbb41fe44b98966 0x2a460f1832494cf 0x1a54549c6b90d95)) (q (w 0x2a5e3848760952b 0x1d8254cc3bd06a9 0x100a54dc70b075a 0x1e6c3fd4a9d87ce) (w 0x1c741aa47fb84da 0x2a8610b8350953f 0xf9c0da4aa387be 0x78c4ff83fc954b)))) (q (q (q (w 0xc1c1aa4aa7875a 0x2aae36e860c9553 0x1efa556c73f04f5 0x40c49a47bf9102) (w 0xca253bca770202 0x1e6c3e24aaf85fe 0x2ac6149827a8f8b 0x1d8a4bfc97f0035)) (q (w 0x26e2559c59b0d36 0x262a55ac53b0a92 0x2ad655a89970a7a 0xd4255bc3b70651) (w 0xfac13d4ab98422 0x2af6176825c9577 0x144a55fc6870ec5 0xa6413d4ac189e6))) (q (q (w 0x1dd2561c3e307b2 0x1a543654ac58e66 0x2b2638e8356958f 0x9b2565c6df0a25) (w 0x86c12d47f98ff2 0x1bac3ae4acd8cbe 0x2b46172825c959f 0x2b4e17181e304b9)) (q (w 0x2a9256ac2ed0805 0x28042914aa58b96 0x235e46b801a95af 0x2b6609781330252) (w 0x2b644b68a1d11b9 0x2b663918356943b 0x19bc12e829f0d95 0xbfc3858ab695b7)))))) (q (q (q (q (q (w 0x4c4093801a956f 0x19bc176825a95bb 0x261c56e896095bf 0x2b8e1d9840495c3) (w 0xfea572c57d0ead 0x176a573c2c5057a 0x6d40d684c30ac6 0x1d163a286fe8ac7)) (q (w 0x21d2574c0d50035 0x1ab4575c46d148e 0x2bbe39d877c95db 0x1fd4578c8810f1d) (w 0xed413d4af3801a 0x2bc442043a5874a 0xc52578c46d001a 0x22044204af585e6))) (q (q (w 0x2be62d6852095ef 0x2bee0b1858d0acd 0xcfa57ec3890651 0xee413d4aff85e6) (w 0x75c30643a7874e 0x1e663cd87989603 0x18223cdc30301bd 0x9ea581c50f0db6)) (q (w 0xcac19483e90536 0x1bfa582c2ff06b2 0x1cac3ba4b07860a 0x75c11f4b09877a) (w 0x2c36182827a9617 0x1442587c72d0ea5 0xffa588c57901da 0xe242004b1387ae)))) (q (q (q (w 0x12f434f8480962b 0x2c5e20986d10d96 0x2c6636882990d91 0x1ca437285290ef9) (w 0x1b2458c86a29637 0x2c7e3a1827a963b 0x101420183af145d 0x1e443c7800c9643)) (q (w 0x13be27786c88f1f 0x1e4618c86df0a21 0x1b2c36884990d45 0x2c960b081b09647) (w 0x1d12593c3890ead 0x12343a947458a02 0x87c58683549653 0x2cb617f83269657))) (q (q (w 0x2cac18283810dfd 0x9ea597c21f04f6 0x10744c74b31842a 0x2bce579826c9667) (w 0x9b259ac1f11659 0x1b7419f47f58fea 0x144436b8752966f 0x2106420846c9673)) (q (w 0x1d5a59dc39f04f5 0x2cfe2878b3d8dae 0xca25a0cacb0631 0x21c0c54b438536) (w 0x2d1e36c8774968b 0x1e263c587890019 0x1e2e46485790a21 0x1dfa5a4c5790bd1))))) (q (q (q (q (w 0x1a1458f4b4b87c2 0x1d042e88786963f 0x2d3e39d877e969b 0xd0a5a8c4f315f1) (w 0x10bc30b4b5385e6 0x2d5e36c875696ab 0x22143e34b59862e 0x2d6e08881b48f8f)) (q (w 0x2d7648d85ad1255 0x3ee07d815f01bd 0x285a5afc3ed0f0d 0x2d444f94b618af2) (w 0x1c043be89ab1376 0x112c26187290dca 0x14f402f8413086e 0x2d8e38a86350c6e))) (q (q (w 0x5325b2c0ed16c1 0x15245b14b678222 0x58c0c44b638a86 0x2dae076831696d3) (w 0x6e42f44b6d872a 0xe141c186fe96df 0xe16030814c8707 0x291c42c4b718222)) (q (w 0x2d7a523c5c308da 0xb1c0544b5f8e86 0x2dd636b852096e7 0x6d40d9812502d5) (w 0x2cee1d48b3a96ef 0x17a25bcc0db0a09 0x2df62be8b7b837a 0x11ec23784bd1639)))) (q (q (q (w 0x1c0c29e85490896 0x17c20987150e52 0x2d8c3a486370c6a 0x2d8e25e86d0963b) (w 0x112a5bfc5471395 0x1b942a4877d0986 0x2dfc20987291636 0x18dc31a871500be)) (q (w 0x160c3ab4635963a 0xc6436e860a9637 0x2e062c18a1696ff 0x4741a34b8381da) (w 0x12643654b858792 0xa4c0fc4b878da2 0x2e2e14984049713 0x2e36194803903f2))) (q (q (w 0x1a0c4bd8b790dfd 0x2cea5bcc68508fe 0x2e3e20183ff05be 0x1d7c1ff86a113fd) (w 0xc9a5c8c73b075a 0xa643af86f90526 0x2e560f88a2e9727 0x2e5e19383ff171a)) (q (w 0xbfc59680391449 0x160c2884b998dc6 0x2e7635f827a9737 0xffc14a83a104f5) (w 0xa4c1924b9f8806 0x16fc4f84ba1880a 0xeb44f48b3a9747 0xe841d7827a974b))))))) (q (q (q (q (q (q (w 0x16fc3c089468743 0x172c3c04ba78b46 0x209e44388269753 0xc9a58dc72d1635) (w 0x2eae138830103f2 0xd5a5c6cb8d064d 0x1f0a5d6c05d00be 0x18ba5d7c6a70d52)) (q (w 0x17e431e4bb18db6 0x27e62df89f89767 0x28bc5dac2e10805 0x2ee61d48bb79676) (w 0x100c20283dd0741 0x9ec1d08b129777 0x2c4e5dd82e905c2 0x2e5e51783a9172d))) (q (q (w 0xdd25dec66b1329 0x19ac4a6415382a6 0x10141748a2e977f 0x17d43174bc187fe) (w 0xaf409882249787 0x27ea5e2c35306aa 0x2f260888bc78b7e 0x19125e5c11d13f5)) (q (w 0x27da5e6c6a5086e 0x18cc1a94bcf877a 0x23aa319c3e10efe 0x2f464dd89f30b7e) (w 0x28bc5e9c2bd0805 0x28ba5eac3a91676 0x2f5e1ff840505ce 0x28bc16f809f05a1)))) (q (q (q (w 0x2f5c1d48b3b17aa 0xb460888354813f 0x2f563b086f90651 0x143c289856901c2) (w 0x2f6e174827a97b3 0xffc20283d707ba 0x2f7e10f835297bb 0x9ea5d8cbb10a49)) (q (w 0x5841c34be187ae 0x1c741f0835297c7 0x2e645748a2497cb 0x2ba617f835306a2) (w 0xbe01780310649 0x6225ccc6a50c75 0x2c6c4f64be782c2 0xd844ad83590e3a))) (q (q (w 0x2e944f289a7118a 0xe2420182bd1676 0x2cea5f4c1070756 0x28644bd8beb97a6) (w 0x28661ff8be900b6 0x2de25f4c64d1321 0x4d45e98b3b0a7e 0x9021a7c2ff069e)) (q (w 0x1514030872117d2 0x73c0fe814d06b2 0xd3e17f832b069e 0x14fc50d8583129d) (w 0xd3c4ad8bea96f3 0x27945f5434f86c2 0xd3e1ff8a19069e 0x53417f80510445))))) (q (q (q (q (w 0xba42024a198652 0x2cec180827b17d7 0x288c4f84bed93ca 0xa4c51789ff11d2) (w 0x2fb419389e5080a 0x2a1c4f28b3b12ba 0x2fbe29c89b90616 0x2cb41eb8b8b04f5)) (q (w 0x2cec1148a1917de 0x88a5f7c2c513ca 0xb141a58bf180b6 0x2fd634a875e97e7) (w 0x27a25fbc5451299 0x9ec342867f0ebe 0x2e9459684050526 0x1bfc29c850497f3))) (q (q (w 0x1a1423f868312f6 0x3dc083829304f6 0xbfc50c8b2d080a 0x2fee58d89a69433) (w 0x2cec46289ed0a7e 0x2fe450c83890756 0x2ff62df89f69433 0xf841eb834d1431)) (q (w 0x2fcc5f7836117ee 0xd36114834f058a 0x253c1a7c2ff17c9 0x28664d489ad06c2) (w 0x26f41b0834f12a1 0xd3e50c84f31372 0x9ec59d8b8b1659 0x26dc1eb83dd1433)))) (q (q (q (w 0x22ec58d89ba9717 0x2ba43b38389075a 0x2e2c1a88131028e 0xd844a882ff15d3) (w 0xd3c4dc899d12da 0x295a1a7c53f0a72 0x177c1a78b8b89e6 0xf741eb8bf8869f)) (q (w 0x4045cd88a897df 0x239c59d832901c2 0x2fbc4fb85bf11b6 0xf7c1de82ff0a7e) (w 0x27b450c4bef87ba 0x28661eb83dd17de 0x2fbe17f8be51335 0x295c4cc8b1b116d))) (q (q (w 0x1d9c1c483ad17de 0x28641a881470652 0x2f941a785450bbe 0x27ba1a7c34d05fe) (w 0x26a44f888c71636 0x257c58d89609433 0x28641b0894f1162 0xd844ad4a1993fe)) (q (w 0x3841924bef93ca 0xea42028b810526 0x2fd45c64bf393fe 0x2e4c13d83010702) (w 0x2ac25c6c405057e 0xc042028ab1857e 0x2fda5fcc329065e 0x14c3204bff86c2)))))) (q (q (q (q (q (w 0x300e1c08bf49803 0x2e5c602ca2311d1 0x27c44ae853f1352 0x101415f8bda972f) (w 0x8a45cb83010642 0xa4c5f683268643 0x27fc1f283a9080a 0xa4c19743218642)) (q (w 0x2862197c3a9080a 0x2fe41c483ad0756 0x14fc5ff8321065e 0xb8459d432197de) (w 0x2fbc1ff8403065f 0x26f2190c34f0642 0x254417f8be515d2 0x26e44ce896d06c2))) (q (q (w 0xd3429f85390642 0x4d44b68adc8643 0xeb45c683fe869b 0x27ba56ec95f069f) (w 0x8a456e8361069e 0x286a1a7c54717de 0x1bec1934add8ad2 0x38450b4ae98dce)) (q (w 0x2e5e2ef8a3c971b 0xcaa5edc6b10ef9 0x1dfa5f6c6e70df6 0x27fc603c4030586) (w 0x1e663cc800c9813 0xb8420182cd0d9d 0x30364ff8bb49817 0x301a607c3bd07fd)))) (q (q (q (w 0x22c45bc896117e6 0x253c1c483ab1676 0x2de629c89510a7e 0x28bc4b08bfd11a5) (w 0x101417483bd13fe 0x1b8c3728b7907fe 0xd8429c832112a2 0x2de62a38bef172e)) (q (w 0x1c2c516836112bd 0xd4a1a7cb79069e 0x2f725bcc3dd17a6 0xf5c5584bf39676) (w 0x1b943718b4a9823 0x239c5e389b69697 0x304e088812d026a 0xf7c4fb85bf11cd))) (q (q (w 0x27b46098359077a 0x1a044d389b71696 0x1b8c17f8b7917e6 0x151c29f85390642) (w 0x2e945ee4b4b869e 0x1b8c3858b7913d2 0xd3c5a582ff0642 0x27ec4dd43218a8e)) (q (w 0x444096813517a2 0x100c1ee8b3a869f 0x2fec4f44b4b880a 0xeac1f089ed118a) (w 0x100c5a58389075a 0xc84169853f080a 0xeac1d48a1897e7 0x10142018389075a))))) (q (q (q (q (w 0xb4c2a3853f13ca 0x2fcc5ff8bf30642 0x286635882248643 0xcaa55dc3f11575) (w 0x1dfa5f9c70f03ea 0xb241a94bfb8d4a 0x1cec1f8877f17ff 0xb141ab4c138e3a)) (q (w 0x9ec60ac2ff06b2 0x18b260bc6ed0e7e 0x1c845ef4c198bea 0x306e390835897bf) (w 0x5125a1cb430655 0x1bfa008c011001e 0xb1c0da414586fa 0xd4260ec3ef06a2))) (q (q (w 0x2aec1ac4c1f857a 0x1c741ac4c218e3a 0x2c7c3bf4c2387c2 0x309e16983fa984b) (w 0x2ed2614ca2f0805 0xec41d1827b07ba 0xc841b18941176b 0x4b45e388d09857)) (q (w 0xafc15e83510222 0x2c6c4578bbb0742 0x2c7a616c3891282 0x168c5d387850586) (w 0x44409689fb11a2 0xc1415e827a974f 0xa545d3835506a2 0x30b44a383e10806)))) (q (q (q (w 0xc8461589451282 0x14fc49a4ba786c6 0xd8c1908ba7185f 0x30c62a28932974f) (w 0x1c744a38c2d185d 0xd8c6158945174e 0xe8c13d4ba78642 0x10dc5cc4c2b8762)) (q (w 0x2e9c29c89369733 0x2f725d3c32106c6 0x2e9c19083631282 0x30b60768b9a974f) (w 0xeee13782750775 0x2d3a617c11113f5 0x1dfa619cc2b0586 0x17e431d4c358df2))) (q (q (w 0xf7460f8402986f 0x30e61ef8350983f 0x24b25cbcba7172d 0x25725d3c94306c2) (w 0x2e9c61dc36306ba 0xc845cb8547174f 0x2e5e39687728643 0x1e143c086b9163d)) (q (w 0x30fe1de8780987b 0x10842368af71051 0xbfc0968a5e95ef 0x2d7c5278c3c9883) (w 0x257a527c7190d62 0x2f725afc8eb023a 0x2faa197cb4b065e 0x1bd430c4beb8752)))))))) (q (q (q (q (q (q (q (w 0x1e02622c75d1887 0x311e58f827b07da 0x2fe437c867f0ebd 0x2fe61d683ff0652) (w 0x1e0e3c186ed0f09 0x1e165c98aad0ec1 0x2ab601b829d03f1 0x2dca503c4cd140d)) (q (w 0x1a143a34b7380ae 0x1136209844c8e8f 0x112a2fdc4170bf5 0x1054282444b8826) (w 0x10d620884348a0b 0x10ca218c4110861 0x19fc35144338822 0x31263828b2c8d47))) (q (q (w 0x1a3a625c1010ecd 0x19dc349468f8cee 0x1a4633b86908d27 0x83a512c6f31449) (w 0x724106420f8392 0xbf60e582fc841b 0x10f2210c4090841 0x102c21f443d8816)) (q (w 0x1abe33c86ae887f 0x1aaa20fc409083d 0x19e435646ab8cf2 0x17de33d85f68d5b) (w 0x7820efc1c703bd 0x4f455141e1838e 0x1be0378acc9547 0x3112566c70d16a9)))) (q (q (q (w 0xed45c94b558e0e 0x2b6e1728ada9727 0x2c5a595c7211655 0x16ec25c4b1784e6) (w 0x31162be8b6e8973 0x2eba319c71d0c65 0x1c845974baf8cf2 0x2c1660a8b04965f)) (q (w 0x2f625c8c7071721 0x71c30d4bd98e16 0x1e563ca800c8c37 0x323c6c78d0019) (w 0x1fc4136400d8f26 0x1fc63f9826c8f27 0xbf2136c7f704d9 0x201c17e47f3900a))) (q (q (w 0xbf640482fc8fef 0x11b2402c83d08d9 0x210c2364807907e 0x20f6422846c9013) (w 0x17da236c84708d9 0x21ac2fb483f90ce 0x211643285f69087 0x17da423c8690bed)) (q (w 0x222439c45f790c6 0x2196445873890c7 0x205a39cc8830e71 0x22143d54817910a) (w 0x1f9644287e48f57 0x1e4a418c8851061 0x22144024793910a 0x17de44285f6900b))))) (q (q (q (q (w 0x1f6a39cc8850e71 0x221c40647db910e 0x1e36443878c901b 0x201a3f8c8870fe1) (w 0x221c4224807910e 0x1e8644087a0908b 0x1f723dac8810f69 0x22043f447dd9102)) (q (w 0x20a644088288fd3 0x20fa41ac8811069 0x21ec3ef483f9102 0x219e43d88788fbf) (w 0x200a415c87b1055 0x21ec41b480390f6 0x3643d800c906f 0x2022136c87b04d9))) (q (q (w 0x217c3dc480990f6 0x1f5642f87d48f73 0x20e2416c85f1059 0x217c427483990be) (w 0x217642f885c909f 0x20f23cac85f0f29 0x208c410483d90be 0x1ec641187b09043)) (q (w 0x1f323f1c8230fc5 0x208c3f747cd9046 0x1e8e41187a28fdf 0x20523ddc8230f75) (w 0x208c3d448159046 0x1f5e41187d68f53 0x6a17ec82305f9 0x11dc00d482392f6)))) (q (q (q (w 0x105620a801a88ef 0x6a208c4110035 0x25e400d485f91ee 0x101e203801a90d3) (w 0x6a209c4130035 0x11c400d4417882e 0x11f623e801a88e3 0x6a435c9150035)) (q (w 0x259400d487992e6 0x22064b4801a90f7 0x6a441c9830035 0x25b400d4885930e) (w 0x22264a5801a910f 0x6a445c9750035 0x24c400d48f792e2 0x225e44b801a922b))) (q (q (w 0x120200dc8b50035 0x4c24040198032 0x5e00b84808027 0x211a240c1cd1085) (w 0x7342fb4843839a 0x21160e688448bef 0x2e4a41fc1cd107d 0x2cac1a848478e16)) (q (w 0x24c61fc8c32916b 0x183a4a5c1d716fd 0x2aac18a496583ae 0x193c4c7496983ae) (w 0xbdc17a8af292db 0x2d0c01881f892e3 0x644bf49738656 0x25d64f28013002e)))))) (q (q (q (q (q (w 0x25e6098812712fd 0x19024bdc11d0681 0x284a4c1c2190e42 0x2aae1e4898786be) (w 0xd7c595c2f3062d 0x7ac181832a96ff 0x305655d8a9e9727 0x19dc141848d0f85)) (q (w 0x1b2a619c60b0c1a 0xcaa626c65b0d62 0x49c4354c4f83d2 0x85458f4c518262) (w 0x31343bf863d0d32 0x19942fc87190d62 0x31561f2840298a7 0x2f82498cc2b1262))) (q (q (w 0x10141ff82df05ce 0x315e1ee840297c3 0xc9a498c93107fd 0x2eac1808c598072) (w 0x211c15f827b1757 0x316e5fc840507fe 0x31761928aad0315 0x317e30586d50ea5)) (q (w 0x318627b84f515e1 0x1b6c19281cf0c19 0x318e28a850f01c2 0x2bca565cacb062d) (w 0x1e02632c2030412 0x1c2c62d4c678e76 0xa7c0fc4c5b875a 0x1be419383290072)))) (q (q (q (w 0xca2634c7630ec2 0x9ea5d5c3011756 0xfea173c2e705be 0x169c5624c6b877a) (w 0x33e0678156958b 0x17a2636c2071831 0x140457d45a98b52 0x37a57dc73d0b9e)) (q (w 0x57c18185030272 0x123428a413981f2 0x31c617d834098df 0x504639c3df06a9) (w 0x143a63ac72305fe 0x169c2f44c778ad6 0x8fa63dc56b18f3 0x175c6334c7d841e))) (q (q (w 0x1c6c6334c7f8e36 0x2afe2b48abe9903 0xf461e8826507a9 0xf564b083e711a5) (w 0xf541ef83e111d9 0x320e2b585a887ab 0x1d82642c6010dc1 0xf9c6404c878e7e)) (q (w 0x15bc63c4c898bae 0x31e6103862e8adf 0x322e1e485b50eed 0xcfa646c4a10ec1) (w 0x8141a14c8f8db2 0x4c00b88849923 0x1cc0634c9393da 0xf9c2004073810e))))) (q (q (q (q (w 0x32561ef83fa810f 0x24021e1c3c30ee9 0x325e0e381cd0c16 0x19dc33e875513cd) (w 0x326e40583989933 0xd941e9826d1039 0x327e33e8752993b 0xe3c650c7310ead)) (q (w 0xaac15787729947 0x1034204850e994b 0xaac1578776994f 0x32ae34e8a6c9953) (w 0x29b434e89ff1901 0xaa46478ca4995b 0x1e4c3fe4c8f8556 0xac3074caf85b2))) (q (q (w 0x135c40288489963 0x32d614186929967 0xac20f8799105d 0xfcc6334cb78812) (w 0x32ee3588aee9973 0x32b64b0895b1959 0x30f265ec67b0c15 0x32fe1f083fd0752)) (q (w 0x330615582a90689 0x327a661c2ab067d 0x71c1214c9f8cee 0xa043ad4cc58392) (w 0x1a2420d8b02998f 0x3326026862e9607 0x332e15782a91831 0xcb2666c6b113bd)))) (q (q (q (w 0x17d43054ccf875a 0xeb41d588c899a3 0x1c2c1d68aae99a7 0x33260258cc899ab) (w 0xf4a66bc485083d 0x1ac43684cd986e2 0x33760ad81aa99b7 0x2cb2658c1d91961)) (q (w 0x222266fc70b075a 0x174c00980170032 0x29b4656855d0942 0x256c38583ad1486) (w 0x183a250c95f12c2 0x21ca656c48b0922 0x338633b8cb50ff6 0x338e33e86790ee1))) (q (q (w 0x33964f38a4d13d5 0x1e0a673c4910c11 0x110c31d4ce98d62 0x33b6358865919d7) (w 0x117a677c5d711a5 0x12b43b84cf189d6 0x32f2679c5b10bda 0x33bc4b04cbd8cee)) (q (w 0x33d601e841099df 0x337267bc5f50dc1 0x1a740fc4cdd855a 0x33ee014824299f3) (w 0x4c00c801710f1 0x331e1418cc699fb 0xd6267fc5b513ed 0xef43ba4d018e46))))))) (q (q (q (q (q (q (w 0x341617788a69a07 0x32aa683c7350ee5 0x27f2655c70b076a 0x1002684c4850912) (w 0xf9c61e8d0b85d2 0x20f443886909a1b 0x1ab2688c28d1a1f 0x4c43c4d1390fe)) (q (w 0x1964358863c9a2b 0x1ad410f863c9a2f 0x32fc1748c3c9a33 0x221a65fc71d07c2) (w 0x26dc00c8013002e 0x34761ee83fc9a37 0x1e0268fc49b0315 0x348639d8cab1576))) (q (q (w 0x156a691c1fd0485 0x13d42874d2582e6 0x34a64ff8c3c9a4f 0xba417089ff1849) (w 0xeac0858aae984b 0x21f4356410b8e22 0x34b617784009a57 0x34be32c86b1170d)) (q (w 0x25d2698c6b1184a 0x2eaa699c4db09c6 0x1cfc3af4d3586fa 0x143c30287529a6f) (w 0x34ee2da85e89a73 0x30f269ec01719e9 0x169c41e4d3f87ea 0x13d463b4d418b62)))) (q (q (q (w 0x27b400c8c9298ef 0x274400b8d149927 0x26b42eb88da9a2b 0x266c2eb88d89a87) (w 0x351e2eb88e09a8b 0x2cea6a4c4c50f0d 0x2f5c04f8b8f059a 0x2f5e26985ee813f)) (q (w 0x352e17482e104f5 0x27b2691cd2306ad 0x353634086850efa 0xff26a7ccab13fd) (w 0x15dc4af4d519a96 0x318c1c48b3e9aa7 0x3556397875298c7 0x190431d82c90445))) (q (q (w 0x17ee34185fa9aaf 0x29b262ccc590651 0x1cb43b84c8d991a 0x356e045818a9ab3) (w 0x285634d85951429 0xc9a6a8cbab1aa1 0x1bcc3af8c5919f2 0x1cac5934cf98dda)) (q (w 0x357e65389669abb 0x1a44210882d10e1 0x1444146802b1ac3 0x1a2420d89fc9ac7) (w 0x359e11382569acb 0x35a625684a90c55 0x18ea6b5c21106a5 0x33b26b6c6b10cb2))))) (q (q (q (q (w 0x18d431e4ced8e36 0x18d638987690c76 0x17426185310895 0x35be2d788ce8a63) (w 0x245a6b8c1070651 0xeb41944d7380f6 0x343e081209aeb 0x35e6036886a9aef)) (q (w 0xafc4238c0304f5 0x1c1c49283ad080a 0x27fc1d48ba09807 0x2fe63858bf89743) (w 0x1d726bdc71d169d 0x35fe3838d7d8d2a 0x24c61f0871d1261 0x24945dacbb517b9))) (q (q (w 0x316c60183fe9b03 0x246a601c925075a 0x3b44938537142e 0x22b4601890f06be) (w 0x360448885690b26 0x101415f87848a6f 0x243c38583ad07fe 0x14dc2a3892706be)) (q (w 0x292c6c08911124a 0x307c5cf45378bbe 0x2ee4487478587c2 0x2494096891106be) (w 0x243c5c188ac973f 0x2f741978c1f0742 0x2edc5e04bb9924a 0x27e448788cf17d6)))) (q (q (q (w 0x24945dc891106be 0x1c643588c24976f 0x151c1af89269773 0xde45e289111807) (w 0xf6c1ff8b3b121e 0x24945dc82e11a96 0x249c1af89109b07 0x243c6c187130e3a)) (q (w 0x352c1ed83ff1676 0x243a6c1c92505c2 0xf9459d89111806 0x360c201840507c2) (w 0x2e7c5e04c03924a 0x2edc0888bc7119e 0x14e452589271236 0x2494601892b0a8e))) (q (q (w 0x14de29b89290bbe 0x30025cfc5391235 0x1a5c3694bb780a2 0x300e2be8a1a9803) (w 0x15f42f44d83872a 0xff43628a6c9b0b 0x361e5a786b91856 0x17a26c4c5b51889)) (q (w 0x35bc48d4d8b8aee 0xb2431b82249b1b 0x2ed44944d8f80be 0x364e07f818a9b23) (w 0x3604494408d811a 0x148c19a87749b03 0x1d7a19ac4f30e5a 0x2c841d983ff1586)))))) (q (q (q (q (q (w 0x4742d785229587 0xebc60483a09b2b 0x365e181886a9813 0x36665f589ff07fd) (w 0x246c6cdc5af13f5 0x4940948d9d919e 0x4cc6ce4d9f8222 0x36326cec1110256)) (q (w 0x2a726c6c1250252 0x233c4928b3b05c2 0x24745ae891b0b5e 0xf9c1ff853b0a6e) (w 0x24745ae85af119e 0x368629d891b0a6e 0x185a69cc72d1a71 0x36844fd4da397da))) (q (q (w 0x150448c814d0222 0x368603b853b1236 0x22b438583b717a9 0x15a42bb85791252) (w 0x14dc48e85411232 0x1b46ce814c97ab 0x1e2441284209b3b 0x1ec5bd88909b4b)) (q (w 0x369e4fd8111029a 0x6d403d8a070f05 0x36344ff88cf029a 0x369c2d18b5d0b5e) (w 0x1c3c6258b43115a 0x36744358303124a 0x150448c853b1236 0x281c3c34da7923a)))) (q (q (q (w 0x6d437186e51b53 0x5341f3807b12e6 0x2d742d78d8d119e 0x3636181891b0b46) (w 0x10744fa872f15e1 0xccc6b28c630dc2 0x19242fa89fb023e 0x115c6ab433389e6)) (q (w 0x367c0a64af188ba 0x24a4199892115e2 0x23bc37186e70e16 0x247c06489231226) (w 0x21ac4888da71b1a 0x246c5ea8d9d1b42 0x150448c8549124e 0xcce29b891d0a76))) (q (q (w 0xccc1958b4303f1 0x367443583031b4e 0x24742a0891917aa 0x22b2199cda10a6e) (w 0xd62578cc4b16f6 0x224457886e3179e 0x24a44958b5d00f6 0x49c66a8c23029a)) (q (w 0x367443583030666 0x247429d85411232 0xcce5ea8da10a6e 0x3840808b611159) (w 0x246429b891d0666 0xcce29d891b0a82 0x15c1638a190f0d 0x297c52e81b50df2))))) (q (q (q (q (w 0xf5438e88cf025a 0x168c2d68b5d0b5e 0x244429d891b123a 0xb1c39082249433) (w 0x15045c6891894bb 0x17a2578c53b1236 0x2d761ef88cf0376 0x22b25b0c72106aa)) (q (w 0x286c07689290766 0x30541c4892b142e 0x2494112826f15ce 0x2f564358307121e) (w 0x2d845ea8b5d06a1 0x534183807b1122 0x2bc46ce8c5110d6 0x150448c853b1236))) (q (q (w 0x534088852296bb 0x13cc5788b5d00ee 0x14ec48d85411232 0x2866488891d1432) (w 0x244450c85771b21 0x249c199890f06be 0x24942a085491232 0x1dd2199c537123a)) (q (w 0x1be46d445378e6a 0xcce19989169433 0xfea578c7110651 0xe2450d4b5d875e) (w 0x1a640f8861296c3 0x363629481b497ab 0x2d826c8c7150e51 0x2f3c1fd4b618afa)))) (q (q (q (w 0x18ec58e863c979f 0x36762fc8612963b 0x532330c6610e51 0x2ffa6cfc0ff00e2) (w 0x30d45f24bff859a 0x89261ac21f0d7e 0x16645214da180b6 0x12e425d4da78766)) (q (w 0x1e0c16183a08977 0x36a659083e707fe 0x8926d5ca4d1251 0x30445964dad857a) (w 0x36be27386d29823 0x15562a785550a21 0x36c60e481cb067d 0x10141ff837f1561))) (q (q (w 0x36d639686e09b67 0x33d2653c577194d 0x36de19283290606 0x6d26dcc6b90f05) (w 0xb3e1f28783059e 0x287a6ddc5af16dd 0x18ea50fc40d0816 0x1c6435e8dbd8882)) (q (w 0x29605281b49b7f 0x2f6a6e0c1eb0649 0x1c7c6754bdb8e32 0x370e124863c99d7) (w 0x37161bd83ab02d5 0x258a6e3c5691abd 0x371e6e38dc98a82 0x1d826e5c3b30ec5))))))))) (q (q (q (q (q (q (q (q (w 0xf9c63383b30dc6 0x22cc46a85a30e76 0x287c2908981130a 0x25ac6538af90af2) (w 0x258c2a2853b12de 0x102c6e489671abe 0xbb457148b3881a 0x329e1768a9c943f)) (q (w 0x357e38383b30ec1 0x22ce4a48dc71165 0x1e0a4a4cdb30649 0x1d7a6d9c6b70bb2) (w 0x1c1c39d8dc78762 0x1e40a64dc98d42 0x373e38283289b9b 0x1b82330c7030cc1))) (q (q (w 0xef42014dd185e6 0x4fe09f85329ba7 0x1ca437386b10c69 0x184231ac7150cae) (w 0x1ac12d4dd5884e 0x376651783fa9baf 0x10026edc395062d 0xbb46eb4ddd8d8a)) (q (w 0x3786083814c9bbf 0x376a6f1c06b0299 0x1b4a6edc2f306be 0xeb453f4de585da) (w 0xc0c28180de9bcf 0x352a6f4c12901ee 0xb142014deb8e7e 0x37be16e82551bdb)))) (q (q (q (w 0x1b3a69bc6951a6d 0xbac2024df1857e 0x2fd63838bf49be7 0x159a6d3c7091b4d) (w 0x190a2b3c5c50e82 0x1b426fac71f0886 0x1ed44074df789b6 0x37ee1e48a1c9bf3)) (q (w 0x143a6fec1010311 0x14944b54dff8aee 0x10342058111026a 0x3840a64e019166) (w 0x35f2702c5131c07 0x1e026bec7070e76 0x381e1f98a5f0df2 0x168c2d7871d11aa))) (q (q (w 0x102c57c8521130a 0x25bc4b588b3081a 0x38044b185450a76 0x2b7e03f8ade91ab) (w 0xd5a700c3e106a1 0x1c3c1954e098432 0x3dc1954e0b85fe 0xd0a706c70f03d6)) (q (w 0x644404e0f941e 0x38464d380170026 0x384e0f58301064d 0x96a53cc2db14f1) (w 0xd4a16ec21505ba 0x13cc2924e158e42 0x386638c863a9c2f 0x18f431f871f0895))))) (q (q (q (q (w 0x12442a7846c9c37 0x2c1e3908b069c3b 0x387e35887190c85 0x38861e083c70f85) (w 0x962711c03d03ed 0xe94191825d057a 0x39c07787989c4b 0x2cfe2bb8b3e9c4f)) (q (w 0x3f627f80fd0f35 0x136626c84e1002d 0x9ea270cabb1af5 0x1e6470e479b86ee) (w 0x1d5c18b87550052 0x4b40534d7b862a 0x1565b9835100aa 0x2b92053c971062d))) (q (q (w 0xe4c3ab4971872a 0x53403d854a95cb 0xbdc0168d769c53 0x143418b831d05e6) (w 0x47c64881de9aef 0x1fe43fa87950fba 0xc54144875a9c57 0x1be45bc4e2d8726)) (q (w 0xf841ff83a11812 0x13c2924c098e3a 0x10fa717c11f0686 0xc0c42f4e318952) (w 0x1d45c9885e9c67 0x10dc2934b9380d6 0x38de0828bf29c6b 0x146a71cc3dd1ad5)))) (q (q (q (w 0x41c194838915ba 0x4346274add8e22 0x241c197410d8e22 0x242c4838bb4989f) (w 0x38f637480de9c77 0x217e07b810510bd 0x21da5d9c21f1765 0x1cb44864877906a)) (q (w 0x39062bc8b6e9c7f 0x148a5b7c5b516dd 0x1a544854a6594ca 0x390e343872d192e) (w 0xcaa722c5f919d9 0x7241a14e478dfa 0x1fc7124e498396 0x184c47c8bed15d2))) (q (q (w 0x7ac38589070d2a 0x151447c4bed9202 0x392e2a488f89c4b 0x10141ff8847145d) (w 0x2d3a726c3ad120e 0x39463588e4f8e32 0x2fb2729c7a300c9 0x35425f6c6470c92)) (q (w 0xeb41fe8bf505da 0x353c6a8c70b120e 0x3956486873b120e 0x217c13d83010651) (w 0x1fc03782dd15a6 0x1be32d82ed120e 0x1dd43958e430ebd 0x393446685b50792)))))) (q (q (q (q (q (w 0x313c479870b075a 0x390e71288ff1caa 0x241c6a88deb07f9 0x1bc4774d51875a) (w 0x35441de8db106c2 0x242438583ad11f2 0x1be62788f31c96 0x23bc0378bed1205)) (q (w 0x242462788f306c2 0xef46d88e431c96 0x1be62788f31aa2 0x240a5f6c1e304a9) (w 0x19b43944d518c9a 0x390e24e84309bd7 0x39363c386f70a65 0x72c72ac4f30dc1))) (q (q (w 0x19ac47c4e57839a 0x39661d489fe8cd7 0x396e39685ad0ee1 0x1cb42a18e5711f5) (w 0x242c3948713121a 0x23f4335870500de 0x15dc50b4e5d8a7a 0x398638c87809cbf)) (q (w 0x184c30b86970861 0x217e42f8b929cc7 0x9ea5c9c53b11f1 0x95410a8b3b1c26) (w 0x184c48382ed0d32 0x19542fc870f03d6 0xc9c0178e329ccb 0x97410d82151676)))) (q (q (q (w 0x23ea719c90704aa 0x5342a080e11702 0x39240888cc500c2 0x1bc4858c4f11e6) (w 0x23e45c988fd11de 0x23bc3278c4b1156 0x1bec3738e5d1212 0x2332733c5f91202)) (q (w 0x241c724811d1852 0x38cc0f18c4f11e6 0x399c373865b05da 0x36c2719cb9311fa) (w 0x313c47982ed1ba6 0x23ec5c088aa9ba7 0x242c07081070202 0x1c6471f4e6780de))) (q (q (w 0x1b447d8d571cae 0x399c0a684570a82 0x72c0e483430222 0x313c479806f1216) (w 0x19647198b9311fa 0x1b2a6e9cdd311f2 0x1ac45914e338d6a 0x27e46ec88cc9c7f)) (q (w 0xb7459d8e3f121a 0x242c48382ed1cca 0x2b4c5c988fd00de 0x23bc47c865f00fe) (w 0x313c4798dd306c2 0x384a6e9ce5d1212 0x217a709c70f073e 0x199412e870f00d6))))) (q (q (q (q (w 0x241c0f58e1314f2 0x444733814c90bf 0x2e4e5c988fc9ccb 0x392466280611cca) (w 0x193462788f306c2 0x374c481885f11de 0x2cea42fce5d1212 0x30366cc8beb181a)) (q (w 0x201c39784f50dc1 0x14d447d843d1066 0x23d400481cb0a3a 0x242c64b8689120a) (w 0x18bc31684b100de 0x217c4808649039a 0x39744848dd31206 0x2bac35740098392))) (q (q (w 0x23d4131872d0e5e 0x242c64b8689120a 0x18bc31684b100de 0x217c4808649039a) (w 0x39744848dd31206 0x150447d406f8392 0x23f447c806f1cae 0x150447c40098012)) (q (w 0xf8456a406f91f6 0x217e0988de2887b 0x23ba47ac6b71bed 0x23f61768bb91aa2) (w 0x240a482cdb51219 0x1abc043862d1772 0x209c433842108c2 0x143c3058819103a)))) (q (q (q (w 0x1d3c3a6890d07a6 0x395c18a872d0712 0x1448381cb0392 0x9a413181cd038e) (w 0x1bc279800911e2 0x23f40434005919a 0xc543968389121a 0x71c48381cb1cae)) (q (w 0x14037800911e2 0xd0c08e88cd1b62 0x23c4725890906be 0x160e581c90012) (w 0x4440968d9b1199 0x30b460488aa84c7 0x23c403784f3120e 0x241400288f30012))) (q (q (w 0x1bc27981cd0396 0x1be1d983fe800b 0x1fc0e6c2630299 0x1fc2a5426391f2) (w 0xd0c0888269829a 0x72413188f306be 0x147400488f10396 0x98e47f89090a0e)) (q (w 0x5340308c270479 0x36c41a183bd0222 0xe240e381cb0392 0x17e422d861090cf) (w 0x23e448187070d2a 0x191c327864d1202 0x71c0e480610486 0x73400488f106c6))))))) (q (q (q (q (q (q (w 0xd8c18a886711e6 0x71c0e5826311de 0x2447880051216 0x17b20e6c8ff1212) (w 0x38940e64263837e 0x116e5da88f2839b 0x241c0e680e114c6 0x23c4002890b038e)) (q (w 0x20420e6c9090012 0x219e1cd84211056 0x1c0438b866b0e51 0x23be002890b039a) (w 0x22aa335c66b0399 0x2e145b288cd1586 0x1c4c486854711fe 0x72433587290dda))) (q (q (w 0x2447889070396 0x1448581cd0e02 0x23ea0e4c8ef11e6 0xffa0e4c1c90a86) (w 0x30aa0e6c3150712 0x71c0e6466b8d72 0x36c41de800911e2 0x1471d41c78396)) (q (w 0x17a20e3c1c711e6 0x1ccc37041cb8b5a 0x12a436b8af8839b 0x1c845d948ab99e6) (w 0x71c1af845a919b 0x1448581c91212 0x1600488f1120e 0x10c2004c389157d)))) (q (q (q (w 0x145c941c7807a 0x72634e8762800b 0x2aca22dc2d315c5 0xf8454f48ef8766) (w 0x210e207884291e3 0x120241fc40f107d 0x103c2fb4481881e 0x103e20788448bef)) (q (w 0x3062422c6491785 0xbbc04348f38c92 0x1c5638a8b1c91f3 0xb7247dc7071a6d) (w 0xeac6fe42dd8cb6 0x23fe33b8e1c91fb 0x3592480c64919a1 0x1cec64649038afe))) (q (q (w 0x241e38e8d20920b 0x33e2484c7191a61 0x1c2c634490b8dc6 0xcd62d68334921b) (w 0x190a55fc7211869 0x198231fc63f0dde 0xc0c70646438e26 0x2bae3258c6c9587)) (q (w 0x2c0a484c4751211 0xfc455f4b038afe 0x2afe2bf8d0887e3 0x2c76326864f1399) (w 0x337a5c2c1d714c5 0x15d42364b9383c6 0x17d45804bb38ad6 0x2f0e00c8d3c9603))))) (q (q (q (q (w 0x2c0261acbe9122d 0x33245794c4f8c92 0xc5415583650196 0x2bfc1a1823f0632) (w 0x2bce002820705e6 0x2bcc11f82810629 0x8fa579c20705e6 0x7c18c4c699996)) (q (w 0xcc445982f315e6 0x192c636c24315e7 0x32360eb85f5040e 0x2bca64bcaeb0cf2) (w 0x192c1218aeb0cf2 0x1b82579c5f5040e 0x77418c4cc58902 0x33260028da483bb))) (q (q (w 0x21c267cc7170e51 0x12743b14d09909e 0x71e24d81c6893b 0x32e2690c66d19f1) (w 0xd9c19f4cb98e3a 0x2cdc3164d3186ca 0x34de15782ab166f 0xc44b9806b0829)) (q (w 0x1cec73049738dfa 0x33f64e88cfc9a7b 0x354634e83b50ec5 0x257c4f98c4111d5) (w 0x6841ba4d65928a 0x9620aac73702aa 0x24aa39bc06b042e 0x21642e04d998c9e)))) (q (q (q (w 0x14042994da5900e 0x15c428745018e36 0x1e646648db188da 0xbec1a14dd3800a) (w 0x2ca42874df7822e 0x1ecc0784dfd8afe 0x782706c0050f12 0x15044c64e1d84fe)) (q (w 0x23642be8d3a9c4b 0x38ee4cc88b71336 0x27b2724c1bd0bdd 0x28bc4f488c51806) (w 0x4456a838907ce 0xeb41d5810d05fe 0x5340f483250752 0x41c03a85351c4a))) (q (q (w 0x10442d0851a821b 0x94a601c47108fa 0xc0c601805b05da 0xeb4388832b0dfa) (w 0x10cc28d4e258756 0x1d1c239855f1c97 0xeb43888685181a 0x2654606455f873e)) (q (w 0x196c2af86ff0e4a 0x16bc4de455f8e22 0x16b447647258b6a 0x157a392c72511ba) (w 0xb7459d431f863e 0x375c18f86830bf6 0x14d4098805b05da 0x15042a181491c4a)))))) (q (q (q (q (q (w 0x38ea18fc107021a 0x22dc46c8c0d0372 0x157e1d583ad132a 0x1c4418f8c03024a) (w 0x4342a083ab075a 0x4ac2af431f820e 0x43418f84ff082a 0x265453c431f8a82)) (q (w 0x1bf4601805b04a6 0xc7c56181eb0656 0x43408387110292 0xeac1cf83ad0a82) (w 0x157e6f18c02863f 0x2b0c0f5832b0dfa 0xeb408681070e22 0x157a2fdc31f0756))) (q (q (w 0x1c4419586fd0606 0xeac1d6810d020e 0x13fc4b9814c8abf 0x11fc21985a10a36) (w 0x1504083871108ea 0x392a219c3ab075a 0x3f40b484730ac2 0xc7c6f040fd89fe)) (q (w 0x3f638880fc82d3 0x41c38889731805 0x168461480fc8b43 0x10cc53c816900d6) (w 0xeac18f85fb0abe 0x41c1d483ad073e 0xfea07ec541021a 0x1cb42d6810d9a06)))) (q (q (q (w 0xc7e39285e882d3 0x2b5a07ec0fd14fd 0x10ce08e85bf0792 0xca41808a790809) (w 0x3f44e281070e22 0x27fc4fc89ca8abf 0xea429a89af0806 0xe7c53c83ad1392)) (q (w 0x3f446f89c50abe 0x16845a589528b43 0x27142af839f14f2 0xea461445a181fa) (w 0x157c2d0839f14f2 0x23da07ec0fd138a 0x22a22afc12b024a 0x22322d0c88f037a))) (q (q (w 0x16862d081b90376 0x1c6432286811739 0x4c00c88968bf7 0x3832446c8a3002e) (w 0x2ea2447c117023e 0xa843cd48a387ce 0x6bc0c381890596 0x12c09141af8362)) (q (w 0x1dc2150c341067e 0x10fa165c7330b6e 0x16ec3e1479b9076 0x17a24b9c0050b6e) (w 0x2eba561c5ed090e 0x146324b4b800a 0x2ea60028c32973b 0x323c4c0050f11))))) (q (q (q (q (w 0x143c6400d800a 0x2ebe0028c608f1b 0x1e3a3ccc0050f31 0x143ca478f800a) (w 0x1fe600287f88f2b 0x1fd23fdc0050ff5 0x143c947f5800a 0x1fc600287f08f27)) (q (w 0x1f0a136c00504d9 0x1465747c3800a 0x30ce0028cb69807 0x3272630c00519c1) (w 0x147104c65800a 0x32be0028d76993b 0x35ea053c005014d 0x147134cb7800a))) (q (q (w 0x160028e2a99c3 0x35de035821704b5 0x6aa6bdc7950ff1 0x28241ab4dd78132) (w 0x26c40eb891a9bc7 0x3896670846c9c43 0x2c04305848d0d25 0x1e72713c1d70bea)) (q (w 0x1e543f04e2b8f12 0x1f2466e4e3b83be 0x33763ca878f0ff2 0x1dda725c5bb0eed) (w 0x218e37088630b5a 0x64009801711ed 0x1e642364e57938a 0x1012730c4a91cbb)))) (q (q (q (w 0x1a543694e658742 0x126c24e4e6789ce 0x12760eb83188937 0x952335c66b169d) (w 0x2b3a734c25b0062 0xa8c0c54acf8df2 0x2cc431f42a5854a 0x1bc409a83549cd7)) (q (w 0xa471d4e6d8dfa 0x2bfa737c315062e 0x32743e18b97056a 0xe4c1c6857f0ae2) (w 0x29d63c68a749ce3 0x2102739c0cb1c19 0x1ab273ac5ab0b4a 0x8445864e77855e))) (q (q (w 0x2d62586c351182a 0x382260ac58301da 0x1bec1c34e098e42 0x195c38a4e798dea) (w 0x271273dc6830d02 0x249273dce7b0a8e 0x285c4db4e7d85da 0x1a0432f8ceb1cff)) (q (w 0x88c3224e818d06 0x39f63278e7c9d07 0x19fc34084e70d91 0x1a14383875e9d0b) (w 0x15dc2884e878cfe 0x15dc3b189e89d13 0x3752745c67f0ad2 0x1a0c33f870d0ca6)))))))) (q (q (q (q (q (q (q (w 0x3a3639289f69bab 0xef41f083df13da 0x16b44fb4e8f8a3a 0x239c1f389ed1d23) (w 0x3a3c4ad835f1426 0x1c243af4e8f877a 0x112a749c67f0d0a 0xbb47114e9580a6)) (q (w 0x9cc38686130c22 0x274432386830cfe 0x1b8c31d4e979cfa 0x1b2422c84530c22) (w 0x191c73e89d1132a 0x3a66341867f0d02 0x73c0eb861513a1 0x18ec0fe8451047e))) (q (q (w 0x1a0c33f86810c7a 0x3a3c2a289c488a3 0x1b8c3af8e9b93d2 0x1a1467589b708a2) (w 0xd8c341867f0d02 0x11464f289250cb2 0x5341798111068d 0x7f410c824b12b6)) (q (w 0x269c740863d01c2 0x1d7c38485690dc6 0x197c33f86850ec6 0x26dc74d86810d06) (w 0xb4c228865f19d6 0xfe41de86830d02 0x265473d89e51d32 0x26dc7478e568497)))) (q (q (q (w 0x1146328863c868f 0x2abc39085170dfd 0x1c44341868505fe 0x91c5b883408a2f) (w 0xca449281cf05e2 0xb4c08380fd064a 0x256c1de853f0e22 0xfe412589410a2e)) (q (w 0x3a0673d89e51d32 0x3a041b080fd1249 0x279428b895b0a7e 0xfe412589411cf6) (w 0x1a041288dc28a2f 0x17c31d42518d06 0x370e34186810c7a 0x1a041108bad0c89))) (q (q (w 0xe643aa4e818d06 0x144c0e98b9b0c0e 0x3844078cfd13d2 0xc943c7870f0e16) (w 0xbec0e78021064e 0x91436c86df05f2 0x24945f7833f047e 0x11d416981fd049a)) (q (w 0x25044bb847f08f6 0x27a2010c95b0c8e 0x40438588c51702 0x14140a686ff01c2) (w 0x1124029805d136e 0x370c74080210c8a 0x1a043428015007e 0x25041de868308fe))))) (q (q (q (q (w 0x11544ca4021934e 0x1bfc06c88229d03 0x1a0c3428c590652 0x18f474086449d33) (w 0x2312740c6830d02 0x88a74dcb810202 0x9dc1988e8105da 0x92c1fc85170042)) (q (w 0x14e468d4e819cf6 0x27dc2da85bf138a 0x11fc23d84751d3b 0xf841ef89ed11ce) (w 0x1c2c4f48e8112b6 0xfe41de80211d32 0x145c12589411cf6 0x210441a843e8043))) (q (q (w 0x3a660708e9a9d03 0x1d7c19489b713d2 0x1a1401086e30e3e 0x92c4a083f90cfe) (w 0x7e2010c517134e 0xc9274dc27304a2 0x20fc2fe8e9b1d32 0x16dc3708dfd1082)) (q (w 0x18744bb867509e6 0x1cb43b984b5001e 0x112409f4e9b93ee 0xfdc2d18e9b1a36) (w 0x9e413b876913ee 0xef423f847b08ea 0x24945f7833e827f 0x112432281fd0436)))) (q (q (q (w 0x3a6e4ad86830d02 0x239c74d8bcb136d 0x27b46a683e70b46 0x269c73d83bd027e) (w 0x256c37e82f10a2e 0x27a4125894105fe 0x1a141fc86eb0ebe 0x4fe01086f30cfe)) (q (w 0x534128852f1d05 0x9dc3408105064a 0xbfc379802f0d06 0xc0c09f882307f2) (w 0x145e12589410042 0x191422ac4550895 0xc9412882230c7a 0x4fc4118517020a))) (q (q (w 0x84379830305fe 0x9dc340824b1282 0x861fc868308f6 0x265209fc361047d) (w 0x16b46a6424b8a92 0x151472b89fb0b46 0x11fc23d8475132a 0x145e2a0899484a3)) (q (w 0x14be37186f318b1 0x14bc28b8251134d 0x14ac3be83f68a2f 0x145c68d812f026a) (w 0x4140a681110a5e 0x9dc3408685005e 0x11fc23d847504f2 0x145e09a835687ef)))))) (q (q (q (q (q (w 0x19fc342870b0ebd 0x39ee29d89948a57 0x269c2c18e7f134d 0xca446280e1020e) (w 0x269a73fc6f31896 0x239a741c1071d32 0x3a661f385a31796 0x29bc19f83611249)) (q (w 0x1b843b985f50c4a 0x189613c82770e5a 0x18944f68e991a99 0xbc419284f3077a) (w 0x3a0c557895b0652 0x26dc01089db1cfe 0xfe429589e91cf6 0x29be103833e8c4b))) (q (q (w 0x14fc07e892517de 0xbc44ad8625134e 0x27947418329155e 0x27a473d89b7077a) (w 0x844ed83f90a56 0x35341f385dc8c4b 0x39fe23f847b13da 0x2d9a312c24b0c49)) (q (w 0xc940fc8251049e 0x1c4438789a71d06 0x39ec4db86250dc6 0x14ac4f483f704e6) (w 0x81c122425187f2 0x18961798a6e87ef 0x1892508c35f1421 0x4c44114a6f86ba)))) (q (q (q (w 0xd1c4f44b67824e 0x11d474985350a7e 0x38921a3c47f08f6 0x39fc5a88ac50876) (w 0x27d43718cfd0836 0x27a43af8e870a1e 0x19d43428e8f142e 0x14741de89770cfe)) (q (w 0x11ec72b8e8b09e6 0x2652712c47f08ea 0x269c7128e7f8a8a 0xbbc2774e8b868e) (w 0x19fc23d84750d02 0x346c29c853b09df 0x11fc23d84751d16 0x250401089db07f2))) (q (q (w 0x151c2774e8b84a2 0x3a2c4f244ef8a92 0x38944db44ef89de 0xd1c4d385450a76) (w 0x3a1c74e89e8868f 0x27b447383470ce6 0x18944ad83e107be 0x11ec23a872706c6)) (q (w 0x24944ed83bd08fe 0xd1c5de89e4868f 0x250401083f905da 0x2652010c4ef04a2) (w 0x1a0430886c908b2 0x2652128c6830cfe 0x346a128c2510cc6 0x15dc2f285ad0a76))))) (q (q (q (q (w 0x1b2474284cf1cae 0x11ec23a86810cc6 0x27b44ca867f08fe 0x27a434086850efe) (w 0x1b8c3868707134e 0x9464e8802104a2 0x2e921a3c7130efd 0x2504193832b1d06)) (q (w 0xb4c09f81cf03ae 0x26dc4ad820704ee 0x1b8c379871b0e3a 0x2794492864b0efe) (w 0x1a143408021068e 0xd841fb434784a2 0x11fc73d8d1a87ef 0xd521fcc47508f6))) (q (q (w 0xd4222cc3531b42 0xbe472a44ef826a 0x15043fa89a70e6a 0x1aa421d89950f1e) (w 0x74c6fb8c190c5e 0xd84103813f03b2 0x192c2fa89770cea 0xcac74189e88ce7)) (q (w 0x269a712c2ff19be 0xe245d28b1b15ba 0x38940fc803d0a5e 0x1b8c3788c4b118a) (w 0x19cc4ad82ff178a 0x8413b827305a6 0x249412885fd0c3a 0x27941fc834713da)))) (q (q (q (w 0x36841a9452f8496 0x30ca339c2ff06b2 0x283c291831909f6 0x4b447385bf13f6) (w 0x7f410483510222 0x313c480848d047e 0x27b4325802105a6 0x9440eb83f9068e)) (q (w 0x14bc4a0892506c6 0x1bac5de8728868f 0xd1c4f2871708b2 0xd1e30e802104ee) (w 0x256c103835d047d 0x14bc4a081d7068e 0x2494128864b05a6 0x2e94295425185da))) (q (q (w 0x1dfa1a3c27713d2 0x1b8c195452b8e32 0x1e643cd452f8de6 0x344e3fd8d12977b) (w 0x36862a387151cad 0x1842712c6591329 0x9cc72ac6131c46 0x1b2273dc6830cfe)) (q (w 0x1a044ca867f08a6 0x9444ed86810c7e 0x88c093835488a7 0x1bac2148dc31046) (w 0x274430986150dc6 0x7f411f81cf03ae 0x19fc13b82d308a6 0xbb449283630042))))))) (q (q (q (q (q (q (w 0x9444ed8da113ca 0x11d423d847f0d06 0x385a229c9950d02 0x370c21b822305a2) (w 0x1b8c375863d0c76 0x3a5c4e889a71cf6 0x33ac4db84531cfa 0x8413b82ed132a)) (q (w 0x276c6d089e50616 0x11ec23f868304a2 0x269a168c68108ea 0x38944ed445381ce) (w 0x1e1c4f646c984a2 0x33ae29385a30b7e 0x2aa26d0c0ff0299 0xb42411c82316ce))) (q (q (w 0x45c29142d18d92 0x18ec21b8cea9553 0x4b44db88e70d92 0x1c841ac8111026a) (w 0x8434186810d0a 0xb444a0825113b6 0x10cc29589ec8d93 0x269a5b3c6810d0a)) (q (w 0x112c5228ceb8a82 0x38646e185a3086e 0x1a0434287190f0e 0x39ee28e868308f6) (w 0x13cc2d18b5b0a49 0x15045b989a7148a 0x10dc225822305d6 0x9dc31e863b1b86)))) (q (q (q (w 0x1a0c5b388e70a3a 0x1b244ad868108f6 0x2d6e010825113b6 0x370e02e80590369) (w 0x11ec6e185450895 0x16c02b81b49cfb 0x6cc07b8dc49d0b 0x9245b9852f064e)) (q (w 0x9dc742822305d6 0x2504010847f08f6 0x1bcc37186c905a2 0x395c5a88cea8367) (w 0x10dc6e18e7d0896 0x239c28e81b30c7e 0x11d423d847f16ce 0x39ec4f6895b0d02))) (q (q (w 0x8412889db0d92 0xc8419941b396b6 0x15142ed81b28493 0x386c38c871f136e) (w 0x11fc23d86810c7a 0x6ce12889db0d06 0x18e42218b5b136d 0x11d612889db0366)) (q (w 0x88c17580a91b19 0x11d42258c75025e 0x8423d82770366 0x40407b816a8367) (w 0x6d405480c3029a 0x11ec13c82770362 0x4bc294802108fe 0x30e23d81b308aa))))) (q (q (q (q (w 0x30e06182d11281 0x26dc3648b6712b5 0x239c12889db0042 0x110c4ca40c38186) (w 0x30e12889db0186 0x28842d18dc311cd 0x84364895b148a 0x30c22489b7086e)) (q (w 0x2502010c25113b6 0x17402982d11bc2 0x8601089a70186 0x88c02d80510299) (w 0x1a04322863b049a 0x9444ed868304ee 0x250408386c90042 0x14fc4e240c385a2))) (q (q (w 0x231439687570afa 0x312c4f68389174a 0x30c37987190652 0xb444a08711020e) (w 0x30e12889db04ee 0x5ae1c48b1b1749 0x2e042b4876513d1 0x5ac19480e10a22)) (q (w 0x27b44db88c509e6 0x1bcc38c871f1896 0x19fc13b86850dc6 0xd1c74183f882d7) (w 0x1440a682d11282 0x18ec126822300b6 0x1b244a0816b0c8a 0x1a0c13b868105a2)))) (q (q (q (w 0x269c010825113b6 0x2d1c19f40218186 0x5ae09683508187 0xd120d9c2ff06a5) (w 0x182a126c8450a3e 0x532128c285051a 0x5041a842d1825e 0x192c1038b0a88ab)) (q (w 0x14be0ea824688eb 0x2ec231cce2b00c9 0x1d4a364c43b023e 0xc9a4dbc72f0ae2) (w 0x1d52510c6e30de6 0x73c18e4b5b8e5a 0x11561ef845496cf 0x17925d8c57d1189))) (q (q (w 0x75c18a4ceb8b5a 0x370e01c81f69b1b 0x286a6e2c389062d 0x2ec61c483ab1762) (w 0x1dc26f0c2f50629 0x21b270dc5b10d4e 0x18a41214e2b8f26 0xc1c09b80fa9cf7)) (q (w 0x107430640fb89fe 0x10ec422413783b2 0x8143c744ff8412 0x153c3a94e7d8fea) (w 0xfcc2ee4e838e5e 0x1a04342877f1a9a 0x27b438e847f08f6 0x5661b781588d0b)))))) (q (q (q (q (q (w 0x37f26a6c3df0805 0x842014e8589e6 0x3a2e1c483249d0f 0x2712749c5931b95) (w 0x284c47349c59cfe 0x27941af83bd07ce 0x9fc18a4e7f8496 0x27dc5d88c6a9d2f)) (q (w 0x16b41a389c50042 0x9a21a3c9c513da 0x1b543164bb18202 0x208c6cf8a269d33) (w 0x15c112872106aa 0x6d40d8835100aa 0x11ec13b83df025a 0x3754229427788fe))) (q (q (w 0x75c0e889d1000a 0x19d45bf83150052 0xbcc12589e512ee 0x208e1038df688a7) (w 0x75c0e889db000a 0x2dfc18a84530052 0x92c4f289770cea 0xf1c1e0899505e6)) (q (w 0x27b401083bd162a 0x18fa229c3471282 0x2be44ed84371c4a 0x2bfc500862503fa) (w 0x1a0413b895b08a6 0x11fc23d85df0bb6 0x27144f685ad0a3a 0x9de49283471282)))) (q (q (q (w 0x133c46281b90bd9 0x3a3c4f486cf15c6 0x1a0413b88e71d0e 0x27b42d680210cfe) (w 0x250412589e5138a 0x19bc3654277868e 0x1a0413b8453932a 0x249213bc0210cfe)) (q (w 0xd1c4a0836308a6 0x2794010867f0d02 0x1a1213bc2770496 0x1da44e2851d0bbe) (w 0x38d42fd434784ee 0x9e413981fd067a 0x15ec5eb42738d06 0x81c13989da84f3))) (q (q (w 0x4747078a0f0682 0x239a139c9c50b5e 0x845f78273153a 0x92c13b834712b6) (w 0x9ce0108a9c8497 0x239c229c11d1b35 0x249407e89a704e6 0x27142ef89410496)) (q (w 0x92e1a3895b04ee 0x1e0a139c11f0f1d 0x11ec3408a9d0bba 0x27142ef802108fe) (w 0x256c13b851d1cfe 0x1b22010c24b068e 0xae4316420b8416 0x8ac18a424b8562))))) (q (q (q (q (w 0x343e0427795fe 0xcc21843478542 0x841fc447b8a6a 0xfe62bb87568043) (w 0x11fe0eb85f518d9 0x176e1de81fd15fd 0x298a33ac0ef0f1d 0xd7c5a9467f839e)) (q (w 0x11402782448d03 0x1347394683887e 0x13cc4fd85210d0b 0x76412348c591aa) (w 0x172c65c48e7803e 0x25062578524924b 0x349a4adccc90a1d 0x20bc23684210a9e))) (q (q (w 0x9140208e1692ef 0x143a104c2090876 0x1b824cac41b19ce 0x269e33e826b0fe6) (w 0x306442284b10d5d 0x21fc65a89010456 0x36c24e2cccb10e6 0x2d2a4e8c82f0842)) (q (w 0x276e60c823f03a6 0x14844f2c4b11ab1 0x21542c249e98b76 0x1c6457749ed9012) (w 0x1c8465d4a278d62 0x2fbe233858497af 0x1dca4d3c67b134d 0x11b473b89950daa)))) (q (q (q (w 0x26544034c6d90fe 0x1ab41ba88750dba 0x1fec0ab8d070e6a 0x1d5a4cacc6d0f9a) (w 0x32ee2b88c6d8e5e 0x1d524cac9951b49 0x106c2874ce78d16 0x39726cfc46d1b37)) (q (w 0x81c5758df70cf2 0x232c61188b09b63 0x278460d89609bab 0x1c2c1d683d51486) (w 0x38d61b687f69c4b 0x39fe39083df06b1 0x58c27484d9140d 0x2a940d885f10f06))) (q (q (w 0x23aa26cc0210b96 0x13a64ef895f1cfe 0x90c12382a9041d 0x232c1d58a249cff) (w 0x2012743cbe506a6 0x4447124e8f895e 0x12bc2dd85bd0a4a 0x3a6e02782429c4b)) (q (w 0x243274ec81907a5 0xf9c69e4e9f875a 0x32741288ce69a7b 0x9843fb4ea18b6e) (w 0x1cac3b84ea383c2 0x1cc43aa4ea58eca 0x91412f820e9d4f 0x3aa673f8e1d03c2)))))))))) (q (q (q (w 0x23aa755c3ad0809 0x39fa756c95f1872 0x12c42368eaf8fde 0x232a758c6790c52) (w 0x2a246bf83b70e76 0x1f9c3f08ea89d67 0x90a75ac78d0f2a 0x1f8410383f71c3a)) (q (w 0x258275bc795177a 0x91275cc95f149a 0x1e0a75dc2431c3a 0x1c2c53684010d8a) (w 0x23844eb89d507ce 0xae41e94ebd99a6 0x3b060118cc89d7f 0x251449c8925128d))) (q (w 0x2042761c92d11a2 0xa04408c39b04da 0x338c25887c29d8b 0x1fda763c40b1ab2) (w 0xebc61e4ec98f2a 0x3a142364ecb9a1a 0x3b362db85bb0e5a 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,9683563503006389360226722564636575695824484450308),(4,139095536541757),(6,1805979735667294212),(8,963870386419851397),(9,1053962173398220933),(11,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(16,235),(23,103366240837765),(42,927845989125062799),(55,16980099229),(57,7674750854955835465861),(67,140200350449823),(70,990895283725639813),(79,128655008456849),(82,8191286718315256602774),(83,17613609731753707957505723450309787652),(97,4685896367175817945126),(103,10404368998033204142103),(125,959367336615452819),(126,123159597981865),(132,846776247090651269),(133,117110270763165),(134,846773495492722782),(155,3837377684775725506565),(156,968373436358566035),(159,36573843213834234657816612),(162,74357940935336641697374386),(169,36874525164759746403885085),(170,27505276271261526756876303),(172,10404369016175280226331),(174,1270082716897075218),(180,6936768475076586381399),(181,104465886920863),(215,579423041885830131666939723924),(217,1107989974220185766),(227,995412079304810661),(228,139102986404013),(229,572010485164728352),(230,572011034853392434),(238,3726494533608875917317),(239,10773348923201055662084),(240,10773348927599370608644),(260,257522661221330479463602135047),(261,468430991934283783),(262,10847144907794660253702),(263,10847144912193109417990),(292,15100870713),(293,468430992672546863),(294,2454426608218827128124894301577254),(296,468429893160902701),(305,87046238103985947683291152),(308,74961665921338910543364244),(310,1806001728584532012),(313,119989097627488584571437060),(315,153522700824964436900501135401),(316,563003284902903825),(336,688320656035441644330211852306),(338,1067474069576982676),(357,69826371084375),(359,1148539962515513494),(360,118208171507848),(366,127005338443912),(371,128655344148625),(382,15089697890763104739346),(399,9371909846632638414880),(400,15099961385),(402,103366241058964),(407,15704973493),(409,11274756136),(410,38388006895679902000291895),(419,14290539747243178506192709895837499396),(422,100615448461398),(423,9372080997165997981781),(424,104465886920854),(428,1107989974220185750),(449,9076897086833086128283),(450,10067542025),(464,128655545450653),(466,1139539361270243502),(467,1139539361270186141),(477,1135011022027219100),(481,572024229194063903),(488,1432213954964668446),(490,105011816611870),(504,140203236188335),(507,36573843430010865532084232),(508,563017030140862524),(515,80273342496835),(519,216060880781411),(520,108311694327940),(521,109411205955716),(522,116008275722372),(523,124804368744580),(527,1459212463857246212),(528,1459221259950268420),(536,954875284611965060),(537,69824827285535),(538,1103494072113733764),(542,17114259625),(543,1468229558850871302),(549,963883583378350214),(550,1035941177416278150),(552,9076870067985376362662),(553,436896998315450399),(554,118209782268063),(556,74357424264358147099312296),(557,16979828785),(566,15053020595190753755202),(568,112709740839044),(570,31133566349611409837785129),(571,113809252466820),(573,968386083494076553),(574,120406322233476),(575,2150192940648814773646997491884070),(576,224307217989731),(589,139101979844796),(590,3726494533608876089364),(592,7932919706341547671606),(604,69824827482127),(605,38387453479846891496267846),(620,631417430230369983511210991766),(624,9408979019155184738476),(628,76169005032684441536217118),(631,118210252169382),(639,4464575992130506661895),(640,9408839397120100843670),(642,981902380739747986),(651,1108003718115508390),(661,1148555359906750654),(663,31434137584033785293373445),(664,122608969900183),(667,69825297104955),(682,52232909922324),(684,968378385771675798),(687,1008893737839919200),(689,628941247698974383220349649038),(691,9408852908469007302810),(695,572010485097168925),(720,711654512695975969),(724,436899747496984607),(749,860279341807231029),(757,1004356049392238624),(763,213861857525859),(765,77077544414117043620905126),(778,1062977070777794724),(781,11601851321933478112127283614826985679610540244996),(786,3800308533151081603113),(793,9408965505607322230962),(794,17114800359),(796,2435051291319650533380),(799,1071984270166769830),(801,17114800357),(816,16712122597),(821,9408979023553231306941),(825,74357424264358147300638888),(826,119989023840511190087385094),(831,743160462661034004),(832,544965795038674966),(833,807168341448865030436876058665),(834,21460868502579972841578500),(839,1639378441399468108),(840,1639370194458083372),(841,1639378441399271468),(849,1135037413527748780),(853,1648386740300070990),(854,1648378493358686254),(855,1648386740299874350),(868,3837386685925653004295),(906,9187550532977523703905),(914,1144031963700273247),(923,1044935730206638215),(924,14352134411077055889466),(930,74357940935341591244529842),(931,1144052860663316666),(945,139104060407996),(947,1098977826827378836),(961,140203706269886),(962,1148546560122134678),(964,1751936540138848260),(965,76168082578372321199407124),(966,1769950938648330244),(967,1787965337157812228),(968,3394583746320766631956),(969,1751958533056086060),(970,1823994134176776196),(971,3318039),(972,1842008532686258180),(973,1837524728295251974),(976,3252489),(977,3350793),(980,3350797),(981,3186959),(984,3350799),(986,3252501),(988,3318037),(989,3350805),(991,3252503),(993,262470492037476332793191841836),(994,3350807),(995,3186971),(998,3350811),(1002,3318049),(1003,3350817),(1005,3219749),(1006,3252517),(1007,3285285),(1009,3350821),(1010,3186983),(1012,3252519),(1013,3285287),(1015,3350823),(1016,1769972931565568044),(1017,14757656497436332810258),(1018,1783483730447679532),(1019,14905230450026009223186),(1020,1819512527466643500),(1021,1842030525603495980),(1025,3285297),(1026,14352044320389790793794),(1027,14499618272979467206722),(1028,14794766178158820032578),(1030,3219773),(1032,37480611392548597035008028),(1034,3350845),(1035,3187007),(1040,3350847),(1041,3800421123141765767187),(1043,3219781),(1044,3252549),(1045,3285317),(1046,3318085),(1048,3187015),(1050,3252551),(1051,3285319),(1052,3318087),(1054,14942340130748496445506),(1055,218259904036963),(1056,14610298737421724516418),(1057,222108194734179),(1058,544992186539229222),(1059,139100369068205),(1063,3318097),(1070,3318111),(1071,100616656552071),(1073,544472392338743929706584993514618278592562),(1074,15053110685878018850874),(1075,2515266401832800706736031281676292),(1076,80273342496875),(1077,756685010740740136),(1083,3006791),(1084,1026900988382969956),(1085,109960961769604),(1088,954843394345042004),(1089,1134987379439861884),(1090,1143994578694602878),(1091,963850593599782998),(1092,819735405523927094),(1093,1035908187637710950),(1094,981897982155816976),(1095,215421516141055859897210675204),(1099,657604719426961424),(1105,1148555360443572383),(1109,4685909891720273322016),(1113,1491011),(1114,8634116662475879710870),(1122,28412966877247168575610884),(1126,8781695141208258961583),(1130,67),(1131,711649014467035166),(1139,31435797804511218035236869),(1143,16980222109),(1144,140200014921878),(1145,544996034964398118),(1146,1148545462221480112),(1147,1008886589873487968),(1148,140200350310545),(1149,139103590383803),(1150,120958427046042),(1151,15053034108739421585474),(1152,544994935452770340),(1153,68726255427661),(1154,1148557009576632508),(1155,9408979016955356176565),(1156,140203236368585),(1157,9335165015761937146024),(1158,9335079442970970595496),(1162,810728206269186100),(1170,1148557008301383839),(1176,140204713001143),(1184,427889798859579414),(1188,1053945679045681300),(1189,32644834507256671550906388),(1197,2028468767025094827514121668313092),(1202,3984965149812410720297),(1204,31435797858561011640344617),(1206,1026930674324283433),(1208,563017030140600349),(1209,2576128491667288936085707345477676),(1210,1117012568181407864),(1211,8275485591804860788177345702281220),(1212,1116993323036344440),(1213,3210012722792375926815),(1215,1116972980930379896),(1217,8560329705973257527465),(1219,4464503913093844607007),(1226,23975452445174257275961319619347935481818594075458435476502908808585397108754),(1235,14757877189211370979346),(1243,68726725238869),(1250,67793183675686473214771921759121055785),(1256,67793163348704680587203968074812768260),(1261,1416238894687192871841258653671781878452264998),(1266,572025878461669447),(1268,572025877991931983),(1270,2515281263158786803703400460992540),(1274,463924093772251215),(1275,69827377741886),(1276,572025877991710751),(1277,51682885672982),(1278,563009333223923780),(1279,140203437580460),(1280,69825297276990),(1281,572025878662799391),(1282,855787294636171401),(1283,131401304367238),(1284,1071984270166614182),(1285,140203706269907),(1286,4685896367175817945110),(1287,51682885394454),(1288,544969643463712790),(1289,3210012722792375951391),(1290,140204712829133),(1291,50583374045204),(1292,631423777164660390964994629766),(1293,69827377725500),(1294,83021986971678),(1295,16979927197),(1296,135802303979684),(1297,572004987136565279),(1298,135802303979668),(1299,140204712976606),(1300,1067452076055625780),(1301,1067469668241670228),(1302,134702322122872),(1303,128655679651999),(1304,495453140528439366),(1305,2039892),(1306,136352931709012),(1307,983124),(1308,2039904),(1309,16643981408),(1310,983136),(1311,110512998875188),(1312,12080283700),(1313,1148557009576755388),(1314,51682885673030),(1315,2555846082063747991168796903096350),(1316,1148505326489878670),(1317,92365419872296),(1318,140204712886453),(1319,9408893446913168605343),(1320,123158791979092),(1321,15033172052),(1322,1843284),(1323,786516),(1324,786518),(1325,15101247574),(1326,9113515823514512384134),(1327,1148518522240098454),(1328,9335151507164830122180),(1329,544965795038658580),(1330,572017632124526614),(1331,12752224425),(1332,17046683744),(1333,10603986974),(1334,1148557009576886460),(1335,463904850171043881),(1336,12214501430),(1337,8412724170455587283040),(1338,19949268407121976427069444),(1339,81919253839900),(1340,128655344148649),(1341,12080578612),(1342,252231819058339855),(1343,1540265),(1344,10469769244),(1345,109961162686516),(1346,136905640345652),(1347,1116974629257904180),(1348,139103590645948),(1349,1148549312323993772),(1350,140204713042109),(1351,1098995419684708499),(1352,846776247359185044),(1353,1148547662922252463),(1354,9408979015856314253487),(1355,1139548159443902652),(1356,1107986125593690175),(1357,139104999932085),(1358,17114202271),(1359,1148522370866495638),(1360,855784545856962695),(1361,100616656642183),(1362,1148541610709139598),(1363,77078356106875737340190885),(1364,423386199232012307),(1365,4686017978109585170463),(1366,125355601207437),(1367,1098981675453816980),(1368,1053947328648847525),(1369,139101979771037),(1370,983126),(1371,1139511323186667668),(1372,855784546259771542),(1373,1148546560659218604),(1374,127554691563656),(1375,68725181653069),(1376,47834460618772),(1377,53332622811168),(1378,69825498669118),(1379,1139541563179573424),(1380,1148518522240155798),(1381,3136252770294392332308),(1382,8560320698775009263749),(1383,139104060407987),(1384,1044930232648499336),(1385,1044934630963486856),(1386,1556649),(1387,572008835561537558),(1388,968374537145335958),(1389,1071967223843987592),(1390,64383048409795006278131837),(1391,13490266278),(1392,1143997327339405366),(1393,16979984541),(1394,563017029805056045),(1395,12617900199),(1396,124807187701924),(1397,495452590638030889),(1398,274854729019115366590001463342),(1399,1148557009711120606),(1400,959370086871089300),(1401,31133566349611409837727780),(1402,270246767659229220),(1403,262473514794756239832709087236),(1404,572010484829143110),(1405,1139531116677685405),(1406,1098977826827305021),(1407,279253966913970214),(1408,3837386693623106936873),(1409,563007134804648013),(1410,609140252437304072374379004052),(1411,75566866777478066511241399),(1412,138001528119390),(1413,31435797804513967284232230),(1414,77077654932443652016119958),(1415,69827377856604),(1416,436895898602479645),(1417,15704973469),(1418,12752126013),(1419,8781695134059420057773),(1420,130857454665901),(1421,572025877857533981),(1422,1035953266741813289),(1423,140204578291884),(1424,128654672912541),(1425,76171108339870595208839340),(1426,8191210155471250104470),(1427,103912238432348),(1428,563017029805252677),(1429,270246767659229204),(1430,1098981675453816996),(1431,4949487369053198098334472266375318),(1432,8634116660276118233255),(1433,1026930671908069381),(1434,9003042535651304448173),(1435,33249297426074484129325094),(1436,563009333223923732),(1437,128655545508014),(1438,68725651431484),(1439,563003285440069692),(1440,3136252768095167610900),(1441,1098977826827509908),(1442,8117414155483744444549),(1443,69825297104947),(1444,436900846605959197),(1445,314470321470415540720478142508),(1446,9408947493956786569375),(1447,1148557009711120574),(1448,572010484829167686),(1449,252231819259592726),(1450,9335115476717939490980),(1451,68725651243059),(1452,4612100382582213353492),(1453,69827377856572),(1454,104465417216157),(1455,9297978755151536250903),(1456,851250156950790173),(1457,1071984268556165296),(1458,436896998315434013),(1459,743126927623495700),(1460,8117553784115361456276),(1461,3136216739298148761629),(1462,4612068855185597153309),(1463,572010485164269597),(1464,9932300297),(1465,113260906021007),(1466,67626274054214),(1467,67103426624814251014062222),(1468,135252212596911),(1469,436900847075696657),(1470,563003286043729937),(1471,544968543952085012),(1472,562997787881611284),(1473,562997787881807901),(1474,4464566959640202780692),(1475,130857454641328),(1476,1026918033095172228),(1477,6443163731),(1478,81919790997589),(1479,128655612616849),(1480,1148557008905740469),(1481,1139511323186798761),(1482,8634107655826246508703),(1483,69827377872958),(1484,9076843046387409870919),(1485,562996688168656916),(1486,2150190453584585897409895756611588),(1487,123706333118504),(1488,1148546560659202196),(1489,9372062948129113825311),(1490,103915996954748),(1491,1116992775226073129),(1492,17282012711237326575327518455906025508),(1493,9003038032051945513128),(1494,1107994922022486151),(1495,262468981064678267941168398340),(1496,614085967227608361769584795798),(1497,123314344747336099095494722),(1498,16980459703),(1499,9076843046387410083975),(1500,140203437908145),(1501,128655142813853),(1502,30830486412040401280090116),(1503,136904835514422),(1504,15705014431),(1505,8634058124478226407589),(1506,74357424264358147099336872),(1507,572004987136368662),(1508,680113368560476191),(1509,423386199433338911),(1510,9076838540034976899143),(1511,846773495492747358),(1512,9372081014208897974367),(1513,12752117927),(1514,9003056068993060610221),(1515,1148557008704356535),(1516,9334899277538486009924),(1517,140204511650014),(1518,15705014455),(1519,1040435979809603759),(1520,128655478415505),(1521,75564874335441879278280861),(1522,140200014921894),(1523,8117414171977157157012),(1524,1035937873579024425),(1525,1482925),(1526,8560104498502420471974),(1527,105181121531399714988720156),(1528,819750800968704151),(1529,1031423832416747653),(1530,139105000005820),(1531,15100985398),(1532,16980025492),(1533,1148555360443285615),(1534,572025877991768095),(1535,1108016912255041711),(1536,1044961021591658672),(1537,3910970979345934680080),(1538,74959230559257430262980663),(1539,1148555360443285679),(1540,140203437514909),(1541,15839396015),(1542,17114677429),(1543,1540159),(1544,73753108933009770930413745),(1545,1148557005482770607),(1546,4612068857384821760029),(1547,76473819410093227761827990),(1548,495453140528439334),(1549,1040435979809628310),(1550,999899734335545494),(1551,12282355862),(1552,9408893420522138075286),(1553,140200014946454),(1554,1148553160883519665),(1555,12752224305),(1556,128654673019039),(1557,139103925936302),(1558,562996688168853533),(1559,83019436843093),(1560,15100969012),(1561,3099395315889445421062),(1562,1035937876733272169),(1563,9076870068535266418886),(1564,100616455315606),(1565,1116992766971650089),(1566,1148553159809417388),(1567,1148555360443547711),(1568,140200014946463),(1569,9261364533069014925476),(1570,563003286043746333),(1571,77078097852481245260644511),(1572,1121499673590669476),(1573,134152566751389),(1574,1148547662855143593),(1575,4464575992129231691817),(1576,824251100920053800),(1577,9408879935012627415209),(1578,17114202287),(1579,12282364079),(1580,1098981675319574661),(1581,1139539363887489192),(1582,68916889132202542184505492),(1583,4612172464368527310884),(1584,37480722140567033904218156),(1585,54708505492010290301804612),(1586,38085074311364760144543774),(1587,1148557009710989502),(1588,257522661737708704190003724324),(1589,12617908287),(1590,68725651497020),(1591,490942942623146004),(1592,279253966913716243),(1593,1107986125593763990),(1594,118209782390943),(1595,53332421550148),(1596,3837386691973973729321),(1597,572010485097603104),(1598,48851238468251133071095738901568192518),(1599,1148557007630352543),(1600,1148557008100319422),(1601,436899197338517535),(1602,4501496501875354673202),(1603,1139544860908814523),(1604,140204712845471),(1605,572017632325591071),(1606,32040334703961209678766121),(1607,571987942693019695),(1608,2066283061725517496327),(1609,1144034165945630846),(1610,103366375375007),(1611,3800484173536549052457),(1612,16912310332),(1613,14314948152665208881180),(1614,2576128490155799620174094440783916),(1615,8389484636),(1616,68725651243067),(1617,68725651234845),(1618,69827176046639),(1619,17114144927),(1620,69825296998447),(1621,140204712566957),(1622,468429892825489444),(1623,15453999626671632325760431472930643974),(1624,3984965149810598518789),(1625,32039854998555396720312336),(1626,1639378441399271473),(1627,1393962650317419330517230361919151664936402950),(1628,1148557008100057247),(1629,68725584339004),(1630,58830852235300),(1631,140202632208565),(1632,252231818991230998),(1633,2066283061726054572070),(1634,15053092659383337893938),(1635,68725651152941),(1636,30225949706249592599789572),(1637,468430992873758767),(1638,1148556459484610662),(1639,9335151479123860553876),(1640,486445941273698340),(1641,103915996545052),(1642,139100503318676),(1643,1459212464192790532),(1644,11732696752056516853790),(1645,1148545463832150192),(1646,79327204186965461012833467434564999974414723166814212),(1647,139100503318692),(1648,15089819494550180372486),(1649,8523702366),(1650,990891432280555627),(1651,563017030409093165),(1652,140203236507838),(1653,572010485164728400),(1654,1148544913740849353),(1655,8228216230858358964254),(1656,8560194582591139094664),(1657,572024229395554336),(1658,108312969494662),(1659,549495786166698034),(1660,136905574121655),(1661,31434137529985090864611333),(1662,1026940575633997924),(1663,572025878662856735),(1664,968378385771700374),(1665,105011884277854),(1666,139649856028688),(1667,69826370846779),(1668,2990417),(1669,12752224429),(1670,1148553159809400991),(1671,269902968788186869195566759980),(1672,269902968788186869195566759997),(1673,33551602663459632861003820),(1674,8412697195593711370340),(1675,9408947490108965724326),(1676,9076843046387410460847),(1677,981902380337037398),(1678,103366375375023),(1679,7564052382712138465420),(1680,136905573720233),(1681,4989925902355422837949898359603208),(1682,302085782737004513073710735381),(1683,50583642480708),(1684,1148553160614985900),(1685,1819515279198765102),(1686,12752224401),(1687,1148544912331448496),(1688,274752016621166630),(1689,1117012568382709880),(1690,9261364528668149719208),(1691,31435871591491361701224486),(1692,38388006931716396070641746),(1693,572010485164277791),(1694,1148557008704356511),(1695,9408947485157740609695),(1696,122408425186410819356295234),(1697,8228216247351033626654),(1698,1004420927826411550),(1699,9408866420916887519262),(1700,77078245480477032680317118),(1701,15704998065),(1702,12282364063),(1703,1148557008905429173),(1704,139102986346669),(1705,9297978721614351212598),(1706,68726725247067),(1707,609136625549358428175966994566),(1708,69827377872990),(1709,8117490733720443977873),(1710,138001393885276),(1711,1139548160047939741),(1712,4021840609817492029444),(1713,269901155104287026273338302525),(1714,9297726534876007923742),(1715,4706088535477877643381044008779910),(1716,468430992672694351),(1717,9076653868811560542377),(1718,9408947490108965724358),(1719,6198817630840223883304),(1720,1098995419684708530),(1721,92368708640808),(1722,1139544858291486868),(1723,1044935730676441223),(1724,7416347802642181816360),(1725,262463237744553761983627837444),(1726,140204712960220),(1727,139105000005852),(1728,100616589246504),(1729,572025878662783005),(1730,563003286043754525),(1731,9408979023553902756030),(1732,572025878662602781),(1733,563003286044188704),(1734,3726512549656854413353),(1735,131404995559591),(1736,136905574121703),(1737,990895282651758725),(1738,436896998114123807),(1739,6678527591384127406120),(1740,9371702663459204046949),(1741,454914145604223053),(1742,9003074085041173471396),(1743,8275485592106981585138407568949314),(1744,86321730224261),(1745,73753035317174659844440212),(1746,2555846082366163931527589801771038),(1747,140204712829085),(1748,1148546562739396765),(1749,9408830369026970452008),(1750,1035925232349929606),(1751,1062977070509400240),(1752,1148625866756142866285768114191956277628813316),(1753,140201625632927),(1754,572025878730129458),(1755,9002898420463094104198),(1756,140202632265903),(1757,436899747228540957),(1758,74357719601440902302261449),(1759,9408884439714182586569),(1760,1031427680908943508),(1761,810742502202318997),(1762,851211119455780884),(1763,1139548161054703789),(1764,140204712960173),(1765,139104060407965),(1766,92918800089233),(1767,1121499673456427156),(1768,549493036112338997),(1769,170158797759864816824706172686144343425028),(1770,6678423998696555724828),(1771,44863351597381040143491275976083636230),(1772,1053945678710276255),(1773,4612230984222426505236),(1774,131407545876668),(1775,127554691580039),(1776,270248416993779748),(1777,74357719601440899416244374),(1778,129757943038121),(1779,16980025513),(1780,118209647952019),(1781,136905708437673),(1782,11812593831),(1783,127555094257828),(1784,1071986467646464175),(1785,12617851025),(1786,8781695141207319584934),(1787,391843957598109715),(1788,2597141),(1789,5571511255235857735735),(1790,563017029335531597),(1791,563003285440184388),(1792,140200014823574),(1793,10067443733),(1794,675614716601188420),(1795,9408947485158277374102),(1796,1040432131183288470),(1797,1031424932129833108),(1798,19949194611137382822494212),(1799,3468379729814993813526),(1800,981901280825409620),(1801,125906632220841),(1802,1040435979809603750),(1803,47834460635158),(1804,9408911461862038323398),(1805,572024229798355023),(1806,10773348927599706152964),(1807,1148545463832068262),(1808,8412679160296561352741),(1809,887308094182588581),(1810,5131994378048815085822415953584182),(1811,901257829137551587253078556713),(1812,74961665921338909268279441),(1813,1643872141999194156),(1814,4612100380382988746797),(1815,3210102794784923336711),(1816,1468229559052197894),(1817,1062977070911848623),(1818,14905252968024146075666),(1819,125906229543045),(1820,1107986125593895081),(1821,247607956756593339174915981316),(1822,9039706321523815121043),(1823,631425590996300850455075225772),(1824,436900846605951005),(1825,1067469673342738564),(1826,1148544913942175945),(1827,1098994319703179412),(1828,436899746758762513),(1829,572017631654699070),(1830,631423777755100336306609701014),(1831,1148557009174192318),(1832,140204712976574),(1833,1841981044291584004),(1834,604186074354943536044875022504),(1835,1008926177124515936),(1836,1148546560659267765),(1837,572025879535558743),(1838,262470492037476332790507159556),(1839,563003285574426644),(1840,2150158271677700505475193753354244),(1841,604184865318429938479321612420),(1842,128654673035421),(1843,9335097462319765594288),(1844,1044931881915957381),(1845,589330189420618157237992784041),(1846,118211661512887),(1847,16616688734915021052845882554951286790),(1848,172884213733436579276844224387677927432245),(1849,19949194611138482535448580),(1850,119687567288493311217205314),(1851,1648378493358686257),(1852,1022421581635739802),(1853,274854124593013466932936212488),(1854,17613609726801645310645872814238875652),(1855,5963285945831437142463892603076614),(1856,262474119257666047147430658054),(1857,68726725271643),(1858,563017029469773901),(1859,470472529963214960432337895452),(1860,563003285440184340),(1861,99516809379901),(1862,76774685463631068784238654),(1863,117571947095157761389420610),(1864,572025878663061566),(1865,139104060448925),(1866,963883583378350217),(1867,2213861519564692922413),(1868,554003234286264358),(1869,31434690999862946835791879),(1870,14462814841979846115358),(1871,1139536064815734952),(1872,95044101807836033148280069631324533193782702654349367),(1873,8194816467083355486296141260275716),(1874,626471413061253009550160543838),(1875,68726724984891),(1876,3278607011270598256519489436786753319976615940),(1877,16980025520),(1878,9297906693159451541534),(1879,8295763050251379241217826500968454),(1880,10140327370247743785153733803335013936508780478470),(1881,9335083946570127753244),(1882,1159777602145984871263846645736545161048014852),(1883,90552450311710188280770736876116738880890148529160196),(1884,8117387147078643187766),(1885,5922721126019670882801484392628228),(1886,564567759975410893685535260700),(1887,11732696745459447185438),(1888,30225949706249592599814150),(1889,54406311020664021645164574),(1890,37480611392548597236351004),(1891,2576175533086661006099687254900780),(1892,163425616602537183589726994436),(1893,9408947485158747136157),(1894,1010197460063806521014512951362)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570404,get4 s2570404 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570404 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12d43f3862b1cfd 0x91c15487c30fe2 0xae47634ecf8486 0x8fa763cd5913ee) (w 0x24944cd4ed183a6 0x2662769c94d11b2 0x3b5e74f8ed58a8a 0x3b5c76cce9f1391)) (q (w 0x30c449c4edb8bfa 0x136276dcedb1dbb 0xeac62e44d987ce 0x3b745408edf8202) (w 0x15a476d8b811dc3 0x3b6e27985fd0a22 0x3b4a55bc101156d 0x3abc2404ed38a8a))) (q (q (w 0x210a757c2430c4e 0x10fc3708ee39072 0x8fa772c4670aa2 0xb41214ee783c2) (w 0x3ba676082071992 0x1b843f186271d75 0x10840688551105e 0x1342458cc915ee)) (q (w 0x2e9460f895e9dd7 0x2a22776c405075a 0x3bc64e48eef875a 0x91c1698eed1db9) (w 0x4447758eed805a 0x13cc290843913f6 0x1b8431182ca9dd7 0x3b0457b80d10aa2)))) (q (q (q (w 0x122c21c8eeb0046 0x27ec2798521009a 0x1f943f18ea89dd7 0x3bb42108825105e) (w 0x3aa6026848b0222 0x1cac76e8a9b09d1 0x45441285f70dc2 0x8c760842101a2)) (q (w 0x15a40888eeb1d52 0x13cc290804d0916 0x12c47254ea993f6 0xcf419d8ee51d02) (w 0x3b04664802d0486 0x122c02681171dd2 0x27ec27985211d52 0x27cc3768a9a9d53))) (q (q (w 0x3ae417f8c2306ae 0x251c700892c9dd7 0x20b42104eeb9dd6 0x3874779c7e11ddb) (w 0x3bd61228243005a 0x3b0c5268ed31395 0x3bd476081151aca 0x44446a8eeb03fa)) (q (w 0x3b4e026848b0ad2 0x3aac4f98a9d11d5 0x3bde1698edd1deb 0x3b04664802d048e) (w 0x3aa47698bcb022e 0x1484026848b11aa 0x10fa754c9fb09e6 0x2bdc41a802d1cf6))))) (q (q (q (q (w 0x1346ac84b11082 0x39ee4fd84f30a42 0x40447e83ab1291 0x22ba769c0211baa) (w 0x3b4c4a3892d0f0a 0x396420147858042 0x39660108a69080a 0x22bc46884d91265)) (q (w 0x136672c8939128e 0x3324016824705a6 0x39ec3c28bcb022e 0x122c2b4811111aa) (w 0x27ec2798521009a 0x1e1273dcea90ae2 0x2bdc08b84b11ab2 0x15c473d80231d82))) (q (q (w 0x44446a8ea91702 0x1444289848b0ad2 0x27ec2798521009a 0x1cfc5584e7b9db6) (w 0x2a6c755832707fe 0x2e6c4f38ea9875a 0x1c3c1788c4b1186 0x19ec49f89cf0dc2)) (q (w 0x15a476d8e7b0cfa 0x39ee01084f30a22 0x3b4e21c82030f85 0x3b6e4658ab712c1) (w 0x12c4121833d1c95 0x3b046648e81005a 0x3be602681171dd2 0x1ec275865308bd)))) (q (q (q (w 0x275c4cd88a713c2 0x276c0e98ba89df7 0x17d431486a91696 0x1ddc10183cc8d53) (w 0x1b8439a86a91832 0x1e642fa80d1022a 0x13cc5d98e811042 0x2302354c56b009a)) (q (w 0xef476f88b11836 0x1aa44fa84b11c96 0x15a427985210222 0x3b424edc5fd0af2) (w 0xcf41fd87f505a6 0x392c1de83c1078e 0x1e643c78bb30962 0x13466989db022e))) (q (q (w 0x15e42bb84f30a42 0x1bac14c8ea493b7 0xef41aa83fb116a 0x12c449e8e4b0e42) (w 0x44449686a913ea 0xecc2b484f30a42 0x15dc4a28579115e 0xb5c09f42998042)) (q (w 0xf1c19e87f503a6 0x17b472581bf0782 0x2ecc3e984a90962 0x2f2c08b87990f1e) (w 0x13446a89db0532 0x15e44fd84f30a42 0x243476f88c88533 0xf841aa46a999a6)))))) (q (q (q (q (q (w 0x232452688ca921b 0x37745a749db9dbe 0x24b45e588d107ce 0x1d8437186eb121a) (w 0x22bc39d8dcb0766 0xa644ed8945128e 0x15a408885fd083a 0x15e42bb89fb0916)) (q (w 0x12c46078e4a8533 0x303e46a852115ee 0x1ddc25886291d01 0x90c16983fb077a) (w 0x303c011802d048e 0x148402688d519a6 0xf7c35088b4981f 0x12c4468893d1d4a))) (q (q (w 0x332457b811513ea 0x1c1c290804d0222 0x91a6eec0211276 0x3774011802d08b6) (w 0x2514457892d0766 0x148446a8ef9181e 0x303e17f8c4a88b7 0x10126eacdd51d72)) (q (w 0x3324016824705a6 0x1c3c6ea81171d82 0x44446a8cd313b6 0x1484026848b0ad2) (w 0x15e42bb89fb09e6 0x357e39d8d5e9bab 0x37764a3893b115e 0xa6422d8dd5128a)))) (q (q (q (w 0x122c2b484f313f6 0xa662bc85770ad6 0x73c65e8ec10485 0x3444ac832d0676) (w 0x2adc08083b705e2 0x279c46186e10e16 0xa6433e867b127e 0x13473d85770af2)) (q (w 0x144428985210916 0xa6646a84f313f6 0x3b7c45e85831db1 0x17f450b845b8ad2) (w 0x15a42c18ef0956f 0xbfc3878c4b117a 0x2adc4df8a171bab 0x1aa255bc93912a6))) (q (q (w 0x15e42bb85690bfa 0x4543cc8bb28d53 0xf7c3bb88d10962 0xecc1ff804d077a) (w 0x1aa44a288af174e 0x144c2908ce3083a 0x2354279872713f6 0xd8455b85790aee)) (q (w 0x1ba354c2990642 0x251c4578ba707c2 0x1aa4037c9db128a 0x1c9c2b485770af2) (w 0xa641908361156e 0x305a354ca170bfa 0x8843204c178042 0x39ee76f88be9c97))))) (q (q (q (q (w 0x337c0f88c171535 0x7d403688889d4b 0xc940a680dd0a96 0x22c408088fd1896) (w 0x37628e870b1d4a 0x1c3c4648c0f12bd 0x27ec0888e7b01ba 0x334c2b485070e4e)) (q (w 0x6a06ec5770af2 0x1aa406e4c0f8262 0xa641908361156e 0x1d8458483fe81bb) (w 0xf5c1ee827a9613 0x251a73dc02106aa 0x1c1c1d98a431612 0x3744a2893b115e))) (q (q (w 0x2adc2b485770af2 0x1aa414c832106c2 0x160472e40dd942e 0x33ea14cc0eb0ae6) (w 0xa412346a9803e 0x2fc0324ab7803e 0x19f433d86e099f7 0x3b4632c8e1e9d4b)) (q (w 0x13cc5ecc3ad17b1 0x3b7c3878aae9db3 0x3bc666988c912be 0x15fc2b88eb11ab1) (w 0x15a407088d51de2 0x7c0148243009a 0x148418580dd118a 0xfea758c9fb09e6)))) (q (q (q (w 0x2d7c1928edf172a 0xcf44fb8cd31192 0xb4c76c8eb10662 0x7c0148ab70486) (w 0x14342b480e1118a 0x8418589fb01ba 0x13cc2868bd8972b 0x3ac676a89c897b3)) (q (w 0x3745ca858317b2 0x375422d4b958616 0x2e54190836112a6 0x2e5615c87f488b7) (w 0x35644fb8ca3072e 0xb543fa4bd99636 0x3b661c282469bab 0xc2c06e80e117f1))) (q (q (w 0x18a46ac89989df3 0x266277ec22b1cfe 0x90c75d8607161e 0x5342a280611dfa) (w 0x1484026850f0222 0x2e5277ec9fb09e6 0x35644fb8ca3198e 0x3bf677e89c9172b)) (q (w 0xc941c48b1b1331 0x15140308247039e 0x272277fc111029a 0x3bf477f8bd997b2) (w 0x1f9c006830b134e 0x1e3c3ca87e10f1a 0x27ec2798521009a 0x2e544cc49a791aa))))))) (q (q (q (q (q (q (w 0x13cc290804d0f1e 0x2c3c4f34b9593f6 0xcf44fb4efd8cee 0x1845ca8999048a) (w 0x27ec088814d0a8a 0x269c77e8bd91dfa 0x134739878f1df2 0x32c28785210056)) (q (w 0x38446a84f313f6 0x269e22d830b01ba 0x2e5655786e306b1 0x27ec1c483bd0222) (w 0x2fe44e48a1b13ee 0x269c190836112a6 0xc2c06e80e108b6 0x744140831c88b7))) (q (q (w 0xf0e39a83c2934f 0x2f664d38ca90fe9 0x1dd4258873308d9 0x9447604ef98eee) (w 0xc6418e82470dba 0x3be41e587f503a2 0x33225ecc3c317b2 0x45c5318eff83ae)) (q (w 0x122c4fd8521009a 0x3c0627985110a26 0x3b72781c6b50c89 0xa343494f0588b6) (w 0x75c4a5831d1e0f 0x298c0ea8f009e13 0x144c2458bd89e03 0x1343cc878f0a22)))) (q (q (q (w 0x29d44fd84f30a42 0x13cc290804d11aa 0x2f744aa4bd993f6 0xe24785ca890042) (w 0xc6418b81d71e1b 0x14442b48bd905ee 0xc72787cce309e6 0x3c3c0ea841d1e1a)) (q (w 0x13cc28885690a26 0x11b2786c8d51e02 0x90c21c86290596 0x106c0a680611cfe) (w 0x259400489688597 0x75c16580098a1e 0x2ed44aa42cb89e6 0x151445b4f0f8042))) (q (q (w 0xecc2c98f0a9e23 0x39ea789c0ed1e22 0x1a546bf8acf0dda 0x3c2c1d983b11162) (w 0xb2c7894f0b9e1e 0x3bc3c687e719c6 0x1340708ce101ce 0x27ec08884f30a42)) (q (w 0x18e2165c8d51e1a 0x3c561238f13817e 0x3c5e46a82810516 0xe6c1e087350ef1) (w 0x2ef425884b31e2e 0x23543c7880f1c62 0x75c57983150ef3 0xc5278cc2f30e92))))) (q (q (q (q (w 0x1fd404d81d11e2e 0x2ef431283c70782 0x20bc2108461090a 0x3bc3c787af19c2) (w 0xbcc75288d501ce 0xf0429b4f1b89e6 0xbcc0e8861a9e3b 0x8fc10387789e3f)) (q (w 0xc543bcc39b0502 0x3c6478e8f1f1e43 0x2f2c17981c11d4a 0x20ec3e9880f0596) (w 0x3bc0738ce10f1e 0x13446a8f0d01da 0x1d244fd84f30a42 0xbdc5ec42cb9e0a))) (q (q (w 0x144c0eb841d0632 0x2ed44a94f0d89e6 0x23547808f198042 0x3c7e0eb8f1e9e47) (w 0xbcc78e81c11e42 0x1f4c4078f191796 0x39c670878f1076 0x270c79180ed01de)) (q (w 0x23543a48f050596 0x27ec2798521009a 0x15c41c68ec68597 0xbdc18b8ed51d8f) (w 0x1444289848b0a42 0x35644f34f2189e6 0x15cc1cd4f238cf2 0x39fc3148ed31ab2)))) (q (q (q (w 0x1fd43c987e91016 0x91c17a82a9134e 0x8c18c831d0486 0x27ec290804d03aa) (w 0x13cc28885130916 0x3c8476389c89e4b 0xbdc18c831703a2 0x144c2458f2517b2)) (q (w 0x13cc29088d50a22 0x15c42ad4ec79e46 0x37f40ce84b11082 0x3ac439689f71ab2) (w 0x3bc073878f14ea 0x148402688d51d8e 0x67679189fb09e6 0x27dc1c983c70fe9))) (q (q (w 0x3b1c0e087789d8f 0x203c78e8f1f062a 0x33843c7883b0fa6 0x45c78080ed01de) (w 0x3c8c0ce8bcb05e6 0x148402682cb1e0a 0x67646a84f313f6 0x67419083631271)) (q (w 0x6e453a419d88b6 0x32c46a8b4901d6 0x38d4258883c8597 0x338c36c8b470ee2) (w 0x1fac4fa8e7e88b7 0x1de63de87c1100e 0x1fd476987e91cfd 0x6542f64f058486)))))) (q (q (q (q (q (w 0x18a465987771e43 0x12a47904f2393ea 0x1fbc4038f219df2 0xb5c7918e7f0fce) (w 0x1de409083c31e0a 0x143c63b8ca90aea 0xac0148ab70486 0x235416588c5003e)) (q (w 0x13cc290804d19c6 0x135a3bcc9fb0196 0x17940de84a9090a 0x15e45a488510a1e) (w 0x13446a8e730f32 0x27ec06584f30a42 0x20f443e8e769e47 0x81c2ba87770962))) (q (q (w 0x90c2878c77067a 0x7c0158029156e 0x235406e87791e46 0x338c279852113f6) (w 0x27d457b4779833a 0x1cd41b287749e47 0xbdc18b88671e4f 0x2c440ea81d117b2)) (q (w 0x15dc78685750a26 0x3c3667184f30a22 0xc6417b8f2517b1 0x2f6667188d51e1a) (w 0x338c2ba8f211765 0x6542428ef89e1b 0x143c2f485e51e43 0x39c6708a751e1a)))) (q (q (q (w 0x338c46a8bd901de 0x27ec2798521009a 0xe6c140823e97b3 0x12c43564f25867a) (w 0x189457f877703fe 0x3c7c18a8ec71e4a 0x1e3c43f880f1e3a 0x45c78080ef19c2)) (q (w 0x1de45888bd905e6 0x14840268ce311aa 0x1de60ce89fb09e6 0x48425887c51765) (w 0x235439a83c30ee2 0x2f25ecc04d19c6 0x1f4c1e681bf1952 0x17b43cb87bf103e))) (q (q (w 0x3be425484b30242 0x338c46a8bb31e1a 0x1efe5ec8575009a 0x38a44498cd51129) (w 0x3bc677889449e03 0x32a665482b50481 0xb5c21f86290481 0x1ddc65487f91e02)) (q (w 0x2e2654cce30bbe 0x6540d087f905ae 0x201c4198ca90796 0x338c08888d5107a) (w 0x12a42f64ca9809a 0x3bc47808ca90376 0x2f643df87c50242 0x31dc2b485750aee))))) (q (q (q (q (w 0xac01280290a1e 0x3840658e0d003e 0xd8c1b080dd0596 0x444290804d0ef2) (w 0x1c9c0ce85df13f6 0x2354279851d0a0e 0x1ac42fc8e18833b 0x249447047798ca2)) (q (w 0x1efe4aa89bf13ae 0x3a9438e82f11219 0x3bfa492c95913d6 0x2f6624588d503aa) (w 0x252c12887510d25 0x122c3cc88731992 0x148402685110a26 0x1b7418e89fb09e6))) (q (q (w 0xe6a349c3630632 0x3c1440585730ae2 0x91c4d382a90f26 0xbd434980230486) (w 0x23545ec8319063a 0x13428885130916 0xd8c4fd84f30a42 0x215441584208d27)) (q (w 0x219a415c48b0b0a 0x210a42ac48b0ae2 0x10e42fb4867907a 0x1b842108af7104a) (w 0x2f66245882b0e9e 0x91403284d5017d 0x1a8461488ec9953 0x1efc38386191486)))) (q (q (q (w 0x32a41698eb10042 0x213404d80850382 0x1eac3d187a90fae 0x189c412882f1052) (w 0x9942f98ee50842 0x15442b888550dc2 0x23542798bd908ce 0xe2424584190ad2)) (q (w 0x1ce442186e08d43 0x2bdc412882d0872 0x30b42b9838b0842 0x73c0eb81d10d42) (w 0xbdc08a8319062e 0x122c46a86930006 0x148402685110a26 0x24941b189fb09e6))) (q (q (w 0x13cc06e89fb0222 0x15144c74693833a 0x35f453446a1937e 0x1c741ad46a18d42) (w 0x1e8e1d988b08e73 0x1ea62bf85711081 0x230a3d5c2d71ba9 0x844ac89eb1812)) (q (w 0x26fc2c988be8f7f 0x26342c988b6909b 0x1a54331861490ab 0x255460488be924b) (w 0x18e41214dd58042 0x1e3c3fa87ab0552 0xe346f04ee591aa 0xdac67b820e9bc3)))))))) (q (q (q (q (q (q (q (w 0x18e473f4cf784ca 0x1cc41c787589dff 0x3c360fe8eea9e03 0x308c792cbf712a5) (w 0x11845f74f299dba 0xac415981aa97df 0xab415581aa9e57 0x375a796cf2b047e)) (q (w 0xaea6ebcf2d079e 0x18e404a8ca9032a 0x23543c6879f048a 0xaac0e281aa9e5f) (w 0x3cbc156c7ab055a 0x1e9c04287d30fea 0xb62797c8d50f1e 0x3cce26a8f318176))) (q (q (w 0xdd40ca8ca9046a 0x188c797826502aa 0x15442a986e10c4e 0x20043d38585010a) (w 0x2ef43c6879f0f1e 0x55646a804d17de 0x25415d8195017d 0x25646a82450c72)) (q (w 0x56c3708623055a 0x1f244328b9d0fea 0x2354026878f0fa6 0x3c4e7898244855b) (w 0xdd4313819b031e 0x3cbe02688d50dc2 0x64e0e281930179 0x64c0d580c10131)))) (q (q (q (w 0x1b541b9862d045a 0x1e3c3e987af1e5e 0x99446a804d177a 0x18e431382448133) (w 0x6841b880bf0dc2 0x2ef43578099032a 0x26613288d5009a 0x30613286af0c59)) (q (w 0x63e0ca818f06e9 0x2ec0d0819b06e9 0x30436a82d9031e 0x99404c822b046a) (w 0x124c2438099855a 0xc44189815508c6 0x200443f885103a2 0x215c5f78bbd0f1e))) (q (q (w 0x30606588d5009a 0x23545ce8ee5047d 0x63e347829082ab 0x2b40c740b38166) (w 0x91c31c80b30356 0x7146eb40ad91aa 0xf3c05680b38f56 0xbd4187815504be)) (q (w 0x1e3c3e987af1036 0x2b646a8bbd0f7e 0x2bc3d583650355 0x189c31c823f016a) (w 0x2b418a86e11d5e 0x1e3c2c285510aa6 0x23545f78bbd0f7e 0x5540598290815b))))) (q (q (q (q (w 0x206c17a830f02b6 0x1e3c3e987c90f5e 0x8fa059c7bf11aa 0x219414086e10c4e) (w 0x2bc0d5418f8736 0x18e411f80af816a 0xda43708eaf0c4e 0x63c0cdc36b06ca)) (q (w 0x124c24880b3062a 0x2ef406080ad08c6 0x21cc42b8a7517de 0x134065878f101e) (w 0x3caa056c7bf11aa 0x1f4c04a822d0326 0x337204ac8d50f1e 0x2543d582ab038a))) (q (q (w 0x1b84398815b0fea 0x1e9c0e88311010a 0x32c3c787d30f92 0x2dc473f409591aa) (w 0x1484026878d0fce 0x25446a89fb09e6 0x12a425884391086 0x2b42bf85710f52)) (q (w 0x29d4670836301c2 0x32c07787950f1e 0x14843df804d11aa 0x25607689fb09e6) (w 0xc44189875b0131 0x1e3c400887f03a2 0x32c46a804d177a 0x5541c9818e8133)))) (q (q (q (w 0x2b646a878f101e 0x26405983150336 0x1214246848f177a 0x143c664846108c6) (w 0x29d46708363012a 0x2354065804d01de 0x27ec27985210f7e 0x1d445f7409581da)) (q (w 0x25945808969177a 0x215c07780ed0a1a 0xe1473f409999c2 0x1f9c070811103ae) (w 0x67404a80ef0f1a 0x32c290804d06c6 0x13cc46a869313f6 0x5541418ed88167))) (q (q (w 0x38408881d71202 0x25407680ef0f7e 0x14840268363033a 0x13cc34989fb0196) (w 0x2bc31c40b38166 0xd941b48b0b0486 0x2cc17a831519ee 0x1e343f3809503ae)) (q (w 0x23541b180ef14ea 0x13434980cb033a 0x2564fd84f30a42 0x3cc2057c8d51e25) (w 0x44479440b3846a 0x6744fd80c194d2 0x7fc3fa4095812a 0x144c2458cc8831f)))))) (q (q (q (q (q (w 0x2fbc4ad41938a22 0xdac432419b88c2 0x7fc11f41a18aa2 0x3bc0ea8a628523) (w 0x13cc5c28192855b 0x215c0cd4369855a 0x214654419b8f32 0x124c24380ae8923)) (q (w 0x214453e84918922 0x1e7c3c787a70f32 0x12422a8c8d50f1a 0x1e6442885510136) (w 0x1e7c3c787af0f4e 0x23545de82070f1a 0x15460428f328923 0x154424984871e61))) (q (q (w 0x124469b82350136 0x1ebc3d3879910a2 0x7045de82071002 0x8d646a878f0fa6) (w 0x2ca248c2b70135 0x121424780af1a6e 0x70411a850f1992 0x20043e982f303a2)) (q (w 0x2ef43128491040e 0x1ebc27980ed0336 0x3b92059c8d50f1e 0xc5411ac2811a62) (w 0x2ef410380b3047e 0xbcc75288d50336 0x3c52059c0ed09e6 0x8c4798449391aa)))) (q (q (q (w 0x99469885538926 0x3c5c042839b0d1f 0x38c40e0841b0966 0x2bcc18a850f177a) (w 0xbcc05981d70132 0x1e9c3cc883b09e6 0x1e3c40788010fa6 0x2ba059c0ed11aa)) (q (w 0x1b840428731031e 0x38c442184610966 0x20ec3ca8ea5177a 0x23543c787a70f32) (w 0x1a4e246875a831f 0x1e3c3d48dd30a1e 0x1ebe15587f48f3f 0x1b84115873115fe))) (q (q (w 0x1e7c21c8843031e 0xbcc75281d10626 0x23543ca878f09e6 0x5540c7495b81da) (w 0xc541c683931dca 0xbcc75281c112b6 0x23543c787d309e6 0x3b94249418f81da)) (q (w 0x2141c681c10966 0xc547168bbd1c62 0x75c04c8af31206 0xda407680b3031e) (w 0x1e3c41d87a70fa6 0xbcc75282ad0f32 0x47408b88d509e6 0x293a04cc361023e))))) (q (q (q (q (w 0x275c4e688e10b96 0x3bd449f40b38042 0x4441c28eb6831f 0x45c07084f30a42) (w 0x23541b089fb023e 0x228e38c88a286d3 0xce419d82bb0fe9 0x29344e4495b85f2)) (q (w 0x2baa527c9cb1272 0x1e6443f8bbd0d5e 0xcfc1b886e094fb 0x24e475589c896e3) (w 0x181c69287589953 0x81c6d8813f0e5e 0x33762908361177a 0x181c0ff8f010fe9))) (q (q (w 0xe14123824503a6 0x3840888cdd08d2 0x27ec08f81170f1e 0x160c2878b0311aa) (w 0xe162798361118a 0x11a65de8ccb14f9 0x45c664846106d1 0xda64fd811f11aa)) (q (w 0x219253ecce5127d 0xcec0f086e104c2 0x10e405784931086 0x29f414c84a90966) (w 0x15a40be857302f2 0x13cc29083690a1e 0x1e543f08799118a 0x27ec08f88d5022e)))) (q (q (q (w 0xdbc0c0417986c2 0x1eac17c8d31067e 0x3adc1038639016a 0x3324230848f177a) (w 0x23543c783610a1a 0x251439d88a2816b 0x10e44a388d1127a 0x2d428782991dea)) (q (w 0x5e4169818f1952 0x47c08e811711aa 0x148404c80dd118a 0x2540ce89fb09e6) (w 0x32ec3978d2482f3 0x3b9a0bec58309e6 0x1a0c3cf8207072e 0x327c66480b508c2))) (q (q (w 0x23140bc85830a1e 0x13cc290809901ba 0x1e543f087991076 0x27ec08f88d5022e) (w 0x2e920bcc09506c2 0x29ac1928a9d05c2 0x18412381cf14d2 0x474088814d1dba)) (q (w 0x67404c80dd01c2 0xd844fd84f30a42 0x26408e8ef7012a 0x27ec2798521033a) (w 0x1b643a9418f812a 0x181c1b7c33f06d3 0x300c77281ff0556 0x328c1c28cc70f56))))))) (q (q (q (q (q (q (w 0x63c2c1850f193e 0x2354462878f02f2 0x26406e811f022e 0xd844fd84f30a42) (w 0x44426c4179812a 0x2adc16980eb023a 0x5e4015850f0ad2 0x27ec290809901ba)) (q (w 0x13cc04a8361033a 0x2661ce8374812b 0x230c4e78d5f13cd 0x3b04297417993d6) (w 0x3c8c421418f9992 0xe6c1b58ea50dc2 0x20bc41681d1102a 0xbdc21083170632))) (q (q (w 0x2b244ac43858006 0x7f41548f0513d6 0xc6412182f105ea 0x63c0ea82ad134e) (w 0x14341c28cc91d82 0x134588811111aa 0xd8c4fd84f30a42 0x83a0c7c5750ad6)) (q (w 0xc440ad823f1e5a 0xdc40d5438585ea 0xe14370886506e6 0xc441328862870b) (w 0x18e41228247041e 0x29d41c281950376 0x1f9c3c787c9001a 0xe1646a80cb0f1a)))) (q (q (q (w 0x21411680bd04c5 0xdc4130831515fe 0x47437088650342 0x12cc421838505e6) (w 0xd8c4fa84a90962 0x1e3c3e987a70f2a 0x2354290804d0196 0xc443d58efe845b)) (q (w 0x1e343f3878f05ea 0x6ec16c426391aa 0xdc413082650356 0x98c370886506e6) (w 0x210c3c7880114ea 0x98e46a80cb0f2a 0x21940d0837104ed 0x210c13182f30dc2))) (q (q (w 0x2ecc4fa84b3045a 0x3bc670879502f2 0x15d40c785130196 0x2c4446a85690ad6) (w 0x27ec2798521009a 0xecc45b417986c6 0x34520c7c92517ea 0x6c4184858d0bb2)) (q (w 0x352c0b083870312 0x238439d83b30802 0x8b601089d7117e 0x3bc66484850bc9) (w 0x5e4288850f0196 0x13cc290804d11aa 0x5e60ce809513f6 0x3384254848513a1))))) (q (q (q (q (w 0x143c64f85e501de 0x1340bc85770a22 0x235427989fb0a42 0x35f44a24179812a) (w 0x3b6a131c9471276 0x334c2024265949a 0xa412382d304c6 0x5e406e88c5003e)) (q (w 0x2542bc85770ad2 0x9946ee4277833a 0x15e413b83611de2 0x2540ce85690aee) (w 0x9de0bc80dd01c2 0x33240dc84850bcd 0xac06588d514ea 0x6f431c4309809a))) (q (q (w 0x11842428eb70bce 0x231418488d51992 0x143c290802b009a 0x25427989fb0196) (w 0xc2613b817901ba 0x143c290802b0d09 0xdc646a84f313f6 0xdce4a38cd512c1)) (q (w 0x27ec290804d0595 0xe161b882cb89e6 0x37413b830906c2 0xe6a0bcc09502f2) (w 0xbdc17a878f101e 0xc742bb841d051a 0x1444289894b0632 0x75c588836311aa)))) (q (q (q (w 0x2594783896884ef 0x338443985750a1a 0x27ec026827711aa 0xc261b184f30a42) (w 0xe7612389c51cfd 0x4c4ff86b70efd 0x23bc3af80930dc6 0x2b2445887a3030a)) (q (w 0x2582259c0210e76 0x136601088cb1626 0x136456484b312bd 0xc540d582f1029e) (w 0x97c14681fd079e 0x1534343827d04c2 0x11b44808e271616 0x12a471880b70162))) (q (q (w 0x18e405581bb0bce 0x4441b18a75073a 0x21cc41d81d7197a 0x1e343f3878f1036) (w 0x24a058c8d5009a 0x6b40c280a9001e 0xba4170827b02c2 0x23041f3808711de)) (q (w 0x2de0108ed111c6 0x264446c83e71ca1 0x4fc69887aa829f 0x2de05b814e8357) (w 0x23bc649858d16d1 0x2de05b88cb11da 0x27cc4cc8ed113bd 0x2ac0d581fd016e)))))) (q (q (q (q (q (w 0xe2425385e7037e 0x2bcc18a8bbd1c62 0x67405882f3023a 0x38421b8b110222) (w 0x1e3c3e98ce11076 0x9dc07780e711aa 0x32f429089fb009a 0xc24287841b03ae)) (q (w 0x5e42798363012a 0x11b41c68cba8163 0x1a2c2548e3102aa 0x15dc4818c5f0bca) (w 0x3384073883b0162 0x1484026827701de 0xd8c0eb89fb197a 0x5e404a88d509e6))) (q (q (w 0xcf406780988163 0x1f9440a820f023a 0x318443688730f8e 0xa0c154804d196a) (w 0x90c36e86d50bea 0xa447381371962 0x15d42bc88c5003e 0x3740bc80950ad6)) (q (w 0x13cc29089fb0162 0x2de5d283248133 0x38c431c846907ed 0x17a42f281bd0952) (w 0x23143cc883b0596 0x235404c850f083a 0x32c0bc8095033a 0x148402680b101ba)))) (q (q (q (w 0x398204cc9fb09e6 0xdc42f2841d02fa 0x15dc4818c9f0a1e 0x32c290804d0132) (w 0x25446a84f313f6 0x26605880dd02f2 0x1be2b4857900dd 0xe1209bc37313e5)) (q (w 0x2540ce872700de 0x2c406e81790bfa 0xe12037c09906c2 0x2641b0806f0aee) (w 0x1be04a80b101ba 0x2564aa8cb911c1 0x15c11240999afa 0x1be435c86b10e72))) (q (q (w 0x2c638e87810f06 0x2a241c48b6716a9 0xe9c3b140dd8d2a 0x2bbc2f886b90d86) (w 0x255445f884d0e3a 0x230a0a7c021137e 0x2a2a0bcc9c30b26 0x1bbc61e8aef06ee)) (q (w 0x198c49286110536 0x1cec5fa86950e0e 0x32e44a6417d8042 0x168c0be819d91b2) (w 0x2c40da41ab8832 0x237a058c12d07e6 0x6742a289531972 0x9de0228e9a833b))))) (q (q (q (q (w 0x11b4670811b0a4a 0xb2e27985bd0b72 0x168c46a841b033a 0x32f4279800903ae) (w 0x2f5c471419d83ae 0x289c4ab430991a6 0x1e3c27f83091972 0x13cc004841b1cea)) (q (w 0xd8c0eb8cbd0b46 0xd8c46a819d0b5e 0x90a004c0e701de 0x9dc292804b0082) (w 0x137400981f6833b 0x35fc2f883b90e7a 0x22dc34a8a8916aa 0x842a2898f10aa))) (q (q (w 0x395c1f780a484ef 0x6bc3b28163074e 0x348a052c021025a 0x395c26d845f00c2) (w 0x149421b80a50b1a 0x1bd437d819d14ea 0x249430881cf0dde 0x4b438386950cc6)) (q (w 0x26fc45e88df131a 0x120c46a827712a6 0x366a052c41909e6 0x3c3a13bc46d195a) (w 0x1064758830981ba 0x37404c89d686e7 0x257c05888ea870b 0x16bc1c289f3073b)))) (q (q (q (w 0x144c2b4841906e6 0xdce2d184f30a22 0x213442a817d09b1 0x106407685a30d42) (w 0x35f40a7417d9d62 0x5f428785691d62 0x3b426c85a309e6 0x15a40d5850e829f)) (q (w 0x168c2798099012a 0x13640a785af073a 0x2562d1837301da 0x13b426e80550369) (w 0x23ac2f883df025a 0x1064184895f1392 0x26628885130ad2 0x238445483b31511))) (q (q (w 0x1e8c0968f0a829f 0x53e0a78f0f1512 0x23540a7817915ed 0x143c05280ef01da) (w 0xc2c279814f0ad2 0x39c07780ed01c2 0x257c58988c8814b 0x16ec04c80ed014a)) (q (w 0x2542d685bf0b6e 0x25601085a309e6 0xbdc784878f10dd 0x144c18c8cad083a) (w 0x23aa04cc1d70a22 0x3b544e480b10b5e 0x168c26c800912be 0x75c0ce809901da))))))))) (q (q (q (q (q (q (q (q (w 0x23541b1806f012a 0x16ec13b400989e6 0x26467080090b6e 0x2540eb8cbd033a) (w 0xd8c03788d509e6 0x2561f08c668013 0x2964aa80998e3a 0x27cc4af8c091191)) (q (w 0x37544eb414f8042 0x5f6030824482f3 0x1e620d5c12d1c51 0xc6420e88ff05ee) (w 0x75c28885131296 0x16f453a852484ef 0x9dc20e82f7095e 0x235427985130632))) (q (q (w 0xbd40aa427783ae 0xdce08b80d28613 0x38bc15681750326 0x13cc28882f3062e) (w 0x16ac57b438586c6 0x155424583851056 0x3a9415685110a26 0x2ef21c2c4f305e6)) (q (w 0x14941cec343040e 0x13cc08e85bd08d3 0x1aba259c0e705e6 0x81c31286310572) (w 0x119c231897689db 0x14be27982f31d4a 0x66e430819b0b81 0x39c67080ed0a5e)))) (q (q (q (w 0xdd22a6c4f30966 0xc4c30d83c10e6a 0x18c22b9c2f303a2 0x179e10386250ede) (w 0xe6c12f809b1e2d 0x179c24086e106d6 0x12142b983150737 0x16dc2dd815708da)) (q (w 0x12cc0e0854d1e36 0x3b427982f31d4a 0x1e2440587cf19c2 0x1e343d6800d0f96) (w 0x11a22a6c8d501ce 0xbcc279819b023a 0x66e0738ce101da 0xd04103876d1989))) (q (q (w 0x147c1cd44698686 0x55c2b9831508d2 0x121c0cd85bf0382 0x143c2a7858517de) (w 0x215c0768ea50a9a 0x1e2440587cf19c2 0x1e343d6800d0f96 0xab4037838501ce)) (q (w 0xd8c27982f31c5e 0xe720abc8d50012 0xf9c116419b8a3e 0x4440c788e113ae) (w 0x8b6358852a831f 0x27cc5af89df07ce 0xdac18a81cf031e 0x1204370872b10ca))))) (q (q (q (q (w 0x149427682f30662 0x120c28784190336 0x16b42d28e751766 0x21fc0ab85af0b56) (w 0x3b40738ce10f1e 0x1bc46a838501c2 0xbcc7178ea5055a 0x55e004836309e6)) (q (w 0x21424982310aa1 0x1ff43d284d51e2e 0x7fc04d88d50f12 0x106c3c687ad03ae) (w 0x23543c487cf0382 0x75c11a8b0a831f 0x66c428818e8337 0x63e27982f31d4a))) (q (q (w 0x12dc78b80850aa5 0x66c0ff818f0956 0x3a9420d84b30382 0x3b40eb84f305e6) (w 0x1ff43e787a519c2 0x63e46a80e70f12 0x66e656854f0b09 0x13cc0cd818f0a1d)) (q (w 0x338442b80ed03ae 0x2ecc6cd418f91aa 0x1e3c0c785ab1cea 0x298c18a80e719c2) (w 0x3a94717815703ae 0x13cc00482f3055a 0x261b1806f11aa 0x1efc2df83cd172d)))) (q (q (q (w 0x33220abc2670cf2 0x18c20c7c8d505ee 0x45410185c11696 0x1f0c3cc883f10b2) (w 0x66e2368841100e 0x18c2118c82f0841 0x108441285f70406 0x66c25a82310ff6)) (q (w 0x1d3c5ec86e10a4a 0xc6418b81d1071a 0x15dc616818f1d4a 0x144c2aa85110afe) (w 0x63e27988d506c6 0x21c40cdc6910ea9 0x1b641868421105a 0x8c61b1819d03a2))) (q (q (w 0x18c4210882d1085 0x1b8429284b50096 0xc5c3a78bd915ee 0x30b40c782311d4a) (w 0x1554288857f0aee 0x13cc46a83630a26 0x1efc6358b96831f 0x3c1476742318cf2)) (q (w 0xe4c16982a90462 0x91c36e82f50712 0x8c18c831d0486 0x15fc0c7800103aa) (w 0x235428885130aaa 0x63e2798363185a 0x14343ac848d1991 0xc440ce830f0db2)))))) (q (q (q (q (q (w 0x235407380ef09e6 0x1ea453a89408463 0x13cc0ce878f0596 0x15fc46a80e701de) (w 0x8c42878157046b 0xc440ce800d103a 0xd8c61688d505ea 0x63c07380ef09e6)) (q (w 0x17e4358845082af 0xf843c042318e32 0xc4c3ad42678e3a 0xacc0cb80be861b) (w 0x10fc11f80650a4a 0x1fe40aa8ee51cfe 0xc3418a838d0726 0x1e743ca83630b82))) (q (q (w 0x23543c687e70f12 0xe340568bbc82ab 0x29d43cf85250626 0x123424781550b5e) (w 0x10842308463090a 0x20bc41d88611d9a 0x3bc61688d519c2 0xd8c0ab8ea501ce)) (q (w 0x2b60c7850d09e6 0x99c3c0871912ad 0x1a443ad415587aa 0x108441688710567) (w 0xc4c0e8850d01de 0xc4c34984f3033a 0x13cc28680ad033a 0x1bc1b18009031e)))) (q (q (q (w 0xc360908524815b 0x11b43e084af0b7a 0x23542798ce1001a 0x21ba188c0e701de) (w 0x6a21c2c691107e 0x56c16a82ab038a 0x20fc37087310f86 0x13c21d8049048a)) (q (w 0x1f3408d8525008a 0x3a9446a846d0fae 0x1704396819a82b7 0x201c438885902b6) (w 0x3a9446a87a9107a 0x15fc2a7857709e6 0x1b841c2875482b7 0x66c39581548337))) (q (q (w 0x14940258a690c62 0x12bc25a85bb0b7a 0x744189831102b6 0x15dc2a7857f046a) (w 0x55c75280ad0a1e 0x1bc2d1818f01ce 0x13cc1b18009185a 0x1b843458308815b)) (q (w 0x14945de85f51202 0xc4453a84670aae 0x9dc07780e70596 0x75c5818cbd033a) (w 0x1bc46a84f3015a 0x3322056c00906c6 0x15fc5ec8525022e 0x144c2aa83170aee))))) (q (q (q (q (w 0x3a941568c2d0a22 0xd8c27982f31c5e 0x55e103863082ab 0x7fc57f82ab015d) (w 0xbcc0e88085000a 0x56e46a87890f4a 0x1cc40ad874f0629 0x7040ab84810dc2)) (q (w 0x12ac25b84b50b7a 0x15dc2bf87a9095e 0x1e3c6708ea5185a 0x55407387890f9e) (w 0x235427982f31c5e 0x14ba0adc363055a 0x38bc0aa8ce1055a 0x63e1b184f305e6))) (q (q (w 0xe343d582910ff1 0x38b43ad81bf0626 0x1704242848d0bde 0xbcc1b188d508da) (w 0x744159419b90c2 0x11841798363062a 0x2bfc155823e838b 0xc4c1c987f903fe)) (q (w 0x12043708731038a 0x66c25784b502ae 0x56c28784b3031e 0x1e3c4398ecd0f9e) (w 0x39c67087890f2a 0x30b403788d502aa 0x38bc75282ad0012 0x2b41b184f305e6)))) (q (q (q (w 0x2c2c1558afe82ab 0xe4c3ca87f903fe 0x298c18a80e7071a 0x3a94717815503ae) (w 0x2405682f3055a 0x2646a84f306c6 0x2b845f28eb91259 0x18a468340ad9dd6)) (q (w 0x20f43f68e7f0486 0x2b42df830d11aa 0x235440387bd0ad2 0x1fdc71a824303fa) (w 0x74001802d0046 0x20f440288250842 0x122c2aa82f111aa 0x55627985110a26))) (q (q (w 0xb401187eb1cfd 0x3440908a750f82 0x12d42de85250c56 0x1b7446a8155095e) (w 0x3a8a090c4f30a26 0x40ce8eed0fc2 0x144c2458121000e 0x24e2090c4f30a22)) (q (w 0x5564e4895319be 0x15e46b2826504c5 0x2403785af0b5a 0x4c447b415b8ad2) (w 0x2740518054831f 0x4c446f83df036a 0x3dc4e588f70b7e 0x254c49c8cd5149a))))))) (q (q (q (q (q (q (w 0x168c2b4815b1392 0x285c190800900de 0x244df89391c6e 0x56c50b40558642) (w 0x1bc0908055013b 0x2392051c2f10012 0x1d742df8c17025a 0x2a2434a89eb076a)) (q (w 0x8438585a3120e 0x256427985110ad2 0x1bc49f89cf13ce 0x34a051c0a30012) (w 0x3aea069c151022a 0x1494020804b1de6 0x2bdc090c001095e 0x25449641518002))) (q (q (w 0x1be43798a9b128e 0x251417f895e812b 0x90c0fe80ad012a 0x1e6400e802d0046) (w 0x168c46a85c101a6 0x2b3c3768354812b 0x1c1c3ae83df025a 0x24ec4968a2911a2)) (q (w 0xffc6088404815b 0x56e010870b075a 0x2b40ad8eef12a9 0x201c42c80950b7e) (w 0x122c0a8846d13da 0x14442b488d51d4a 0x2b627985130aaa 0xd640adc05714b9)))) (q (q (q (w 0xf7c09681b51d5a 0x25140cdc95f11d6 0x216404a85bf015a 0x168c403846d13da) (w 0x144424581510ad2 0x28c75285130aaa 0x13cc46a806f0012 0x38947868630812b)) (q (w 0x14947618d650222 0x12bc25a85bb0b7a 0x13cc2888569012a 0x24e204ac00900de) (w 0xc8402a895305fe 0x15604e8009012a 0x397204ac1311105 0x2762dc85bd02a2))) (q (q (w 0x16e42de802b15ed 0x251c04c892c8147 0x2bda0e2cbf9015b 0x98e015823591aa) (w 0x3b2470581cf0339 0x9ac75289cf019a 0xa62132c0e111aa 0x2fe476e426b81ca)) (q (w 0xa46758827781c2 0x27244a98cd51271 0x15400482908533 0x24b465c88d080ab) (w 0x16b42d785a3128e 0xf541d683fe8523 0x35942d685af0522 0x1bc02a85af0b5a))))) (q (q (q (q (w 0xbec06940558012 0x1db437040d3813a 0xc774843e8523 0x27b440380d31066) (w 0x16f42928a7d02a2 0x15a42aa811d0b7e 0x13cc28885130916 0x35fc05940d386c2)) (q (w 0x1cec3b0875d0546 0x35fc4df40b38e16 0x1842059c73b0166 0x17e434a82b38ca2) (w 0x1c2c05989d713c2 0xb2e08b8c708167 0x12bc25a81570165 0x2ce46a8a7d1b4a))) (q (q (w 0xa4617d82910595 0x90c21f833b0a49 0x1b843cc802d0046 0x16ec27988430522) (w 0xb401182428613 0x2a6a188cdf70f32 0xc4410383090e56 0x20f4403846d1066)) (q (w 0x16ec46a84f302a2 0x3a941788ea8870b 0x3b7438580b3070a 0x122c20c85690aaa) (w 0xd8427985110a26 0x2ce01088d501a6 0x2a941ff82c11749 0x14940888ef507ce)))) (q (q (q (w 0x279c4f98da5095e 0x5fa1c2c9c911d6 0x91c14082d70386 0x25cc0168023004e) (w 0xa4439a815d0f32 0x7fc10388430612 0x1f4441987cb0622 0x20f4403880908da)) (q (w 0x5441c285bb13da 0x34c05989e7128a 0x144428985550916 0x9e1b088d509e6) (w 0x24ec4a382311279 0x27ac11889d88167 0xac5de40d3939e 0x70e1d988ae82ff))) (q (q (w 0xb5e0108ba107fd 0x9de7588277004d 0x8141cdc0451d75 0x8141cd8524873b) (w 0xe6e3ed878d023e 0xc444188207087d 0x10843f18825073a 0xed6231846b12ee)) (q (w 0x2fe44a344518b82 0xace2fc82b288cf 0x9ea235c02113fd 0x84517427b8042) (w 0x124e0108aa6890f 0x2cba259c0211169 0x8458244ed8042 0x15360108b208a5f)))))) (q (q (q (q (q (w 0xe9a2a8c0211645 0x8459d43a78042 0xe8601083a08aa7 0x2eea2b9c0211721) (w 0x845e045858042 0xcbe010832e8bcf 0x2aea30dc0211561 0x845ee462b8042)) (q (w 0x1a4e0108c288d0b 0xe92350c0211855 0x8462343a58042 0x1d7e0108c208e73) (w 0x4a3b2c021171d 0x8462d40138042 0x1e7e0108be08edf 0x5a173c02105cd))) (q (q (w 0x8400c40178042 0x1e960108c248033 0x2e823e4c0211a51 0x846c347e58042) (w 0x27e010809e8fef 0x30323fec0211a95 0x846a748098042 0x20ae0108bb89017)) (q (w 0x24c2416c0211769 0x8458948318042 0x21460108948909b 0x302242ac0211b51) (w 0x8427048638042 0x21be0108a7889c3 0x37620d7c021035d 0x845e148718042)))) (q (q (q (w 0x22d60108e3e9147 0x39aa462c0211cc9 0x8459848ff8042 0x19ae010866a9207) (w 0x300a010c0211619 0x1f7466087ab04fe 0x6741ce868305f2 0xe6c419817f1c5e)) (q (w 0x1521cec02b09e6 0x1bc004874904ee 0xbe437049078452 0x8fc0e78cce924b) (w 0x24c638582f10676 0x1b824a4c2f916e1 0x252443287ab1262 0x1e643a48ebb0c72))) (q (q (w 0x23543c487d90f1e 0x18e416c82469263 0xdac0f08181037a 0x1b84432815d04c2) (w 0x1d2449881ff0676 0x1f6400687cb0f32 0x149424788d50f12 0x1e640bf848108da)) (q (w 0x16b42d585af1c1a 0x38403789070b4a 0xac1cd87ff0a1a 0x243a4805506c2) (w 0x576279822911aa 0x57408f839d0a49 0xd8446a800909e6 0x241c2d5874900aa))))) (q (q (q (q (w 0x27aa0aec22900de 0x16b40ae89cf0ae6 0x576114806f120e 0x23444a38d3d1279) (w 0xcee66c86e08303 0x20cc41d840f1042 0xb2c29281ff087e 0x1c08b80cd1bee)) (q (w 0x24279818102ba 0x1d2402a83610b46 0x241c2d685ab0b5e 0xcfa0aec22900de) (w 0x18bc35786dd0572 0x18e21b5c20702ae 0x16ac23684851c92 0x143403789070b4a))) (q (q (w 0x1f6475d83111c1a 0x23546fb86c90f12 0xd8401582070012 0x15ce114874900aa) (w 0x1b242b984651dd1 0x23540ae82071bee 0x8a43a4805506c2 0x1d247598ebc82bb)) (q (w 0x37dc35480f088cb 0x81c23281808ae7 0x20143d9857308cb 0x15a42bc857514fa) (w 0x24279815d0a1e 0x1541b085a311aa 0x16b42d585af0e92 0x8a403789070b4a)))) (q (q (q (w 0x2ecc232831082bb 0x15e42ba8a7d02a2 0x57428885130ad2 0x168c46a800909e6) (w 0x16bc3a4805506c2 0x241c2d285ad0b56 0xb2a0aec22900de 0x1e640ff80cd0676)) (q (w 0xcee410802b0622 0x11b473a883f02a2 0x16942d685ab0b5e 0x251440489f288cb) (w 0xcec3cd85248fff 0x1b540bb8e2f111e 0x3a143ad85ef0db2 0x13cc242848d0ffe))) (q (q (w 0x16bc0ae88d50012 0x8a403785ad0b56 0x279a483c02b0a1a 0x241c2324931993e) (w 0x2354004806f09e6 0x57428689310452 0x331c1428c7c88cb 0x20343f7839904be)) (q (w 0x149421f88331076 0x7823f7c8d51ce6 0x3c414287b70fbe 0x5dc3f78007033a) (w 0x3a143ad85ef0e62 0x1541318485091a 0x24279893108ca 0x1bc2d285ab02ba)))))))) (q (q (q (q (w 0x1196015850d0452 0x2584392812d0299 0x16bc1ea83fe901b 0x12343ad83890b5a) (w 0xd84286822900de 0x252e14481e0920f 0x154498890715ed 0x1434015846506c2)) (q (w 0x16942d5815d11aa 0x3432232c22900de 0x1c64287857919a6 0x25144ef88eb13e6) (w 0x16bc2d684651bfe 0x1bc2d1800909e6 0x63a232c15d0452 0x2d0c73d818f824e))) (q (q (w 0xbfc38787211c6e 0x254c4df89391382 0xd9c3f949078642 0x1f643ef85f70dc2) (w 0x155c7418cbb1296 0x143402a8c9f04c6 0x4840ce80070056 0x13cc114806f0012)) (q (w 0x20942fb86e086cf 0x155c6e98421019a 0x235403784f304c6 0xd9c015822900aa) (w 0x23540658a748bef 0x24fc13289588fe7 0x17dc3f9894084cb 0xac132806f06ce)))) (q (q (q (w 0xd9e27982290012 0x149402580411d75 0x67470e86830bef 0x252e21f85249283) (w 0x1f6c41b89410fe6 0x2c3c2e0885910b6 0xd9c2308463091a 0x154004806f09e6)) (q (w 0xd9e015850d0452 0x5ce0b981770351 0x1d6a0d4c5530649 0x3c043c982ab02e6) (w 0x1f8413f87b901e2 0x13c75d82450fb2 0x46c29280450092 0x3844838007033a))) (w 0x12ef 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,9683563503006389360226722564636575695824484450308),(4,50779349004302458756177961),(6,1805979735667294212),(8,963870386419851397),(9,119860593524869),(11,119860593524871),(12,119860593524883),(13,702641815212294172),(16,9408695262137929769110),(19,1382810916256480792869005062131247155337568276),(23,103366240837765),(42,3407751859117066822048974518009897),(55,50779349004306307181355049),(57,7674750854955835465861),(67,140200350449823),(70,990895283725639813),(74,9297983254904349687932),(76,140204712902839),(78,649855940501766109009490909771322946829550990832940761092),(79,12148007057),(81,2150183034710132432621166083170325),(82,9408979013656820613174),(83,17613609731753707957505723450309787652),(86,9335052399378812026932),(87,1159747649986576731346121217919306581141405700),(88,1148539963052458143),(89,6641575533349660557364),(90,6076884335794808633976547428017270797128859793317693153656836),(91,815247201072742524),(96,567506333231120407),(97,4685896367175817945126),(103,10404368998033204142103),(105,747666814557536356),(110,76473007690310728194367508),(125,959367336615452819),(126,123159597981865),(132,846776247090651269),(133,117110270763165),(134,846773495492722782),(144,1159774879056708001372681918035912134899343367),(155,9371612591466857545780),(156,968373436358566035),(159,36573843213834234657816612),(162,74357940935336641697374386),(167,1134976383651856412),(168,79328117737031996227259546146452608683343095684997127),(169,36874525164759746403885085),(170,8264880003536931700788),(171,4058752127206894788649),(172,10404369016175280226331),(173,1112489724550111375),(174,76469022671120475678744617),(180,6936768475076586381399),(181,104465886920863),(185,18740600846431277616898062),(188,1026889990984351772),(190,5054876281347210813478),(191,252563344687448504474666156038),(192,76472749255711231345852446),(199,1008906931979452512),(201,247613700556306142509884555268),(205,76170517805334264900141086),(206,31435281412775142526058503),(208,15053110685878018875453),(212,99517480599700),(213,614085967227608362868425261201),(215,67103500272163014149587092),(217,1107989974220185766),(225,1139514621653581852),(226,9335052381786625982516),(227,995412079304810661),(228,139102986404013),(229,572010485164728352),(230,572011034853392434),(238,3726494533608875917317),(239,10773348923201055662084),(240,10773348927599370608644),(260,257522661221330479463602135047),(261,468430991934283783),(262,10847144907794660253702),(263,10847144912193109417990),(278,140204511649982),(280,140203236565158),(282,32040223973969267557703684),(292,15100870713),(293,468430992672546863),(294,2454426608218827128124894301577254),(296,468429893160902701),(305,32040223973969267557703701),(306,145658135034563252985720360694261498421252),(307,140204511576247),(308,74961665921338910543364244),(309,262471398990104467994314973190),(310,1806001728584532012),(313,119989097627488584571437060),(315,168800160675839940535767219498443256266793),(316,563003284902903825),(317,12483674284),(328,314466392166340380495289180179),(332,8264807945942893772852),(336,688320656035441644330211852306),(338,1067474069576982676),(342,4464494902046164852741),(345,1099008066954502340),(357,391847256200241171),(359,1148539962515513494),(360,118208171507848),(363,140200350490772),(366,127005338443912),(371,12483698833),(382,15089697890763104739346),(388,168273130577371316679268954368824020559908158343670335790387634182),(390,688320959004829360779572690950),(392,67958890870525027017198196204792758278),(399,9371909846632638414880),(400,15099961385),(402,103366241058964),(407,1499317),(409,11274756136),(410,38388006895679902000291895),(413,306061645355355854624121281309178346825558913471127558),(419,14290539747243178506192709895837499396),(422,100615448461398),(423,9372080997165997981781),(424,104465886920854),(428,1107989974220185750),(435,11053765909917099912335680155850792062440385527829),(436,68726725247027),(437,7423673907262282981572768860397609),(439,37782916774042337309810726),(440,28413151353713248478396437),(441,26297162090371741957390355),(449,9076897086833086128283),(450,2810140280386365465397528642751656552422719518),(461,4382238005593021277701651296145635605735424004),(462,43611093942988819340479231991806459562392857214126998452978229266),(464,12685000861),(466,139100905971886),(467,139100905914525),(474,637592982562721881297641930290839706728731993324409659396),(477,1135011022027219100),(481,69825297080351),(488,1432213954964668446),(490,105011816611870),(504,140203236188335),(507,36573843430010865532084232),(508,563017030140862524),(515,80273342496835),(519,216060880781411),(520,108311694327940),(521,109411205955716),(522,116008275722372),(523,124804368744580),(527,1459212463857246212),(528,1459221259950268420),(536,954875284611965060),(537,69824827285535),(538,1103494072113733764),(542,17114259625),(543,1468229558850871302),(549,963883583378350214),(550,1035941177416278150),(552,1179549505304557822909481656899397111304928457746605969946293804711940),(553,436896998315450399),(554,118209782268063),(556,74357424264358147099312296),(557,21103401202440462021043841292199944210),(562,2454429084401321666279580604112917),(563,1144053403506163764),(564,67793203898667096151048163705359769622),(565,17114325164),(566,15053020595190753755202),(568,112709740839044),(570,31133566349611409837785129),(571,113809252466820),(573,968386083494076553),(574,120406322233476),(575,2150192940648814773646997491884070),(576,224307217989731),(579,12819202207),(584,9961593115210722435078),(585,9408978987815210918053),(589,139101979844796),(590,3726494533608876089364),(592,7932919706341547671606),(601,1040435979809554582),(604,69824827482127),(605,38387453479846891496267846),(620,139646432886812),(624,1148557009173799084),(628,76169005032684441536217118),(630,604184562976222496840935071894),(631,118210252169382),(639,4464575992130506661895),(640,9408839397120100843670),(642,981902380739747986),(651,1108003718115508390),(661,1148555359906750654),(663,74357940741665912788271252),(664,122608969900183),(667,69825297104955),(678,11812462749),(680,9298230997419579277484),(681,12685058222),(682,52232909922324),(684,968378385771675798),(687,1008893737839919200),(689,628941247698974383220349649038),(691,9408852908469007302810),(695,572010485097168925),(697,45860475440596871215412264565911814165),(706,12282364061),(720,711654512695975969),(724,436899747496984607),(749,860279341807231029),(755,1540255),(757,1004356049392238624),(763,397467086556057715949134088035033096970244),(765,77077544414117043620905126),(778,1062977070777794724),(781,105015844151461),(786,3800308533151081603113),(789,140200551833772),(793,9408965505607322230962),(794,17114800359),(796,2435051291319650533380),(799,1071984270166769830),(801,17114800357),(816,16712122597),(821,1148557009710727357),(825,74357424264358147300638888),(826,119989023840511190087385094),(831,743160462661034004),(832,544965795038674966),(833,807168341448865030436876058665),(834,1540279),(839,15266548998474087525428040292781593006006516268456806897991684),(840,1639370194458083372),(841,11812569247),(848,16980091054),(849,1135037413527748780),(852,3837174991453258162181),(853,1648386740300070990),(854,1648378493358686254),(855,1648386740299874350),(868,3837386685925653004295),(906,9187550532977523703905),(914,1144031963700273247),(923,1044935730206638215),(924,9408947485157673500831),(930,74357940935341591244529842),(931,1144052860663316666),(943,1148518522441531542),(945,139104060407996),(946,12752167057),(947,1098977826827378836),(951,139103523217576),(956,140203236565190),(961,140203706269886),(962,8117243001649165139996),(964,1751936540138848260),(965,76168082578372321199407124),(966,1769950938648330244),(967,1787965337157812228),(968,3394583746320766631956),(969,1751958533056086060),(970,1823994134176776196),(971,3318039),(972,1842008532686258180),(973,1837524728295251974),(975,12617965713),(976,3252489),(977,1139514621787815964),(978,140204243271857),(980,119688268305299409180672066),(981,14610298719827592028177),(983,14610298722576975142956),(984,3350799),(986,3252501),(988,3318037),(989,3350805),(991,69276413640732),(993,262470492037476332793191841836),(994,3350807),(995,3186971),(996,140204243140780),(998,3350811),(1002,3318049),(1003,3350817),(1005,3219749),(1006,3252517),(1007,3285285),(1009,3350821),(1010,140200551817364),(1012,3252519),(1013,3285287),(1015,51427240590258561729975377111141358107277552734377173319193509892),(1016,1769972931565568044),(1017,1992383480595245744132),(1018,1783483730447679532),(1019,1148557009711169726),(1020,1819512527466643500),(1021,1842030525603495980),(1022,1523889),(1023,138546921832500),(1025,3285297),(1026,14352044320389790793794),(1027,14499618272979467206722),(1028,2089141),(1029,140204712648885),(1030,628938222949171366952694439990),(1032,37480611392548597035008028),(1034,3350845),(1035,3187007),(1040,3350847),(1041,3800421123141765767187),(1043,3219781),(1044,3252549),(1045,17114652849),(1046,2072759),(1048,17114833079),(1050,3252551),(1051,3285319),(1052,3318087),(1054,14942340130748496445506),(1055,218259904036963),(1056,14610298737421724516418),(1057,222108194734179),(1058,544992186539229222),(1059,139100369068205),(1062,1499293),(1063,3318097),(1064,103366240985236),(1066,140202632011933),(1070,3318111),(1071,100616656552071),(1073,17114259613),(1074,15053110685878018850874),(1075,262474119626695511910847709250),(1076,80273342496875),(1077,756685010740740136),(1079,12483698857),(1080,103365905580191),(1083,3006791),(1084,1026900988382969956),(1085,109960961769604),(1088,954843394345042004),(1089,1134987379439861884),(1090,1143994578694602878),(1091,963850593599782998),(1092,819735405523927094),(1093,1035908187637710950),(1094,981897982155816976),(1095,215421516141055859897210675204),(1099,657604719426961424),(1105,981897982156251301),(1109,4685909891720273322016),(1113,1491011),(1114,77078319204407881946759340),(1122,11812585629),(1126,8781695141208258961583),(1130,67),(1131,711649014467035166),(1139,31435797804511218035236869),(1143,16980222109),(1144,140200014921878),(1145,544996034964398118),(1146,1148545462221480112),(1147,1008886589873487968),(1148,140200350310545),(1149,139103590383803),(1150,120958427046042),(1151,71939646596761015184359593),(1152,544994935452770340),(1153,1040433780048076967),(1154,1148557009576632508),(1155,366461082926653926059939364905),(1156,140203236368585),(1157,9335165015761937146024),(1158,1148553157192073366),(1162,810728206269186100),(1170,549493036112371767),(1176,16912310364),(1184,29781351910990546753891787877465378386027183398916),(1188,3615931166055868063782),(1189,98531217826241567279726598),(1197,8032106581893267862889342724923406),(1202,3984965149812410720297),(1204,31435797858561011640344617),(1206,1026930674324283433),(1208,563017030140600349),(1209,2576128491667288936085707345477676),(1210,1117012568181407864),(1211,51427441482043003594032318867655923096335682238249212213976948740),(1212,1116993323036344440),(1213,3210012722792375926815),(1215,1116972980930379896),(1217,8560329705973257527465),(1219,4464503913093844607007),(1226,23975452445174257275961319619347935481818594075458435476502908808585397108754),(1243,68726725238869),(1261,68916889100670195148488732),(1266,572025878461669447),(1268,572025877991931983),(1270,2515281263158786803703400460992540),(1274,463924093772251215),(1275,69827377741886),(1276,572025877991710751),(1277,51682885672982),(1278,563009333223923780),(1280,69825297276990),(1281,572025878662799391),(1282,855787294636171401),(1283,131401304367238),(1284,1071984270166614182),(1285,140203706269907),(1286,4685896367175817945110),(1287,51682885394454),(1288,544969643463712790),(1289,3210012722792375951391),(1290,140204712829133),(1291,50583374045204),(1292,631423777164660390964994629766),(1293,69827377725500),(1294,83021986971678),(1295,16979927197),(1296,135802303979684),(1297,572004987136565279),(1298,135802303979668),(1300,1067452076055625780),(1301,1067469668241670228),(1302,134702322122872),(1304,495453140528439366),(1305,2039892),(1306,136352931709012),(1307,983124),(1308,2039904),(1309,16643981408),(1310,983136),(1311,110512998875188),(1312,12080283700),(1313,1148557009576755388),(1314,51682885673030),(1315,2555846082063747991168796903096350),(1316,1148505326489878670),(1317,92365419872296),(1318,140204712886453),(1319,8265132206217455468596),(1320,123158791979092),(1321,15033172052),(1322,1843284),(1323,786516),(1324,786518),(1325,15101247574),(1327,1148518522240098454),(1328,9335151507164830122180),(1329,544965795038658580),(1330,572017632124526614),(1331,12752224425),(1332,17046683744),(1333,10603986974),(1334,1148557009576886460),(1335,463904850171043881),(1336,12214501430),(1337,8412724170455587283040),(1338,19949268407121976427069444),(1339,81919253839900),(1341,12080578612),(1343,1540265),(1344,10469769244),(1345,109961162686516),(1346,136905640345652),(1347,1116974629257904180),(1348,139103590645948),(1350,140204713042109),(1351,1098995419684708499),(1352,846776247359185044),(1353,1148547662922252463),(1354,9408979015856314253487),(1355,1139548159443902652),(1356,1107986125593690175),(1357,139104999932085),(1358,17114202271),(1359,1148522370866495638),(1360,855784545856962695),(1361,100616656642183),(1362,1148541610709139598),(1364,423386199232012307),(1365,4686017978109585170463),(1366,125355601207437),(1367,1098981675453816980),(1369,139101979771037),(1370,983126),(1371,3837174995301750185989),(1372,855784546259771542),(1374,127554691563656),(1375,68725181653069),(1376,47834460618772),(1377,53332622811168),(1378,69825498669118),(1379,1139541563179573424),(1381,3136252770294392332308),(1382,8560320698775009263749),(1384,1044930232648499336),(1385,1044934630963486856),(1386,1556649),(1387,572008835561537558),(1388,968374537145335958),(1389,1071967223843987592),(1390,64383048409795006278131837),(1391,13490266278),(1393,16979984541),(1394,563017029805056045),(1395,12617900199),(1396,124807187701924),(1397,495452590638030889),(1398,274854729019115366590001463342),(1399,1148557009711120606),(1400,959370086871089300),(1402,270246767659229220),(1403,262473514794756239832709087236),(1404,572010484829143110),(1405,1139531116677685405),(1406,1098977826827305021),(1407,279253966913970214),(1408,3837386693623106936873),(1409,563007134804648013),(1411,75566866777478066511241399),(1412,9335151500565008080990),(1413,31435797804513967284232230),(1415,69827377856604),(1416,436895898602479645),(1418,12752126013),(1419,8781695134059420057773),(1420,130857454665901),(1421,572025877857533981),(1422,1035953266741813289),(1423,140204578291884),(1426,8191210155471250104470),(1427,103912238432348),(1428,563017029805252677),(1429,270246767659229204),(1430,1098981675453816996),(1433,1026930671908069381),(1434,9003042535651304448173),(1435,33249297426074484129325094),(1436,563009333223923732),(1438,68725651431484),(1439,563003285440069692),(1440,3136252768095167610900),(1441,1098977826827509908),(1442,8117414155483744444549),(1443,69825297104947),(1444,436900846605959197),(1445,314470321470415540720478142508),(1446,9408947493956786569375),(1447,1148557009711120574),(1448,572010484829167686),(1449,252231819259592726),(1451,68725651243059),(1452,4612100382582213353492),(1453,69827377856572),(1454,104465417216157),(1455,9297978755151536250903),(1456,851250156950790173),(1457,1071984268556165296),(1458,436896998315434013),(1460,8117553784115361456276),(1461,3136216739298148761629),(1462,4612068855185597153309),(1463,572010485164269597),(1465,113260906021007),(1466,67626274054214),(1467,67103426624814251014062222),(1468,135252212596911),(1469,436900847075696657),(1470,563003286043729937),(1471,544968543952085012),(1472,562997787881611284),(1473,562997787881807901),(1474,4464566959640202780692),(1475,130857454641328),(1476,1026918033095172228),(1477,6443163731),(1478,81919790997589),(1481,1139511323186798761),(1482,7010609525357037142164),(1483,69827377872958),(1484,9076843046387409870919),(1485,562996688168656916),(1486,2150190453584585897409895756611588),(1487,123706333118504),(1489,9372062948129113825311),(1490,103915996954748),(1491,1116992775226073129),(1492,17282012711237326575327518455906025508),(1493,9003038032051945513128),(1494,1107994922022486151),(1495,262468981064678267941168398340),(1496,614085967227608361769584795798),(1497,123314344747336099095494722),(1499,9076843046387410083975),(1502,30830486412040401280090116),(1503,136904835514422),(1506,74357424264358147099336872),(1507,572004987136368662),(1508,680113368560476191),(1509,423386199433338911),(1510,9076838540034976899143),(1511,846773495492747358),(1512,9372081014208897974367),(1513,12752117927),(1514,9003056068993060610221),(1516,79327752317018450845533381432954128795916466720571396),(1517,140204511650014),(1519,1040435979809603759),(1521,75564874335441879278280861),(1522,140200014921894),(1523,8117414171977157157012),(1524,1035937873579024425),(1525,1482925),(1526,8560104498502420471974),(1527,12839492374438441771036),(1528,819750800968704151),(1529,1031423832416747653),(1530,139105000005820),(1531,15100985398),(1532,16980025492),(1533,1148555360443285615),(1534,572025877991768095),(1535,1108016912255041711),(1536,1044961021591658672),(1537,3910970979345934680080),(1538,74959230559257430262980663),(1539,1148555360443285679),(1541,15839396015),(1543,6752210975542492561436),(1545,1148557005482770607),(1546,4612068857384821760029),(1548,495453140528439334),(1549,1040435979809628310),(1550,999899734335545494),(1551,12282355862),(1553,140200014946454),(1555,12752224305),(1558,562996688168853533),(1559,83019436843093),(1560,15100969012),(1561,3099395315889445421062),(1562,1035937876733272169),(1563,9076870068535266418886),(1564,100616455315606),(1565,1116992766971650089),(1566,1148553159809417388),(1567,1148555360443547711),(1568,140200014946463),(1569,9261364533069014925476),(1570,563003286043746333),(1572,1121499673590669476),(1573,134152566751389),(1574,1148547662855143593),(1575,4464575992129231691817),(1576,824251100920053800),(1577,9408879935012627415209),(1578,17114202287),(1579,12282364079),(1580,1098981675319574661),(1582,68916889132202542184505492),(1583,4612172464368527310884),(1585,54708505492010290301804612),(1586,38085074311364760144543774),(1587,1148557009710989502),(1588,257522661737708704190003724324),(1589,12617908287),(1590,68725651497020),(1591,490942942623146004),(1593,1107986125593763990),(1594,118209782390943),(1595,53332421550148),(1596,3837386691973973729321),(1597,572010485097603104),(1599,1148557007630352543),(1600,1148557008100319422),(1601,436899197338517535),(1602,4501496501875354673202),(1603,1139544860908814523),(1604,140204712845471),(1605,572017632325591071),(1606,32040334703961209678766121),(1607,571987942693019695),(1608,2066283061725517496327),(1609,1144034165945630846),(1610,103366375375007),(1611,3800484173536549052457),(1612,16912310332),(1613,14314948152665208881180),(1614,2576128490155799620174094440783916),(1615,8389484636),(1616,68725651243067),(1617,68725651234845),(1618,69827176046639),(1619,17114144927),(1621,140204712566957),(1622,468429892825489444),(1623,15453999626671632325760431472930643974),(1625,32039854998555396720312336),(1627,1393962650317419330517230361919151664936402950),(1629,68725584339004),(1630,58830852235300),(1631,140202632208565),(1633,2066283061726054572070),(1635,68725651152941),(1636,30225949706249592599789572),(1637,468430992873758767),(1638,1148556459484610662),(1640,486445941273698340),(1641,103915996545052),(1642,139100503318676),(1643,1459212464192790532),(1645,1148545463832150192),(1647,139100503318692),(1648,15089819494550180372486),(1649,8523702366),(1651,563017030409093165),(1652,140203236507838),(1653,572010485164728400),(1654,1148544913740849353),(1655,8228216230858358964254),(1656,8560194582591139094664),(1657,572024229395554336),(1658,108312969494662),(1660,136905574121655),(1661,5354754220278617142819318164144132),(1662,1026940575633997924),(1663,572025878662856735),(1664,968378385771700374),(1665,105011884277854),(1666,139649856028688),(1668,2990417),(1669,12752224429),(1671,269902968788186869195566759980),(1672,269902968788186869195566759997),(1673,33551602663459632861003820),(1675,9408947490108965724326),(1676,9076843046387410460847),(1677,981902380337037398),(1678,103366375375023),(1679,7564052382712138465420),(1680,136905573720233),(1683,50583642480708),(1685,1819515279198765102),(1686,12752224401),(1687,1148544912331448496),(1689,1117012568382709880),(1690,9261364528668149719208),(1692,38388006931716396070641746),(1693,572010485164277791),(1695,9408947485157740609695),(1696,122408425186410819356295234),(1697,8228216247351033626654),(1698,1004420927826411550),(1699,9408866420916887519262),(1700,77078245480477032680317118),(1702,12282364063),(1704,139102986346669),(1705,9297978721614351212598),(1706,68726725247067),(1707,609136625549358428175966994566),(1708,69827377872990),(1709,8117490733720443977873),(1710,138001393885276),(1712,4021840609817492029444),(1713,269901155104287026273338302525),(1714,9297726534876007923742),(1715,4706088535477877643381044008779910),(1716,468430992672694351),(1717,9076653868811560542377),(1718,9408947490108965724358),(1719,6198817630840223883304),(1720,1098995419684708530),(1721,92368708640808),(1722,1139544858291486868),(1723,1044935730676441223),(1724,7416347802642181816360),(1725,262463237744553761983627837444),(1726,140204712960220),(1727,139105000005852),(1728,100616589246504),(1729,572025878662783005),(1730,563003286043754525),(1732,572025878662602781),(1733,563003286044188704),(1734,3726512549656854413353),(1735,131404995559591),(1736,136905574121703),(1737,990895282651758725),(1738,436896998114123807),(1739,6678527591384127406120),(1740,9371702663459204046949),(1742,9003074085041173471396),(1743,8275485592106981585138407568949314),(1744,86321730224261),(1745,73753035317174659844440212),(1746,2555846082366163931527589801771038),(1747,140204712829085),(1749,9408830369026970452008),(1750,1035925232349929606),(1751,1062977070509400240),(1752,1148625866756142866285768114191956277628813316),(1753,140201625632927),(1754,572025878730129458),(1755,9002898420463094104198),(1756,140202632265903),(1757,436899747228540957),(1758,74357719601440902302261449),(1759,9408884439714182586569),(1760,1031427680908943508),(1761,810742502202318997),(1762,851211119455780884),(1763,1139548161054703789),(1764,140204712960173),(1765,139104060407965),(1766,92918800089233),(1767,1121499673456427156),(1768,549493036112338997),(1769,170158797759864816824706172686144343425028),(1773,4612230984222426505236),(1775,127554691580039),(1776,562982392772861988),(1777,74357719601440899416244374),(1778,129757943038121),(1779,16980025513),(1780,118209647952019),(1781,136905708437673),(1782,11812593831),(1783,127555094257828),(1784,1071986467646464175),(1785,12617851025),(1786,8781695141207319584934),(1787,391843957598109715),(1788,2597141),(1789,5571511255235857735735),(1790,563017029335531597),(1791,563003285440184388),(1792,140200014823574),(1793,10067443733),(1794,675614716601188420),(1795,9408947485158277374102),(1796,1040432131183288470),(1797,1031424932129833108),(1798,19949194611137382822494212),(1799,3468379729814993813526),(1800,981901280825409620),(1801,125906632220841),(1802,1040435979809603750),(1803,47834460635158),(1804,9408911461862038323398),(1805,572024229798355023),(1806,10773348927599706152964),(1807,1148545463832068262),(1808,8412679160296561352741),(1809,887308094182588581),(1812,74961665921338909268279441),(1813,1643872141999194156),(1814,4612100380382988746797),(1815,3210102794784923336711),(1816,1468229559052197894),(1817,1062977070911848623),(1819,125906229543045),(1820,1107986125593895081),(1821,247607956756593339174915981316),(1822,9039706321523815121043),(1824,436900846605951005),(1825,1067469673342738564),(1826,1148544913942175945),(1827,1098994319703179412),(1829,74357498236005667501957255),(1830,631423777755100336306609701014),(1831,1148557009174192318),(1832,140204712976574),(1833,1841981044291584004),(1834,604186074354943536044875022504),(1835,1008926177124515936),(1836,99517614506080),(1837,572025879535558743),(1838,262470492037476332790507159556),(1839,563003285574426644),(1841,604184865318429938479321612420),(1843,9335097462319765594288),(1844,1044931881915957381),(1846,118211661512887),(1847,16616688734915021052845882554951286790),(1848,172884213733436579276844224387677927432245),(1849,19949194611138482535448580),(1850,119687567288493311217205314),(1851,1648378493358686257),(1852,1022421581635739802),(1853,1107986125593870486),(1854,17613609726801645310645872814238875652),(1855,5963285945831437142463892603076614),(1856,262474119257666047147430658054),(1857,68726725271643),(1858,563017029469773901),(1859,470472529963214960432337895452),(1860,563003285440184340),(1861,99516809379901),(1862,76774685463631068784238654),(1863,117571947095157761389420610),(1864,572025878663061566),(1865,139104060448925),(1866,963883583378350217),(1867,2213861519564692922413),(1868,554003234286264358),(1870,14462814841979846115358),(1871,1139536064815734952),(1872,95044101807836033148280069631324533193782702654349367),(1874,7181320242),(1875,68726724984891),(1877,16980025520),(1880,16912449632),(1882,1159777602145984871263846645736545161048014852),(1887,11732696745459447185438),(1888,30225949706249592599814150),(1889,54406311020664021645164574),(1890,37480611392548597236351004),(1891,8032148677598882970545627991564341),(1892,163425616602537183589726994436),(1893,9408947485158747136157),(1894,1010197460063806521014512951362),(1896,1148544912062988454),(1897,144296839210555928168030771995941166981159),(1898,16913277052),(1899,8412728728486141034620),(1902,12080382004),(1903,1026941673467609245),(1904,8412706181894996656156),(1905,179776997064803),(1906,144297004714941533521980218647653612830724),(1908,141574580477985279700171504205927859503110),(1916,1010197459362776192571587182654),(1917,76774095338956944619372560),(1918,138546988802140),(1920,563009333223710749),(1921,9076838540037124907174),(1927,139103522553910),(1928,15100772380),(1931,1159747650817506497892950008132335926518005764),(1932,139103254085686),(1934,69825297080375),(1935,1416241610797576531044503415009550893200752644),(1936,555361926459572833109540019335185274494999),(1938,12214599734),(1939,69825297096763)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570404 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3c0431c87ab017d 0x68c7398eb50f1e 0x2fe46a80cb032e 0x1b8439887ef0eb5) (w 0x3940668833081e 0x2fc292817f087e 0x1214246848f12ee 0x9941b385bd0146)) (q (w 0x2354279850d0056 0x1194483805500de 0x28e114800901c2 0x20143ef84af0bed) (w 0x3c413287b30f6e 0x2fe46a80070002 0x14940bfc4af1d01 0xc320d1c8d50fe6))) (q (q (w 0x1fb44038797095e 0x7c0148e7f0fce 0x2fc46a81a30006 0x4b4390852e8007) (w 0x256447289d90e1e 0x241c001893f139e 0x312c465400381c2 0x25820d1c2ff197e)) (q (w 0x5e438781a31012 0x39cc74085248347 0x39fa132c8d50f7e 0x1fa4132801f0052) (w 0x16fc2de87bf0f52 0x153c2bf80bf0006 0x241c051850f0b06 0x235400484f300aa)))) (q (q (q (w 0x1194070822900de 0x5441da85248007 0x2403784f3023e 0x28e1b0822911aa) (w 0x1d4c65d828d0d21 0x11b4114806f0aae 0x2354051879910e6 0x2fc0908cc8817f)) (q (w 0x235400484f301ca 0xc1b0822900de 0x1d5a05fc02b0a1a 0x120441083d306ca) (w 0x4866d285570dc2 0x286c587828d1939 0xb2c0ff81210b6e 0x28c70680cd1bee))) (q (q (w 0x2fc4478525095e 0x2354004806f09e6 0xc1b084650452 0x143464f802b0a1a) (w 0xffc35f8ba48147 0xa4205fc3e70f06 0x11b44208799107e 0x27cc2db85bb02a2)) (q (w 0x25144ef88eb017e 0x2427980a313ce 0x8a403785a311aa 0xac001836102ba) (w 0x20dc4a0833a8147 0x216c43087db081e 0x48601585c110b2 0x12340908b0f1d61))))) (q (q (q (q (w 0x13cc051846108c6 0x8a446a800900de 0xc1b0846502ba 0xb0c2a940a38a1a) (w 0x4863c182d70806 0x48446583ab07fd 0xbc43878afc84cb 0x24fc75289cf0eb2)) (q (w 0x992161c6770cfa 0xe7407282cb077a 0x16f42df85a311aa 0x143403782770586) (w 0x28c08e852501c2 0x1194279800306c2 0x2ca132c2290012 0xe741328df703fa))) (q (q (w 0x16f413b85250586 0x1434051811d0b7e 0x2354004806f09e6 0xd8423280e10452) (w 0x2fc4f940a38006 0x251405fc9df11d6 0x168c46a8da50afe 0x39dc3b942658a9e)) (q (w 0x1b847068337156e 0x20fc102887d0522 0x1ea43dd8573107a 0x3b3439685830afe) (w 0xd8446a800909e6 0xa46114806f0a9e 0x20d4075894104d5 0x11b442089ed0fc6)))) (q (q (q (w 0x143c2a788d50012 0x9ae114806f09e6 0xa7404982e710e1 0x62c1928161006e) (w 0x23244a28cd311fa 0x23ac13584830b02 0x2403782650522 0x1194070815d0452)) (q (w 0xd84051850f0ad2 0x2ca132c4f30006 0x1aa416981fd1cb2 0x242c1888f156e) (w 0x16ec287846511aa 0x99425785250146 0xc1b0822900de 0xe144a2426b89e6))) (q (q (w 0x99423085bb04d6 0x11940ae88d50012 0x13cc051850f0a9e 0x2492132c22900de) (w 0x814740426b8e62 0x15fc3d487b50ae6 0x16f413b85250b06 0x23540048265023a)) (q (w 0x28c287854f08ca 0x1bc279800306c2 0x312c46140038452 0x996178870f0b06) (w 0x24fc75289cf13ce 0x13cc051850f0006 0xe0ae82290012 0x12342f781770eb5)))))) (q (q (q (q (q (w 0x16ac46a8af7090a 0x15dc114806f0b4a 0x28e2798dff0056 0x2c646880b1128d) (w 0xb0c05181a3174e 0x13cc1b080550aee 0x3842d180090e4e 0x8a403785ad0b5e)) (q (w 0x8243ef8e1c8347 0x3c470687b7033a 0x8a446a800909e6 0x73c169823e8413) (w 0xa4619283fb04ef 0x25840fe82ff1d0d 0xa461ea88090522 0x8a414880b11259))) (q (q (w 0x1d6c1c482091046 0xac0518263091a 0x13cc2bb8dff0586 0xc07085a30012) (w 0x16942d685ab0b5e 0x1ffc0d1822900de 0x8a4004806f0b5a 0x63c61140a382ba)) (q (w 0xe2445e8b1b1396 0xbfc5578e371896 0x26fc49c89530e1e 0x8a4004832106c2) (w 0x254a058c0a301c2 0x2de422c418f997e 0x2fdc17f871d07c2 0x2476e8a69031e)))) (q (q (q (w 0x1874114806f0b46 0x98a0d1c0a30006 0x16dc2dd872d1d0a 0x13cc2c1850f0346) (w 0x2aba0d1c22900de 0x8264b088cb0756 0x824090c7e50241 0x2f120bcc1790e1e)) (q (w 0xf8413384030df2 0x5e449689470e3a 0x22c41d585e68413 0x3b74148c32f11a6) (w 0x240d182090b7e 0x384114806f0b46 0x68e05180030c3a 0x55e0ab84b506d5))) (q (q (w 0x28c0ab84af08a1 0x3b341cd887510b2 0x160c287806f0f32 0x2446a86a91c1a) (w 0x81c6fb86c90452 0x13cc05881a30006 0x69c05a80ae82af 0x1494242848f0332)) (q (w 0x13cc08e809d068a 0x23543548e0d00de 0x37dc36482290012 0x160c2878157040e) (w 0x37dc36486a91c1a 0x2427981a3040e 0x2c4001822911aa 0x273c13282c28007))))) (q (q (q (q (w 0x13cc001893f1d4a 0x3ac407082290012 0xc22001c15d0146 0x2761888835040e) (w 0x41407b8c0f1161 0x28e0bc87850202 0x24b44a38863115d 0x14445c085690146)) (q (w 0x1bc2d1800909e6 0x91a051c0030452 0xb41d583e7184e 0x64c5408a6914d6) (w 0x2c6289814d00c2 0x2c408088091195 0x12bc2928111022e 0x235400481511b4a))) (q (q (w 0x15fc03785550a26 0x8a427985111cbe 0xc05183611702 0x230c42a88e48163) (w 0x1bc2d180b113d6 0x2c60018b810452 0xbec1b9819f0595 0x5447748e80816b)) (q (w 0x2354004806f09e6 0x4820abc3610452 0x27ac46181218202 0x16f429280b502ae) (w 0x144c2d180b1023a 0x2e04114806f0aaa 0x28c1b085110afe 0x2452051c00309e6)))) (q (q (q (w 0x28c76e40b18026 0xc11480091cbe 0x2d666983fe8147 0x23ac1f385110af2) (w 0x25144f980270b5e 0x1bc27980a300aa 0xc0ae82290012 0xd540ad81b48147)) (q (w 0xbfc09683df06a2 0xfec14b8d9282af 0x15c1d0827b122a 0x6d4163816102be) (w 0x4b41ef83510362 0xa4449688af11a2 0x54404e415b8ad2 0x13cc76687a9107a))) (q (q (w 0x16ec2db88d50012 0x15fc396822900de 0x1c3c625409d86c2 0x230c178893f02a3) (w 0x56c04e8ea5139e 0x13cc50b8b810a26 0x16fc00185a30012 0x276114806f0146)) (q (w 0x16b404e802700a9 0x2403780030146 0x46c73940038452 0xb54659402791aa) (w 0xc94714889280ab 0x10412080b9039e 0x224a04ec111008e 0xc9449688d10356))))))) (q (q (q (q (q (q (w 0x12412080b9039e 0x15404e8525008a 0x5ec3e185ef0402 0x14741c4839702ee) (w 0x1562ef80e111aa 0xaec16983d50805 0x11b441083d1008e 0x235441e887d0d56)) (q (w 0x154c1fd40478402 0x251a051c3d5013b 0xb4c051892d04ce 0x11c29280450482) (w 0x1a2c3e182a70402 0x1d5c3ad872b0c0e 0x13fc65188d500aa 0x16ac2d28e750f1e))) (q (q (w 0x168c46a87270b5e 0x24e40c789ca808f 0xaac34140558642 0x13fc08d81730a4a) (w 0x1f0c41a878f012e 0x1b8204bc8411b4a 0x181c300819d1d92 0x1d6a051c5571d06)) (q (w 0x6740e98607012e 0x25e65188410f1e 0x25c25780c10a49 0x141c02380550146) (w 0x1bc2d188d50012 0x2c0c07580e50452 0x328c279850f0006 0x2c3c17e8c84808f)))) (q (q (q (w 0x328c023872d1d9a 0x2403784f30a1e 0x394001822911aa 0x25e1288398808f) (w 0x168c1ea87831019 0x332c352824100c2 0x1a2c76987c31832 0x1cc404b875b0c0e)) (q (w 0x149474085f50dc2 0x3c400380cb019a 0x39d423687b5102a 0x16946ff841d0836) (w 0x14742d785ab0b5a 0x1bc46a800909e6 0x11c07080030452 0x1f0c7698c688147))) (q (q (w 0x39cc29284af1d02 0x1cc4303868b033a 0x1bc65d87570eb6 0x2c0c11488d50012) (w 0xc279850f083a 0x56e39880968183 0x33474085f50dc2 0x205429280f1000e)) (q (w 0x210423680270f6a 0x3832013c8d51b4a 0x18040ce86e1019a 0x23542ab8e830c0e) (w 0x204c0ad875282bb 0x6743dc86030c0e 0x149406587f301e2 0x57401384af0b7a))))) (q (q (q (q (w 0x168c00480550182 0x28c023822900de 0x13cc287841d1606 0x33437040278006) (w 0x2c3c3dd860101e2 0x1074013872d1d9a 0x2403784f30a1e 0x11c001822911aa)) (q (w 0xac45cb4027942e 0x1d2c6424047856a 0x28e3c98c9a80ab 0x8a400485fd1dc1) (w 0x15a42bb85830006 0x73c65e4027804e 0x30608083ab064a 0x3044618583193d))) (q (q (w 0x8a40048027127e 0xd943ac40278006 0x208419d83d30c02 0x1e6c2dc85570b6e) (w 0xb2c0ff82071d02 0xd8446a80071bee 0x9c28785111606 0x1bc25784f30006)) (q (w 0x1ebc122415b8452 0x11417c834503a6 0x1ed47178205033a 0x14940ad80f11c1a) (w 0x1444287841d111e 0x8a446a800909e6 0x56e001802706c2 0x32743e183bf1b49)))) (q (q (q (w 0x1494103817e82bb 0x13cc00381171bee 0x9c581836111aa 0x8a4037854f0006) (w 0x9ac772895a82e7 0x1e3c300868b00aa 0x214347417991aa 0x1e9c3aa8f170732)) (q (w 0x23543c7880f1002 0x7040bc860b0daa 0x12dc25a85bd0a4a 0x1f4c3d484af0956) (w 0x2354279819d0f1e 0x9c581836100de 0x5cc11480090aee 0x5e6001841d02b6))) (q (q (w 0xaac19f86d90ea9 0x16f40ff81c1015e 0x21404b84ab096e 0x1f4c40787a90fea) (w 0x1bc46a878f0f4e 0x242bb8b0306c2 0x10740ad81730452 0x180c135860703a6)) (q (w 0x13cc013800302f2 0x5741e28da4810b 0x1b641a284af1d42 0x47c71782050a4a) (w 0x5e40e98603010a 0x2c0c1b088d509e6 0x153c2bb8003004e 0x216114806f02b6)))))) (q (q (q (q (q (w 0x13cc0ae897b1329 0xd8411488d500de 0x25e00180271606 0x1f5405dc1c10175) (w 0xb620bcc7f91806 0x1f1c40187cf0176 0x5e41ba80cf0f96 0x12dc2de8525067a)) (q (w 0x7fc04b84af0956 0x7c01288e70d52 0x1d4436e85f51c1a 0x18340ce874b0d16) (w 0xd8446a80090c1e 0x8a4037854f0aee 0x214289815b02e6 0x96001802709e6))) (q (q (w 0x3c42928e8f0f65 0x144c0128029111e 0x56c2a78173010a 0x2354004806f09e6) (w 0xc0138b030452 0x1fd40ff813e804b 0x1a2c13580859dca 0x23543c783610c02)) (q (w 0x1e3c1b08084812f 0xe5c3ac408591aa 0x3c0430580850daa 0x2161b0819d012e) (w 0x2c0c3038e831081 0x21446a878f00de 0x143c5cd80e501d6 0x13cc11480250b06)))) (q (q (q (w 0x1d6a04bc0270006 0xaac1b740cf8b06 0x33c0bb817b015e 0x7fc04b84ab096e) (w 0x1bc46a878f0fea 0x180c13581d306c2 0x39407580850c0e 0x13cc28782291736)) (q (w 0xc01380250b06 0x25c1b48e2e812f 0x39407580850c0e 0x942c18b9b0a1e) (w 0xc013836109e6 0x1d640708e8a804b 0x30446185831736 0x19f449f8cbd039e))) (q (q (w 0x2427980250cee 0x242a012c0030452 0x359463380ad075a 0x16bc2d6813707aa) (w 0x285c0708299004f 0x8a403785a30012 0xc8401280030bfa 0x9e2d18026810b)) (q (w 0x91a04bc1c5029d 0x2ea414784d519f6 0x3b4c04d81d31202 0x1dac39a8c190406) (w 0x21242fa81c10dc2 0x3a043d087b10fae 0x16dc420846d100a 0x12bc01380970b7e))))) (q (q (q (q (w 0x39406680cb0a4a 0x1c042851101c2 0x168c46a800909e6 0x942fe822900de) (w 0x9e001841b083a 0x6740e783ad0649 0x39d46b2878f015a 0x168c46a85af0b5a)) (q (w 0x35945fc8ec2812f 0x257c1f889de8137 0x2512057cbf9016e 0x4dc05780b7815a) (w 0x1e3c0ce84ff039e 0x26c2de85b91082 0x26e04b85a311aa 0x257c5e8812d09d1))) (q (q (w 0x73c0aa8c3117f2 0x21043c7819d09fe 0x1da42df85b70b76 0x106c01380970136) (w 0x24037851d083a 0x94001822911aa 0x13cc042851101c2 0x252a013c4f30a1e)) (q (w 0x21600381171b62 0x74c34182ab0ff1 0x13fc29282f9068a 0x47c7178205033a) (w 0x20f441a80850f1e 0xd842d585a51cea 0x25e0c08944810b 0x3a042dc85b7016a)))) (q (q (q (w 0x149410383bd095e 0x45c6fb82cb01ca 0x168c46a84f3000e 0x3afc126409b86c2) (w 0x17d457582071292 0x1dbc05f40af86c2 0x8a427980af012e 0x210205ac5fd0b46)) (q (w 0x206c05a85bd0b72 0x2d205fc41b11aa 0x5743f885b91032 0x74c25786830556) (w 0x13fc29282f9068a 0x47c7178205033a 0xd8405f88350f1e 0x235420e80850136))) (q (q (w 0x13cc288850f0836 0x2401280270006 0x25ca042c22900de 0xbe41a281d3078e) (w 0x47c7178205033a 0x16dc2dd88410f1e 0x107420d809b010a 0x9c1b085110a1e)) (q (w 0x2354004806f09e6 0x9e01280030452 0x15e46b289db0159 0x15a42d185af0b5a) (w 0x293c76b80b6810b 0x9c04285690b46 0x2400185fd004a 0x66a042c22900de)))))))) (q (q (q (q (q (q (q (w 0x1a841ff409b9d3e 0x4b41ef8c1f015b 0x26c4a2892d11a2 0x168c00480850b7e) (w 0xc2fe822900de 0x2160138569004a 0x208405789db012d 0x16ac2d685791766)) (q (w 0x235400484f30b5e 0x15a401285fd0b46 0x214114806f004e 0x3b5c4e4406f8006) (w 0x9c2b480250bfa 0x3a7c114806f0006 0x9c2b480030bfa 0x1bc0048edd0452))) (q (q (w 0x6444440278452 0x49c441406f8026 0x25e00c8882810b 0x4c00c80171115) (w 0xc2fe876e8137 0x279c1148009127e 0x6a2001c025004e 0x154c1ff400983d2)) (q (w 0x3b442a88ac804b 0xc013c8cf121e 0xbcc1af8e2e815f 0x100c3c783d5016b) (w 0x39c6ff841b1cea 0x2a7446888eb01de 0x2bc46a84f305da 0x2be50b88090b46)))) (q (q (q (w 0x9c1768a9d14d5 0x2bc40485a30006 0x2be65388d0804f 0x3382013c027142d) (w 0x7a44a380b7816a 0x2214176866f04ba 0x20340a681250256 0x266c070846d00fe)) (q (w 0x16946ff8e5f0836 0x2354279851d0b56 0x1a4a05fc0031256 0x266a060c2ed17d6) (w 0x2fc53440cd8a8a 0x9e01389f311da 0x100c20283a908d5 0x33e23583fe817f))) (q (q (w 0x2fc16d82e30aa6 0x218c05a8910817f 0x30b423688ad19c2 0x24a44878b030a22) (w 0x4de46a800309e6 0x100c20283af08d5 0x22f40adc2ed02ab 0x24e450b80ed02bb)) (q (w 0x5e607688b682e7 0xf9417688c51862 0x15140b982ed0806 0x4dc2d78a1702e6) (w 0x9c2de85b91012 0x9e01385af14d2 0x7ac332870f1b45 0x5ce1088552826f))))) (q (q (q (q (w 0x2c600c80170161 0xffc20282e308d5 0x60634c861282ff 0x21c36286c70c21) (w 0x1b8c37786b90742 0x63e1f38ecb0f06 0x24740cdc545122d 0x63c46785af033f)) (q (w 0x3b445684190b46 0x143c404818f921e 0x13cc495891f0a22 0x89a0d1c0270006) (w 0x97412a8c4d00d6 0x11ac0f38699034f 0xf84176893b0cca 0x19940d341a987ca))) (q (q (w 0x11ac45f81e70d32 0xf941f082ed0742 0x101420181a901da 0x9c0d1880905da) (w 0x79c34c8614834f 0x37bc2a941a98cca 0x284c47641ab83d6 0x232c26c854d06be)) (q (w 0xef40d5894701da 0xbb43328403080a 0x68c01381a713ae 0x4b47034027942e) (w 0xf8461e41a38e3a 0x1d412e41a78e3a 0x28640da41c18862 0x4b41f98a5f1b9a)))) (q (q (q (w 0xffa0e2c71d10be 0x367a100c3d50f46 0xfea101c0b519c2 0x243a104c48710de) (w 0x10ec2368ce117f2 0x143c4908a310836 0x319c3c187190d4a 0xc27988cf07ce)) (q (w 0x16ac2d788d50b46 0x21ba120c0e10b4a 0xc9419484930602 0x21ba126c70b075a) (w 0x234454e817f0746 0x3b4101820084cb 0x384120824d04ca 0x1cec13388d509e6))) (q (q (w 0x16ac2d785a3004e 0x202c53342018b4a 0x8061008a168407 0x906009801910d5) (w 0x100a126c003033d 0xe8c235828f90de 0x80a0bfc17f0762 0x5fc1264203875a)) (q (w 0x63a100c0270402 0x144428780e117f2 0x5fc00184f3123e 0x22120c7c201004e) (w 0xc94181812b03d2 0x2e34100c32904d2 0x1474283870b075a 0x177c001892b0e4e)))))) (q (q (q (q (q (w 0x203405a878e849b 0x266c20d807f1cea 0x2354279851d0a1e 0xa4607380ef01c2) (w 0xf544068a0502d5 0x9720b5c72512c2 0x2f214cc87103ce 0xbac1a088a70922)) (q (w 0xa64242811105a6 0x266c03f8669029a 0x1e743d6848f00ce 0x33843c4878d08da) (w 0x5ac1af82f3016a 0xecc14889d70a1e 0x3b407780e71196 0x24ac46a84f301c2))) (q (q (w 0x16942d585af0006 0x1474392824d128e 0xdfc437416b942e 0x164c57183ff0312) (w 0x119c07688cb0766 0x21ba126c9cb01c2 0xa4620283ff07ae 0xe8c350886f18ad)) (q (w 0xa764b082998522 0x24ac0b5824d0a21 0x9c00184f3031e 0x5ae1fa8db8804f) (w 0xc5205bc4f3016d 0x1fec240418f8db2 0x4c00b80968577 0xb0e313820c812f)))) (q (q (q (w 0x24720c7c18f0ead 0x1dc43542c784d2 0xc0ae891c85ab 0xc09088ac82bb) (w 0x9c05f85830b46 0x15a40018daa8243 0x48609080bf004e 0x22bc001815b121d)) (q (w 0xb5e09080270b06 0x243c16b817f1289 0x2a82090c1210006 0x3fc47b42d78262) (w 0x160c0ae42d981ea 0xdca0aec0270aee 0xb43c782cb02b2 0xbcc05b83190a26))) (q (q (w 0x1f34279835f016a 0x257c0bf891082b3 0x71447542fd8006 0xbf20e2c8311252) (w 0x15d4420815902ba 0x15e446a85ab1766 0x484013854f0b5e 0x23ac551888285fb)) (q (w 0x3d407f88311252 0x5fc46441c5838a 0xc17e81c5115a 0x5742d780270af2) (w 0x338428941c58b46 0x36942e0848b10c2 0x56442942fd8a9e 0x153c17e8bef10ae))))) (q (q (q (q (w 0x272217ec4f3016a 0x5740e2891d02fe 0x56c458415d8006 0x218c45641c59222) (w 0xc0e2815b0613 0xeec1718b1e861b 0xf8414882670806 0xc2c3a4830d0643)) (q (w 0x71418485a30242 0x2640a7430d8006 0x168c00181c5061a 0xc360bf895e829f) (w 0xcde49480991221 0xcdc18680990641 0x5bc18585a30006 0x9c0a785830242))) (q (q (w 0x574001819a829f 0x15140ad88b68643 0x576190815d066f 0xa1e143827f0179) (w 0x77a161c2c30dc1 0x21943ec86e10c06 0xe441b987990f12 0x144c016838b02ea)) (q (w 0x3b42c18a63062e 0x2d417988b302ba 0x4840a7833106be 0x9c2a7800309e6) (w 0x1c3c0f58b2c8243 0x28940f18e7a829f 0xfa413d415d864a 0x15dc534417587de)))) (q (q (q (w 0xa420efc121004e 0xa7449543218766 0x4840ef89f30006 0xedc0808200853b) (w 0x39d40ac89470e16 0x15e42ba8bb31196 0x177c2d785ab0e4a 0x153c393851d0a0e)) (q (w 0x2614001892b004e 0xa7409081df13e6 0xc6f3892a82b3 0x80609081df13e6) (w 0xef41268dc507fd 0x179a126c2f31426 0x3b418b833b8712 0xbcc12688ed05fa))) (q (q (w 0x564100894706be 0x26140ef89f3053a 0xc01381211256 0x4861718b5c804f) (w 0x2f8a0acc0ef0fe5 0x44461141df8dd6 0xc487891113f6 0x14416a854a8403)) (q (w 0xc1c28880e1029a 0x1c741f0890d06a2 0x13cc28e85071222 0x93600185df0e4e) (w 0x285c14ec0e104d1 0x177c393851d0a0e 0x2d3c26485dc85ab 0x18ac01042fd98ce))))))) (q (q (q (q (q (q (w 0x44416a824c8043 0x20c4494424d93f6 0x48401043679222 0x5fc4af88c907c2) (w 0xc1b389fb0222 0x48612685770af2 0x2a7426582c10151 0x22b40af8a490362)) (q (w 0x1dc448886b037a 0x177c0a68e2900da 0x141c2f4891707ce 0x144407088cf0a3a) (w 0x2d3a126c72709e6 0x100452186e30d8a 0x24a445683b31b96 0x9342b485770af2))) (q (q (w 0x44408e88cf07ce 0x9c090800313f6 0x27ec08882d4849b 0x180c0d086e08583) (w 0xb40c981a18f32 0x3845318b7f0a26 0xbcc46a807f029a 0x23245d889451332)) (q (w 0x44408b811f02fe 0x13cc28e850713f6 0x15e42bb85df0e4e 0x9c090824d0582) (w 0xc5c0ee81a08243 0x6a0d0c5130632 0x7760098019002e 0x82126c0bf1259)))) (q (q (q (w 0xf8420182e3185e 0x806100824d05ab 0x172c1f382cf0049 0x27ec088811d119e) (w 0x96001891d121e 0x920d7c15f035d 0x9c0908201017e 0x156a012c1211dba)) (q (w 0x19bc36842018e5e 0x2544af424d89ce 0xdae0168192812b 0xdce45e82d904d1) (w 0x2e0c4e483b107f9 0x8416b82e306e6 0x1c9c28e850707c2 0xdd66178003123a))) (q (q (w 0x15c4370860317b1 0x144c290802d0e9e 0x298c18b8c2d0a22 0x9a44e480e106ff) (w 0x254c1af82f302fe 0x14742838c2f06ea 0x24744b7872709e6 0x6841b543758006)) (q (w 0xdae28985110632 0x94090802706e9 0x71419b830886eb 0xdd401280ed0006) (w 0x62c2c88016870b 0x9ec17382970152 0xe840b081630802 0xb3c0d88783099a))))) (q (q (q (q (w 0x22b42e583e7154a 0x44408e8337119e 0x9c001838513f6 0xdd401280ed01c2) (w 0xb3e1838e08852f 0xc0e282d50611 0x71614b80271702 0x7141af82f306fd)) (q (w 0x94090802709e6 0xc32090c29711aa 0x716001836705aa 0xb414281a11c75) (w 0x298c18b85110a26 0xbcc05a89fb022e 0xa5c09081c506be 0x94013800309e6))) (q (q (w 0x5c120402591aa 0x1be00b806e8243 0xb020d0c3d704f5 0x15e446541c58aee) (w 0x47406088ec8483 0x251c4fd832f12c2 0x94001892b004e 0x15e419088ca852f)) (q (w 0x3840e289f3142e 0x272c4fd811104d2 0x94001892b004e 0xb56283851d0e4e) (w 0xbcc05a811706d5 0x38416a896106be 0x7144fd811104d2 0x13cc28e85071396)))) (q (q (q (w 0x24ac4c280270e4e 0x9e14b80250006 0x382437d865b1305 0xa4460f86a0852f) (w 0x94066802685ab 0x362c0de8370804b 0x1c2c6ba40278aee 0x21ac18180271252)) (q (w 0x534448807700da 0x16b44fd81111c52 0x1c9c28e85070bbe 0x9e0708003121e) (w 0x9c066c5451239 0x1b46cb40278006 0x4040a68c4b00ee 0x24a445681110e16))) (q (q (w 0x16b472f857913f6 0x33400184f30a22 0x9e001890f004e 0xb2c106c2b10419) (w 0x4045fc42e79bee 0xc01389168613 0x5841044027804a 0x24a186c1890413)) (q (w 0x6141fd84a305d6 0x8261048487061a 0xb0a186cde712bd 0xd041a1876d078e) (w 0x1b8431188428587 0x3c9c753836d00aa 0x3a0202ac72d0ee2 0x116c190c6e10c46)))))) (q (q (q (q (q (w 0xae402683cd022a 0x12c4204883d103e 0xcde27985210ee2 0x15419b83390641) (w 0x102402684b1107a 0x15c428985210ee2 0x27dc50b89fb0afe 0xc8601284f30e5a)) (q (w 0x237a19bc86f04b5 0x2362163c2c70abe 0x7a416385450182 0x1c9c28e8507064a) (w 0x30445442c78006 0xb1c1c483ab1636 0xb1e01285ad0b7e 0x14746f380c117a1))) (q (q (w 0xb1c1b3c0250ed2 0x404540436b81c2 0x942d68b81058e 0x21bc12e42c786d6) (w 0xdae0f58e130cd2 0xd9a1b6c5e711bd 0x532163c027058e 0x6ba1b3c06b0256)) (q (w 0x16b476e41af824a 0x121a163c2c7004a 0xdc61ff840505c6 0xec41d1886f0d25) (w 0xf740d0437586e2 0xdfe5c982d70343 0x2ec4464870b1611 0x15a42bc811119a6)))) (q (q (q (w 0x177c16081c513f6 0x94393851d0a0e 0xc9412783fa838b 0xeac58d8a80849f) (w 0x4440a6824f0712 0x944fb89fb077a 0xb0601382c7038a 0xbfc42f80851cf5)) (q (w 0x78c5128bf9061a 0x93a042c32503d2 0x4445af814d090e 0x379c4fd832503c6) (w 0x2ae2042c0850662 0x2d7a127c3dd069e 0x2e9412789fb0182 0x1da41608085075a))) (q (q (w 0x21601382c7004a 0x254c4fd811d06d9 0x27240e288f706fe 0x379c76a41c5838a) (w 0x1ac12941c5838a 0xc8c441886f0426 0x7141d6839f174a 0x38407b81050642)) (q (w 0x2161638027010a 0x14742838c2f04d1 0x47449641c58e4e 0x30c40e2421385aa) (w 0x7160428027058e 0x23445e381110425 0x384190894506ea 0x9c1638085038a))))) (q (q (q (q (w 0x1d443d4027804a 0x7160d7887a810b 0x257a109c82d1391 0x1d40e2424f86ea) (w 0x3c4446c812d029a 0x384076885f0a8a 0x168c01384f30a26 0x71601285690b7e)) (q (w 0x237c03f812d1c09 0x16b427981c5131a 0x13cc28780250b7e 0xb061448314838b) (w 0x942d681c51e49 0xb1e26e85f0838b 0x16b400181c5033d 0x2c9413d41c5804a))) (q (q (w 0xf7c56a430d82ea 0x16fc2d68a6b0643 0xbb42a6434f804a 0x22c42df88d306db) (w 0x13cc0138025185a 0xd3c469824f069e 0x9ea127c0250b7e 0x5840af886b011a)) (q (w 0xd440da81b100ae 0x15a460e83df0742 0x2bda02bc911025a 0xc3c07786e10c02) (w 0x15c50d8b0f0a22 0x1cb47428c2d115a 0x16dc2d1802709e6 0x233c0e284090b76)))) (q (q (q (w 0xc12780250b7e 0x30741ef80ac80af 0x15c4948911025a 0x168c2df824f119e) (w 0x1ea202bc0250006 0x143c07380ef0f1e 0x59406f408d8a26 0x151443d88b701ea)) (q (w 0xd541b9827b0de2 0x7479282d71572 0x454370879905e2 0x1fe41e6862304fa) (w 0x20d440c8055087e 0x15dc403883d08da 0x147428385710f52 0x3a1408883bd0e4e))) (q (q (w 0x23415c8c2d0e5a 0x14840268d590962 0x35ea02ac4f311aa 0x2b9479380e701de) (w 0xae402a8a1b0a22 0x27ec2908d59009a 0x13cc39689f711aa 0x15602b8027004a)) (q (w 0x27ec08882d51da9 0x952046c05500ae 0x22da056ce6903f6 0x220a06fc999143e) (w 0x20b401c88c901ea 0x19bc12e8d7704d2 0x141c06f807f05da 0x84a0b2c7270a3a))))))))) (q (q (q (q (q (q (q (q (w 0x44427981651622 0x15402b802713f6 0x5965fb808d811a 0x15e44588a1f12bd) (w 0x23402a816512a6 0x285c088829c80ab 0x1c9c28e850713f6 0x23402b894d0a8a)) (q (w 0xc0cd805580aa 0x24442bb8d80811b 0xc02a808d123a 0x3384790815882cb) (w 0x143c28885e90bca 0x94046891d02ca 0x14840268913004e 0xc02a89fb09e6))) (q (q (w 0x189c21f405580ae 0x1fb43b688390dc2 0x147c16183430682 0x39c465b40578b76) (w 0x22cc179835f0e5a 0x1d4049408d8662 0xa940c58e031b9a 0x266445b8e930766)) (q (w 0x3b44f685450906 0x5962ef856901c2 0xc64245802d1cb9 0x2340b2819b8a26) (w 0x15c2928111022e 0xd7c00185b70b76 0x22cc27980b505e6 0x15401380250662)))) (q (q (q (w 0x5961408e96811b 0x22dc0e2c36d11b1 0x84e28980ed0a8a 0x1e3c3fa83c71df1) (w 0x3c9c01682850f32 0x122c6578319049f 0x27ec08b82130a1a 0xbcc1af808d148a)) (q (w 0xcc445984f3016a 0x15401380251556 0x1fc701819a811b 0x15c2928111022e) (w 0x16b42db85bb131a 0x2d4179835f0006 0x9419888b309e6 0x66e0468055004e))) (q (q (w 0xc6418b848b049d 0xcc445982f30a26 0xa2c14080bc8427 0x2f41438314817b) (w 0xf042f687f5037e 0x3be425484b9078e 0xbcc1af85751766 0x1f4c52283311166)) (q (w 0x45c14e8212817b 0x66c52289fb0222 0x1c9c28e8507011a 0x9427980b506be) (w 0x37a046c055004e 0x149408882690a8a 0x14742838ecd00ae 0xbcc1af80030e4e))))) (q (q (q (q (w 0x2dc07680e1004a 0x144419888b3016a 0x9c02a84f3011a 0x286c1e08ec680af) (w 0xdd44cc419b93ee 0x141c134854511b2 0x17d40e6424f81c2 0x1214718842108da)) (q (w 0x93a0e6c5e50952 0x15c4fd81110336 0x144407380ef0f1e 0x2d4393851d011a) (w 0x2aac19888b309e6 0x15e02a8027004a 0xc01285ad033d 0x2f4066408d80ae))) (q (q (w 0x1e3c3c4879d00ce 0x245c07680ef016e 0x291427980b50426 0x22cc04689fb022e) (w 0x94555835f0662 0x15c0018055004e 0x15140e6891c80cf 0x2dc417883b122e)) (q (w 0x19c287851101de 0xc02b808d148a 0x22cc27980b505e6 0x15401380250662) (w 0x9e3fe8400804b 0x16b402ac5451385 0x264c33c867d0ee2 0x18b44ec4057804a)))) (q (q (q (w 0x19ec33c81fd0432 0x27ec088835700cf 0x23600180251246 0x24fc00180bf1245) (w 0x15e012805713d6 0x239438e83f306a5 0x1542d685af13d6 0x2564001892300ce)) (q (w 0x19f437082f105e6 0x264c27980570cf6 0x1c744f54003804a 0x19e40018771011a) (w 0x1b84179895905e2 0x15c33d84f30cfa 0xb6c1d04003804a 0x1561488585004b))) (q (q (w 0x15e17f87050ecd 0xf7c20180250521 0x1612012c5bf11a2 0x24541838e7b05c6) (w 0x217c617814d00ea 0x28a012c0250e2e 0x92033c2b9051a 0x151c49c402581c2)) (q (w 0x6e4468408d8b5a 0x224a05ec12d0bd2 0x2f40708dcd16f6 0x2342a389390af2) (w 0xcbc4a18025115e 0x25e41088008804b 0x3844f88c2317ca 0x38e42a9400985fe)))))) (q (q (q (q (q (w 0x1c5c3828329011b 0x2607082ff0012 0x168c2d781a311a1 0x2f605e890c817f) (w 0x2fc05e8305051d 0x22bc2a389390af2 0x251c38b83e100aa 0xc01280091286)) (q (w 0xeac08489788013 0xbfc0ae40258006 0x28840f181a0817b 0x25fc10b835706a2) (w 0x42401280bd01f2 0x9617f80030756 0x96012810100ad 0x15e66a8b9b13dd))) (q (q (w 0x354098810512fd 0x13cc00188c700ae 0x154c0d08ab8817b 0x2e6c51640bf8752) (w 0x35c4bf40cd89e6 0xd4413d8217070e 0x39ec0d086ed1572 0x33462c8b2d03c6)) (q (w 0x231c02b80bd017e 0x15e17f800309e6 0x2d0c2a981a11ad5 0x1c1438b82ff1b9e) (w 0x23617f808c817b 0x2f602b81470179 0x23473d81e31891 0x9402b8717017a)))) (q (q (q (w 0x96a012c00905fe 0x743ca40579d2a 0x2f65cd8a84811b 0x2f40018d211285) (w 0x22bc001894309e6 0x26004802500aa 0x25fa012c65d1b21 0x27ea05ec1250256)) (q (w 0x2a4410440bf8b5a 0x23a2066c3ab0212 0x244ae89f90182 0x40406640d78006) (w 0x57c71e83288213 0x27c207cc30301f2 0x35e00180d71012 0xb1a0aecdbb11d1))) (q (q (w 0x1aec367419b8b92 0x7362e88974833f 0xc06b8de713dd 0x216181808481af) (w 0x35a104c48707fd 0x15dc63142138a8e 0x26004894c849f 0x244fc810911b1)) (q (w 0x266c3898dea8213 0x35c3828109050f 0xd9c042814c8213 0x1ac55e40858656) (w 0x3dc082887b0cda 0x2262042c705010a 0xdc2145cdcd16f6 0x444042828b0646))))) (q (q (q (q (w 0x23642bc85ad017e 0x35c4fc88b7131a 0x35c3828109050e 0x220a004c0090426) (w 0x2662042c07500d6 0x2606b85490012 0xc9c180886f0809 0x22084c705075a)) (q (w 0x82446c421397f2 0x22dc4c685791b76 0x84c08083230a8e 0x35c004810903c6) (w 0x2ef2004c0d70a92 0xec72140d7809e 0x1012084c6170c26 0x29ea109c6930536))) (q (q (w 0x1dca004c0090006 0x34fc39c4287856a 0x1a5c21186148517 0x7362ec81cc851f) (w 0xa466e08ae90211 0x2824262886f00ad 0x8647048297060a 0xa76352863e852f)) (q (w 0x185a152c02d1595 0x35a161c6e30dde 0x14944fd8343095e 0x19c44c840d789e6) (w 0x2eb420942c78cba 0xb5e15e822685ab 0x1f0a191c25d04b2 0x31aa193c57f0ae2)))) (q (q (q (w 0xac4632434f8712 0x1a421bfc34306e7 0xfb459243859c56 0xe6e61688c6870f) (w 0x21341cd439d86da 0x2f2c4ae439b89e6 0x23a42df839b076b 0xc27989f1073a)) (q (w 0x56c5c188c68737 0x27bc00480030736 0x1c0c67c439b8006 0x4c443d439d8cce) (w 0x58c0c343b7824e 0xfa60018a3c830f 0x1a9472d86351335 0x264401286e70e2a))) (q (q (w 0x22da012c2c70a92 0xfb66c482c7909a 0x23641f6843d1335 0xfb617685491a9a) (w 0x266c54e845311b1 0xfb44a682f31b6a 0x942fa84f305da 0xe6c00483e90a92)) (q (w 0xfb62a4898e804b 0x153445b439d873a 0xcd44fc8b6d11b2 0xe742a4894d05e6) (w 0x15244cd439d85da 0xe741f6864307df 0x941cd800907d2 0x962a489988013))))))) (q (q (q (q (q (q (w 0x3972004c0090736 0xa721cdc43b0872 0xb4289429d886e 0x23a20c9c3190326) (w 0xe761ba817f1746 0xdd447482990769 0x260018009073a 0x20421cecbcb11d1)) (q (w 0x6841fe43b5850a 0xfb62a4894c87d3 0x255a1f9c0ed1195 0xa641f643f58532) (w 0xdd46ca88d887db 0x28e41f684f30a92 0x103e2a4891687db 0x106e1ae82f30939))) (q (q (w 0x64a21dc1d51e3d 0xbcc2798117023e 0x22da0c9c41b06ba 0xb4c0be44518a92) (w 0x64c4fd417d829a 0x179c46c445b8b5a 0xecc4fd811d0a92 0x103c22d80ed08a2)) (q (w 0x23541f68a390b5a 0x16602c844a88a3 0x1ca42a487171299 0x116c4168bbe88b7) (w 0x182a228c4510e02 0x1e9222dc5f503ae 0x266c45b8ae30d8e 0x119638087290a92)))) (q (q (q (w 0x1194233c71307dd 0x33e6e480ce88cb 0xec4350846b180d 0x1574360877c891f) (w 0x29b44828a430b3e 0x1cec247873b0e02 0x1ca42a385491336 0x11940b787010a0e)) (q (w 0x319a228c45108ce 0x119639d877f0992 0x1dba233c3ad14f5 0x123e3938a7b0cc2) (w 0x2fd4393890b14f5 0x1c9c233848f0dda 0x11621f6c45107da 0x18fa228c35315ce))) (q (q (w 0x1a7423544678d66 0x394434e862a891f 0x39442478a6c8923 0x1ff435986d08927) (w 0x1cf439f89751a66 0x10045f187fc896f 0x388c25b8dc68973 0x1a5430886130846)) (q (w 0x12de32985f90e0e 0x388c21883b10935 0x19443088613007a 0x13162fc87070d2a) (w 0x23a2264c11f0a45 0x231c1d98a230bce 0x13361f684f31622 0x2b8c266882b13e1))))) (q (q (q (q (w 0x27742798b11118e 0x257226cc3ed0006 0xc26c84e9905a 0x1dbc4a144d987da) (w 0xc00484d909ff 0x28ea26cc5fd07da 0x13661f684d90006 0x13644e9830b096d)) (q (w 0xc00489dd132e 0x121c0ae44b787da 0xeb41ff8405108e 0x231c2bc8309118e) (w 0x12dc4a1815d8612 0xc51e800307da 0x12de03b8da08613 0x13a226cc06d0299))) (q (q (w 0x133651e83ed099a 0x1ac4728848f0d95 0x13344f885139056 0xfb44ee83090c8e) (w 0x5760ae8a3c899b 0x185a297ce291149 0x250a2a7c42903ea 0x5761f684cd02ba)) (q (w 0x126e0fa849b0861 0x1b4a266ca7f124d 0x1ff421188a309b6 0x155630986110e7a) (w 0x131648b84c512d9 0x1a8445f86b5158d 0xecc32388ad0c9e 0x247432789be8aaf)))) (q (q (q (w 0x1b2c27386950abb 0xcca273c6470da2 0x288c470457386c6 0x24422bfc2091e1e) (w 0x82441688cf1446 0x1ff447d857f0c9e 0xc240ae840505d2 0x155c58884e68aff)) (q (w 0xe8c35087fd0d6a 0x13cc28384c50afe 0x139e0ae830b0612 0x39a4365869503f5) (w 0x1a8448186b504aa 0xbb453f83b10746 0xc2432384e70616 0x23ec37a855489cf))) (q (q (w 0x155634a870717ea 0x23046d78b111381 0x15541d183b30ffa 0x191c4908b1d0d2a) (w 0x238c51183f48aaf 0x139c4c8855706ea 0xfd60ae830909e6 0x144c273cd9913ad)) (q (w 0x131632384c50aaa 0x193c365869513ad 0x144c350892b0d6a 0x155e1d186470ffa) (w 0x13122bfc6bf1c9d 0x1afc31e44c58aae 0x17e44cd87190aaf 0x95412d81fb00fe)))))) (q (q (q (q (q (w 0x1a8443789031cd2 0x131453f83b10746 0x7ee18586470a0e 0xe8c35087fd1525) (w 0x191c58e869517ea 0x5fc49044c58e76 0xfd40fd89e1098a 0x243a0fdc15d0612)) (q (w 0x1dbc1fac93b0c9e 0x184424d8932898b 0x17e434a85550c26 0x191c28384c50e0e) (w 0x126e0fd815d0612 0x1a8434a87fd1c65 0x126c1d183ad07ea 0x7ec0ae83090c8e))) (q (q (w 0xcda262ca7f0937 0xeb4481893300fe 0x126c26283b10746 0x126e0fd83090c8e) (w 0x131632385551639 0xeb42628de71241 0xc2424d8991127a 0x15a0aec1fb02ba)) (q (w 0x1ad436888ff097a 0xec448182ed0d42 0xb3420140578746 0x306a0fdc6950d96) (w 0x1c945e54309825a 0x11d224dc51d11da 0x20b4169895d174e 0x231a25ec30b15c6)))) (q (q (q (w 0x13cc51e84bd1622 0x13fc25ec009124e 0x265c2aa89d30012 0x198c25e89d2898b) (w 0x198c27f8997098a 0x12f60048997098a 0x191c325855513a5 0x265c0ae84bd099a)) (q (w 0x155448f44bd87da 0xc3238a7f122e 0x12f4001864d0c92 0x64c27444bd82ba) (w 0x235451e85ad13f6 0x64e004892701da 0x1316076835d1655 0x27c4262883112b9))) (q (q (w 0xe2400489270326 0xeb44a183b3118e 0x7ea004c3ed097a 0x191c32589d30ffa) (w 0x1fc6f683368327 0x265c0c9892710de 0xe8c0ae80090c8e 0x261f684bd0d42)) (q (w 0x64e19b82c90d95 0x21bc03f86a10d2a 0x1d2445680df117e 0x24720fdc3b30746) (w 0xfb648b891f1cce 0x9343658695137d 0x93603f83370592 0x236451182991299))))) (q (q (q (q (w 0x2d941f68375049a 0x1a8400186470ffa 0x191c25e81fb0746 0x2400186490c9a) (w 0x2a54495433782ba 0x5fc4cd43ed923e 0x1ff41f68b65049a 0xc324864d0c8e)) (q (w 0xcdc0fd83a30d42 0x19243268647097a 0x7ee0ae80090006 0x1fc350886f0325) (w 0x7ec499890f1452 0x12f41d683a30e92 0xc324864d0c8e 0x2572004c15d0012))) (q (q (w 0x11ac2bf415d980a 0x15520c9c6a10762 0x304c33941fb8cc6 0x93617f871d07c2) (w 0x237a19bc487004d 0x5c43d43ed87be 0x2b225ec0190026 0x1a82056c9550422)) (q (w 0x1ff2262c6cb0d6a 0x7ac14844cd91f6 0x119e22084668523 0x1c6413d89030aad) (w 0x13fe2c6876089d3 0x155635886b31925 0x265a2abc69d04f5 0x378a2bfc6570cb2)))) (q (q (q (w 0x1acc6de45818e42 0xee435c84e08b23 0x192c66843a7874e 0x13860fe829c8773) (w 0x36722cfcd1904f5 0x5d425945b98ca2 0x16f626885ec82eb 0x17062e885d90979)) (q (w 0x39522e4c5d10241 0xc522e5c75d0dea 0x1343f945f78876 0x182e0e883148c07) (w 0x14ba311c0ff1689 0x1734280452f8222 0x189e17f8e368a03 0x119a147c663051d))) (q (q (w 0x192c58044678cb2 0x153e387854e8c87 0x164232bc7211a31 0x10345d745918cb2) (w 0x199e2048cc88cbb 0x18e21fbc64d07ed 0x235453a463991aa 0x19c62058bbc8cdb)) (q (w 0x4fa33dc40b1d81 0x102c740413f8c9e 0xe6e205839a8d07 0x3b2a148c70f0521) (w 0x1c173440b87ce 0x116e325845a85cf 0x2b214bc65b052d 0xd7421d40ad84de)))))))) (q (q (q (q (q (q (w 0x1a3e32e8dd28877 0x19ea06bc8d501ad 0xe5460a467b808a 0x6be07a81ae8d57) (w 0x39c2056c2db0159 0x1cfc2ab46c186be 0x29ba2abc7610ec6 0x198c53046c7877a)) (q (w 0x1c0643b86ac8d93 0x8c2381c1630361 0x3b44584705858a 0x22dc07689328e2b) (w 0x1ca61f989468e2f 0x24823a5c96d122d 0x1d3e58e891f0c92 0x1d4648e864d1381))) (q (q (w 0x1d66495864d13c1 0x2be406184e10eed 0x125421840c38b5a 0x1bec1aa444f889e) (w 0xa6c72a44958dde 0x13a23b3c5f90b72 0x27823b5c86f162e 0x27023b6c9d70c92)) (q (w 0x1fc568477394e6 0x187e30f85208f0b 0x1c2c1d28c8704f5 0x1e6e32489908f2f) (w 0x3a5447f47a1931e 0x1e9e13a86b505ba 0x1ea637a86e70ec1 0x385437d830509d1)))) (q (q (q (w 0x83a274c2190c56 0x165409040438086 0xf84232420f8b12 0x1eb62cc8dca8f57) (w 0x6d23d7c8ab0bd9 0x107c30647b18142 0xafc13d441f8dba 0x16242ca81dc857f)) (q (w 0x17e40f68acc83bb 0x163c2c988b88f6f 0x105c20989828b1f 0x13e4399855a8b27) (w 0xe443fc455b8b6e 0xbd418b47338716 0x191437d8e1485eb 0x280421b86a5077a))) (q (q (w 0x1c84291852714ca 0x13862708a648f73 0x30e2d68a010185 0x47c1a1804f0a4d) (w 0x1f1e08887b88f7f 0x10ac00b80190821 0x744002442b885e 0xcc445982f303ae)) (q (w 0x1f2e1d38ab2800b 0x1f3623784730bb9 0x14823e7c4f90a45 0x1ecc07946038c06) (w 0x2aa23d9c8d50f12 0x7fc57f47d389f6 0x2f3429047d7878e 0xb3e09382ce8fb7))))) (q (q (q (q (w 0x1f6e50087db0eed 0x1fea3efc2df0805 0xb2c3e984690562 0x10ec27d81171bee) (w 0x2dfc14282f3170a 0x47c648446994c6 0x11a617984690fcb 0xcda259c1a10965)) (q (w 0x1d843b1873f0d3a 0x38c0748794866f 0xe2c39984690ec3 0xe2419b8599117a) (w 0x2aac46f89c30e12 0xcde3eb82f30fca 0x73c4df86950b71 0x247419b83151b1a))) (q (q (w 0xbcc55588df06ea 0x1c2446a882d12a6 0xd7c78c4337938e 0x14fc4e389cb066e) (w 0xcdc29f8938866f 0x58c70843378a86 0x1d863b0873288d3 0xa6446d8aab129d)) (q (w 0x6223f3c00906ea 0x22e40cd88ef08d2 0x269407087610b1e 0x1c1c2dc419b8712) (w 0x73c51589a108d3 0x1d245318b850b1f 0x36342c783148fdf 0x1f9446d87ef0336)))) (q (q (q (w 0x253c17987d71556 0x1f9c2b98919105a 0x26b44cf88d50e92 0x2419b89351352) (w 0x2419b899f0a8e 0xcde1798d8c8337 0x1c742c7c3e10fed 0x101416286a08fcf)) (q (w 0x1c743d547ef8806 0xc7417b8c328f57 0x1fce1038e0e85ef 0xff20c9c1930925) (w 0x1e0a247ca6d091e 0x83c2e88a43151a 0x36cc50a87090242 0x162467e449387ce))) (q (q (w 0x1cec3848a4317ea 0x130c22547f7942a 0x1a5432887668fff 0x1fce08e87f28ecf) (w 0x275a400c82d12c1 0x147c2008845099a 0x81c5378343077a 0x2784416896105e6)) (q (w 0x100a28fc5731256 0xe8c23588038ffa 0x1fcc48b480d8762 0x168c4c888d914e2) (w 0x11ac24786c50f06 0x1f9c4068a6d0d3a 0x15cc2a087090012 0x123e384819302fe)))))) (q (q (w 0x170635085c102d5 0x1a1c0eb83b90135 0x290c53687f70b12 0x36cc50a87090b82) (w 0x15042e0c49307ce 0x15044cd47e786ea 0x200e2438802901b 0x205600483ad1481)) (q (w 0xbf40048a251481 0x177c536869d08d6 0x290c2c485190a3a 0x1fca17ec709102a) (w 0x1bb4781451986c2 0x2a6c6a887a90f2e 0x797875a 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,66527433515093),(2,144294180105450492389471091393669242175492),(4,16979255381),(6,1805979735667294212),(8,963870386419851397),(9,119860593524869),(11,119860593524871),(12,119860593524883),(13,702641815212294172),(16,1148518521837527190),(18,16913473660),(19,12752224442),(23,103366240837765),(33,10847144912193109417993),(35,69827377356839),(42,12282306717),(43,76473118420324671622193321),(44,963883583378350223),(51,274855635860932423614562992156),(55,981897982156128310),(57,7674750854955835465861),(66,1135000024628928636),(67,140200350449823),(70,1824030971037630470),(74,9297839136966555172918),(75,1135026966690889852),(76,140204712902839),(77,1035947774888738918),(78,104465752785070),(79,12148007057),(81,32038784983802034472189980),(82,9408979013656820613174),(83,17613609731753707957505723450309787652),(86,70126110063690255224832054),(87,1148516872367800350),(88,981897982156111924),(89,6641575533349660557364),(90,4464503924088960884743),(91,1012671525351600718481382088725),(93,5841571674518847198156731424276488),(94,1116980128896811128),(95,572010484829167638),(96,12148088991),(97,574473998380409084107030986807),(102,815244451958202516),(103,140204712960188),(105,747666814557536356),(107,2069021206831045989283046283689988),(110,76473007690310728194367508),(111,109962505191452),(124,6936791010669057196179),(125,959367336615452819),(126,123159597981865),(132,604184865318429938479321612437),(133,117110270763165),(134,846773495492722782),(144,981897982156013608),(155,1031432078955454612),(156,968373436358566035),(159,36573732533369792400506916),(162,74357940935336641697374386),(167,1031427681043259561),(168,125906229543069),(169,36874525164759746403885085),(170,17114202269),(171,999899734738272415),(172,25691666153878105062809606),(173,17114144925),(174,74960116142588407275249749),(178,252230719546728493),(180,6936768475076586381399),(181,140202632143007),(185,851280947035054247),(186,1040432130780553366),(188,900805693085753365),(190,53500502207759377060143142),(191,17114833065),(192,9003056068993060544676),(195,8117553768172308562060),(199,4612100382582213353508),(201,140204713083111),(205,9372085527155850346583),(206,31435281412775142526058503),(207,1062963875161702575),(208,12819292332),(209,140202632208543),(211,140202632208556),(212,125907236135081),(213,1044961020316393641),(215,999920074226901139),(217,1107989974220185766),(224,574468258824028433212132106404),(225,1139514621653581852),(226,109962505461790),(227,995412079304810661),(228,139102986404013),(229,572010485164728352),(230,9408956492908697215096),(238,9335047913926496059420),(239,75566903486297736943493277),(240,10773348927599370608644),(253,139103590490300),(256,4612109407376003186714),(257,140204712566953),(260,12617875615),(261,468430991934283783),(262,10847144917140509089798),(263,9335047913926496157736),(265,11812511903),(278,140204511649982),(280,140203236565158),(282,32040223973969267557703684),(288,9371648620262064889941),(292,15100870713),(293,468430992672546863),(294,9408979014753715658920),(295,54708505492010290637348932),(296,468429893160902701),(305,32040223973969267557703701),(306,9408978987264984383518),(307,140204511576247),(308,74961665921338910543364244),(309,563003834994483255),(310,1806001728584532012),(313,119989097627488584571437060),(315,6530890553210060480550),(316,563003284902903825),(317,12483674284),(323,572024227046481959),(325,1148553159809269919),(327,125907840344228),(328,70126147101307335890870441),(331,8523359642337515217046),(332,16980041897),(334,1044962118283944007),(336,688320656035441644330211852306),(338,25691887528330433782775813),(342,4464494902046164852741),(345,1099008066954502340),(349,32040297805993102333558828),(351,105015844151468),(352,4021660454836207239213),(353,1112516666678870180),(355,13423271964),(357,391847256200241171),(359,127005875314835),(360,118208171507848),(362,9076694401208206639236),(363,1035927981732978822),(364,1008892638194090080),(366,127005338443912),(371,88859811269310238687559699),(378,270248416993779732),(379,1703910594448895943285271798513670),(382,77078356012287495479418932),(388,1040435979809628319),(390,67102135280663800726134934),(392,67958890870525027017198196204792758278),(399,9371909846632638414880),(400,12282306719),(401,70126183859670450447646854),(402,103366241058964),(403,2535563671855448907461402672087084),(407,1499317),(409,11274756136),(410,38388006895679902000291895),(411,3726512549656988655657),(413,1302589),(419,14290539747243178506192709895837499396),(422,100615448461398),(423,11811676221),(424,104465886920854),(428,1107989974220185750),(435,92919404068999),(436,68726725247027),(437,1031434827734524040),(438,11342700701),(439,37782916774042337309810726),(440,12617851039),(441,38085074311364760010285086),(442,16979927199),(447,20937491025029295210289999065974554646),(449,9076897086833086128283),(450,32947139744644019507281964),(451,9408839379524156366998),(461,262474421489161483201370275844),(462,74959230527717939220226103),(464,12685000861),(466,139100905971886),(467,1148557005885464733),(474,37480611392548597034950684),(475,109963444936836),(476,486445391383175204),(477,1135011022027219100),(481,69825297080351),(488,1432213954964668446),(490,105011816611870),(500,103366375375020),(502,1008911332173152286),(503,17047691390),(504,140203236188335),(505,9371648620261259255829),(506,8412526037911579992116),(507,4464575966839121977352),(508,563017030140862524),(515,80273342496835),(517,1148553159809163421),(519,16711483432),(520,108311694327940),(521,109411205955716),(522,116008275722372),(523,124804368744580),(525,454893802491289620),(527,802216581254857045536068108292),(528,1459221259950268420),(533,1031444175731146949),(536,954875284611965060),(537,69824827285535),(538,1103494072113733764),(541,21103644531929143198848045331077283846),(542,17114259625),(543,1468229558850871302),(549,963883583378350214),(550,1035941177416278150),(551,954878033323925636),(552,74357424264360896213958824),(553,436896998315450399),(554,118209782268063),(556,74357424264358147099312296),(557,486445391383273513),(562,1148557009710866622),(563,127007486189734),(564,1139540463600836772),(565,17114325164),(566,15053020595190753755202),(568,112709740839044),(570,31133566349611409837785129),(571,113809252466820),(573,968386083494076553),(574,120406322233476),(575,2150192940648814773646997491884070),(576,224307217989731),(579,12819202207),(583,77078356012287497090031669),(584,1148557009107083447),(585,9408979005406860009512),(586,124807321936022),(589,76772619284163130013950007),(590,3726494533608876089364),(592,7932919706341547671606),(601,127005875339414),(603,110511455912069),(604,9224227824150015893661),(605,38387453479846891496267846),(606,119860593524936),(610,9335115478367945072816),(612,423386199232012295),(614,139103590383793),(620,110510986133639),(624,574473998380395573308752715798),(627,9371972902526926135401),(628,9408884439711296618665),(630,604184562976222496840935071894),(631,118210252169382),(639,9335178535358992711837),(640,1148538315932745878),(642,981902380739747986),(649,140204712984807),(651,1108003718115508390),(652,36573806496007914122453023),(655,42208120885310046620783475689572196405),(661,1148555359906750654),(663,614085967227608343624353505296),(664,122608969900183),(667,69825297104955),(678,11812462749),(679,8560320698774204096645),(680,9298230997419579277484),(681,12685058222),(682,1076487319165960318),(683,1139544860908814510),(684,968378385771675798),(685,572007736318550042),(686,8412724196295184293984),(687,1008893737839919200),(689,628941247698974383220349649038),(691,9408852908469007302810),(695,572010485097168925),(697,92367097372725),(703,15638257784),(704,8781695141205171814550),(706,12282364061),(711,1148557009711169719),(712,1108012517094449353),(713,70126220757662196286144644),(719,74357498236005666696650924),(720,711654512695975969),(724,436899747496984607),(732,1099008066954502308),(734,436900846203306001),(736,631425893080096216083315548213),(740,77077249176143169047486504),(741,5132053815798227560791400915501224),(749,860279341807231029),(755,1540255),(757,1004356049392238624),(763,1416241610797617100815773180787850183329333254),(765,77077544414117043620905126),(769,232759024547737348828047777796),(773,2213861519564692889641),(778,1062977070777794724),(781,105015844151461),(783,4095650118955552137298),(785,990895282651799685),(786,3800308533151081603113),(787,125906363785349),(789,140200551833772),(793,9408965505607322230962),(794,17114800359),(796,81073589989720068),(799,1071984270166769830),(801,463926291520200745),(811,1044962122311065775),(814,32039670540121858879045636),(816,16712122597),(819,3689691126247949647876),(821,1148557009710727357),(822,1992383480595044417540),(824,3763487110841554223108),(825,74357424264358147300638888),(826,119989023840511190087385094),(829,3689691127350883926025),(831,743160462661034004),(832,544965795038674966),(833,32040297760945562395926534),(834,1540279),(839,20771337617170997999964174930765987844),(840,1639370194458083372),(841,11812569247),(848,16980091054),(849,1135037413527748780),(852,3837174991453258162181),(853,562996686424023069),(854,1648378493358686254),(855,1648386740299874350),(864,172884214037704912190750648326269000146997),(867,860244157368016937),(868,9335151505515361149124),(896,1472738107891236910),(897,8191340761509711290518),(898,1148544913941979311),(906,6715317451105015078933),(907,900818891990278165),(914,1144031963700273247),(916,9371756723147742289941),(921,14905446626656480772125),(923,1044935730206638215),(924,9408947485157673500831),(930,74357940935341591244529842),(931,1144052860663316666),(933,1026930677478531177),(935,1035953269896061033),(936,8486511172590022500448),(940,9371981909726180876393),(943,1148518522441531542),(944,262463237855265752723526688774),(945,139104060407996),(946,12752167057),(947,76473561142190686250369192),(949,5172603778516096750461322916217001),(950,9371981942711529709673),(951,139103523217576),(953,8486529217774857560160),(956,140203236565190),(961,140203706269886),(962,1044945626079764644),(964,1751936540138848260),(965,76168082578372321199407124),(966,1769950938648330244),(967,1787965337157812228),(968,3394583746320766631956),(969,1751958533056086060),(970,1823994134176776196),(971,9335092953770523795622),(972,1842008532686258180),(973,1035937873579024485),(975,12617965713),(976,1035953272043544681),(977,1139514621787815964),(978,140204243271857),(979,574474001590633507421867573417),(981,140204712779959),(982,139104060350621),(983,4685909895568966672416),(984,8191286718314182787217),(985,3099179116718851145732),(986,3252501),(987,8560329707623531487365),(988,69822218338743175975985174),(989,3350805),(991,3468379729814993911815),(993,262470492037476332793191841836),(994,3350807),(995,69822218338756372330168407),(996,140204243140780),(997,1148557006959206557),(998,1008928926440464542),(999,51683154124822),(1001,51682885427219),(1002,3318049),(1003,4685725226541485776937),(1005,609136323133165828765366542398),(1006,3252517),(1007,12752117905),(1009,3350821),(1010,3209985700644520271879),(1011,9408979014755728744501),(1012,3252519),(1013,3285287),(1015,16979984551),(1016,1769972931565568044),(1017,31133308234806516242522143),(1018,1783483730447679532),(1019,9408979005409410383972),(1020,1819512527466643500),(1021,1842030525603495980),(1022,1523889),(1023,1004420378071195782),(1024,139654956302390),(1025,12483657887),(1026,14352044320389790793794),(1027,14499618272979467206722),(1028,2089141),(1029,140204712648885),(1030,17047396478),(1032,37480611392548597035008028),(1035,3187007),(1043,3219781),(1044,3252549),(1045,17114652849),(1046,2072759),(1048,17114833079),(1051,3285319),(1052,3318087),(1054,14942340130748496445506),(1056,14610298737421724516418),(1062,1499293),(1063,3318097),(1064,103366240985236),(1070,3318111),(1075,262474119626695511910847709250),(1076,80273342496875),(1079,12483698857),(1080,103365905580191),(1084,1026900988382969956),(1085,109960961769604),(1088,954843394345042004),(1089,1134987379439861884),(1090,1143994578694602878),(1091,963850593599782998),(1092,819735405523927094),(1093,1035908187637710950),(1094,981897982155816976),(1099,657604719426961424),(1113,1491011),(1114,77078319204407881946759340),(1122,11812585629),(1126,8781695141208258961583),(1130,67),(1131,711649014467035166),(1143,16980222109),(1144,140200014921878),(1145,544996034964398118),(1146,1148545462221480112),(1147,1008886589873487968),(1148,140200350310545),(1149,139103590383803),(1150,120958427046042),(1152,544994935452770340),(1153,1040433780048076967),(1154,1148557009576632508),(1156,140203236368585),(1157,9335165015761937146024),(1176,16912310364),(1202,3984965149812410720297),(1204,31435797858561011640344617),(1206,1026930674324283433),(1208,563017030140600349),(1209,2576128491667288936085707345477676),(1210,1117012568181407864),(1212,1116993323036344440),(1215,1116972980930379896),(1219,4464503913093844607007),(1243,68726725238869),(1266,572025878461669447),(1268,572025877991931983),(1274,463924093772251215),(1275,69827377741886),(1276,572025877991710751),(1277,51682885672982),(1278,563009333223923780),(1280,69825297276990),(1281,572025878662799391),(1283,131401304367238),(1284,1071984270166614182),(1285,140203706269907),(1286,4685896367175817945110),(1287,51682885394454),(1288,544969643463712790),(1289,3210012722792375951391),(1290,140204712829133),(1291,50583374045204),(1293,69827377725500),(1294,83021986971678),(1297,572004987136565279),(1298,135802303979668),(1305,2039892),(1306,136352931709012),(1307,983124),(1309,16643981408),(1310,983136),(1311,110512998875188),(1312,12080283700),(1313,1148557009576755388),(1314,51682885673030),(1315,2555846082063747991168796903096350),(1316,1148505326489878670),(1317,92365419872296),(1318,140204712886453),(1320,123158791979092),(1321,15033172052),(1322,1843284),(1323,786516),(1324,786518),(1325,15101247574),(1329,544965795038658580),(1331,12752224425),(1334,1148557009576886460),(1335,463904850171043881),(1336,12214501430),(1339,81919253839900),(1341,12080578612),(1343,1540265),(1345,109961162686516),(1347,1116974629257904180),(1348,139103590645948),(1351,1098995419684708499),(1355,1139548159443902652),(1356,1107986125593690175),(1358,17114202271),(1359,1148522370866495638),(1365,4686017978109585170463),(1366,125355601207437),(1367,1098981675453816980),(1369,139101979771037),(1370,983126),(1371,3837174995301750185989),(1372,855784546259771542),(1374,127554691563656),(1375,68725181653069),(1376,47834460618772),(1377,53332622811168),(1378,69825498669118),(1382,8560320698775009263749),(1385,1044934630963486856),(1386,1556649),(1387,572008835561537558),(1388,968374537145335958),(1389,1071967223843987592),(1390,64383048409795006278131837),(1391,13490266278),(1393,16979984541),(1394,563017029805056045),(1395,12617900199),(1397,495452590638030889),(1398,274854729019115366590001463342),(1399,1148557009711120606),(1400,959370086871089300),(1402,270246767659229220),(1404,572010484829143110),(1405,1139531116677685405),(1407,279253966913970214),(1409,563007134804648013),(1411,75566866777478066511241399),(1413,31435797804513967284232230),(1415,69827377856604),(1416,436895898602479645),(1418,12752126013),(1419,8781695134059420057773),(1420,130857454665901),(1422,1035953266741813289),(1423,140204578291884),(1427,103912238432348),(1428,563017029805252677),(1429,270246767659229204),(1430,1098981675453816996),(1433,1026930671908069381),(1434,9003042535651304448173),(1435,33249297426074484129325094),(1436,563009333223923732),(1438,68725651431484),(1439,563003285440069692),(1440,3136252768095167610900),(1443,69825297104947),(1444,436900846605959197),(1445,314470321470415540720478142508),(1446,9408947493956786569375),(1447,1148557009711120574),(1448,572010484829167686),(1449,252231819259592726),(1451,68725651243059),(1452,4612100382582213353492),(1453,69827377856572),(1456,851250156950790173),(1457,1071984268556165296),(1458,436896998315434013),(1460,8117553784115361456276),(1461,3136216739298148761629),(1462,4612068855185597153309),(1463,572010485164269597),(1465,113260906021007),(1466,67626274054214),(1467,67103426624814251014062222),(1470,563003286043729937),(1471,544968543952085012),(1472,562997787881611284),(1474,4464566959640202780692),(1475,130857454641328),(1476,1026918033095172228),(1477,6443163731),(1482,7010609525357037142164),(1483,69827377872958),(1484,9076843046387409870919),(1486,2150190453584585897409895756611588),(1487,123706333118504),(1490,103915996954748),(1491,1116992775226073129),(1492,17282012711237326575327518455906025508),(1493,9003038032051945513128),(1499,9076843046387410083975),(1506,74357424264358147099336872),(1508,680113368560476191),(1511,846773495492747358),(1513,12752117927),(1514,9003056068993060610221),(1517,140204511650014),(1519,1040435979809603759),(1521,75564874335441879278280861),(1522,140200014921894),(1523,8117414171977157157012),(1524,1035937873579024425),(1525,1482925),(1526,8560104498502420471974),(1528,819750800968704151),(1529,1031423832416747653),(1530,139105000005820),(1532,16980025492),(1533,1148555360443285615),(1534,572025877991768095),(1535,1108016912255041711),(1536,1044961021591658672),(1537,3910970979345934680080),(1539,1148555360443285679),(1541,15839396015),(1549,1040435979809628310),(1553,140200014946454),(1558,562996688168853533),(1560,15100969012),(1562,1035937876733272169),(1563,9076870068535266418886),(1564,100616455315606),(1565,1116992766971650089),(1566,1148553159809417388),(1567,1148555360443547711),(1568,140200014946463),(1569,9261364533069014925476),(1570,563003286043746333),(1573,134152566751389),(1574,1148547662855143593),(1575,4464575992129231691817),(1576,824251100920053800),(1577,9408879935012627415209),(1578,17114202287),(1580,1098981675319574661),(1582,68916889132202542184505492),(1583,4612172464368527310884),(1586,38085074311364760144543774),(1590,68725651497020),(1591,490942942623146004),(1593,1107986125593763990),(1594,118209782390943),(1595,53332421550148),(1596,3837386691973973729321),(1597,572010485097603104),(1599,1148557007630352543),(1600,1148557008100319422),(1601,436899197338517535),(1604,140204712845471),(1605,572017632325591071),(1606,32040334703961209678766121),(1607,571987942693019695),(1609,1144034165945630846),(1610,103366375375007),(1611,3800484173536549052457),(1612,16912310332),(1614,2576128490155799620174094440783916),(1615,8389484636),(1616,68725651243067),(1617,68725651234845),(1618,69827176046639),(1621,140204712566957),(1622,468429892825489444),(1627,1393962650317419330517230361919151664936402950),(1629,68725584339004),(1630,58830852235300),(1633,2066283061726054572070),(1635,68725651152941),(1638,1148556459484610662),(1643,1459212464192790532),(1645,1148545463832150192),(1647,139100503318692),(1648,15089819494550180372486),(1649,8523702366),(1651,563017030409093165),(1652,140203236507838),(1653,572010485164728400),(1654,1148544913740849353),(1655,8228216230858358964254),(1656,8560194582591139094664),(1657,572024229395554336),(1658,108312969494662),(1663,572025878662856735),(1664,968378385771700374),(1665,105011884277854),(1666,139649856028688),(1668,2990417),(1669,12752224429),(1671,269902968788186869195566759980),(1672,269902968788186869195566759997),(1673,33551602663459632861003820),(1675,9408947490108965724326),(1677,981902380337037398),(1678,103366375375023),(1679,7564052382712138465420),(1683,50583642480708),(1685,1819515279198765102),(1686,12752224401),(1687,1148544912331448496),(1690,9261364528668149719208),(1692,38388006931716396070641746),(1693,572010485164277791),(1696,122408425186410819356295234),(1697,8228216247351033626654),(1698,1004420927826411550),(1699,9408866420916887519262),(1700,77078245480477032680317118),(1702,12282364063),(1705,9297978721614351212598),(1706,68726725247067),(1707,609136625549358428175966994566),(1708,69827377872990),(1709,8117490733720443977873),(1710,138001393885276),(1712,4021840609817492029444),(1713,269901155104287026273338302525),(1715,4706088535477877643381044008779910),(1716,468430992672694351),(1718,9408947490108965724358),(1719,6198817630840223883304),(1720,1098995419684708530),(1721,92368708640808),(1723,1044935730676441223),(1724,7416347802642181816360),(1726,140204712960220),(1727,139105000005852),(1729,572025878662783005),(1730,563003286043754525),(1733,563003286044188704),(1734,3726512549656854413353),(1735,131404995559591),(1744,86321730224261),(1747,140204712829085),(1750,1035925232349929606),(1753,140201625632927),(1755,9002898420463094104198),(1756,140202632265903),(1757,436899747228540957),(1759,9408884439714182586569),(1760,1031427680908943508),(1761,810742502202318997),(1764,140204712960173),(1765,139104060407965),(1767,1121499673456427156),(1768,549493036112338997),(1773,4612230984222426505236),(1775,127554691580039),(1776,562982392772861988),(1778,129757943038121),(1779,16980025513),(1780,118209647952019),(1784,1071986467646464175),(1785,12617851025),(1786,8781695141207319584934),(1787,391843957598109715),(1788,2597141),(1789,5571511255235857735735),(1790,563017029335531597),(1792,140200014823574),(1793,10067443733),(1797,1031424932129833108),(1799,3468379729814993813526),(1800,981901280825409620),(1801,125906632220841),(1802,1040435979809603750),(1803,47834460635158),(1804,9408911461862038323398),(1805,572024229798355023),(1807,1148545463832068262),(1808,8412679160296561352741),(1812,74961665921338909268279441),(1814,4612100380382988746797),(1815,3210102794784923336711),(1824,436900846605951005),(1826,1148544913942175945),(1827,1098994319703179412),(1829,74357498236005667501957255),(1830,631423777755100336306609701014),(1832,140204712976574),(1833,1841981044291584004),(1835,1008926177124515936),(1837,572025879535558743),(1839,563003285574426644),(1841,604184865318429938479321612420),(1846,118211661512887),(1847,16616688734915021052845882554951286790),(1850,119687567288493311217205314),(1852,1022421581635739802),(1854,17613609726801645310645872814238875652),(1858,563017029469773901),(1860,563003285440184340),(1862,76774685463631068784238654),(1864,572025878663061566),(1866,963883583378350217),(1868,554003234286264358),(1870,14462814841979846115358),(1874,7181320242),(1877,16980025520),(1890,37480611392548597236351004),(1896,1148544912062988454),(1902,12080382004),(1903,1026941673467609245),(1905,179776997064803),(1917,76774095338956944619372560),(1918,138546988802140),(1934,69825297080375),(1939,69825297096763)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570404 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x146628c80fd1255 0x165464984671335 0x7f421b87970b12 0x251c1b08e0f0a4e) (w 0x1e5e2ef80fc88cf 0x27843cb84671255 0x251c2ef811d0a32 0x9ec2e8816a88cf)) (q (w 0xeb41d883a30162 0x17aa0b5c3e71b66 0x1a94417878319ae 0x18241058aeb0622) (w 0xd84103890103b2 0x17d432483311166 0xc4412688888623 0x4c0de82030926))) (q (q (w 0x5c04d80b10032 0x16240ee8687111a 0x29b447c87f70ad2 0x64c6d9816b1486) (w 0x369c3848009142a 0x5ae406809b87ce 0x19aa0eec90b08c9 0xcca101c3b108d6)) (q (w 0x1f943b0424d86ba 0xc4617987d714c6 0x1aec36784db1319 0x11962c485951cae) (w 0x1a542e586631319 0x1a843fe84650762 0x119634a87090746 0x119623284cd0809)))) (q (q (q (w 0x1c2428d80e101b9 0x18646e1851a81bb 0x1a843fe819e89b7 0x17145ed419f8746) (w 0x16240ee8e568747 0x28541d68a4d1016 0x2fd437c8d7083bb 0x254a28cc709075a)) (q (w 0xdd446f82991556 0x17ae0bf89cb1272 0x271a2abc6a10aad 0x36ca2f5c0fd0bd6) (w 0x1bc428d460987ce 0x186650988da8a37 0x1a8223fc20708fd 0x124c247466b85c2))) (q (q (w 0x64c2e0848e8927 0x77449c45c18e12 0xbf604d82fc83bb 0x11fa0eec5c103ba) (w 0x192448b81d7197a 0x3b1455b447f8ae6 0x3c9c3e985c18f66 0x23542d687d70622)) (q (w 0x32f44cd82f30fca 0x193c0eb8b851b1a 0x15cc0048749122e 0x66c4e0431185e6) (w 0x66e185847f0622 0x7740cd882d1299 0x119c476419b931e 0x5ae28e816b0e4a))))) (q (q (q (q (w 0x66e0cd876f1265 0x123a0eec82d1259 0x15040cd43118fce 0xf2408e8ad68337) (w 0xee411588f288cf 0x11fe380843e8457 0x123e495849305f9 0xeb426d8427122d)) (q (w 0x2a2437a86f70762 0x124e34a87091afe 0x28426f8d730189 0x6e444888cf05de) (w 0x15a410785e9037a 0x22b424785ad0926 0x2860cd86950f5a 0xeb426d84271335))) (q (q (w 0x2a2437a86f70762 0x1a543848d7d1afe 0x109e5ed8310818b 0x147a247c5a30e76) (w 0x67c26686d30ca2 0x162434a848f1926 0x2342247c0c50b2a 0x133c24789470136)) (q (w 0x15a42f485ef0b5e 0x1d9c188409b818a 0x123e34a870914da 0x155420086c713c1) (w 0x137c3678801033e 0x324c0de88a71a0a 0x166434a848f1196 0x26c06285950b12)))) (q (q (q (w 0x26c17e89468137 0x31618582fc8137 0x337c68e81f104f5 0xeb44b088fb099a) (w 0x26c18580c502d6 0x1f4c1e085f68137 0x1682062c2f30fca 0x137c25f85ed16ee)) (q (w 0x1eb40cf84cf0982 0x1bdc34a80dd0856 0xef4544873d0e7e 0x16b46bf872b0eea) (w 0x198c49940dd8136 0x1c241d683b10b96 0x37606e8a890d2a 0xc543f285370875))) (q (q (w 0x338c17987d3018a 0x67e60586a0818b 0x1dc435284cd0d9d 0x1a540cf8bf50e56) (w 0x15a42f284cf0b5a 0x28404d85ad01ba 0x20b45d3409b8336 0xccc39383ad0143)) (q (w 0x35c4050833281bb 0x1c2406e8bf50df2 0x26e0cd809b0e4e 0x26c0cd851908c9) (w 0x2861d681c28137 0x1f7a06ec7d30f65 0x6e42d087a30342 0x1a841d883b3031a)))))) (q (q (q (q (q (w 0x67e0968c388337 0x20720e1c2211c29 0x177c04d426d84da 0x363417b896888cb) (w 0x338c4f542f783ae 0x1dc415c86ac891f 0x148c02686828927 0x34437044db8a42)) (q (w 0x146618889e089bf 0x147e36886b50aad 0x147a29bc37511c5 0x17b42f484cf0ad2) (w 0x1626188880c8a3f 0x23b20b5c2fd02d5 0xdd428f82fd8372 0x162432d81931196))) (q (q (w 0x2b8c384816b0a3f 0x1b422cac46505da 0x23643378adf0592 0xb2617683750aae) (w 0x23642ccc7ef15bd 0xbb42ca846706ea 0xbf4465459588ca 0x2b8c384851e85fb)) (q (w 0x107a28fc46505da 0x76c18e831501d2 0x263c33780ac83b7 0x20a439981da815b) (w 0x15bc420883d0f86 0x22c41088ade83b7 0xf0c05681db01be 0x15a42ab82c9054e)))) (q (q (q (w 0x17b42f48ac3099e 0x235400487490f5e 0x2b667182ed15c6 0x13433681b90f65) (w 0xc5429080cb0052 0x2d1c5008ad7062e 0x10142018389077a 0x1c24004851f015a)) (q (w 0xbb42ca85df01fa 0x177c07e81dd08ca 0x234a056c59508ca 0x37e0cd83750532) (w 0xdd406f8df30b41 0x17b42678de481bf 0x37a0cdc6950cca 0x16540cd82ed15c6))) (q (q (w 0x5aa056c465015a 0x37e056835f0866 0x37c07e837511a1 0x2b423285df06be) (w 0x37e2a0894c815b 0x2b605684650532 0x251a0b5c11704e5 0x109a0cdc0fd04ca)) (q (w 0x76e39d80ad0b46 0x76c2ef85ad0335 0x66e23280ad0b5e 0x1474392837508c9) (w 0x1fb2056c0ad0336 0x16244a3419b9072 0x119c46c41db8c3a 0x996176859883bb))))) (q (q (q (q (w 0x76c1ba85ad03b9 0x76e23289330622 0x14642d684670a6d 0x76a0eec465127a) (w 0x3f423281dd04ca 0x2453884650bbe 0xbb402b840483b7 0x2b4323851d0a82)) (q (w 0x15e41681db08ca 0xd6a04dc53f0135 0x1c9c2f540ad827a 0x15e29f809b00ae) (w 0x18ec31e805f0895 0x2b611080ac8137 0x4f610c87210365 0x36320d9c0cb0f65))) (q (q (w 0x9ea0edc49d0ec2 0x1d0c32b863b162e 0x20ac29586f50e82 0x27aa0eec3e10d62) (w 0x1bac47842658b1e 0x1c8c09a89eb04ca 0x15dc498426592b2 0x14e44e18535134a)) (q (w 0x9964da826513ce 0x3bf42bb85351349 0x14e44e1427393ce 0x9ce4ac882d04e6) (w 0x99214cc6b3186d 0x7da132c9b504e6 0x7fc73e42738d32 0xc4624686908593)))) (q (q (q (w 0x35a425586db0a41 0x77e37281de86eb 0x18f431d805f0445 0x1bb43798be2883f) (w 0x11961cf87fc884f 0x119e5f585e70d26 0x1d8a24ec2c517a5 0x24da28cc69d0762)) (q (w 0x220228fc9350012 0x26c229bc0570012 0x155e48d89b90c9e 0x15be68d80091c21) (w 0x162635e84471c31 0x295c060836d0e2d 0x1ffc3c140c191b2 0xa74290436d8ef2))) (q (q (w 0xec4243429d9ab2 0x15661ef85588b1f 0x16563bc805f0461 0x253a2ccc3930c15) (w 0x18ca2e5c9510012 0xa5413d8b1f06f2 0xf841f8840307fe 0xfc618287fc86f3)) (q (w 0x1d42c945eb8806 0xb3c10c82590e6e 0x2402b899e8b27 0x24dc02b851e8bdb) (w 0x11a634a84688bef 0xbcc07380ef068d 0x182e0738674868f 0x39c319c4f70a21))))))) (q (q (q (q (q (q (w 0x19d61038b528cdb 0x6662f281990bdd 0x1bdc35b844d0a65 0x1a4e38d87810f06) (w 0x1442356c71b15dd 0x37ec1a046bb967a 0x1b1e2b68d548d7b 0x287429c85b51cad)) (q (w 0x11dc209847d0a66 0x1bb628e841508e2 0x1bde1ff861b0809 0x3862376c5a30dd9) (w 0x1bd43a087430ed6 0x1c065ed86b10cb6 0xbfc611805b17c9 0x1cce0838af08e13))) (q (q (w 0xc6a39fc1010299 0x2d5c6c6431b96ae 0x1d9e40689ac8e87 0x232a3b5c57713e5) (w 0x111c14c476f8afa 0x1e5e34b86108533 0x5b216fc2df0741 0xe34164416d8ac2)) (q (w 0x17a425584d68f47 0xdfc1a047a98bde 0x1eb65d587fc86ff 0xc8a3d9c57d1b75) (w 0x6ac14843238066 0x15dc55f85ee8357 0x1a5c33286d28523 0xb36166827a8fbf)))) (q (q (q (w 0x251428e85430a3d 0x147c29e89368a3f 0x1b4415182cc8a3f 0x24ca166c3770da6) (w 0xbe416446d18a92 0x1f9e2eb840a85f3 0x28a3f6c3f107f9 0xe823f7c3c1078e)) (q (w 0x1fde2a685e705c2 0xb7e2c282df0f3d 0xe0c37f85650e8d 0x35645cc85208707) (w 0x16b42a289388acb 0x23441778d4c8b0b 0x72c0de81b91126 0x24e42bb884d115e))) (q (q (w 0x1c840ee89470a8a 0x24cc00489450c8e 0x29ec001864d127a 0x12c41e3847e8e8f) (w 0x14846ac89f7023e 0x2514279858513f6 0x1dfa23fc9330012 0x2c42c2c3e50e82)) (q (w 0x36fc69786b10446 0x2cc38c882b0b2a 0x1d1c496847f128e 0x1934499893d0bf2) (w 0xc323864f07ea 0x24da059c22914f6 0x24cc05983f58a76 0x1d1e2718c0088ff))))) (q (q (q (q (w 0x133617086a10999 0xa623cfc4d10bc9 0x1c8c29942998e3e 0x5040d847ff8282) (w 0x1de42ca844a9003 0x13dc1648342902b 0x14d42fb48218dbe 0x14ec2fb4823928a)) (q (w 0x147e3a4851f1286 0x2c62e785d50161 0xd2637e83490a65 0x23e212808f0949) (w 0x1ab2212c8231269 0xa622e7c6b70ba6 0x124c3ba42998ca2 0x1d4c0338d588927))) (q (q (w 0x1cb44fb8a1b06ca 0x175638d87c880cf 0x1c8c183813b06ad 0x183e142860e8277) (w 0x356415c8f270799 0x20f440f872d0eea 0x61e2c581868d5b 0x1e1a411c3a107f5)) (q (w 0x22da294c5290a5a 0xdd2296c9330202 0x16b43d743758952 0x4c409388808f0f) (w 0xddc14a82be8f5f 0x18fc298835a852b 0x1c8432d82191412 0x112c2618d48857f)))) (q (q (q (w 0x1c842228e4a8a63 0x184c1518b2c888b 0x1c3c2fc883383e2 0x17e40f88e630ca6) (w 0xddc55748358e1e 0x20e406d8c1a9073 0x306a06cc70f01b2 0xdf41c08aaf01aa)) (q (w 0x17e439080d90dfe 0x9ea06cc70f05fe 0x1c3c2fc821f1066 0x3541ab40db81b2) (w 0x35639080db05fe 0x7c430982a30659 0x2ffc13d437d8e1e 0x36c31e80d506fa))) (q (q (w 0xbfc2fc872101b2 0x153c0848bf281ab 0x51206cc70f03ea 0x11e4196827b0a0a) (w 0x184c22581090d32 0x1c3c00781f50a9e 0x220c0d081c281b7 0xbfc06c80d5106a)) (q (w 0x2f2427641458bf2 0x105444288d703e2 0x8845968881110e 0xb5432b86410aa6) (w 0x36406a870f0e42 0xc2206cc5f905fe 0x104a06cc0d907be 0x18ec466822101b6)))))) (q (q (q (q (q (w 0xbfc2fc87210c7a 0x104206dc6b101aa 0x185c01d8109088a 0xbfc2fc81f106fa) (w 0x36201dc0d50e1e 0x1c3c5ea40d981b6 0x10ac3cb801681b7 0xd6c1c086ff09fa)) (q (w 0xbfc31b844b00ba 0x195c06d827b0e1e 0x1acc39080d90bf2 0x185c566841080bb) (w 0x1a5456e888281b7 0x1ac4283876719ea 0x88406d81f5082a 0xbfc06a805d0c82))) (q (q (w 0x1c8406c85f90e1e 0x88406d8cf50c22 0x1c3c2fc805d0c82 0x17639080d901aa) (w 0x88420981f501b5 0x1c3c2fc863d0c76 0x36e39080d901aa 0x36406d854100b9)) (q (w 0x392a06cc53500bb 0x4a06dc7210892 0x426208842d0d66 0x155439586ed0ee1) (w 0x7d423884150dfe 0x9ec3a281090c2e 0x18ec10f86a50076 0x1c3c17f87210c82)))) (q (q (q (w 0x17406d80d901aa 0x1d142cf41098bf2 0x7d430b842d0026 0xbfc390803b0826) (w 0x36c06c80d50e1e 0x17408484470bf2 0x1c84056403b8ca2 0x6842a98b3480bb)) (q (w 0x2448d40ad8e1e 0xf841fd40d59232 0x26ec5b688ba81b3 0x22da06dc99d126e) (w 0x4264c4899916da 0x70e4d480091371 0x80627a85710401 0x83210fc3050c35))) (q (q (w 0x11a20cdc43f0336 0x71e34a82b3038e 0x8364fb82b91ab1 0x2a3a184c6550f6d) (w 0xf7455c432d8e22 0xdf60a0855886b7 0x34d21c0c6630e8d 0xf7405644158dca)) (q (w 0xf761ae87d6815b 0xb320eec71d03b9 0xf7c40042cd852a 0x13e027819a885b) (w 0xcda0cdc6791a25 0x9bc3d3433786ba 0xdb62ca836c888b 0xd1a002c35d0009))))) (q (q (q (q (w 0x1034410434791aa 0x11e667186ac881b 0x13b64ef864913a9 0xf5c0d0886f17d9) (w 0x1db21ebc219027a 0x191c1eb83e1015a 0xd7c2c9894c89fb 0x154c13d89330536)) (q (w 0xb341bb84dd088a 0x1e841768403080a 0xa6e12486470a8a 0xdde0f381c10351) (w 0x24cc1af81a11299 0x101416684e506ee 0x92432382ed0806 0x92432381ab0536))) (q (q (w 0x141c28e85450536 0x327c13141ab8006 0xaca124c50f0a22 0x98e37182c304e6) (w 0x349a139c48f09b5 0x15c465d89b71ac6 0x107a14dc4f308c6 0xaf6366863d057a)) (q (w 0xe8a166c7290a21 0x1a1c5ad43778e82 0x187c6ac43a38712 0xa6c3028d26888b) (w 0x118e0018571136e 0x24a2247cd390491 0x12f2282c9d50c9e 0xddc58c84dd09ca)))) (q (q (q (w 0x7022a7c6470d62 0x6a40f386d309ca 0x30d43d082e50d32 0x1f7a0d4c6470a9e) (w 0x1d2a0e0c4e505da 0xafe35882bf06da 0x30d43d081c10979 0x171c2e282bf06db)) (q (w 0x6a428e81a708d6 0xafe28380030a8a 0xdb62a2836d0005 0x1ac440a882b0aa1) (w 0x14742e385c506da 0x15140d486470012 0x2c7a1b6c5070006 0x2f6c3c1874b0e0a))) (q (q (w 0x1e0a272c6b10e02 0x141c0d4836d08d6 0x11aa2a7c0030a8a 0xc2a285070352) (w 0x15562b085f08aa3 0x159c2c3817914c5 0x10c430886c30aaa 0x73c0f581ed1266)) (q (w 0x25343d08c350c8e 0x153c35b84bd057e 0x1bc437786e309ca 0x141c0d48551187a) (w 0x12f6001854506da 0xcc362800f1acd 0x12f416186130862 0x154461e86e30dde)))))))) (q (q (q (q (q (q (q (w 0x1e8461a82bf0c8e 0x141c0d4836d09ca 0x153c35c85450006 0xcc0e087a08067) (w 0x6a41b684e5186a 0xce2a280030a0e 0x6a675288670dc1 0xc323821b1bbd)) (q (w 0x2cc23388d88383 0x119c48740b38a8a 0x6a417980b3119e 0x1874323829d0b6e) (w 0x27a43968e850bfa 0x266446a89f909e6 0xc00485450382 0x14402d8e02857f))) (q (q (w 0x2cc48b4051857e 0x14442b881a905e6 0x18744fc88d500a2 0x27a43968e850bfa) (w 0x242a281c11332 0xec499405189e6 0xf7c02e40b3929a 0x15942df894d11b2)) (q (w 0x15c40d482f104c6 0x2b0428884190812 0x17f4007861d0c8e 0x27a43968e850bf2) (w 0xc2c27980091332 0x11b202ec0030166 0x1b842db830f1932 0x338443f84810926)))) (q (q (q (w 0x144059805d11aa 0x13cc3968e8513d2 0x26642fe803f0c3a 0x266c00485450382) (w 0xd9a028c0330a8a 0x1e3a02ec74b01c2 0x2b0459985ff09be 0x1a0c4208e1700ba)) (q (w 0x23644c98963131e 0xa744f485bf0b6e 0x266c10d872d1d0a 0xfc028874b1332) (w 0xc32384f30012 0x14630e80330a8a 0x1a0c3c780d11c2d 0xa5c4a6405d9082))) (q (q (w 0x1d2c28e8111023e 0x226404180ba8167 0x21ec07f86230316 0x385c0248045035e) (w 0x1b841c4805d0166 0x2ccc30285ff16b6 0x15a44c7861d1582 0x123c2c188b70fa2)) (q (w 0x201c42584d511b2 0x3a144b184631326 0xc4cc89e90e5a 0x1d2a022c4f30012) (w 0x168c2df80450182 0x1cb4742861d04e6 0x244cc89e908c6 0x144001899b09e6))))) (q (q (q (q (w 0x1162ef85450066 0x21fc23685b70925 0x195c13e830c8093 0x2d6c4a68691025a) (w 0x3c446c830f1ba2 0x2b0436e886d116e 0x1eec2c185a30b7e 0x9cc11a81a9100a)) (q (w 0x27a474280490492 0x264c4cd829b0e5a 0xcc001864709e6 0x17e42fe861d0a8a) (w 0x4003800b008a 0x740d7887a8003 0x16fc02e88b711b2 0x6a42b485830b46))) (q (q (w 0x27a4742848f09b6 0x264c4cd829b0e5a 0x13cc001800111aa 0x14430e85450066) (w 0x244cc80450bfa 0x213446040018a8a 0x30d2005c6ab000f 0x11142df88d90642)) (q (w 0x13cc019899b1322 0xc00080091332 0x1b0418b40458a8a 0x13cc4f482f3016e) (w 0xd9c19184108093 0x24cc29681eb026e 0x6bc022894d0092 0x168c2df88b711b2)))) (q (q (q (w 0x111423685690b06 0x258c4c8829b091e 0x1cb474289e91326 0x1e844cd879b1332) (w 0x15140198001186a 0x2427986470356 0xa2457a40018006 0x2682019c39316b6)) (q (w 0x1a7c25240458012 0x6841a940518122 0x20e661823e80bb 0x2d2c15c84ad0335) (w 0x2464fb8d590bca 0x2ce32984290c2d 0xc9205bc5730d55 0x310c5fa40bb820a))) (q (q (w 0xaf2060c7070d2a 0x18ec0fa81eb089e 0xacc2dc85f90e3e 0x35a068c70f0ca2) (w 0x15c4d140d78c42 0x12bc4f240ff8012 0x12b42558d58826f 0xce1af80328317)) (q (w 0x24620d5c5ad1b15 0x1c0a0d7c92900ae 0xbcc5b541c18ba2 0x384c43782548437) (w 0x44f7426383d6 0x153447542738a8e 0x298c0768a231192 0x9741b581cf128a)))))) (q (q (q (q (q (w 0x193449482ed00fe 0x191c4ef899909da 0x251214bc9ef0006 0xe243fe80c5073e) (w 0x24a44c083ff0806 0x191c06183bd15aa 0x27244f785ad0006 0x36ea062c29704e6)) (q (w 0xdc446488eb0af2 0x1fc16e8ba5118a 0x251449482ed1332 0xa5c062835f06c2) (w 0x9cc4e489ef12be 0x39046a688ea818b 0x15617680551192 0x2514588884d1191))) (q (q (w 0x141432689df028a 0x141c06280551252 0x16b4001864709e6 0x9cc4e489ef13e6) (w 0x251433f825c80ab 0x38407a8101010a 0x9cc4e484f30f16 0x3844f780030c8e)) (q (w 0x82062c2ed12be 0x25439b8d770526 0x8204ac3311106 0xe412e82e5028e) (w 0xe63238085012a 0x3d6093830711e1 0x27bc00180c50072 0x1884027403980aa)))) (q (q (q (w 0x45c6fb82cb1c2e 0x1e144cc404f8006 0xb3c27640c58c8e 0x3140f281e7012a) (w 0x7b412e40c58c8e 0x13b4042809505da 0x31401084e9024e 0xeec57340218c8e)) (q (w 0xbb402d822702aa 0x13b403f8adf06d6 0x11aa010c0211332 0xbb46268c530d32) (w 0x27bc00180550042 0x1fc56d88b480b7 0x16c4cc82ed0d62 0x27bc00186470042))) (q (q (w 0x147401c826900aa 0x25a010c2730a0e 0x77448482230b0a 0x8c46df86b10e32) (w 0x19344ef85f90b2a 0x8449485051332 0x27bc001864700aa 0x112c6ab4021804a)) (q (w 0x1d042e88780804b 0x1562a089988073 0x298a02dc0211356 0x2161af8af50ec2) (w 0x266402d853b1375 0x41407b82d480b7 0x1ba4723409585fe 0x51617f8ad8818b))))) (q (q (q (q (w 0x28320a3c53b1331 0x8c44ef42738792 0xa82149c1fd040e 0x13dc2368c9d0f8a) (w 0x14a214bc6df09ea 0x5c4033429b9b1e 0x15b42ad85e91436 0x16b410641718b5a)) (q (w 0xaf60dc85ee853b 0x77215fc5b30f85 0x2c7c58342c38ca2 0xabc31842cf84f6) (w 0x12243a942d58552 0x290216ec57b0bca 0x14742fb89450aee 0x22ba172c6d11286))) (q (q (w 0x6ec0dc889305be 0x16bc17282df8bd2 0x16d421e8946861b 0x14cc37c829a8643) (w 0x4d473688f11c02 0x251c19083e10e46 0xc3449b85a30b6a 0x24d42bb82de8537)) (q (w 0xa6c18689370a6a 0xa6c41689448537 0x251405080268537 0x10b449a81610aee) (w 0xa6c46883df0a6a 0xb9449b40a1915e 0x15dc477894485bf 0x14d405089350162)))) (q (q (q (w 0xa6c46888af05be 0x15e42be84248143 0x28636889430142 0xba43958b27010d) (w 0x251c38e87c904ce 0xa6c46885a30b5a 0x284499851f128a 0x1d5c0b884788163)) (q (w 0x24fc0c5872d05ba 0x251414d8331125e 0xa6e2f289330a3e 0xb7e487847f1481) (w 0x2c414d8947087a 0x175c0d140a18142 0x24cc05083f48163 0xcec3ab40a19dba))) (q (q (w 0x8c01682468537 0xc362838a3e85cb 0x10fc3708d391dc5 0x27a44fb811f0672) (w 0x16b45a884450a46 0x284496800309e6 0x15dc39686d11286 0x251449c830d126a)) (q (w 0x28649983f50a3e 0x24e42be815b115d 0x2514050894705be 0x1b444a1851d0bee) (w 0x2bc6dd88ae861b 0x2844a382df02b6 0x2861fa830d1272 0x2be176865b19b5))))))) (q (q (q (q (q (q (w 0x28661880a11265 0x56e46e87251c81 0x1dc41c884ad1939 0x13d42428b7f1402) (w 0x3b458885150dae 0x237216fc5790bca 0x6f40dc889d013e 0x26bc45d85790bd2)) (q (w 0xc861b0891a861b 0xc8e1ff84650805 0x3aac6f384cd0f59 0x262a19cc70b075a) (w 0x29fc2a9849d15be 0x20e0ff80828677 0x376a1a9c8090141 0x9dc1c0436781da))) (q (q (w 0x194420f4277851e 0xdb638c86b10bf2 0xdc620183f11789 0x2821c8c5530141) (w 0x39444d943f18672 0xeb61d680a087eb 0xc92204c48b1651 0xf8c243855303e2)) (q (w 0x107e2bc89aa87c7 0x2da2022c0570089 0xeac5ca44258b16 0xbe617d82f8885b) (w 0x10c62d689e909b5 0x2362225c5770bdd 0xcbc38b444f8a92 0x14442a4884d1466)))) (q (q (q (w 0x24010857709e6 0x28cc3938a3d156a 0x2644169847488cb 0x19844c7863502aa) (w 0x288c3fb88d888eb 0x30b445b847507de 0x24010840f049a 0x28cc3938ab509e6)) (q (w 0x288c0e2424d8a92 0x2401083350212 0x114c22741c585e6 0xbb40e283ef153a) (w 0x15242a180a1049a 0x1c9c55a8a33147a 0xef474883ee838b 0x28f40e283231012))) (q (q (w 0x1c9c55a80090042 0xa6c46c41c59466 0x1c4c1f7872d13f2 0x842bb8549038a) (w 0x1c9c51e8ab50012 0x11944a641c59466 0x26aa0e2c549038a 0x1452126c9bb0042)) (q (w 0x1b9425c429b8622 0xf8422c43118dd6 0x36340418c64866b 0x18943458343023a) (w 0x75c103864b08b6 0xb1411343ef85e6 0x27dc16e8c9c844f 0x3282207c72d0066))))) (q (q (q (q (w 0x12346b0444f871a 0x63c3ad860708b3 0x1b5c077850f1c5a 0xd7c2bb83f916b2) (w 0x181c6b0445b85e6 0x298c59c8515005a 0x10d424f8d1e88cb 0xf6192803d1b6e)) (q (w 0xdaa21ac2910f51 0x5cc131436b80fe 0x6c426581ac82e7 0x11463f6845084c7) (w 0x11d64de80011359 0x11fe68d80011c21 0x12064d980011345 0x295a242c1370335))) (q (q (w 0x122e2ef84878a0e 0x262400085391315 0x1aea245c5450916 0xec41d489990e2e) (w 0x15e417484050712 0x2b5405b43b1916e 0xec40d088b70142 0x20b44cc43b1865e)) (q (w 0x23621d8c3b1093b 0xe5435d449f99fe 0xef41ef849e894b 0x2440c88200893f) (w 0x27dc79385e905ba 0x2c3c146872d0b6a 0x1fb41be44b98aee 0x342c0ba44bd87be)))) (q (q (q (w 0xec2265c3df025a 0xec6245898d109a 0x266a1bcc37903b9 0x15f41bc84d59436) (w 0x213434288b70712 0x122c4c6882d1332 0x266c5b088b689b7 0xbfc404810b0e66)) (q (w 0x26644c4898d0142 0x1c7419a410b905a 0x5bc6c183bb1336 0xe6a19ac30b1332) (w 0x1c94293852309f6 0x4d4096801d1316 0xeee4c98111076e 0x90c13f81d71a1d))) (q (q (w 0xd4403081fd048a 0x15ec2b683bb029a 0x245c4c989631436 0x15cc3968e1b16b6) (w 0x266c4c88c350216 0xec426d882d1332 0xb1a13fc48b131a 0xec4416810b066a)) (q (w 0x1a1426d848b131a 0x127c58a827e858f 0x266c6c188b70206 0x20b44cc810b1312) (w 0x1ff4245898d0762 0x100a085c2c7060a 0x1ff4085827f87c2 0xe82085c2c7060a)))))) (q (q (q (q (q (w 0x15b445b83bb06b6 0x266c50d857b0afa 0xbb44c883fb0712 0xb1e4168999087a) (w 0xf7c46c85b50ee9 0x266c39682c7077a 0x20b44cc810b087a 0x42e245898d09b6)) (q (w 0xe4c5ad82890639 0x1ff41d08be6858f 0x5cc0a7433585c2 0x135c6848690829f) (w 0xeac64a41738912 0x1ff4213867286b7 0xf7c1d5835b05c2 0xd6c461806686b7))) (q (q (w 0x2421adc0a10076 0xe5c1c7817105ba 0x2462be872d1436 0x31720b8c1ef0175) (w 0x22e40a883ab04d2 0x15a42bb857d14ee 0x340c21642698142 0x1c943968e290b42)) (q (w 0xd3c50d438f8ed2 0xeee17783b193ee 0x17a41c781010b42 0xbfc392854104d2) (w 0xe3e050853b0ed2 0xa340c581bd02e5 0x2c3c2f285fd06b6 0xe2417687fd1756)))) (q (q (q (w 0xd643718a1b0762 0x9a21acc0a107be 0xd642f442698a82 0xbfc29d838f04d2) (w 0x714245810b0142 0x16b419d815684d3 0x7141c782690b46 0x122c08580a10a76)) (q (w 0x8441a5809c82af 0x36ea04ec2ed15be 0x1ebc46b801b0aee 0x49c098812d069a) (w 0x15dc2be88b884d3 0xbfc39985e90697 0x286a1acc7690e4a 0xe241d585410696))) (q (q (w 0xfec17785a086b7 0x2ec0f781a106b2 0xbfc399812d04d2 0x149c132806683df) (w 0x1dc32c845f086e 0x1740fc822509c6 0x158413882750b3a 0x15a4556818502da)) (q (w 0x3b7c01e86e3064a 0x5bc0a88c4b0202 0x2741ad873303de 0x4b409881270e4a) (w 0x16c29d81570222 0xbfc085848b0662 0x294201ec7690142 0x295a033c55d0006))))) (q (q (q (q (w 0xec3a880778006 0x1dcc001406780ce 0x15041eb836b133e 0xf452c80670cde) (w 0xf6050810b0916 0xff4533882b1b59 0x27640489ca80cf 0x21d4403868d0fe1)) (q (w 0x18b431784b10d5e 0x1d5c65186d50e5e 0x232c4f0857d0eb6 0x27ac4c2875913e6) (w 0xa9c5ef82111012 0xbfc0fe85530342 0xea41d58389013a 0x5b66dd88ec82af))) (q (q (w 0xd4439189bd025a 0x232c0d0805d0afa 0xea40ab8be513e6 0x17604e82ff0756) (w 0x27605684fd09cd 0x191c3b6814f0eb1 0x4f401d84e6829f 0x26f201dc09d029e)) (q (w 0x1d9c01d80030a76 0x19c5f2403b8216 0x17401d83e10e12 0x28417f848b007a) (w 0x26ca01dc0a10672 0x17b44d7403d81fe 0x11602289b080bb 0x19e3f888190799)))) (q (q (q (w 0x27645c80091175 0x3fe2bb84f30a1d 0x82026c04d02b1 0x1a8a085c0091cbe) (w 0x16943e7413d8546 0x3ce17380f2829f 0xd0419f804b068d 0xbe41a2415785e6)) (q (w 0x56619888b30682 0x22cc04187e503b5 0x76e0eb82f30662 0xcc445983930f45) (w 0x7ba0fcc31503df 0x282134c0e701de 0xc2401242a79b9e 0xd0a012c5f9001e))) (q (q (w 0x1d520fcc2f303f2 0x82160c3930582 0x2a5a173c0091702 0xeac050420f841e) (w 0xce62e681208613 0xeac18083d917c5 0x39bc3448840868f 0x38c0748e2f0f1e)) (q (w 0x2dfc3ad86d70e5e 0xbcc1ca8e2d0eae 0x1d5c36b89f486b3 0xd6e2be839506b2) (w 0xd643ab84a916e9 0x2dc1a9436b872a 0xd6c1a940b78042 0x246c06a80b686b7))))))))) (q (q (q (q (q (q (q (q (w 0x2de28381c5124e 0x2dc1c7c53b122d 0xeae2a08916816f 0x248c199891306b5) (w 0x2dc0e28927035e 0x24844158a9c86b7 0x6bc3d988cf06b6 0x714493891b016e)) (q (w 0x24ac05b89190a6a 0x16342e78120816f 0x6be6d380d50b36 0x1a7434d83390f91) (w 0xecc0d787630b9e 0x6be6d380d50e36 0x22b42ea82e902a9 0x22c6b980c686b7))) (q (q (w 0x6ec267889105de 0x22e2bb85e90bca 0x24a404585351231 0x17344678121035e) (w 0xd6c2d185d70ba6 0x65c508408b915a 0x2dc04541978332 0xb043e1408b9256)) (q (w 0x202449080a10872 0xf1416e89171da2 0x1b5c21b81fd077e 0x53c2938e0f0682) (w 0x16bc08e8a0f0a46 0x6bc49489231226 0x150448c435b8666 0x22c48d89fb079b)))) (q (q (q (w 0x1a3c324867087af 0x17940158abf0952 0xc07f810b148a 0x47c2a089190aee) (w 0xf5c3e989231226 0x71449381af1252 0x22b4495808b1236 0x181412443d7816e)) (q (w 0xf662798e850ea6 0xf6436c80d70685 0x42c0278e170056 0x13e2bb800301fe) (w 0x35e24186090241 0xf32090c2e9010d 0xccc0d78929009e 0x22b449581c5124e))) (q (q (w 0xf5c2d285ab016e 0x39d2027c08b1236 0x42c015816b01ae 0x7042a0891901fe) (w 0x244c1eb804f0222 0xf9c0d789291246 0x22c48d835b119e 0x13e05b88ad1256)) (q (w 0x245a045c7fd010d 0x77461a404f809e 0x15c06a40b78c8e 0x7144938c891236) (w 0x1a6c19c80d481af 0x1cec1018763041e 0x15a438e87ab0132 0x24a42bb83cc835f))))) (q (q (q (q (w 0x6be4888917035e 0x6e446785d90b91 0x282107c5a30bd2 0x31441c4839518b2) (w 0x1be439588f10eae 0x26449482670dca 0x3a430185228133 0xbc43ab83170dae)) (q (w 0x24a405088f1072a 0x6e406b8c41025a 0x168c10785e90f9a 0x24442ef83330132) (w 0x2661c7891b035e 0x53425b83071af1 0x35bc4fd40d791e2 0x38406b8111025a))) (q (q (w 0x2444001810b016e 0x22b40e289271236 0x246204cc38f0132 0x24ac02780990756) (w 0x2662838a4b009f 0x26448c8001173d 0x13c48e81c5124e 0x3a14231848e809f)) (q (w 0x286a04cc5770e5a 0x1f0a05bc5770972 0xf2c0c8818b0402 0x17a42f282dd051a) (w 0x1cb458789f70eae 0x35e2da83c30aee 0xffa0c8c6591be9 0x2820d7c4030cd6)))) (q (q (q (w 0x3504409420197f2 0x83e3f7839913ee 0x262133c6070a29 0x2d442798929026e) (w 0x14ec48d80d50006 0x249c2a2891d0a0e 0x11e2027c04f038a 0xf3204cc9f7193a)) (q (w 0x16c42f2404f809e 0xebc04940d58316 0x61e2398425030e 0xcce35c8df10efd) (w 0x282145c5d70515 0xc0c05041018202 0xce62b685e88607 0x2692160c6df0581))) (q (q (w 0x1721adc9e700ae 0x283a1c7c51d0a8a 0x78c05043ab8222 0xf2e62580a083c7) (w 0x282195c32b0141 0xe7c05043298652 0xea61d480a0873f 0x282083c1070141)) (q (w 0xc2c0874325864a 0x3de07b80a0821f 0x282082c1050141 0x1c4405043cd8e16) (w 0xf6638780a087af 0x2820f4c1e90141 0xc0405042ff85fe 0x7ae0f580a08603)))))) (q (q (q (q (q (w 0x2820f8c1f10141 0xc2c0fb41f583ea 0x10b656980a083ef 0x282017c02f0141) (w 0x1d7c05043a5874a 0x11e63b280a088e7 0x28209cc1390141 0x3404050448f8942)) (q (w 0x128665580a0893f 0x282254caaf0141 0x27c05044b998ea 0x135e40580a0813f) (w 0x28226dcdc10141 0x37a405044df90a2 0x139e47e80a089cb 0x282274ce0b0141))) (q (q (w 0x189c05040fd81fa 0x13de76f80a089db 0x2820a8c1510141 0xcbc05040f981f2) (w 0x13f651280a0865f 0x282066c0cd0141 0x119c05045058e66 0x147e39f80a088cf)) (q (w 0x282196c32d0141 0xc2c1664415882a 0x2b605680a0859b 0x28206dc30b01b5) (w 0x51405040d181a2 0x31606280a0828b 0x28205dc0bb0141 0xc340504095812a)))) (q (q (q (w 0xc3619180a08617 0x282191c33b0141 0x5c4050433b87c6 0x93e12780a082e3) (w 0x26a2050c3470141 0x5744f84347838a 0xdb44d9415d9372 0x2ce2fc80b286db)) (q (w 0x90a1f1c5830949 0x100a252ca6304d2 0xf143fc417d82fa 0x1e543e08123077e) (w 0xa9418e400d801a 0x286c4de412381de 0xc761e0843a854b 0xd62294ca5b135d))) (q (q (w 0x17921acc57d06be 0x19f41ac85ab06d6 0xcc4459857d0eae 0x23721acc39506be) (w 0x26ca1b5c8db0012 0x149a2a1c3470012 0x31e2270ce0f09c2 0xe3a19fc33f0dba)) (q (w 0x26221a3c3470bbe 0x17343be438f8a76 0x2d6a2a6c71b0e82 0x7441c9823f0506) (w 0x14d44cf428386c6 0x8600480208a9f 0x154637186f30655 0x15dc28a840908c9))))) (q (q (q (q (w 0x31bc23244098e5a 0x6f413c44659672 0xcfe103833e84f3 0x154e10281190685) (w 0x108c34b86630c21 0x15662bb85288aab 0x16d42adc53f135d 0x21c446e83c913ee)) (q (w 0x9ec1f882e11376 0x12a40f8830112a2 0x41c38683250652 0x156a2aec353137a) (w 0xe241a982a50afa 0xeb44dd83091176 0x163c2f342a58aba 0x73c18d41af835e))) (q (q (w 0x112e0de844a8ab7 0xd322aec1c51371 0xa54365434d89da 0x1ff42024295969e) (w 0x372471043db87b6 0x3b406d8a6302fe 0x15741af82f3133a 0xdb42ab40db9176)) (q (w 0x5fe48d87270c9a 0x36c1b6c5411315 0xf941ed8391075e 0xae457f40db88d6) (w 0x2b5215ac35f056a 0x5f215cc9bd01b6 0x81c07086810222 0xe240bf89b316fe)))) (q (q (q (w 0x100c1ff82e11056 0x246c1b080db0662 0xd4c15c89bd0aba 0xc0c19440db937a) (w 0x5fe01d855c82fb 0x5fc4a88d3b01b5 0x15e404f88dd0372 0x1c9c71481011176)) (q (w 0xa9452d89af133a 0x27c0ad417f8aba 0x1da452d89af133a 0x16d4139415b9176) (w 0x7d448d8a1d06c2 0x404184832509b6 0xd344a880db02b6 0x296c4d7817f0222))) (q (q (w 0x1af20adc55d054a 0x152c036814d0222 0xc0c19281f5110e 0x4041e5830905e2) (w 0xa9452d83d90e4e 0x1d5a0bfc0db0aba 0x26ec3968b0f1a22 0x169c2f784d307e2)) (q (w 0xc2c2bc81bd0b62 0x26bc4b589b51176 0x5fc26d832084e7 0x17f413981010612) (w 0x15741528a5b133a 0x5fe06d815b113a 0x54454f82731379 0x17f417f80ad069a))))))) (q (q (q (q (q (q (w 0x22741528a5b133a 0x5fc4a840ad82b6 0x1da406d40ad815a 0x5fe533845082b7) (w 0x1c741bc843d06e1 0x56c4a8427387c2 0xe544af415b84e6 0x155472b42739162)) (q (w 0x245a152c6f50e82 0x169c19c404f809e 0xc2e2da83c28573 0x31b2190c5971ab5) (w 0x132a19cc7c3064e 0x7d405d434d8712 0x2bfc0258a108177 0x7d636c8e2c8097))) (q (q (w 0x842798e850491 0xdc6146860e8493 0x26721bcc00914b5 0x14e41bc853f068e) (w 0x14e41bc8988868f 0xc921a3c53f068e 0xefc509437983d2 0xf1c1438afe8723)) (q (w 0x1a9c2dd84ba850f 0x15dc59c43af8316 0xf6e6a9894e8797 0x107e1a5841f1191) (w 0x10f64d680091379 0x254c4a7800112a1 0x98c5b981ac88a3 0x20c406d8950835b)))) (q (q (q (w 0xc8c2ab44bb8ed2 0x134e056855d0e4e 0x2ea226dc5b10f3d 0x6f409f82b9191e) (w 0x9ac370820f05f2 0x13c1b084db052e 0x27c1918951113a 0xec14686010c0e)) (q (w 0x2dc50d8b0f11ba 0x15644da88d50e5a 0x134c127841d1606 0x2b605689b10aba) (w 0x267209fc15b1379 0x2b609f80ad06da 0x14a405683f11375 0x83e12e804e815b))) (q (q (w 0xca2127c3090649 0xca2135c3cd075a 0x13a15cc6e70df6 0x7ac02742f985da) (w 0x10761a584d48647 0x134e01783890612 0x236c440830901f1 0x136e3a48577083e)) (q (w 0x4e445b8ca31805 0x24c4663887b11b2 0x266c6478a0309b6 0x5243a480810156) (w 0x13c1b0853509a6 0x1ba437e83288273 0xe242d184fd0a66 0xfea26dca1b0762))))) (q (q (q (q (w 0x236c18484f70676 0x136c2b48577083e 0x14c4cd87491406 0x14d40a581490272) (w 0x2b429d835305a6 0x280c46b413994b2 0x1aec4d0433b910a 0xa241648ab703b2)) (q (w 0xd2c3ab875b0e62 0xe2418483d91932 0xc0c29a83250656 0x1d2446a80c901ee) (w 0xcea064c1cf06c2 0xce41c741d986a6 0x1cc414484ab0912 0x1d5c3ad85e90bde))) (q (q (w 0x14d464c834b0b42 0xbc03883890612 0x762017c74911aa 0x9140ff802f0192) (w 0x13c0308361048e 0x14cc0a580c4805f 0x17a44c885a30e3e 0x93a038c0530266)) (q (w 0x168403841d98202 0xbc29a80690696 0x73c0ec83f70a76 0x1840278361048e) (w 0x14d41a984d2805f 0xe242eb84d480e3 0x154406283250a66 0x14c1a5814b025e)))) (q (q (q (w 0x1c40ec80810a6a 0x1a4064887a80a7 0x14ec017807100a6 0x4e41238245039e) (w 0xd840308a59015a 0x1a5c23d402f809e 0xf642fc85b90c2e 0x14ec323896d17d2)) (q (w 0xe0c2724053809e 0x21ec1a983030a06 0xf642fc871f176e 0xc429d896d17d2) (w 0x2b4017864700a6 0x2532017c749009e 0x2b4017853b0076 0xc61d48170805f))) (q (q (w 0x3512029c53b0159 0xa3429681b90132 0x1b6c27a87531ad2 0x1aec2888abf0dae) (w 0x17942f480e111aa 0x1a63a489310b46 0x6f46a183bb1135 0x1a453b80718372)) (q (w 0x2b461a85e91322 0x404083834b00a6 0x17a2034c5a314b2 0x2b453b85a300e2) (w 0x296408081070696 0x35140c5829680e3 0x144446a852d0372 0x2ce433b8489051a)))))) (q (q (q (q (q (w 0x168c2f285e906c2 0x512040c0e10d76 0x21ec4a681330442 0x127a04cc0f7020a) (w 0x2224442813507c2 0x262062c0f7020a 0x2b403480710102 0x41c1a58053009e)) (q (w 0x3a22034ca590202 0x1c8c04a853309e2 0x235a038c13301c2 0x222406284b9016e) (w 0x20607b810511aa 0x2b404080711299 0x35414b407194b2 0x2642040c8d5016e))) (q (q (w 0x14cc21b844918f2 0x13c4099899b0e36 0x221204ac5110db6 0x2b4040809506a6) (w 0xa3428a848d0cee 0x2ce428886d70eae 0xaca04aca5906c2 0x2544b68be907b2)) (q (w 0x2ce434385150832 0x3dc08280e100e2 0x296408081070696 0x14c02780691506) (w 0x1c629a838e80d3 0x236406b83531335 0x24c446a814d025e 0x1c63a480710aee)))) (q (q (q (w 0x25646c80b71335 0x1c204cc1350299 0x2b4017805300d2 0xfc402d402f94b2) (w 0x22da017c02f00a7 0x9aa034c8d916de 0x1072038c0f70606 0x7a41bc81d90712)) (q (w 0x3162ef80fd020a 0x386c01f8b330cb9 0x144428a872d1606 0x266c4c7899110f6) (w 0xc9407080f71506 0x199449884d50712 0x3143a48abd0cb6 0xd2c1a980ad0a76))) (q (q (w 0x29642ef802f01fa 0x21c4034899a8193 0x3561a584d50712 0xbb4064810583c6) (w 0x2b42ef80fd0a76 0x32652c802f06a6 0x240c1cf887100d1 0x96c0f587a11336)) (q (w 0x324323842d04ba 0x14ec17683530696 0x177c01780fd015a 0x4cc43d40c994b2) (w 0x324080814d0252 0x296429d8353018a 0x31602980ad005e 0x14ec17681050649))))) (q (q (q (q (w 0x32607b85df01fa 0x32606483a901a9 0x21ea066c1010199 0x14ec17680cd0192) (w 0x1d403585df01fa 0x25604a89888193 0x14ec46a805b0192 0xd4c06285df01fa)) (q (w 0xfc40568a59005e 0x26242bc88b6805f 0xffc180861a818b 0x7640a880c9880a) (w 0x35607b817c819b 0x2b407bc53b132d 0xbe056853d005e 0x82056c0290479))) (q (q (w 0x6f429740fd81fe 0x141c2ef81ab017e 0x3fe4f880bf8a3a 0x141418087fd0219) (w 0x27bc396802f0b5a 0x152a082c9f1035e 0x25fc082814d00da 0xbc28e89c7017a)) (q (w 0x4a609584d880db 0x21e4440864f0005 0x4cc094854a8267 0x3a4452b41398a3a) (w 0x1b409c85070ece 0x7c4018802f0606 0x78c02783fb077a 0x15c02d832510e2)))) (q (q (q (w 0x13c5c481390a0a 0x21c209cc325005e 0x51619281e305da 0xca443883010ff9) (w 0xc9409c83d903e2 0xcb42a54139828a 0x267c74889ac8297 0x355c1de874f0006)) (q (w 0x115c22e83fb192a 0x16c1ec814d1712 0x1c406a81250296 0x147409c8015065a) (w 0xae427e8325005e 0xc41044071828a 0x1054050407180e2 0x21c407f88c70ffa))) (q (q (w 0xbc0a280310176 0x4144d481af00b6 0x231a018c071138e 0x1b405e80f9017e) (w 0x41402d89a90062 0x1c44f889c7035e 0x16bc46d4031805e 0x27e446f406d933e)) (q (w 0x37cc049407192a6 0x61401b8aad0946 0x1bdc26f827109ce 0x236a01bc325019a) (w 0x423a845113f2 0x26a2049c5df0a3a 0xbc28e809302ba 0x16c1a982a70a0a)))))))) (q (q (q (q (q (q (q (w 0x147474640938402 0x237c21989528143 0x1ff41fd83bd0142 0x32415340a18602) (w 0x1d9c25480a08177 0x152c28383d70a0a 0xfc402d85e70176 0xd4c192802f0a3a)) (q (w 0xbc03889ca8143 0x1c941768bce80e3 0xc4038802f0a3a 0x2ee1a980a10a92) (w 0x5445c48011096d 0x1ff417783010b42 0x6ac086802f0a3a 0x253a008c72d005e))) (q (q (w 0x150405ec8db0866 0x1c9419280bb0022 0x2842a4803100e2 0x46017851d06a6) (w 0x444b0849b0ecd 0x1524018802f00e2 0x25e2008c3530142 0xbbc71484eb00e6)) (q (w 0x6e40dd88c7114a 0x23a44f889a90356 0xbfc01d8505138e 0xc4017851d0022) (w 0x14c1a980a10a92 0x1bdc18080928023 0xc94008832f08ce 0xc6000815c8023)))) (q (q (q (w 0xbc05e83531359 0x41a9815c80e7 0xbc28e854700e6 0xc2039c4670a7e) (w 0x6dc44f40318a3a 0x24e2d088df117a 0x3612050c16d1195 0x1c944fb88cb05fa)) (q (w 0x27c23c8071077a 0x16c184802f0a3a 0xd4c0398011075a 0xe7c1d48802813f) (w 0x1dbc2f440bb8022 0x295c28e87251d22 0xd4c1d6805b005e 0x1cc04f80bb0126))) (q (q (w 0x100c1de80110612 0x2f6008839f0ffa 0x1c42bb81cb0141 0xeb402d8309005e) (w 0x2ec0498353017a 0x441848073013e 0xea40d0830c80e3 0x2952008c01100e2)) (q (w 0x27c2038c02f0002 0x1ce1a980710a8e 0x2a1c233832f0061 0x1c4008802f0a8e) (w 0x14a018c0730ed2 0xd4c4d685ad0122 0x267c4d28a7711aa 0xbc0188011020e))))) (q (q (q (q (w 0x841a58a1680a7 0x1c417388bc80e3 0x44083810101c2 0x46017803100a6) (w 0x1d6a017c06b009d 0x13a018c3950afa 0x2b54027405384b2 0x20544158b6280d7)) (q (w 0x1c632887790d62 0x174c2c486f517b5 0x196c24c8e5700e7 0x15344158c4d015e) (w 0x2fc432240918d62 0xf941f086f50a66 0x111c6748bdb1416 0x24e38c86b10ba6))) (q (q (w 0x24c72b89091319 0x24635880910a9a 0x7144e389870021 0x26bc1f388df077a) (w 0x24e1f089530122 0x19440388dbf0549 0x1dfc37a86e50122 0x27e35887190126)) (q (w 0xff2050c11d1c1d 0x11bc25f86cf027a 0x24c674805d1056 0x271c04f80910d62) (w 0x2a742ee409f838a 0x1d04674882b013e 0x1ac438c80930efe 0x4d423940938122)))) (q (q (q (w 0x2be25a819a813f 0x172a05dc0290365 0x1ba05ec95100ae 0x21ea037c59b0b1a) (w 0x32644380bf8a76 0x1c1c36440cd8a6e 0x15c29a888681ab 0x3e644181c512fe)) (q (w 0x220a07fc66f009d 0x14f44ba40cd819a 0x11f407c856f019a 0x33623b84711106) (w 0x150a07cc02106b5 0x1bcc1a44101807a 0x41e1f28c06820b 0x82086cd8b0041))) (q (q (w 0x1c1c0e341259d0a 0x4f638d828a8273 0x820a2c6770709 0x19e4576414b88c6) (w 0x5761ae8c8c82a3 0xeba0b6c1ab0041 0x75400241718872 0x3646a800c800b)) (q (w 0xfba024c35f0091 0xd740fc417d86ba 0x62e171804e830b 0x13a0d5c1e5009d) (w 0xbac02741b385b6 0x71e332804e836f 0x13a0e5c669009d 0x197c02741d98cb6)))))) (q (q (q (q (q (w 0x1e603c804e83c7 0x13a03ec07d009d 0x1d4027407f80fe 0x796108804e80eb) (w 0x13a0f4c215009d 0x79c02741eb8432 0x7b60f6804e83cf 0x13a0f8c217009d)) (q (w 0x94c02741f984aa 0x82612d804e8403 0x88a027c257009d 0x8a411242118452) (w 0x7de11481f6842b 0x185a10bc56d0b51 0x7da10cc3d90646 0x88e30b8611053e))) (q (q (w 0x42112c2f90411 0x1f4678422986c6 0x89c58a407d81fe 0x89e066833108b6) (w 0x7940d0c1a11045 0x112c00d82271112 0x133c47b889703ce 0x151403e820f0412)) (q (w 0x21ec10c807f08be 0x334323864910f2 0x187420984170822 0xe2457a401b9102) (w 0x86638c8d6c80fb 0x89e05f8003110d 0xc32682f90035 0x150444080bf110e)))) (q (q (q (w 0x105c20982191116 0x8661f0817e8037 0x21ea127c2f902a9 0x133c67542538a82) (w 0xb141084255910a 0x96600d888484af 0x6143fa816b110d 0xf7407780e7017e)) (q (w 0x18544448409039e 0xe3446b86870996 0x35c58783890726 0x222c43d82591436) (w 0x21a420386470c9a 0x15dc43c80110822 0x89c06682531102 0x322113c2531102))) (q (q (w 0x220411388f70002 0x104006422784a6 0x17f409980c884b3 0x117a064c253044e) (w 0x21ec03f801b04aa 0x3342bb84130822 0x2fc44380030c8e 0x6e12988810192)) (q (w 0x6c47b853908fd 0x94c238847d08ee 0x6c0e2897e8037 0xfec0f283a08037) (w 0x5041ef80bf86a2 0xbdc36f819c8193 0xb1c03340cd862a 0x1b1c5878a468267))))) (q (q (q (q (w 0x6760fe80a08283 0x145a113c07f0449 0xecc27f42538e46 0x142c3c842558e7a) (w 0x96e0eb8c4f0a12 0x9760c581b304f5 0x42135c1eb17c9 0x1bec3ed427186be)) (q (w 0x4441a88357077a 0xa2e39081eb0f72 0x80214bc0571311 0x50c1a841ab8356) (w 0x2fec479414383e2 0x380447881fd0df2 0x3802100c3e10e3a 0x892098c13103e2))) (q (q (w 0xc1412e429f83d6 0x14a129c2530412 0x157c0f6820f05ae 0x822095c12d0256) (w 0x87e1a88357043e 0xa960e28077138d 0x1242c1851f1179 0x4940b8846d0492)) (q (w 0x1cb44e1896f0296 0x2724326807f0c92 0x15044cf851d00ba 0x7144e382a5131a) (w 0x191c51188df0256 0x15044cf864d00fe 0x271c1528773131a 0x13a2024c61d038a)))) (q (q (q (w 0xb9c07080ed0646 0x1dcc4c68541133e 0x193402489530c3a 0x4ae0e289c7054a) (w 0x5c616c81f10449 0x7c409381ed0035 0xbe4112814d041e 0x254c09588bd02e2)) (q (w 0x19344c6807f0092 0x187415286470ee6 0xa2a024c1c5138e 0x4b4095c8df0b7e) (w 0x4aa0b8c0491382 0x7ac0b8835107be 0xfb2095c0491382 0x27241a883bd17fa))) (q (q (w 0x1da0b8c51d00ba 0x7144e3812b0c9e 0x27043e3817083e3 0x1664258819a8493) (w 0x441b18a0f0a4e 0x16fc1e1820d1ab2 0x1744e480490256 0x4ae0e289c70a3a)) (q (w 0xc1c3fc808d11ed 0x454259835504fa 0x88409581110236 0x8341e183bd0492) (w 0x270c4b785bf17fa 0x272402489c10e42 0x7144e3851d00ba 0x7cc059898c811b))))))) (q (q (q (w 0x26fc375830711ee 0x5c4110817503e2 0x271c04688df025a 0x31cc02489c1038a) (w 0x1c8404688df025a 0x32da046c0491382 0x3c741e0838d0596 0x374415d82f30e5a)) (q (w 0x440198287016a 0x17f452984f313d2 0x12439689c312de 0x2724046895304e2) (w 0x7144e3851d00ba 0x1a244b984928167 0x4563fd887f0e5a 0x4543a9832714ad))) (q (w 0xcc05989bf1386 0x1244b7872d050e 0x271c02e89c904e2 0x2344a9851d038a) (w 0x93 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,123703179010133),(1,66527433515093),(2,2150150837085366486082543937691666),(3,126456118951964),(4,16979255381),(5,69519986699178189460537397),(6,2150148362716445149295238034014212),(8,52),(9,119860593524869),(11,119860593524871),(12,119860593524883),(13,9798992004),(16,8322211925),(18,40878466961411727328514890921005203589),(19,12752224442),(23,9195020328),(24,563009333559205917),(25,4686036011199792324653),(27,103364630315060),(28,1148553159608090783),(29,12281913396),(30,1139537163924217958),(33,10847144912193109417993),(34,1139536064412590180),(35,69827377356839),(36,67704531803807354227998773),(37,4464391319804625461255),(38,25692293347692855668432917),(39,8560081975006121230376),(40,8117504253867792375965),(41,1044926384022028328),(42,16913178748),(43,139102516093015),(44,963883583378350223),(45,2064508),(46,1139533865389334624),(51,32038858770779428822024222),(52,7379409283995375771740),(53,1556520),(54,8265096195010676318292),(55,9335047910076594757686),(56,1148544913942167752),(57,1148545463832207567),(58,9195003944),(59,66527433588823),(60,9731907624),(62,851211119590023204),(63,13490004008),(64,1416267478904393604407901595575471465415761964),(65,31434137593042084462665764),(66,2454434025279486026121456887504902),(67,140200350449823),(69,140200350531743),(70,1008906930368544855),(71,71334740861516989435453573),(72,1148544913606631520),(73,140203236524128),(74,76774611865823000725823554),(75,1135026966690889852),(76,118209782120584),(77,609138438975003871660595593416),(78,1139528367697264668),(79,1148536114761793588),(80,3468379729814993813535),(81,32038784983802034472189980),(82,9408979013656820613174),(83,17613609731753707957505723450309787652),(86,16926732546704361415311365),(87,4095636603756207259692),(88,140202162446495),(90,4464503924088960884743),(91,4686035998007666163743),(93,3099219652964123844614),(94,1139528365683712054),(95,7010587003508998979624),(96,1139536612960993444),(97,574473998380409084107030986807),(98,954873082635100253),(100,7932924207194610835496),(102,17282012684000832248505731472517570596),(103,140204712960188),(104,589330793846625478553500041268),(105,747666814557536356),(106,1139536614974365892),(107,38388006936217796204838943),(108,140200350507184),(109,117656200593463),(110,232759024621528827622867386372),(111,14295679030),(121,400217923933899419159358254057230923112452),(122,17114259603),(123,16644759672),(124,68177841971287),(125,959367336615452819),(126,53332153114692),(127,15638011944),(128,1139537163924963430),(130,8191322751510859112615),(131,140204511772847),(132,76170148956014581995970610),(133,53332153114644),(134,436900846740611104),(135,7822122130718134927413),(144,140200350425247),(145,382838957433856005),(146,67076048461901),(148,110511590113415),(152,140200014569512),(153,172884213733362294713426108385599584190484),(155,69827377619015),(156,9335092958719869878472),(157,118209782268051),(158,140202162356383),(159,14362329174),(160,170159130188587935166052737932396421726238),(161,968378385771323432),(162,4021840609816753848364),(163,16913195132),(165,66526561099861),(167,53332421566486),(168,33551455035463848864268334),(169,36874525164759746403885085),(170,17114202269),(171,212951378718400715111855800341),(172,262462028744987703457804894212),(173,17114513494),(174,3911173669917072728105),(178,252230719546728493),(180,6936768475076586381399),(181,14647106643980540108804),(182,572010484829167648),(185,4021840612566875078672),(188,900805693085753365),(190,2555893127110266522464330552090665),(191,1108011964922560695),(192,9003056068993060544676),(194,2535563660369472862852026797801476),(195,66196547653035009932132484),(197,11879686184),(199,4612100382582213353508),(200,1071983719337238694),(201,140204713083111),(203,2454411751124856262146163608920095),(204,436899746759041055),(205,4095636594410358423596),(206,6161635906816477421599),(207,12282282143),(208,824255500510396573),(209,140202632208543),(211,140202632208556),(212,2474706541639984282934696663859250),(213,6494033127949890265128),(214,7010514936568910889104),(215,2072735),(217,11879702568),(219,11879456808),(224,9408825870374541697174),(225,1139547059529613432),(226,249),(227,15638241320),(228,139102986404013),(229,128108474212392),(230,9408956492908697215096),(236,15638257704),(237,2150192940043835355005619037085725),(238,140203303690423),(239,9039760383413524357277),(240,10773348927599370608644),(241,128108608430120),(242,100617059360808),(243,125905692565544),(244,127005338427432),(245,127005875298344),(246,125905155432488),(247,2535563662182935433296210846433284),(250,4612240011762847883309),(251,774709854475821097),(252,1044931881714614312),(253,139103590490300),(256,9408663718795173224549),(257,140204713099453),(260,1044931881714384936),(261,468430991934283783),(263,1044931881580167208),(264,819750800901324841),(265,11812511903),(266,1035923583015108649),(267,563003285842427935),(268,1148553160346271927),(269,3136216739298283003933),(271,609136623778200762978118205480),(273,604184865318429929678664278057),(274,127554490007592),(275,127556839063592),(276,8120639529),(277,36574064813484140019458089),(278,140204511649982),(280,140203236565158),(282,32040223973969267557703684),(288,9371648620262064889941),(293,468430992672546863),(294,138552828133500),(295,17114046504),(296,468429893160902701),(297,8560257624737571733544),(298,139104597270685),(299,860287595594170409),(300,2150148362716445149295238034038788),(301,299612623073542257717983748137),(302,12483698728),(305,932349587141902486),(306,7181353014),(307,4021845122214286106644),(308,2535563669436711720926666868187157),(309,1148544910854864936),(310,1436706559140151340),(312,8120639543),(313,9297978754047796494389),(315,69218567243288444632637478),(316,563003284902879249),(317,12483674284),(319,17114259632),(321,314474553374930016325123514406),(323,4686022464666782310447),(325,8523219990610918957096),(327,125907840344228),(328,563003285440143392),(329,77078319190838247581622311),(330,77078356160950272977076413),(331,1139520665008398420),(332,127008962699471),(333,110016271425549869557055508),(334,572025878663061551),(335,1044962119424999464),(336,688320656035441644330211852306),(338,123152282419287),(342,4464494902046164852741),(346,544996581498593327),(350,436899746758778909),(351,17614238573117500627372516487536672799),(352,4612235503215418187821),(353,140203236565175),(355,4686035975465530138644),(356,2150098843603716459575852614696964),(357,391847256200241171),(358,76772545497184086262431797),(359,631423173033954123608812273836),(360,118208171507848),(362,468430990793383983),(366,563017030140936269),(367,21103948867120189582466235848754372637),(370,3837233546495422439429),(378,270248416993779732),(380,1450024),(388,12684861492),(389,69825498406943),(392,1103486374928179357),(397,4612100382582011887636),(398,21103644531930654356122563617545666566),(399,9371909846632638414880),(400,7859236316688510255249),(409,9408965512754483560623),(410,990889235472162964),(411,454896551404675113),(412,20771337580030681127386425495774412844),(415,31435871654545605244936233),(419,2072801),(422,127005875232829),(423,11811676221),(424,104465886920854),(428,309521583406448604964677025821),(435,4612231000715235336221),(436,68726725247027),(437,1139528367697281054),(438,14363041878),(439,37782916774042337309810726),(440,468429891147636781),(441,38085074311364760010285086),(442,468430991934496847),(443,140203236532443),(446,118209782366367),(447,2555846071786624006220452909531158),(448,125907840344240),(451,9408839379524156366998),(455,14430142548),(456,3209999211993493839903),(461,262474421489161483201370275844),(462,74959230527717939220226103),(464,12685000861),(465,130304812507261),(466,139100905914420),(467,1148557005885464733),(469,83019436843059),(472,792703361794949212),(474,37480611392548597034950684),(475,109963444936836),(476,486445391383175204),(481,69825297080351),(485,563009333559468052),(486,16980549684),(488,1432213954964668446),(490,105011816611870),(492,16443547700),(493,9298113876332685008950),(494,571987392802971689),(497,562996686222499860),(500,103366375375020),(505,9371648620261259255829),(506,9408979005958091751510),(508,563017030140862524),(516,2576175541247168583439066335641620),(517,1148553159809163421),(518,17613995154482023720002075248344350724),(519,172884214037704913400008563384017880539189),(525,454893802491289620),(527,1135023664799686749),(528,1459221259950268420),(530,8080633274370178130068),(531,9113547359708362563741),(533,1031444175731146949),(536,2576175536713881281387383289954380),(537,69824827285535),(538,101554380970547025157554192),(541,21103644531929143198848045331077283846),(542,1144053407936053374),(543,1468229558850871302),(546,38388006931717495716503634),(550,1035941177416278150),(551,68725651234869),(552,7896161326732369723446),(553,436896998315450399),(554,118209782268063),(556,490947339595644932),(557,37783396411918896547160117),(562,309521583221972157028326801428),(564,139103724937380),(565,17114325164),(570,9371959417022582866041),(576,8486515701484524347494),(578,314474553005986137548154847276),(579,1744992),(581,1843321),(583,7932919676104843116596),(584,1148557009107083447),(586,124807321936022),(589,76772619284163130013950007),(590,13423272060),(592,140204712501300),(594,1393961289188134205779458618596886835336871944),(603,110511455912069),(605,140204712837206),(606,118210117951647),(610,9335115478367945072816),(612,423386199232012295),(613,127006210973855),(614,16980418737),(619,140204712648756),(624,574473998380395573307746213910),(631,118210252169382),(640,1148538315932745878),(649,140204712984807),(652,16980345005),(653,9113790571682171748500),(661,1148555359906750654),(664,631424986976031819071848169606),(678,140203706245335),(679,123159731503188),(681,2066283061725517570055),(682,1099004218328064201),(684,963839045975851093),(685,6087988544859135189012),(689,628941247698974383220349649038),(703,15638257784),(704,8781695141205171814550),(712,1108012517094449353),(714,140203236565127),(716,4611938249146934599721),(720,711654512695975969),(734,436900846203306001),(736,11327819770381442509541805058016730126481459658758),(741,1139528367697477686),(743,140204712845519),(746,140202632470700),(749,860279341807231029),(755,1540255),(757,12752183475),(765,77077544414117043620905126),(772,17114456223),(773,14647097636781151133702),(780,524934332436987819692409675829),(786,3800308533151081603113),(789,140200551833772),(793,50583239294995),(796,81073589989720068),(799,1071984270166769830),(801,463926291520200745),(811,1044962122311065775),(814,32039670540121858879045636),(819,3689691126247949647876),(822,50583239565331),(826,3800281511003427250198),(829,3689691127350883926025),(832,544965795038674966),(839,20771337617170997999964174930765987844),(840,1639370194458083372),(841,631418941461494533986939224198),(848,16980091054),(852,3837174991453258162181),(853,562996686424023069),(861,563000536660934676),(897,8191340761509711290518),(906,6715317451105015078933),(914,1144031963700273247),(924,9408947485157673500831),(929,37782658519624205864443945),(944,262463237855265752723526688774),(947,17046683732),(949,9372080965826292457557),(950,9371981942711529709673),(956,140203236565190),(961,140203706269886),(963,572010484829118496),(964,1751936540138848260),(966,1769950938648330244),(967,1787965337157812228),(968,3394583746320766631956),(969,1751958533056086060),(970,1823994134176776196),(972,1842008532686258180),(978,140204243271857),(980,12396648917279309037584),(983,954863736451006548),(984,8191286718314182787217),(985,563003285573984285),(986,3252501),(991,3468379729814993911815),(993,262470492037476332793191841836),(997,1148557006959206557),(1001,51682885427219),(1002,3318049),(1006,3252517),(1009,3350821),(1010,3209985700644520271879),(1011,1148553159339401373),(1012,3252519),(1013,3285287),(1016,1769972931565568044),(1017,31133308234806516242522143),(1018,1783483730447679532),(1019,1302685),(1020,1819512527466643500),(1022,1523889),(1023,8191322758108935544991),(1030,17047396478),(1032,37480611392548597035008028),(1035,3187007),(1043,3219781),(1044,3252549),(1045,17114652849),(1046,2072759),(1051,3285319),(1054,14942340130748496445506),(1062,1499293),(1063,3318097),(1070,3318111),(1080,103365905580191),(1113,1491011),(1122,11812585629),(1130,67),(1143,16980222109),(1144,140200014921878),(1146,1148545462221480112),(1154,1148557009576632508),(1156,140203236368585),(1176,16912310364),(1202,3984965149812410720297),(1206,1026930674324283433),(1208,563017030140600349),(1219,4464503913093844607007),(1243,68726725238869),(1268,572025877991931983),(1275,69827377741886),(1276,572025877991710751),(1277,51682885672982),(1278,563009333223923780),(1280,69825297276990),(1281,572025878662799391),(1283,131401304367238),(1284,1071984270166614182),(1285,140203706269907),(1288,544969643463712790),(1289,3210012722792375951391),(1293,69827377725500),(1306,136352931709012),(1307,983124),(1309,16643981408),(1314,51682885673030),(1315,2555846082063747991168796903096350),(1316,1148505326489878670),(1322,1843284),(1324,786518),(1325,15101247574),(1329,544965795038658580),(1334,1148557009576886460),(1335,463904850171043881),(1348,139103590645948),(1356,1107986125593690175),(1358,17114202271),(1369,139101979771037),(1371,3837174995301750185989),(1375,68725181653069),(1378,69825498669118),(1393,16979984541),(1394,563017029805056045),(1399,1148557009711120606),(1402,270246767659229220),(1404,572010484829143110),(1405,1139531116677685405),(1407,279253966913970214),(1409,563007134804648013),(1413,31435797804513967284232230),(1415,69827377856604),(1416,436895898602479645),(1418,12752126013),(1422,1035953266741813289),(1429,270246767659229204),(1435,33249297426074484129325094),(1438,68725651431484),(1439,563003285440069692),(1440,3136252768095167610900),(1444,436900846605959197),(1445,314470321470415540720478142508),(1446,9408947493956786569375),(1448,572010484829167686),(1453,69827377856572),(1457,1071984268556165296),(1458,436896998315434013),(1470,563003286043729937),(1471,544968543952085012),(1474,4464566959640202780692),(1475,130857454641328),(1477,6443163731),(1483,69827377872958),(1486,2150190453584585897409895756611588),(1517,140204511650014),(1524,1035937873579024425),(1537,3910970979345934680080),(1565,1116992766971650089),(1566,1148553159809417388),(1567,1148555360443547711),(1570,563003286043746333),(1578,17114202287),(1583,4612172464368527310884),(1586,38085074311364760144543774),(1595,53332421550148),(1597,572010485097603104),(1599,1148557007630352543),(1600,1148557008100319422),(1601,436899197338517535),(1604,140204712845471),(1605,572017632325591071),(1611,3800484173536549052457),(1612,16912310332),(1618,69827176046639),(1622,468429892825489444),(1627,1393962650317419330517230361919151664936402950),(1629,68725584339004),(1630,58830852235300),(1635,68725651152941),(1638,1148556459484610662),(1645,1148545463832150192),(1651,563017030409093165),(1652,140203236507838),(1654,1148544913740849353),(1655,8228216230858358964254),(1657,572024229395554336),(1675,9408947490108965724326),(1677,981902380337037398),(1685,1819515279198765102),(1686,12752224401),(1699,9408866420916887519262),(1710,138001393885276),(1726,140204712960220),(1729,572025878662783005),(1733,563003286044188704),(1734,3726512549656854413353),(1744,86321730224261),(1756,140202632265903),(1765,139104060407965),(1773,4612230984222426505236),(1776,562982392772861988),(1787,391843957598109715),(1788,2597141),(1790,563017029335531597),(1802,1040435979809603750),(1805,572024229798355023),(1807,1148545463832068262),(1814,4612100380382988746797),(1824,436900846605951005),(1826,1148544913942175945),(1830,631423777755100336306609701014),(1832,140204712976574),(1833,1841981044291584004),(1837,572025879535558743),(1850,119687567288493311217205314),(1852,1022421581635739802),(1860,563003285440184340),(1864,572025878663061566),(1866,963883583378350217),(1868,554003234286264358),(1870,14462814841979846115358),(1917,76774095338956944619372560),(1934,69825297080375)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2570404 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27240248b8b13d1 0x14740e289c700ba 0xb2c0258cb68093 0x3c741e0838d0b76) (w 0x270c4b782f30092 0x2344a982710e5a 0x271c28e805d1392 0x822024c011038a)) (q (w 0x2c2a046c1eb03b2 0x24c4e540b38c9e 0x160c18d41158092 0x1aa08dc39501da) (w 0x1d40d5406b87c2 0xc1c167801b0316 0x7ac37586fb0dfa 0x298a095c26b0262))) (q (q (w 0x3a720b8c02d0056 0xe3400241758fe2 0xbd20d5ca631656 0x12bc29141f1871a) (w 0x78c29841f38a4a 0x1be437d85fb0c7a 0x7ac13782750d7e 0x1c64095826b0262)) (q (w 0x1934152412b87c2 0x7144e381151382 0x22f40e7811a822b 0xbe44cf8155041e) (w 0x1744e486470a82 0x272c28e81c5138e 0x45403f80110092 0x7144e3898d00ee)))) (q (q (q (w 0x14e10f80528093 0x1764e580911381 0x35203bc049135d 0xbe457140d58bf2) (w 0x90c0318c02822b 0x4c638d82028237 0x22f41d082e118a9 0x2dfc29a899f01da)) (q (w 0x23c2106c0110712 0x254c09a83e10bd6 0x1c6c3f3420d841a 0x7543548a62843f) (w 0x81c5378599001a 0x44c08c835f05e6 0x270c10f88df049e 0x3628e80931382))) (q (q (w 0x3445e83670a9d 0xef417c83fc801b 0xd7c0068a110cea 0x3600880931382) (w 0x834006821912a5 0x3604989c90e36 0x1d741d284970665 0xf3439d869b120a)) (q (w 0x83609880ce8233 0xd8c07685790f21 0x4c410c422183ae 0x273431280a48493) (w 0xf840a140a586c6 0x8041d58d8c84d7 0x1ac410a420186c6 0x23c437c81070efe))))) (q (q (q (q (w 0x1c6c1f084ef026a 0x1bd46768998842b 0x141c12686b10a56 0x8440c8899884df) (w 0x854358826f07ca 0x2662108c507049a 0x1e0c2e980970702 0x9c638d87a50a9a)) (q (w 0x140404b82771331 0x1a9435b8631086e 0xef433a811104e2 0x81c0ae8aff13aa) (w 0x257c10889df0c9a 0x279c0088363042a 0x2bd204bc507049a 0x7ec09c421186be))) (q (q (w 0x194434a84c51512 0x81c59b4271899a 0x5c00c801a84eb 0x7240d340138026) (w 0x663a08012802f 0x336c5c384dd0025 0x1ac41bb81d905f2 0x72634f86ce834f)) (q (w 0xbe01780750035 0xc4a84075860e 0xf1440842a5929e 0x65c2f742a7877e) (w 0x9b41e741978bca 0x6c0178da084db 0x9ac07a82b3826a 0xaee07683e28573)))) (q (q (q (w 0xae64a682b9116d 0xb164e48c8911bd 0x1c6c4e4824912a5 0x2664124894c8597) (w 0x83445f42498e36 0x86c46442cf9192 0xd7c20283890262 0xbe40aa80110492)) (q (w 0x362c2d186928493 0xf8413581350372 0x2a744a682b911b2 0xd7c084426b85f2) (w 0x554008826b05e6 0x2634124874905f2 0x23ac10688e08493 0x262429c824884d7))) (q (q (w 0x73c017820e8493 0xe544a6831b01ea 0x15dc45b80ed06b2 0x8417c804902aa) (w 0x9240ad80030c8e 0x44c440f59312 0x92407a8a5b0573 0x38b423240f58022)) (q (w 0x5a124c2f306be 0xe9c00985cd0b1a 0x3a2200bc5cf0f96 0x4a16bc577167a) (w 0x6dc1fd42d98b9a 0xb8e29d80f485b7 0x83c38a82730ab5 0x254c1ed807f02aa)))))) (q (q (q (q (q (w 0x2a7422988a884e7 0xd7c355807702aa 0x24139815b0042 0x3fc171815b0042) (w 0x122c03582f901ea 0x236c036819c8013 0x267403f8a9d0412 0xbe407a80ff05c6)) (q (w 0x1514004894f06be 0x26008806b01ea 0x29b207ac1391af9 0x1ac438c8491052a) (w 0xbc12e808c81ff 0x160470a812707d6 0x1ac40ec81eb1412 0x6540d285e88273))) (q (q (w 0x15340398012833b 0x168c5ed40738d62 0x15dc3a985e50e56 0x133c3438073049a) (w 0x336c3658b870a26 0xbe435881d90126 0x69600481a70012 0x173c08c854d0025)) (q (w 0x6cc0f4820884e7 0x2e1c03941b383b2 0x2417c86b103b2 0xb8e09c8008852b) (w 0x5544d583591171 0x7644cf82f90a26 0x253c14a899d0012 0x240d381a505c6)))) (q (q (q (w 0x182c05341a58022 0xe3439883f8814f 0x1e3c22787f4834f 0x1fd214ac8d50cda) (w 0x5660ac83bf078a 0xd8417980830109 0xb8e1a389aa810b 0x1b5c27d82dd0735)) (q (w 0x53c2918527003a 0x764d281110f5e 0x2d02173c6390489 0xbae0ea80ef05ca) (w 0xbb64e48e511381 0x266217ac3f50499 0xbde0d28be91ca2 0x193c58e8e5113a9))) (q (q (w 0x5c45442fd834a 0x1da46408c7f19de 0x23bc0bf88b0802f 0x173472080130406) (w 0x394464085cf0b46 0x51c010815b0e36 0xb2a0a3c02102b6 0x840ad81470122)) (q (w 0x391410689de8123 0x69432682f705fa 0x5fe1de8090828f 0x123c02d84a1013d) (w 0x27e3b4802102b6 0x322400b822111c1 0x23aa00bc1a5041a 0x5c4af82cb8162))))) (q (q (q (q (w 0x56c04f817f058a 0x255200bc3bd0042 0x5fe4a689571c8a 0x2d3422085550025) (w 0x1ac43bc85f907b2 0x255c4a689550e32 0xa94469864d0c9e 0x92c13642c5834a)) (q (w 0x1d5c0c786d503a2 0x18c059868e85ff 0x2e7444a824509a2 0xbfc1c483931a5a) (w 0xbac0d38199157e 0x19b445983bd12ae 0x1002180c57706c6 0xc0e415822d1aba))) (q (q (w 0x15dc1de87690602 0x193c0bf4301834a 0x9940d283010c9a 0xc4c74443018a3a) (w 0x2e74125823f0db6 0x69c17f839304da 0x15dc1b1866d05d6 0x63c0e884588497)) (q (w 0x15dc0918b3f0eb6 0xf2c22c85148247 0x8fc0ea831305ff 0xe4c1c6826d0562) (w 0x7562bb83630246 0x3784158839304d9 0x7540eb8b0b0e86 0x1a0eac3630aee)))) (q (q (q (w 0x754323864d03ba 0x1da41b186ab0602 0x4428e8265034a 0x33bc20588b083ab) (w 0x9b638d876911a6 0x9b41618d4719d1 0x91c15880428587 0x1a021c1d71616)) (q (w 0x92c021826d0586 0x147413283bd11aa 0x7541e8881d0fd6 0x6941b186ab0ed2) (w 0x87c4604043802e 0x191c32681dd11c6 0xd8c355826d0086 0x4400b81d5034a))) (q (q (w 0x27ec0ca810c8087 0xdcc11e410d8b5e 0x1d6c2cc80630626 0xa4424686d9037e) (w 0x3bc3058421024a 0x235408580fd1262 0x15dc3a483630d56 0xb120eac0030c9e)) (q (w 0x209c3ea81d50076 0xf4440c881f1036 0x1da4021815b021a 0x10e00b83bd034a) (w 0xc086c00d135d 0x24c4e0864d03ab 0x69400b87490086 0x277c63f88e2802f))))))) (q (q (q (q (q (q (w 0x92e07382c88087 0x32042e7811905b1 0x29c3fa41198e36 0x22cc1e283bf0aa6) (w 0x273a053c2f30662 0x9aa161c9e7041a 0x86c05382cf043e 0xb0c0d282ad06c2)) (q (w 0x1e52053c02102b6 0x1fe407685790c66 0x22cc1e28553054e 0xbcc15683610662) (w 0x48409e421f86ca 0x29c1c4821f04d6 0x840ad81a50586 0xd9465e824a814f))) (q (q (w 0xcdc0eb8b851616 0xd8419888b3014e 0xef4010815b028e 0x4860d28017055a) (w 0xb3c559829313a9 0x6ec31c413d834a 0x4f41b8850d0bd2 0x4c3ca881f07a6)) (q (w 0x39c0768389040a 0x91c2d185d30b9a 0x30f45318211047e 0x9f4130825f03a2) (w 0xcc445982ad0242 0x1da400b81a506c2 0x840ad81470e36 0x46402d40e7877a)))) (q (q (q (w 0x840ad80e701db 0xab412c40e7877a 0xd8417985990cda 0x116c18982488243) (w 0xb243408121047a 0xbcc0d3866d0b32 0x24c419888b3055a 0x4861b087490aee)) (q (w 0x2cfc3ad8ab708b1 0x4f61b085770d76 0x2afc41284210a1d 0x6740cc8793081a) (w 0x1d242bb8931078a 0xf2a10fc36506c2 0x1ea2125c5770536 0x5dc3c4829100c6))) (q (q (w 0x203c1cc824b01ca 0x1f8c3ee884f10e6 0x9140f087d90fc2 0x22cc10f8373047e) (w 0x1d242bb89310662 0x18e09e836506c2 0x4f61728ab70a29 0x6643ce84d100c9)) (q (w 0x5d43c98339040a 0x181c041823f048e 0x2cfc3ad86d90e62 0x24c419888b30eae) (w 0x2c0c2bb813d0e92 0xafc5a4406586c2 0xf1405181b9042e 0x87e1b283311166))))) (q (q (q (q (w 0x9162bb82670795 0x32e17d80cb0685 0x3c61cc8df901e1 0x504523860718ed) (w 0x5dc5a485ef0956 0x8fc12280cb01e2 0x1941b2821f06e6 0xcc445980631606)) (q (w 0x4f409087491262 0x394a031c3610aee 0x108411a882f09a2 0x1d242bb89310332) (w 0x2064413842080cb 0x91c102806507a6 0x1d6c2468289047e 0x15dc09e8b3f1976))) (q (q (w 0x3c612f826106c2 0x15dc0cc8abf00c9 0x2afc2e185e480cb 0x209c42e842108c2) (w 0x5061e98819103e 0x26dc4fe820500ca 0xa14146823f048e 0xd842bb813d01e2)) (q (w 0x317a032c25f04c2 0x18c03281d30d16 0xac22c40638aee 0x15dc16b8b3f0eb6) (w 0x143c148842080cb 0x28c20688290372 0x24c41e2819d02b2 0xd941b087490aee)))) (q (q (q (w 0x5dc05c843481e3 0x203c125839902f6 0x1f8c3ee884f10e6 0x15dc11c81e10fc2) (w 0x15dc17f40b98c9e 0x143c22c8368827b 0x32c12c840d0686 0xadc05c823d027a)) (q (w 0x24c4078837302ea 0xd9409087490aee 0xd84031864f00ca 0x21b4075824a8173) (w 0x8f2051c7930146 0x2b2011c02d0046 0x7fc0118515003e 0x1941b280b90146))) (q (q (w 0xd843a485771262 0x7e031864f0242 0x8e4608309006d 0xb6118819112d9) (w 0x7f407280230d62 0x6742a983430f12 0x1084412881707a6 0x1d6c36c80e1091a)) (q (w 0x1da43ab82d7167e 0xd842bb83311166 0xde0d2864f0c9a 0xd0c35881fd0059) (w 0xd842bb819d0046 0x3840a081a50c9a 0xf2c4db89fd06d2 0x1da401b8397051a)))))) (q (q (q (q (q (w 0x694327851d0aee 0x2cfa011c25f04c2 0x27f2016c2d70056 0xb414683cb0056) (w 0x484031801f0046 0x5c0d287690a3a 0x22a00fc0e70aee 0x2f6c47188c1070e)) (q (w 0x2afc0bb85e50b46 0xd0c33381110522 0x1d4c1b4872b0fca 0xdcc22c83891bee) (w 0x15dc498876900ca 0x193c32684530e92 0x42c07e802b0006 0x1f92011c1a506c2))) (q (q (w 0x1494092843f0db2 0x20dc0b5842103e6 0x206440e881b104e 0x8c130825f07a6) (w 0x3f4326864f0056 0xc27984530216 0x1da4073801f02b6 0x6941b083311166)) (q (w 0x80c067401f802e 0x4640ae871b137e 0x844e482ed135e 0x1da016c9c3034a) (w 0x27044c689bf1c8a 0xde0d2864d0c9e 0x7c016874903aa 0x56a00bc3bd002e)))) (q (q (q (w 0x18e000801f8a72 0x2441654017802e 0x24467740a392be 0x2460518c810ed2) (w 0x394404882030431 0x4f2048c71b0146 0x2cc11f81230626 0x19b417581a7173a)) (q (w 0x255c051c57706c6 0x2b646a800304ca 0x235435580a3000d 0x99405681a506c6) (w 0x15dc18181a50006 0x2443a4800d0022 0x10dc0888e4c8147 0x9d419f83450d4a))) (q (q (w 0x1e0a056c71b040e 0x2b664080ad199a 0x2e64778e411181 0x9ba065c9df0086) (w 0x69453780cb1ca2 0x17342e980130b46 0xd8401680ad01da 0x19b416440ad834a)) (q (w 0x22cc1b08aff034e 0x1d242bb89310662 0xab4537805d0197 0x28c05680e58022) (w 0x28e00b81a50ed2 0x1754458806f0a31 0x2f6c052822107c2 0x69439d85cf041a))))) (q (q (q (q (w 0xf844af406f813e 0x23bc72088b0813f 0x173400983e107aa 0x173c3b4806f0b46) (w 0xf844a9406f813e 0x28c00b809f80de 0x22c417488c4814b 0x1aac1f085d507ca)) (q (w 0x39e00881a506c6 0x133c23587a50391 0x1dec2d1871b0bca 0x39c2e685d30026) (w 0x2943a4800d0aee 0x165412b40a58146 0x14ec4c840e78462 0x25a075c1a514de))) (q (q (w 0x2bbc50585330892 0x284408880eb0d62 0x16a04bc71b034a 0x25c00840eb84e6) (w 0x238c05c89de812f 0x125c28c89988173 0x11ac3d2869f0d9e 0x2bfc0fe80b90322)) (q (w 0x6941b0871b14de 0x17343bd801301d6 0x25c2d185d70ba6 0x1da407280978e36) (w 0x2940d280a3002e 0x39653784d68173 0x29405c805d001a 0x5c0d287690146)))) (q (q (q (w 0x242051c00302b6 0x1be001815b00de 0x1bc2bb8393031d 0x1be0d2836303a2) (w 0x18ac00687490121 0x296001815b12a6 0x29400b806f0021 0x2b2037c0a304fa)) (q (w 0x25e001815b012e 0x44052c2f30b31 0xd840518017012e 0x462056c06f034a) (w 0x174006846b14de 0x9f40ad806f015a 0x5c0d287690146 0xc00f406f8006))) (q (q (w 0x391417e401f80de 0x3d44cc406f85ee 0x1b9c07f40a39c8a 0x28c4b689d519da) (w 0x28e0d2864f0c8e 0x51c005c3630015 0x5fc0ee83e10076 0x694327864d0c8e)) (q (w 0x255c005803a815b 0x56c01081a50c9a 0x130c00c400b815a 0x33a44848779045a) (w 0x2554073894d12aa 0x193c323800b03ba 0xee0d2801f0033 0xe2413481fb13bd)))))))) (q (q (q (q (q (q (q (w 0x2bfc1178af514c6 0x27645f48b1d06c2 0x5c00880ad8c9a 0x2e601d81a5003e) (w 0x1b9c13481930499 0x2bd4531896d0886 0x8c40698e1f0c7a 0x1da457f81fd045e)) (q (w 0x193c3268647002e 0xec0d28361003e 0x5e05c86b10e32 0x7e068869700e5) (w 0x26c200bc0170021 0x2c54091403b81ce 0xd8c00b82d300e7 0x19ec12140b9834a))) (q (q (w 0x3a246fe850f0626 0x18b474c82d50db6 0xaa42bb83630cda 0x134441e40d1855e) (w 0x6ec14885ef1906 0x48c06887f91806 0xc132895704da 0x5c66388d50576)) (q (w 0x15dc0d28363089e 0x27a068c0b907c2 0x1b82048c091077a 0x255c04fc5f504b6) (w 0x27c00340d386c6 0x1e443a6830f01a6 0x3440eb8c5f031e 0x15dc0d283630576)))) (q (q (q (w 0x2443a4800d0022 0x1e005800302b6 0x33c13986b90749 0x8ac4ec400b8e36) (w 0x3633b8679139e 0xd8400b8165014d 0x83402d409f834a 0xa9a053c00302b6)) (q (w 0xcdc11080430502 0x5c179809f02ba 0x3b41de81a5000e 0x25c1de80a7001a) (w 0x56c0d28007002e 0xef4072400d8006 0x344e0802d1392 0x5d2006c1a5000e))) (q (q (w 0xb241558681033a 0xab40d3866d0196 0x1d2449883311166 0xb60088577198e) (w 0x4340d280170ed2 0x1c001800d0e92 0x33c03e800a801b 0x2e01089df1366)) (q (w 0x442e68c3f0159 0xe0400987410e36 0x5c1698b1d11ea 0x10e0d28be90c8e) (w 0x8c015845906dd 0x10c0ad810b01fa 0xdc0058577198e 0x193c1198237163a))))) (q (q (q (q (w 0x1c1b0800d0c9a 0x3fa003c017034a 0x2440ad400b8e0e 0x394402d400d8006) (w 0x340038097077a 0x2e2006c0070126 0x77407340238bfa 0x19440d2800d0046)) (q (w 0x77400f4023800e 0x1c35886510046 0x1ca00fc00302b6 0x2532011c95507c2) (w 0x1a1c365865901b2 0x1d0c0eb838918be 0x1ac416983630046 0x5c0068577000e))) (q (q (w 0xb4008801f034a 0x3400b81a50ed2 0x3402e89ae801b 0x1c30e87690006) (w 0x1874051817e801b 0x26c200fc1a50c9e 0x7c4a8824d0016 0x2e0d2864f0c8e)) (q (w 0x7e30e803b05e9 0x1bc1de8aff0021 0x840058331003e 0x8ec119864f000e) (w 0x2e0d28017001a 0x660d280190019 0x1a04155819d18c9 0x194008801f95fe)))) (q (q (q (w 0x15dc00c8931198e 0x193c3b4800b0e92 0x5c006823b0466 0x18c0038093034a) (w 0x2e0eb80cc800f 0x26ac2d18c451171 0x4c402f81050742 0x13bc46d88f1043a)) (q (w 0x2c409a82150432 0x1c1f0871d034a 0x5e04781f6801b 0x36003800d133d) (w 0x73c15186630c25 0xc54083827b1312 0xbc437c86eb060a 0x80447884951342))) (q (q (w 0xf840d28229003a 0x80c4d583890022 0x1b200cc0070e3a 0x86400c85a30346) (w 0x267438e89a3133e 0xe3a006c007001a 0x60413d4019800e 0x1bbc0428167039e)) (q (w 0x22e46dc81b10dc6 0x4c0e085d10072 0x9dc33188db0c12 0xef44d08111023a) (w 0x44537815d0cea 0x1c1148967134a 0x26240d282070c9a 0x253c00c899d0416)))))) (q (q (q (q (q (w 0x6944d1864d001a 0xf9c30c400d800e 0x129c3e14023877a 0x2842ee814f0562) (w 0x63408e89870722 0x1c44d0402b8b46 0x4c1c48909066e 0x444158609010e)) (q (w 0xb401588da805b 0x1cac3a080a505ba 0x33a429589ab0b46 0x269400880231ca2) (w 0x267c0d2822912ce 0x644ce800d0d62 0x9fc003894f000e 0x1e245800d1056))) (q (q (w 0x9044d6400d8a6a 0x8e0f584548033 0xba015c3df0285 0x7640f582530276) (w 0x298c1da8b7e805b 0x15dc08a8998806f 0x1f0a01dc5ef0073 0x2afc227835f050e)) (q (w 0x26644a6872d0066 0x178417c81150192 0x16c42da88d90076 0x266c63d899312c6) (w 0xe42f4403b801a 0x1ffa01dc9890076 0x6bc46c4043889a 0xaec5a489990b6a)))) (q (q (q (w 0xec4c4899b116e 0xc1c159403b801a 0x16e391814306aa 0xdc1e382b50eed) (w 0xf7c04a849c80bb 0x3446a813500b6 0x14540b8878c80b7 0x12c15081570f7a)) (q (w 0x19b4179835f11aa 0xb440c183fa80bf 0x57c0b0802f04ba 0x4bc02f83bd0362) (w 0x14742d185b511b2 0x18e01c800d1336 0xbe408a83b11331 0x16c4a6803900c6))) (q (q (w 0x17201cc00d1336 0x16e2f185771e3a 0x262202ec1e7041d 0x79435040398072) (w 0xf540db84ef07f6 0x6e40de89f3114e 0x3446589610576 0xaec0d7895e80c7)) (q (w 0x1962da88b111a6 0x226427887b10085 0x4bc01183df0056 0x22dc46c81bd1622) (w 0x18c2d185b500ca 0x234a011c03b0072 0xaec0dc895f035e 0x20b420f402b9162))))) (q (q (q (q (w 0x28041838a988087 0x38401a8511021e 0x4d403c8099018e 0x133c2d081b70e46) (w 0x1a844cc40358bca 0x9ec0c583b107f6 0xdf4277830503ca 0xac021803507be)) (q (w 0xec01c80630046 0xe241de82da8047 0x6f410d805f114e 0x147446580190372) (w 0x31200cc35f001a 0x6bc084402b8072 0xac179835f00d2 0xec01c80230032))) (q (q (w 0x360c0d789aa8033 0x26b445c81b911b6 0x3401d80390032 0x8e006899a8033) (w 0xd3a015c1610359 0xe602f803585f2 0xee32b83a10995 0x12f2021c5770939)) (q (w 0x266450d80950712 0x344cd88d5105a 0x302021c94d0086 0x18e20c81cf0712) (w 0x29bc025865d0351 0x16c39a83c119e6 0x15dc15682f3006e 0xd8c1ee85750ad6)))) (q (q (q (w 0x4c2d1870280b7 0x16e5c2805a80cb 0x1a1c34a8965131d 0x266402d850d1b96) (w 0x5bc46a85690aee 0x16e006899b1326 0xb1c1e5848d0101 0xf7428a8511006e)) (q (w 0x12b4695406986c6 0xf240cb879514de 0xf7417985531916 0x584131406d86c6) (w 0x2bec47780270026 0x46c14a406f8766 0xcc09082690626 0x4bc03789991436))) (q (q (w 0x14741de83c100d2 0x23644c983dd02de 0x266c02d866d00da 0xd8c46a82ad001a) (w 0x2664234898e80d3 0x298c1248b85039e 0x1a453781571322 0x266c02d866d00da)) (q (w 0xd8c46a800d0a3a 0x16e00c8043055a 0x298c28a8063131d 0x5e408482210436) (w 0xbcc02d88b7018a 0x262400c83630086 0xa3c02880168087 0x7b402740178846))))))) (q (q (q (q (q (q (w 0x277c2bb89a2809f 0x16e3b589ac80a3 0x18e2cb858b0025 0x1a61c683930fe9) (w 0xea02ec1cb00b9 0x3da01dc5f90ca2 0x12343e1406d838a 0x1ce220845e80df)) (q (w 0xc2c5a5839319cd 0x16203cc72d1cb6 0x265a02cc563098e 0x27bc03681c30a82) (w 0x16b44fd8a3680fb 0x23e54e808193e2 0x16bc2a089fb1351 0xbe44cb808f11d2))) (q (q (w 0x26e2047c06d1372 0x2292040c06d0102 0x1fdc17788c716fa 0xbbc13f4091953a) (w 0x30ec3558a348127 0x265c3fb81a3118e 0x27c42d185af11d2 0x25603689b90b5a)) (q (w 0xf9c48481cd19d1 0x2540488080812f 0x1b43f989b88123 0xc4463409986ba) (w 0x20ac36581550d0e 0x231a04fc57f0d62 0x6ec2f4857d109a 0x2644ae8093114a)))) (q (q (q (w 0x23a4040809f13ba 0x1f404780950122 0x23e017814c8103 0x1c34217851b0049) (w 0x88c0c3842a804b 0x962fc870d004a 0xc52048c577146d 0xd7408b8f1d000a)) (q (w 0x2443ab409585e6 0x2464f8807d0e5a 0x3c0948541021d 0xdec52480a9002a) (w 0x179c17787fd05c2 0x3e54e86090fee 0x5544638b65146d 0x257447883050ffa))) (q (q (w 0x24400788e9023a 0x26e40408111132e 0x2241f4400f80da 0xac3fe401585de) (w 0x4b41a883fb05de 0x109c205402b87be 0x16bc47483e70116 0x182c08540818b46)) (q (w 0x15044d484f30992 0x1fd42d6899712fa 0x1b44dc89f1053a 0x1f41c689e30726) (w 0x540634089801e 0x229403d84eb05de 0x15044d4816d0376 0x2244ae802b11d2))))) (q (q (q (q (w 0xe2403689b913e2 0x1f41ca88c7132e 0x18c19a4015801e 0x274a031c0870c12) (w 0x1ce40be81cd0aaa 0x5840ef8e7913ba 0x25c17482e1084e 0x278c043808b07ce)) (q (w 0x93c3b4806d1372 0x26a41ce884d12ba 0x204426895d0a82 0x1f41ca88c7002a) (w 0x26e40078389132e 0x1d4029400f80da 0x1c840ec81eb06ae 0x4b407d808e802b))) (q (q (w 0x71c02740538206 0xbe093802e809f 0xc62007c00f1475 0x3a036c3150ec2) (w 0xf44ef400f838a 0x1d61a389ba807b 0x19c4fb80af172d 0x2544006896080f7)) (q (w 0xe4c3458b5a801b 0x19e472d89c280fb 0x77401689bc8103 0x2f44af402d83b2) (w 0xd0402580ba8113 0xd7c17983c11bc2 0xb0457c404b801e 0x11c059408b8e5a)))) (q (q (q (w 0x1cb40078363194a 0x1d603a89ae808f 0x3a047c2e3133d 0x844c440438086) (w 0x3e44da40919316 0x266003843c812f 0x1a04fc2971315 0x4ca050c00f00aa)) (q (w 0x8c4c540a383e2 0x29e00389ac8047 0x2632054c1f515c9 0x2b1403740ad8916) (w 0x19c70d86430772 0x11c03e8de100f6 0x2a023c72d03ae 0x193c0eb8743195a))) (q (q (w 0x151403b400b801e 0x1be29f804880cf 0x7ac00a802f0449 0x1474037845103b2) (w 0x7e2037c00f14b2 0x236c10984030bb6 0x76404789f905f2 0x4037835f090e)) (q (w 0x1be0078a590092 0x29a03dc1390ecd 0x1bc00780010a7e 0x1202037ca590092) (w 0x1474024806f0a7e 0xc5a024c00f14b2 0x36a037c3150176 0x15c4cc407d8a6a)))))) (q (q (q (q (q (w 0x3ca047c00f00fa 0x1ba053c7b50fd2 0xbcc007835f023e 0xa43df80dc815f) (w 0xd7c1798317062a 0x15ec22740b1801e 0x2c42d78e7507a6 0x2bc50886810562)) (q (w 0x326401480a71036 0xd7c46a8315062e 0x124007835905e6 0xe2417c84048053) (w 0x1f400780570052 0x1504047861d0a0e 0x1ec12789608053 0x22c409588ca80fb))) (q (q (w 0xa4283807c811f 0x133c15e88d280fb 0xbe44b08cdb153a 0x1874024807b03b2) (w 0x141c03e808f0afa 0x1874024851d0052 0x27cc095895e80f7 0x3c28e805700f6)) (q (w 0xb4006407b8052 0x36007802900f6 0xd644fb80350161 0x154014c00f0b5a) (w 0x1874024800d0a0e 0x32016c00f00ae 0xbe430e804902d2 0x18fc5b18e94806b)))) (q (q (q (w 0xe840d986b503d2 0xb428e88b1006a 0x23201ac2f903b2 0xbe401a8015005e) (w 0x1874024800d1b06 0xa2c4af40158a82 0x15c2d6802d002a 0x3c006861d0092)) (q (w 0x3429a898a801b 0x1c9c2a5400d8a82 0x187402485df001e 0x12145224015801a) (w 0x16b472d80291e3a 0x1cb414380330092 0x2bfa016c00f06be 0x73c0fe8af5069e))) (q (q (w 0xd7c17c820f0412 0x5403f81e3001e 0xbe29d8018802b 0x3430e8049002a) (w 0x89c4cd4015801e 0x258400181eb0c8e 0x3400389ad137a 0x253201ac015001e)) (q (w 0xd42d680150516 0xa7a03dc61d0092 0x27ea03ec1e300fe 0x235406b810b009a) (w 0x2564126804d8b5a 0x2362e5894f16a2 0x1874024807b00fa 0xd601a8015001a))))) (q (q (q (q (w 0xd44a8807d0a95 0x187402485df0e4e 0xbc00a800f001a 0x3c30e8049001a) (w 0x266c12788b6801b 0x15c4cc800f06b2 0x14fc03b4015801e 0x150406d8015005f)) (q (w 0x22c43d988d2802b 0xbc17c824f153a 0x266a00ac01512c2 0x15c4cc801500d6) (w 0x5609f8541001e 0xbc01ac0291299 0x15c4cc80150a0e 0x2642035c541001e))) (q (q (w 0x13c1db407b801a 0x1e41a8898f0292 0x23641d0856d03ca 0x22dc02983fb0762) (w 0x3a441de8d8305ba 0x16b417c872d11aa 0x14fc03b854100f6 0x15c02a806b002a)) (q (w 0x562a0898b001e 0xc4a684450059 0x3c2d6803509e6 0xd415c8076806b) (w 0x54004899b0122 0x126a01ac00f001a 0xbe41c4805d10e2 0x8403b876d08b6)))) (q (q (q (w 0x26b423a89610006 0x3c00680150012 0x255a027c03500fe 0xb6027800d005a) (w 0x14e27984450005 0xa62d6800f0052 0x253c15284f30889 0x3c2d6802d0052)) (q (w 0xd4033804f002a 0xb60d7836a8053 0xa412680890866 0xa600a800f009e) (w 0xfcc46583950635 0x17410781a1039e 0x16c11282f903ca 0x1dc03f86470eda))) (q (q (w 0x11d44cd80030042 0x5400489ad0132 0x86014800f001a 0x268c01ac04d16a1) (w 0x5400689d90092 0x12601080290662 0x360c00e80bf1171 0xbe400a8e91077a)) (q (w 0x12401080290b5a 0x8400785ad00a6 0x122c03b401d8092 0x76007801d0043) (w 0x74024c82d0499 0xfe200ec0150052 0x1dc2ac80d70072 0x26d44ce88d514b6))))))))) (q (q (q (q (q (q (q (w 0x2400e89bd0e5a 0xa6007800d002a 0x237445d83890055 0x235405b82bb1436) (w 0xae2ac8077137a 0x24014895114b6 0x7400a899d001e 0xb41264029801a)) (q (w 0x272016c0150052 0xb42da82df022a 0x267400489bd11aa 0x1d4126800d136a) (w 0x3c00a801d0052 0x2402480888013 0x2600780150052 0x14d400c400d8a76))) (q (q (w 0x360078009001a 0x34004851d14b1 0x1cd41c581528013 0xd0404281130876) (w 0x235417983c90aa6 0x36007800906c6 0xd8c4ef8c9713a9 0x10a00ac00f0012)) (q (w 0x147429a8a590a76 0x44c2e0806e8033 0x280c18580371422 0xbcc00683c90aa6) (w 0x3c004836307ba 0x7629a8270801b 0xef4241806505b9 0x9a41438aff028a)))) (q (q (q (w 0xcc5878249025e 0x116c2bb81a711b2 0x22dc29c898d01ae 0x193c1b188d506ce) (w 0x266439682991326 0x8c5f4896d003a 0x14ec29a89890a3a 0xa600780090032)) (q (w 0x35c1fc834d11b1 0x2624014894d015a 0x744cc872d0a6a 0x2fa44b680231326) (w 0x235428e853b0032 0x11200cc00f0012 0xd8c00a803d192e 0x5600c800f0012))) (q (q (w 0x844531806d0b81 0x26f200ec7d3000a 0x3c7400e40238976 0xd8c46a87e50b5a) (w 0xbcc0078019012e 0xdb400ec00907ba 0x27ca014c0190a0e 0x3c04480290142)) (q (w 0x15c011402d8032 0x640448029005a 0x8e00c802f001e 0x241b1804b03e1) (w 0x641b64029801e 0x149c09b840e805b 0x1e3c354833d029e 0xa43e987f50356))))) (q (q (q (q (w 0x360c74885ad0102 0x177c05288d507ba 0x241b182f30fca 0x6ec2de4037801e) (w 0x2adc16e8c030f86 0x1f4c16486d70356 0xf14340814f0a46 0x284c08e83910b5e)) (q (w 0x241b180a511aa 0xe240574039801e 0x264408180630cea 0x150403888d9116e) (w 0x64007800906c6 0x15044c740438a0e 0x345a021c80d0086 0x23b446c88e30e32))) (q (q (w 0x124043880c8093 0x7f430682d30be6 0x5ac57f8171156e 0xe24034837f18ca) (w 0x325c19b841b0106 0xbcc46a804303ae 0x3c0048363014a 0x141c0168039006e)) (q (w 0xaac13c82e68073 0xb244398aff0d22 0x3a422780050f32 0x15f4018808501c6) (w 0x235401c81db1bb6 0xbcc01687e5014a 0x16007800906c6 0x264a01cc54111b1)))) (q (q (q (w 0x8c01780050a82 0x842002c0df0032 0x10ec164804504a2 0x40408986d504e2) (w 0x29bc57f8a110eea 0xf2418585b5055a 0xd8c46a8553001a 0x1dc15282f30012)) (q (w 0x64126843d012e 0x360078005000e 0xe241d9821b1175 0xf453783bd0802) (w 0x241b184cd04e2 0x644ce824d001e 0x346c73c85908047 0x9540b084271316))) (q (q (w 0xef44778311004e 0x8841c48157013a 0x5402283370836 0x241b1899d0046) (w 0x9341b5800f054a 0x7200ac0050032 0x10f400680150006 0x1dc1528007049a)) (q (w 0x360078019000a 0x10425283130811 0x19b416482950d02 0x69c15683dd1436) (w 0x26d44ce89bd0aee 0x34052800711aa 0x6400282a500ee 0x56007800906c6)))))) (q (q (q (q (q (w 0x5400180371359 0xa940038077001a 0x160078019000a 0x2952006c01914b6) (w 0x3c002800d0006 0x26ec006c82d000b 0xac4ce40158032 0x54002815b005a)) (q (w 0x5600c8a5b0032 0x7621283210025 0xa0a013c84d0009 0x1f0c0a8808b0c52) (w 0x6ec18582170f0e 0xb7472d829d11aa 0x1cb400483630b5a 0x22da015c00f002a))) (q (q (w 0x152013c0270a82 0xde007801500ae 0x1794450837502e5 0x1e0411685a316fa) (w 0x1cac38e83e10126 0x25c400580a9101a 0xe542be80311b06 0xd8c0018005006e)) (q (w 0x3c00a80270012 0x9e29f801900ee 0xc013800d1355 0x1b32006c015001e) (w 0xbbc27583fb0746 0x540018007135a 0xc6006800f004e 0x12dc0af81290035)))) (q (q (q (w 0x4b40cf81ad01c2 0x226c01588db0146 0x22e41de86a50062 0xa746c18e911cb6) (w 0x2624245866300ee 0x26b400483630662 0x1400c89a5000e 0x540018027001a)) (q (w 0x34b444d401b801e 0x2c1de802b0712 0x1dc4d08e91008e 0xcc446a848b0036) (w 0x1c4d6800906c6 0x9c00a8003134a 0x34002800f0032 0x642a0809e8007))) (q (q (w 0x66a002c507001e 0x26c21b84a70116 0xf0c06f87210c76 0x193432380191406) (w 0x16b42a08be90bf2 0xb472d86a5053a 0xc002805506c6 0x92005c009001e)) (q (w 0x2c3c2538569003a 0x2c40a2819b0712 0x644a680a50052 0x2fa4283864d0c8e) (w 0x16b416e829d1cb6 0x2c01c81030e5a 0xd8c0168d83116e 0x1504327800500aa))))) (q (q (q (q (w 0x3600780090006 0x1c8409680590c75 0xef40058039001a 0x16b472d89f70d4a) (w 0x177c32380190ed2 0x17e40028055005a 0x24007854117d2 0x1c440640058006)) (q (w 0x642a08be9000a 0x16004800f0006 0xc002854112d9 0x640178009001e) (w 0x2042005c023000b 0x7dc04a806d04fa 0x3c74270831d0852 0x1f9406a84690fa6))) (q (q (w 0xf7400585ad0186 0x25c323836311aa 0x24001864d007a 0x64002824d0132) (w 0x22403382f3001e 0xa52005c00f0032 0xcc156829d0fca 0x27844ec805105e6)) (q (w 0x19344ab89a31366 0x241b187490006 0x640078005000e 0x281c26086cc801b) (w 0x6d405582d30026 0x168c0df823d0e06 0xb7414881110082 0x61401f87d10906)))) (q (q (q (w 0x9a41898687028a 0x19b414a87f1077a 0x237402f8249161e 0x1cb401983dd1176) (w 0xab406b8577034e 0x26f44a886ab08b6 0x191c46a89b5133a 0x241b180030c9e)) (q (w 0x640078005000e 0x1a5c2718016802b 0x15a40c481630026 0xe2458788db1172) (w 0x51425380e10c16 0x66c0d587f5012a 0x1f4c78e84e105ba 0x16b472d82f30fca))) (q (q (w 0x27e401983dd1b06 0x2354040808d0e5a 0xc326864f0c8e 0x1400483630bbe) (w 0x540068019001e 0x130403940178016 0x168c38181b50026 0xef411e85e500c2)) (q (w 0x2bfc00f8483157e 0x106433383130222 0x1f94476837f03de 0xfcc054866d05e6) (w 0x116c15680fd0216 0x16c4b089eb08a6 0x3400a8017135a 0xc327864706c6))))))) (q (q (q (q (w 0x3c00280070012 0x64010800b0e92 0x10c403b400b801e 0x40a5872d1bfa) (w 0x26244c9899b09e6 0xc32680911316 0x3c00280070012 0x15dc14a400d8032)) (q (w 0xcc05a8077053a 0x13cc00082ad049a 0x1144d889d712aa 0x193c00589a1139e) (w 0x1400380090006 0x2e0068019001e 0x1400c824d105a 0x237401d88ba801b))) (q (q (w 0x26744de80d70d56 0x193446a89b51366 0xd8c006800b0006 0x3c00280070012) (w 0xec46d40138032 0x13e40a88787032a 0x18ec21b8af90a4e 0x22e44fb82dd0d4a)) (q (w 0xa7472d85f90e42 0x268c3968d830b5a 0x193432388d5135a 0x24006800b0006) (w 0x4c0078005000e 0x148421b8efa802b 0x23b4392831f0376 0x2c3c4f082cd0076)))) (q (q (w 0x2a4077841908b2 0x13cc2bb810b01fa 0x193c1b18013002a 0x1c00480030c9a) (w 0x2c00c800f000a 0x640078021001a 0x401a8076801b 0x1144d889d7049a)) (q (w 0xcc400689a1139e 0x193c00280070016 0x3c00480190006 0x22) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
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
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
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
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h36 h44 h58 h59 h64 h76 h80 h81 h92 h96 h108 h120 h128 h188
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2570404 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3547,(R u1 Z3 1),(R u1 Z3 1)⟩,Z942,(R (R u96 (R Z1656 u80 80) 96) u128 128),Z2547⟩,⟨⟨Z190,Z3854,Z190,Z190⟩,(R u21 Z1078 21),(R u101 (R Z1904 u69 69) 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u76 Z497 76),Z4001,(R u76 Z497 76),(R u76 Z497 76)⟩,(R u121 Z1268 121),(R u121 Z2102 121),(R u121 Z2973 121)⟩,⟨⟨(R Z695 u142 142),Z4099,(R Z695 u142 142),(R Z695 u142 142)⟩,(R u85 Z1488 85),Z2347,(R Z3260 u128 128)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3612,(R u1 Z38 1),(R u1 Z38 1)⟩,Z982,(R Z1735 u36 36),Z2604⟩,⟨⟨Z335,Z3911,Z335,Z335⟩,(R u85 Z1110 85),(R u101 Z1939 101),Z2797⟩,⟨⟨(R Z533 u12 12),Z4027,(R Z533 u12 12),(R Z533 u12 12)⟩,Z1320,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z3040 121)⟩,⟨⟨Z741,Z4116,Z741,Z741⟩,(R u96 Z1529 96),Z2379,Z3353⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3665,(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z1012 u148 148),Z1797,Z2644⟩,⟨⟨(R Z379 u136 136),Z3954,(R Z379 u136 136),(R Z379 u136 136)⟩,(R u85 Z1158 85),(R u101 Z1988 101),(R u120 Z2886 120)⟩,⟨⟨Z557,Z4045,Z557,Z557⟩,(R (R Z1364 u59 59) u155 155),(R u108 (R u76 Z2264 76) 108),(R u121 Z3143 121)⟩,⟨⟨(R (R Z800 u12 12) u32 32),Z4134,(R (R Z800 u12 12) u32 32),(R (R Z800 u12 12) u32 32)⟩,Z1566,Z2406,Z3427⟩⟩,⟨⟨⟨Z141,Z3757,Z141,Z141⟩,(R u21 Z1046 21),(R u37 Z1873 37),(R u120 Z2684 120)⟩,⟨⟨Z459,Z3973,Z459,Z459⟩,(R u120 (R u96 Z1217 96) 120),Z2048,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z647,Z4064,Z647,Z647⟩,Z1403,(R u101 Z2311 101),(R Z3207 u128 128)⟩,⟨⟨Z908,Z4153,Z908,Z908⟩,(R u96 Z1586 96),Z2437,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3561,(R u1 Z10 1),(R u1 Z10 1)⟩,Z946,(R u37 (R u1 Z1666 1) 37),(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z287,Z3870,Z287,Z287⟩,(R u21 Z1083 21),(R u37 Z1908 37),Z2770⟩,⟨⟨Z502,Z4011,Z502,Z502⟩,(R u121 Z1280 121),Z2122,(R u121 Z2978 121)⟩,⟨⟨(R Z720 u80 80),(R Z4103 u36 36),(R Z720 u80 80),(R Z720 u80 80)⟩,Z1500,Z2361,Z3317⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3635,(R u1 Z43 1),(R u1 Z43 1)⟩,Z989,Z1754,Z2613⟩,⟨⟨(R Z349 u69 69),Z3940,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1130 21),(R u37 Z1959 37),Z2824⟩,⟨⟨(R u76 Z542 76),Z4032,(R u76 Z542 76),(R u76 Z542 76)⟩,(R Z1337 u92 92),(R u108 Z2201 108),(R (R Z3100 u92 92) u128 128)⟩,⟨⟨(R Z745 u143 143),Z4121,(R Z745 u143 143),(R Z745 u143 143)⟩,(R u96 Z1537 96),Z2386,Z3380⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3689,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1016,Z1811,Z2649⟩,⟨⟨Z406,Z3959,Z406,Z406⟩,(R u85 Z1168 85),(R u101 Z1998 101),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨(R u108 (R u76 Z600 76) 108),Z4051,(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,Z1381,(R u108 (R u76 Z2269 76) 108),Z3158⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4139,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1572,Z2417,Z3445⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3773,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u21 Z1053 21),(R u37 Z1880 37),Z2689⟩,⟨⟨Z476,Z3978,Z476,Z476⟩,(R u120 (R u96 Z1223 96) 120),Z2055,(R u121 Z2933 121)⟩,⟨⟨(R Z668 u69 69),Z4082,(R Z668 u69 69),(R Z668 u69 69)⟩,(R u21 Z1455 21),Z2329,Z3211⟩,⟨⟨Z923,Z4159,Z923,Z923⟩,Z1591,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3602,(R u65 Z21 65),(R u65 Z21 65)⟩,Z967,(R u101 (R u65 Z1692 65) 101),Z2588⟩,⟨⟨Z293,Z3900,Z293,Z293⟩,(R Z1102 u150 150),(R u37 Z1913 37),(R Z2776 u56 56)⟩,⟨⟨Z512,Z4018,Z512,Z512⟩,Z1296,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z2982 121)⟩,⟨⟨Z727,(R Z4107 u36 36),Z727,Z727⟩,Z1517,Z2370,Z3322⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3642,(R u65 Z64 65),(R u65 Z64 65)⟩,Z995,Z1760,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z360,Z3945,Z360,Z360⟩,(R u21 Z1140 21),(R u37 Z1970 37),(R u120 Z2837 120)⟩,⟨⟨(R u76 Z546 76),Z4037,(R u76 Z546 76),(R u76 Z546 76)⟩,Z1341,Z2214,(R u57 Z3112 57)⟩,⟨⟨(R Z773 u80 80),Z4125,(R Z773 u80 80),(R Z773 u80 80)⟩,(R u96 Z1541 96),Z2390,Z3390⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3696,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1028,(R u108 Z1846 108),(R u120 Z2674 120)⟩,⟨⟨(R u1 Z420 1),Z3964,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1180,Z2020,(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z619,Z4055,Z619,Z619⟩,(R Z1388 u92 92),(R u37 Z2284 37),Z3178⟩,⟨⟨Z894,Z4143,Z894,Z894⟩,(R Z1576 u32 32),Z2424,Z3470⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3816,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u85 Z1062 85),(R u101 Z1890 101),Z2693⟩,⟨⟨(R Z480 u12 12),Z3983,(R Z480 u12 12),(R Z480 u12 12)⟩,Z1235,Z2064,(R u121 Z2937 121)⟩,⟨⟨Z674,Z4086,Z674,Z674⟩,(R u21 Z1462 21),Z2335,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨⟨Z927,Z4166,Z927,Z927⟩,Z1597,(R (R Z2485 u80 80) u128 128),Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3608,(R u65 Z32 65),(R u65 Z32 65)⟩,Z971,Z1712,Z2592⟩,⟨⟨(R Z323 u5 5),(R Z3906 u36 36),(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1106 85),(R u101 Z1934 101),(R u120 Z2792 120)⟩,⟨⟨Z529,Z4023,Z529,Z529⟩,(R (R Z1312 u58 58) u154 154),(R u108 Z2156 108),(R u121 Z3036 121)⟩,⟨⟨Z734,(R Z4112 u36 36),Z734,Z734⟩,(R Z1521 u32 32),Z2374,Z3327⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3649,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1005,Z1782,Z2640⟩,⟨⟨(R Z374 u136 136),Z3950,(R Z374 u136 136),(R Z374 u136 136)⟩,(R u21 Z1144 21),(R u37 Z1974 37),(R u120 Z2841 120)⟩,⟨⟨Z551,Z4041,Z551,Z551⟩,Z1353,(R u108 (R u76 Z2256 76) 108),Z3129⟩,⟨⟨Z781,Z4130,Z781,Z781⟩,Z1546,Z2395,Z3418⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3752,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1039 u92 92),(R u108 Z1855 108),(R u120 Z2679 120)⟩,⟨⟨(R u65 Z441 65),(R Z3969 u36 36),(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R Z1206 u32 32) u56 56),Z2042,(R u57 Z2925 57)⟩,⟨⟨(R Z642 u5 5),Z4059,(R Z642 u5 5),(R Z642 u5 5)⟩,(R Z1392 u92 92),(R u37 Z2296 37),(R (R Z3183 u58 58) u190 190)⟩,⟨⟨Z899,Z4148,Z899,Z899⟩,(R u96 Z1582 96),Z2428,Z3488⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3822,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u85 Z1073 85),(R u101 Z1895 101),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z491,(R Z3993 u36 36),Z491,Z491⟩,(R u57 Z1248 57),(R u57 Z2076 57),(R u121 Z2941 121)⟩,⟨⟨Z684,Z4093,Z684,Z684⟩,(R u85 Z1478 85),Z2342,(R (R Z3237 u59 59) u191 191)⟩,⟨(R Z932 u81 81),(R u96 Z1634 96),(R u121 Z2516 121),Z3524⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3548,(R u1 Z5 1),(R u1 Z5 1)⟩,Z943,(R (R u96 (R (R Z1657 u80 80) u92 92) 96) u128 128),Z2551⟩,⟨⟨Z247,Z3865,Z247,Z247⟩,(R u21 Z1080 21),Z1905,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u76 Z498 76),Z4003,(R u76 Z498 76),(R u76 Z498 76)⟩,(R u121 Z1271 121),(R u121 Z2106 121),(R u121 Z2974 121)⟩,⟨⟨Z703,Z4100,Z703,Z703⟩,(R u85 Z1490 85),Z2348,(R Z3261 u128 128)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3613,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z983 u81 81),Z1750,Z2606⟩,⟨⟨Z344,Z3913,Z344,Z344⟩,(R u85 Z1111 85),(R u101 Z1940 101),Z2804⟩,⟨⟨(R Z534 u12 12),Z4028,(R Z534 u12 12),(R Z534 u12 12)⟩,Z1331,(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z3041 121)⟩,⟨⟨Z742,Z4117,Z742,Z742⟩,(R u96 Z1530 96),Z2382,Z3359⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3666,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1013 u148 148),Z1799,Z2645⟩,⟨⟨Z385,Z3955,Z385,Z385⟩,(R u85 Z1159 85),(R u101 Z1995 101),(R u120 Z2888 120)⟩,⟨⟨Z558,Z4047,Z558,Z558⟩,(R (R Z1365 u59 59) u155 155),(R u108 (R u76 Z2265 76) 108),(R u121 Z3144 121)⟩,⟨⟨(R (R Z802 u12 12) u32 32),Z4135,(R (R Z802 u12 12) u32 32),(R (R Z802 u12 12) u32 32)⟩,Z1569,Z2408,Z3428⟩⟩,⟨⟨⟨Z147,Z3765,Z147,Z147⟩,(R u21 Z1049 21),(R u37 Z1875 37),(R u120 Z2685 120)⟩,⟨⟨Z465,Z3974,Z465,Z465⟩,(R u96 Z1219 96),(R u120 Z2049 120),(R u121 Z2930 121)⟩,⟨⟨Z648,(R Z4079 u36 36),Z648,Z648⟩,Z1409,(R u101 Z2317 101),(R Z3208 u128 128)⟩,⟨⟨Z920,Z4156,Z920,Z920⟩,(R u96 Z1587 96),Z2439,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3598,(R u1 Z11 1),(R u1 Z11 1)⟩,Z956,(R u37 (R u1 Z1672 1) 37),(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z288,Z3872,Z288,Z288⟩,(R u21 Z1084 21),(R u37 Z1910 37),Z2771⟩,⟨⟨Z504,Z4013,Z504,Z504⟩,Z1288,Z2126,(R u121 Z2979 121)⟩,⟨⟨(R Z723 u80 80),(R Z4104 u36 36),(R Z723 u80 80),(R Z723 u80 80)⟩,Z1506,Z2362,Z3318⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3637,(R u1 Z44 1),(R u1 Z44 1)⟩,Z990,Z1755,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨Z353,Z3941,Z353,Z353⟩,(R u21 Z1131 21),(R u37 Z1960 37),(R Z2827 u56 56)⟩,⟨⟨(R u76 Z543 76),Z4033,(R u76 Z543 76),(R u76 Z543 76)⟩,(R Z1338 u92 92),(R u108 Z2203 108),Z3105⟩,⟨⟨(R Z748 u143 143),Z4122,(R Z748 u143 143),(R Z748 u143 143)⟩,(R u96 Z1538 96),Z2387,Z3382⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3690,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1021,Z1813,Z2651⟩,⟨⟨(R u1 Z408 1),Z3960,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1169 85),(R u101 Z1999 101),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨(R u108 (R u76 Z606 76) 108),Z4052,(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,Z1384,(R u108 Z2270 108),Z3166⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4140,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1573,Z2418,Z3446⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3774,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u21 Z1057 21),(R u37 Z1885 37),(R u120 Z2690 120)⟩,⟨⟨Z477,Z3979,Z477,Z477⟩,(R u96 Z1225 96),(R u120 Z2056 120),(R u121 Z2934 121)⟩,⟨⟨(R Z669 u69 69),Z4083,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u21 Z1456 21),Z2330,Z3225⟩,⟨⟨Z924,Z4160,Z924,Z924⟩,Z1592,(R (R Z2459 u64 64) u176 176),Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3603,(R u65 Z23 65),(R u65 Z23 65)⟩,Z968,(R u101 (R u65 Z1698 65) 101),Z2589⟩,⟨⟨(R Z296 u69 69),Z3901,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1103 85),(R u37 Z1914 37),(R Z2777 u56 56)⟩,⟨⟨Z524,Z4020,Z524,Z524⟩,Z1305,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z3026 121)⟩,⟨⟨Z729,(R Z4108 u36 36),Z729,Z729⟩,Z1518,Z2371,Z3323⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3644,(R u65 Z65 65),(R u65 Z65 65)⟩,Z996,Z1761,Z2627⟩,⟨⟨Z364,Z3947,Z364,Z364⟩,(R u21 Z1141 21),(R u37 Z1971 37),(R u120 Z2838 120)⟩,⟨⟨(R u76 Z547 76),(R Z4038 u36 36),(R u76 Z547 76),(R u76 Z547 76)⟩,Z1344,Z2222,(R u57 Z3117 57)⟩,⟨⟨(R Z774 u80 80),Z4126,(R Z774 u80 80),(R Z774 u80 80)⟩,(R u96 Z1542 96),Z2391,Z3412⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3745,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1036 u92 92),(R u108 Z1849 108),Z2676⟩,⟨⟨(R Z429 u137 137),Z3965,(R Z429 u137 137),(R Z429 u137 137)⟩,Z1182,Z2026,(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z621,Z4056,Z621,Z621⟩,(R Z1389 u92 92),(R u37 Z2285 37),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨⟨Z896,Z4145,Z896,Z896⟩,(R Z1577 u32 32),Z2425,Z3471⟩⟩,⟨⟨⟨Z180,Z3817,Z180,Z180⟩,(R u85 Z1064 85),(R u101 Z1891 101),Z2697⟩,⟨⟨(R Z481 u12 12),Z3985,(R Z481 u12 12),(R Z481 u12 12)⟩,(R u57 Z1239 57),(R u57 Z2067 57),(R u121 Z2938 121)⟩,⟨⟨Z677,Z4088,Z677,Z677⟩,(R u21 Z1467 21),Z2336,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨⟨Z928,Z4167,Z928,Z928⟩,Z1598,Z2488,Z3519⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3609,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z972,Z1729,Z2593⟩,⟨⟨(R Z326 u5 5),Z3907,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u85 Z1107 85),(R u101 Z1936 101),(R u120 Z2793 120)⟩,⟨⟨Z530,Z4024,Z530,Z530⟩,(R (R Z1313 u58 58) u154 154),Z2168,(R u121 Z3037 121)⟩,⟨⟨Z735,(R Z4113 u36 36),Z735,Z735⟩,(R Z1524 u32 32),Z2375,Z3328⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3651,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1007,Z1785,Z2641⟩,⟨⟨(R Z375 u136 136),Z3951,(R Z375 u136 136),(R Z375 u136 136)⟩,(R Z1154 u151 151),(R Z1983 u167 167),(R u120 Z2842 120)⟩,⟨⟨Z554,Z4042,Z554,Z554⟩,Z1355,(R u108 (R u76 Z2258 76) 108),(R u121 Z3132 121)⟩,⟨⟨Z786,Z4131,Z786,Z786⟩,Z1551,Z2399,Z3420⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3754,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1040 u92 92),(R u108 Z1859 108),(R u120 Z2680 120)⟩,⟨⟨(R u65 Z447 65),Z3970,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u96 Z1213 96),(R u120 Z2043 120),(R u57 Z2926 57)⟩,⟨⟨(R Z643 u5 5),Z4060,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1393,(R Z2299 u173 173),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨⟨Z901,Z4149,Z901,Z901⟩,(R u96 Z1583 96),Z2429,Z3489⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3823,(R u76 Z185 76),(R u76 Z185 76)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1896 101),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z492,Z3995,Z492,Z492⟩,(R u57 Z1251 57),(R u57 Z2080 57),(R u121 Z2943 121)⟩,⟨⟨Z688,Z4094,Z688,Z688⟩,(R u85 Z1481 85),Z2343,Z3257⟩,⟨(R Z934 u81 81),(R u96 (R (R Z1653 u80 80) u92 92) 96),(R Z2537 u81 81),Z3525⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3559,(R u1 Z6 1),(R u1 Z6 1)⟩,Z944,(R (R u96 (R (R Z1658 u80 80) u92 92) 96) u128 128),Z2553⟩,⟨⟨(R Z272 u5 5),Z3866,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u21 Z1081 21),(R u37 Z1906 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u76 Z499 76),Z4005,(R u76 Z499 76),(R u76 Z499 76)⟩,(R u121 Z1274 121),Z2112,(R u121 Z2976 121)⟩,⟨⟨(R Z718 u80 80),Z4101,(R Z718 u80 80),(R Z718 u80 80)⟩,(R u85 Z1493 85),Z2353,(R Z3262 u128 128)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3632,(R u1 Z40 1),(R u1 Z40 1)⟩,(R Z985 u81 81),Z1751,Z2607⟩,⟨⟨Z346,Z3915,Z346,Z346⟩,(R u85 Z1112 85),Z1957,Z2806⟩,⟨⟨(R u76 Z539 76),Z4029,(R u76 Z539 76),(R u76 Z539 76)⟩,(R Z1335 u92 92),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3050⟩,⟨⟨Z743,Z4118,Z743,Z743⟩,Z1533,Z2383,Z3372⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3668,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1014 u148 148),Z1801,Z2646⟩,⟨⟨(R Z404 u80 80),Z3956,(R Z404 u80 80),(R Z404 u80 80)⟩,(R u85 Z1166 85),(R u101 Z1996 101),(R u120 Z2889 120)⟩,⟨⟨Z564,Z4048,Z564,Z564⟩,(R (R Z1366 u59 59) u155 155),(R u108 (R u76 Z2267 76) 108),(R u121 Z3150 121)⟩,⟨⟨(R (R Z803 u12 12) u32 32),Z4136,(R (R Z803 u12 12) u32 32),(R (R Z803 u12 12) u32 32)⟩,Z1570,Z2411,Z3430⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3767,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,(R u21 Z1050 21),(R u37 Z1876 37),(R u120 Z2686 120)⟩,⟨⟨Z466,Z3975,Z466,Z466⟩,(R u120 Z1221 120),(R u120 Z2051 120),(R u121 Z2931 121)⟩,⟨⟨Z650,(R Z4080 u36 36),Z650,Z650⟩,(R u21 Z1449 21),(R u101 Z2322 101),Z3209⟩,⟨⟨Z921,Z4157,Z921,Z921⟩,(R u96 Z1588 96),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3498⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3599,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z959,(R u37 (R u1 Z1677 1) 37),(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z290,Z3896,Z290,Z290⟩,(R u21 Z1085 21),(R u37 Z1911 37),Z2773⟩,⟨⟨Z505,Z4015,Z505,Z505⟩,Z1293,Z2135,(R u121 Z2980 121)⟩,⟨⟨Z724,(R Z4105 u36 36),Z724,Z724⟩,Z1507,Z2365,Z3319⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3639,(R u1 Z45 1),(R u1 Z45 1)⟩,Z992,Z1757,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨Z354,Z3943,Z354,Z354⟩,(R u21 Z1132 21),(R u37 Z1961 37),(R Z2829 u56 56)⟩,⟨⟨(R u76 Z544 76),Z4034,(R u76 Z544 76),(R u76 Z544 76)⟩,Z1339,(R u108 Z2204 108),(R u57 Z3106 57)⟩,⟨⟨(R Z771 u80 80),Z4123,(R Z771 u80 80),(R Z771 u80 80)⟩,(R u96 Z1539 96),Z2388,Z3384⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3691,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1022,Z1814,Z2656⟩,⟨⟨(R u1 Z414 1),Z3961,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u85 Z1170 85),(R u101 Z2000 101),(R u120 Z2908 120)⟩,⟨⟨(R (R (R u76 Z612 76) u80 80) u92 92),(R Z4053 u36 36),(R (R (R u76 Z612 76) u80 80) u92 92),(R (R (R u76 Z612 76) u80 80) u92 92)⟩,Z1385,Z2276,Z3167⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4141,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,(R Z1574 u32 32),Z2420,Z3449⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3810,(R u76 Z176 76),(R u76 Z176 76)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 (R Z1888 u5 5) 37),(R u120 Z2691 120)⟩,⟨⟨Z478,Z3980,Z478,Z478⟩,(R u120 (R u96 Z1226 96) 120),(R u120 Z2057 120),(R u121 Z2935 121)⟩,⟨⟨(R Z670 u69 69),Z4084,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u21 Z1458 21),Z2332,Z3227⟩,⟨⟨Z925,Z4161,Z925,Z925⟩,Z1595,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3604,(R u65 Z25 65),(R u65 Z25 65)⟩,Z969,(R u101 (R u65 Z1703 65) 101),Z2590⟩,⟨⟨Z308,Z3902,Z308,Z308⟩,(R u85 Z1104 85),(R u101 Z1932 101),(R u120 Z2790 120)⟩,⟨⟨Z525,Z4021,Z525,Z525⟩,(R (R Z1310 u58 58) u154 154),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z3027 121)⟩,⟨⟨Z730,(R Z4109 u36 36),Z730,Z730⟩,Z1519,Z2372,Z3325⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3645,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1001,Z1763,Z2630⟩,⟨⟨Z370,Z3948,Z370,Z370⟩,(R u21 Z1142 21),(R u37 Z1972 37),(R u120 Z2839 120)⟩,⟨⟨(R u76 Z548 76),Z4039,(R u76 Z548 76),(R u76 Z548 76)⟩,Z1347,(R u108 (R u76 Z2253 76) 108),(R u57 Z3118 57)⟩,⟨⟨(R Z775 u80 80),Z4127,(R Z775 u80 80),(R Z775 u80 80)⟩,Z1544,Z2392,Z3415⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3746,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1037 u92 92),(R u108 Z1852 108),Z2677⟩,⟨⟨(R u65 Z434 65),Z3967,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1188,(R (R Z2032 u36 36) u56 56),(R u57 Z2923 57)⟩,⟨⟨Z634,Z4057,Z634,Z634⟩,(R Z1390 u92 92),(R u37 Z2287 37),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨⟨Z897,Z4146,Z897,Z897⟩,(R Z1578 u32 32),Z2426,Z3473⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3820,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u85 Z1066 85),(R u101 Z1892 101),Z2700⟩,⟨⟨(R u76 Z486 76),Z3989,(R u76 Z486 76),(R u76 Z486 76)⟩,(R u57 Z1242 57),(R u57 Z2070 57),(R u121 Z2939 121)⟩,⟨⟨Z681,Z4090,Z681,Z681⟩,(R Z1470 u157 157),Z2340,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z929,Z1599,(R u57 Z2490 57),Z3521⟩⟩⟩,⟨⟨⟨⟨Z35,Z3610,Z35,Z35⟩,Z979,Z1732,Z2594⟩,⟨⟨Z331,Z3908,Z331,Z331⟩,(R u85 Z1108 85),(R u101 Z1937 101),(R u120 Z2794 120)⟩,⟨⟨Z531,Z4025,Z531,Z531⟩,(R (R Z1314 u58 58) u154 154),Z2170,(R u121 Z3038 121)⟩,⟨⟨Z736,Z4114,Z736,Z736⟩,(R Z1526 u32 32),Z2376,Z3351⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3661,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1010 u148 148),(R Z1787 u36 36),Z2642⟩,⟨⟨(R Z376 u136 136),Z3952,(R Z376 u136 136),(R Z376 u136 136)⟩,(R u85 Z1156 85),(R u101 Z1985 101),Z2849⟩,⟨⟨Z555,Z4043,Z555,Z555⟩,Z1358,(R u108 (R u76 Z2259 76) 108),(R u121 Z3137 121)⟩,⟨⟨Z792,Z4132,Z792,Z792⟩,Z1553,Z2400,Z3424⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3755,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1041 u92 92),(R u108 Z1864 108),Z2682⟩,⟨⟨(R u65 Z449 65),Z3971,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u120 Z1215 120),(R u120 Z2045 120),(R u57 Z2927 57)⟩,⟨⟨(R Z644 u5 5),Z4062,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1396,(R u101 Z2304 101),(R Z3205 u128 128)⟩,⟨⟨Z903,Z4151,Z903,Z903⟩,(R u96 Z1584 96),Z2430,Z3491⟩⟩,⟨⟨⟨Z186,Z3824,Z186,Z186⟩,Z1076,(R u101 Z1898 101),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z495,Z3997,Z495,Z495⟩,Z1256,(R u121 Z2096 121),(R u121 Z2944 121)⟩,⟨⟨Z689,Z4097,Z689,Z689⟩,(R u85 Z1482 85),Z2345,(R Z3258 u128 128)⟩,⟨Z936,(R (R u96 (R Z1654 u92 92) 96) u128 128),Z2541,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3560,(R u1 Z9 1),(R u1 Z9 1)⟩,Z945,Z1659,Z2560⟩,⟨⟨Z284,Z3868,Z284,Z284⟩,(R u21 Z1082 21),(R u37 Z1907 37),Z2753⟩,⟨⟨(R u76 Z501 76),Z4006,(R u76 Z501 76),(R u76 Z501 76)⟩,(R u121 Z1277 121),Z2117,(R u121 Z2977 121)⟩,⟨⟨(R Z719 u80 80),Z4102,(R Z719 u80 80),(R Z719 u80 80)⟩,Z1496,Z2359,Z3263⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3633,(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z988 u81 81),Z1752,Z2610⟩,⟨⟨(R Z348 u69 69),Z3917,(R Z348 u69 69),(R Z348 u69 69)⟩,Z1129,Z1958,Z2823⟩,⟨⟨(R u76 Z541 76),Z4031,(R u76 Z541 76),(R u76 Z541 76)⟩,(R Z1336 u92 92),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3052⟩,⟨⟨Z744,Z4119,Z744,Z744⟩,Z1536,Z2385,Z3375⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3670,(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z1015 u148 148),Z1808,Z2647⟩,⟨⟨(R Z405 u80 80),Z3958,(R Z405 u80 80),(R Z405 u80 80)⟩,(R u85 Z1167 85),(R u101 Z1997 101),(R u120 Z2892 120)⟩,⟨⟨(R u108 (R u76 Z595 76) 108),Z4049,(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,(R (R Z1367 u59 59) u155 155),(R u108 (R u76 Z2268 76) 108),Z3155⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4138,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1571,Z2416,Z3441⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3769,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,(R u21 Z1052 21),(R u37 Z1879 37),Z2688⟩,⟨⟨Z469,Z3976,Z469,Z469⟩,(R u96 Z1222 96),(R u120 Z2054 120),(R u121 Z2932 121)⟩,⟨⟨Z660,Z4081,Z660,Z660⟩,(R u21 Z1452 21),Z2325,(R Z3210 u128 128)⟩,⟨⟨Z922,Z4158,Z922,Z922⟩,(R u96 Z1589 96),(R (R Z2457 u44 44) u176 176),Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3601,(R u65 Z19 65),(R u65 Z19 65)⟩,Z962,(R u37 (R u1 Z1678 1) 37),(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z291,Z3897,Z291,Z291⟩,(R u21 Z1086 21),(R u37 Z1912 37),(R Z2774 u56 56)⟩,⟨⟨Z510,Z4017,Z510,Z510⟩,Z1294,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2981 121)⟩,⟨⟨Z725,(R Z4106 u36 36),Z725,Z725⟩,Z1510,Z2367,Z3321⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3641,(R u65 Z63 65),(R u65 Z63 65)⟩,Z993,Z1758,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨Z359,Z3944,Z359,Z359⟩,(R u21 Z1133 21),(R u37 Z1969 37),(R Z2830 u56 56)⟩,⟨⟨(R u76 Z545 76),Z4036,(R u76 Z545 76),(R u76 Z545 76)⟩,(R Z1340 u92 92),(R u108 Z2205 108),(R u57 Z3111 57)⟩,⟨⟨(R Z772 u80 80),Z4124,(R Z772 u80 80),(R Z772 u80 80)⟩,(R u96 Z1540 96),Z2389,Z3385⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3694,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1027,Z1845,Z2662⟩,⟨⟨(R u1 Z417 1),Z3963,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u85 Z1171 85),Z2011,(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z618,Z4054,Z618,Z618⟩,Z1387,(R u37 Z2278 37),Z3168⟩,⟨⟨Z883,Z4142,Z883,Z883⟩,(R Z1575 u32 32),Z2421,Z3469⟩⟩,⟨⟨⟨Z177,Z3813,Z177,Z177⟩,(R u85 Z1060 85),(R u101 Z1889 101),(R u120 Z2692 120)⟩,⟨⟨Z479,Z3981,Z479,Z479⟩,(R u120 (R u96 Z1228 96) 120),Z2059,(R u121 Z2936 121)⟩,⟨⟨Z671,Z4085,Z671,Z671⟩,(R u21 Z1461 21),Z2333,Z3231⟩,⟨⟨Z926,Z4165,Z926,Z926⟩,Z1596,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3606,(R u65 Z27 65),(R u65 Z27 65)⟩,Z970,(R u101 (R u65 Z1704 65) 101),Z2591⟩,⟨⟨Z317,Z3905,Z317,Z317⟩,(R u85 Z1105 85),(R u101 Z1933 101),(R u120 Z2791 120)⟩,⟨⟨Z528,(R Z4022 u36 36),Z528,Z528⟩,(R (R Z1311 u58 58) u154 154),(R u108 Z2147 108),(R u121 Z3029 121)⟩,⟨⟨Z731,(R Z4111 u36 36),Z731,Z731⟩,Z1520,Z2373,Z3326⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3647,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1002,Z1765,Z2639⟩,⟨⟨Z372,(R Z3949 u36 36),Z372,Z372⟩,(R u21 Z1143 21),(R u37 Z1973 37),(R u120 Z2840 120)⟩,⟨⟨Z550,Z4040,Z550,Z550⟩,Z1352,(R u108 Z2255 108),(R u57 Z3124 57)⟩,⟨⟨Z779,Z4128,Z779,Z779⟩,Z1545,Z2394,Z3417⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3749,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1038,(R u108 Z1853 108),(R u120 Z2678 120)⟩,⟨⟨(R u65 Z437 65),Z3968,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1194,(R (R Z2034 u36 36) u56 56),(R u57 Z2924 57)⟩,⟨⟨(R Z640 u5 5),Z4058,(R Z640 u5 5),(R Z640 u5 5)⟩,(R Z1391 u92 92),(R u37 Z2290 37),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨⟨Z898,Z4147,Z898,Z898⟩,(R u96 Z1580 96),Z2427,Z3475⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3821,(R u76 Z182 76),(R u76 Z182 76)⟩,(R u85 Z1068 85),(R u101 Z1894 101),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R u76 Z488 76),Z3990,(R u76 Z488 76),(R u76 Z488 76)⟩,(R u57 Z1245 57),(R u57 Z2074 57),(R u121 Z2940 121)⟩,⟨⟨Z683,Z4092,Z683,Z683⟩,(R u85 Z1475 85),Z2341,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R Z930 u81 81),Z1605,Z2511,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3611,(R u1 Z37 1),(R u1 Z37 1)⟩,Z980,(R Z1734 u36 36),Z2600⟩,⟨⟨Z334,Z3909,Z334,Z334⟩,(R u85 Z1109 85),(R u101 Z1938 101),(R u120 Z2795 120)⟩,⟨⟨Z532,Z4026,Z532,Z532⟩,Z1319,Z2188,(R u121 Z3039 121)⟩,⟨⟨Z740,Z4115,Z740,Z740⟩,(R u96 Z1527 96),Z2377,Z3352⟩⟩,⟨⟨⟨Z88,Z3663,Z88,Z88⟩,(R Z1011 u148 148),(R Z1788 u36 36),Z2643⟩,⟨⟨(R Z377 u136 136),Z3953,(R Z377 u136 136),(R Z377 u136 136)⟩,(R u85 Z1157 85),(R u101 Z1986 101),Z2850⟩,⟨⟨Z556,Z4044,Z556,Z556⟩,(R (R Z1363 u59 59) u155 155),(R u108 (R u76 Z2262 76) 108),(R u121 Z3138 121)⟩,⟨⟨(R (R Z798 u12 12) u32 32),Z4133,(R (R Z798 u12 12) u32 32),(R (R Z798 u12 12) u32 32)⟩,Z1565,Z2401,Z3425⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3756,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1044 21),Z1867,Z2683⟩,⟨⟨Z455,Z3972,Z455,Z455⟩,(R u96 Z1216 96),(R u120 Z2047 120),(R u57 Z2928 57)⟩,⟨⟨Z645,Z4063,Z645,Z645⟩,Z1398,(R u101 Z2310 101),(R Z3206 u128 128)⟩,⟨⟨Z906,Z4152,Z906,Z906⟩,(R u96 Z1585 96),Z2435,Z3493⟩⟩,⟨⟨⟨(R u76 Z187 76),Z3825,(R u76 Z187 76),(R u76 Z187 76)⟩,(R u21 Z1077 21),(R u101 Z1901 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u76 Z496 76),Z3999,(R u76 Z496 76),(R u76 Z496 76)⟩,(R u121 Z1265 121),(R u121 Z2100 121),(R u121 Z2945 121)⟩,⟨⟨(R Z692 u142 142),Z4098,(R Z692 u142 142),(R Z692 u142 142)⟩,(R u85 Z1487 85),Z2346,(R Z3259 u128 128)⟩,⟨Z941,(R (R u96 (R (R Z1655 u80 80) u92 92) 96) u128 128),Z2544,Z3546⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
