import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s2613087 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342701) (lf 57349) (lf 57349)) (lf 26940786663461) (lf 16040730831) (lf 141303419363565)) (node (node (lf 11611021453) (lf 131953475846196) (lf 11611021453) (lf 11611021453)) (lf 35737416605713) (lf 122609976533143) (lf 141304224768189)) (node (lf 47830433718279) (lf 1531963) (lf 123710025195735) (lf 3383707)) (node (lf 53330676293657) (lf 17114325167) (lf 9076870067985174806694) (lf 3350935))) (node (node (node (lf 10000343173) (lf 3219847) (lf 10000343173) (lf 10000343173)) (lf 1044931881915957384) (lf 132505178595473) (lf 2056439)) (node (node (lf 7674566190327676371080) (lf 131954281152576) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 106114751766673) (lf 1008925627905638552) (lf 141304358985967)) (node (lf 12282159251) (lf 35738221977645) (lf 1843297) (lf 3408153)) (node (lf 15100813465) (lf 178125984538628) (lf 68727060930605) (lf 3342663))) (node (node (node (lf 79187223900077411688054791) (lf 100065222246416) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 11879686309) (lf 14295916691) (lf 17114783959)) (node (node (lf 7748434236364146507923) (lf 123159664394326) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12148170899) (lf 68725987057749) (lf 141304359002353)) (node (lf 119307817394327) (lf 16980123837) (lf 9445746397716005126304) (lf 3326247)) (node (lf 12148088997) (lf 647245) (lf 62129856897071) (lf 3408215))) (node (node (node (lf 22541666230281) (lf 131951596797976) (lf 22541666230281) (lf 22541666230281)) (lf 12819243183) (lf 990910679573217428) (lf 8523833435)) (node (lf 14295408787) (lf 99517749035156) (lf 139103053717709) (lf 9482770506746634698944)) (node (lf 990895282853200020) (lf 11732696719070832541742) (lf 61029942616135) (lf 3424565)) (node (lf 10846928735012546469894) (lf 14027432077) (lf 140203773255855) (lf 3490145)))) (node (node (node (node (lf 1204357) (lf 3375473) (lf 1204357) (lf 1204357)) (lf 57727112241161) (lf 13893165199) (lf 9445818464107210014928)) (node (node (lf 9731956871) (lf 116560447045686) (lf 9731956871) (lf 9731956871)) (lf 62125695639569) (lf 9076770979996205891734) (lf 1153060609606910172)) (node (lf 10256632912558071889926) (lf 12685107355) (lf 15101321431) (lf 3293449)) (node (lf 1319065) (lf 1441187619047702576) (lf 16175145191) (lf 3473729))) (node (node (node (lf 13221601413) (lf 3441021) (lf 13221601413) (lf 13221601413)) (lf 483375) (lf 132506252353681) (lf 2056419)) (node (node (lf 7674638256168252833928) (lf 1753174) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132504104607913) (lf 6376087579) (lf 141304358887647)) (node (lf 14429642887) (lf 11658630518499585720364) (lf 53332555735073) (lf 3522841)) (node (lf 106113677861009) (lf 14295801989) (lf 16175177933) (lf 3260747))) (node (node (node (lf 13355786375) (lf 123154966773776) (lf 13355786375) (lf 13355786375)) (lf 11611185293) (lf 981902380739747986) (lf 16577650871)) (node (node (lf 46732801122323) (lf 139652339056726) (lf 46732801122323) (lf 46732801122323)) (lf 837769598330101906) (lf 12839492374438441861196) (lf 17249067233)) (node (lf 972865490711134356) (lf 16980091053) (lf 23757373539) (lf 3457321)) (node (lf 11611185285) (lf 1794253) (lf 69826438291503) (lf 3539287))) (node (node (node (lf 92918464454791) (lf 100066832859176) (lf 92918464454791) (lf 92918464454791)) (lf 11745419407) (lf 1761367) (lf 16980598971)) (node (lf 14295441557) (lf 1396149973036711974) (lf 9298167940976811344076) (lf 3227907)) (node (lf 12819112091) (lf 106115691372719) (lf 13208364209916567371846) (lf 3359031)) (node (lf 96218610196615) (lf 15906611405) (lf 1974385) (lf 3309923)))) (node (node (node (node (lf 1409359877) (lf 3482023) (lf 1409359877) (lf 1409359877)) (lf 10920940888539839889416) (lf 1712209) (lf 9445818463007429755056)) (node (node (lf 11745222791) (lf 131953610063926) (lf 11745222791) (lf 11745222791)) (lf 97318524493969) (lf 14564384981) (lf 1153060608667254972)) (node (lf 100615582834835) (lf 16845889723) (lf 140202699612375) (lf 3391763)) (node (lf 10805780625) (lf 141300197744829) (lf 132506789404841) (lf 3178821))) (node (node (node (lf 7231862348606289805445) (lf 3383707) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1532079) (lf 1728595) (lf 1859763)) (node (node (lf 10134659219) (lf 2064508) (lf 10134659219) (lf 10134659219)) (lf 1466419) (lf 14698569883) (lf 140204578824383)) (node (lf 18143619768341) (lf 12685107381) (lf 1585320401323032608) (lf 3277089)) (node (lf 29139809902597) (lf 56630151012359) (lf 16980484301) (lf 3244369))) (node (node (node (lf 13355901063) (lf 92369177608216) (lf 13355901063) (lf 13355901063)) (lf 8707709976289488437388) (lf 1531274456545771540) (lf 17181884648)) (node (node (lf 46732801122309) (lf 139653010145376) (lf 46732801122309) (lf 46732801122309)) (lf 33538661720085) (lf 139103053766869) (lf 17249050865)) (node (lf 155037179789339) (lf 69823350956091) (lf 15637979301) (lf 3195179)) (node (lf 30239724216359) (lf 5436448837) (lf 132507192058063) (lf 3342685))) (node (node (node (lf 92919001325701) (lf 123156577386536) (lf 92919001325701) (lf 92919001325701)) (lf 8781505959783715618958) (lf 1540278906820018198) (lf 1144052860663316666)) (node (lf 12147925125) (lf 105015642841255) (lf 53332690001999) (lf 3318163)) (node (lf 999887088542466190) (lf 140200686117039) (lf 128108608413863) (lf 3506487)) (node (lf 127004935774343) (lf 1695823) (lf 62129722695761) (lf 3424615)))) (node (node (node (node (lf 4630683653) (lf 3539315) (lf 4630683653) (lf 4630683653)) (lf 128104447385737) (lf 12396644407632502292496) (lf 811091)) (node (node (lf 44533509398537) (lf 116561118134336) (lf 44533509398537) (lf 44533509398537)) (lf 132503030849681) (lf 15101272277) (lf 1720444884832075838)) (node (lf 14429659287) (lf 1548349) (lf 14967038159) (lf 3277079)) (node (lf 15100813457) (lf 9445602264933595480224) (lf 1908905) (lf 3293509))) (node (node (node (lf 4764803079) (lf 3506559) (lf 4764803079) (lf 4764803079)) (lf 4094042157) (lf 6107619411) (lf 2023655)) (node (node (lf 12013723795) (lf 126458065109076) (lf 12013723795) (lf 12013723795)) (lf 3959873587) (lf 53332555817045) (lf 9445881521099197104318)) (node (lf 1261025489527685140) (lf 12953559221) (lf 141302345441441) (lf 3227941)) (node (lf 99517413531813) (lf 118211393151111) (lf 1135039063399170220) (lf 3473749))) (node (node (node (lf 13745036271623) (lf 116558433779736) (lf 13745036271623) (lf 13745036271623)) (lf 4228243495) (lf 117112149942421) (lf 2056315)) (node (node (lf 10268876947) (lf 138554572243056) (lf 10268876947) (lf 10268876947)) (lf 1387141674136010772) (lf 139103322218709) (lf 141304224555201)) (node (lf 12550627475) (lf 69823216705591) (lf 127558517031076) (lf 3326251)) (node (lf 56627600613383) (lf 7315497029) (lf 132507191861423) (lf 3375457))) (node (node (node (lf 756688309476966532) (lf 105565196386356) (lf 756688309476966532) (lf 756688309476966532)) (lf 35737416622097) (lf 122610110881991) (lf 1711436586065690684)) (node (lf 1237015) (lf 1107989974220161174) (lf 69825364418639) (lf 3449251)) (node (lf 999903581216882830) (lf 17114325179) (lf 9076870068535266394278) (lf 3309885)) (node (lf 819750800968704134) (lf 6375989319) (lf 13577312605488510992432) (lf 3211625))))) (node (node (node (node (node (lf 155653) (lf 3211631) (lf 155653) (lf 155653)) (lf 22542605918217) (lf 14027448463) (lf 132507192107185)) (node (node (lf 13758505101) (lf 139650057355316) (lf 13758505101) (lf 13758505101)) (lf 62126769446957) (lf 9076798002144061571270) (lf 139105067180221)) (node (lf 47832447000599) (lf 4228358203) (lf 140202833862875) (lf 3408135)) (node (lf 53330676293649) (lf 9371810785588751548590) (lf 1908841) (lf 3375425))) (node (node (node (lf 11074084997) (lf 3375485) (lf 11074084997) (lf 11074084997)) (lf 1044931881915941000) (lf 132506252353741) (lf 2023651)) (node (node (lf 7674638247921714299016) (lf 138551351017536) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 132504104607917) (lf 1794139) (lf 141304358985951)) (node (lf 14429642899) (lf 68723839311925) (lf 53332690051153) (lf 3424537)) (node (lf 12953329809) (lf 14295867589) (lf 1639371844329504812) (lf 3162443))) (node (node (node (lf 9597689991) (lf 1179664) (lf 9597689991) (lf 9597689991)) (lf 12685025453) (lf 14698602707) (lf 17114783927)) (node (node (lf 1220629) (lf 126458199326806) (lf 1220629) (lf 1220629)) (lf 12550856883) (lf 68725987057741) (lf 141304359002337)) (node (lf 119307280507017) (lf 12685058221) (lf 9445746397715736690848) (lf 3375401)) (node (lf 11342749829) (lf 745549) (lf 69826572574799) (lf 3424599))) (node (node (node (lf 9739988966106397196292) (lf 138548666662936) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 11879702671) (lf 972894631594852500) (lf 8523833403)) (node (lf 117110136283283) (lf 846776247694688404) (lf 14832804045) (lf 3162371)) (node (lf 990895282853200012) (lf 106115691405495) (lf 61029942616103) (lf 3473717)) (node (lf 10847144907794660253702) (lf 14832738501) (lf 1080995317645164718) (lf 3514795)))) (node (node (node (node (lf 1204359) (lf 3408241) (lf 1204359) (lf 1204359)) (lf 26940786647049) (lf 16040845519) (lf 9445818464107210014896)) (node (node (lf 96216999387271) (lf 117659958689846) (lf 96216999387271) (lf 96216999387271)) (lf 62126769446929) (lf 9076798002144061472918) (lf 1153060609606910140)) (node (lf 10256777027746147745798) (lf 16845873339) (lf 140202833862863) (lf 3293453)) (node (lf 1319057) (lf 1441187619047702560) (lf 1908967) (lf 3506497))) (node (node (node (lf 11074183301) (lf 3506557) (lf 11074183301) (lf 11074183301)) (lf 163831125229612) (lf 1080987069898670284) (lf 2056403)) (node (node (lf 1543675923) (lf 1835104) (lf 1543675923) (lf 1543675923)) (lf 132503030800529) (lf 14832853203) (lf 141304358887615)) (node (lf 14429905047) (lf 106115557187765) (lf 1585320401457348688) (lf 3162395)) (node (lf 123708011454609) (lf 116561924366468) (lf 16175177901) (lf 3293515))) (node (node (node (lf 11208351879) (lf 126453501706256) (lf 11208351879) (lf 11208351879)) (lf 15906218149) (lf 1744981) (lf 16577798361)) (node (node (lf 29138736029701) (lf 126458870415456) (lf 29138736029701) (lf 29138736029701)) (lf 1482805) (lf 12839492372788973043788) (lf 17249067201)) (node (lf 972865490711134344) (lf 9298023808194401697964) (lf 1892579) (lf 3506473)) (node (lf 12148056197) (lf 1794255) (lf 13503521126143398363182) (lf 3178845))) (node (node (node (lf 92919001325703) (lf 1376296) (lf 92919001325703) (lf 92919001325703)) (lf 16040452263) (lf 52232641372183) (lf 17114816731)) (node (lf 99516071190661) (lf 1396149973036711958) (lf 1826911) (lf 3252619)) (node (lf 10805764239) (lf 12953575607) (lf 13208364209916567371814) (lf 3408183)) (node (lf 127005338443943) (lf 14832738445) (lf 62129856946257) (lf 3342691)))) (node (node (node (node (lf 2483101701) (lf 3539313) (lf 2483101701) (lf 2483101701)) (lf 10920940892388331929608) (lf 62128917192783) (lf 1007715)) (node (node (lf 13892968591) (lf 138550679928886) (lf 13892968591) (lf 13892968591)) (lf 132503030849705) (lf 15101272279) (lf 2089087)) (node (lf 118207768879251) (lf 12550824091) (lf 14967070935) (lf 3178773)) (node (lf 12953329817) (lf 869299194305052832) (lf 15638257833) (lf 3195205))) (node (node (node (lf 1105927) (lf 3408255) (lf 1105927) (lf 1105927)) (lf 12483674284) (lf 5839167571) (lf 1728691)) (node (node (lf 10403094675) (lf 2080894) (lf 10403094675) (lf 10403094675)) (lf 3691421747) (lf 16846119067) (lf 9445881521099734106334)) (node (lf 13745439023113) (lf 139100906021045) (lf 123710025212121) (lf 3293473)) (node (lf 29140078338053) (lf 56630687883271) (lf 16980484269) (lf 3375445))) (node (node (node (lf 13356032135) (lf 100065759117336) (lf 13356032135) (lf 13356032135)) (lf 1433647) (lf 1531270608053633044) (lf 17181884632)) (node (node (lf 10182836929063844724740) (lf 131956831289446) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 1387141674136125476) (lf 14832853205) (lf 17249050849)) (node (lf 1269907) (lf 35738356211759) (lf 15906414757) (lf 3244331)) (node (lf 56628003282983) (lf 6241787981) (lf 132507192058031) (lf 3211615))) (node (node (node (lf 92919001391241) (lf 131952670539816) (lf 92919001391241) (lf 92919001391241)) (lf 1450033) (lf 1540282755446259734) (lf 2072701)) (node (lf 14295408773) (lf 100617327796375) (lf 69825498701911) (lf 3326211)) (node (lf 999903581619568790) (lf 17114341567) (lf 127008828350631) (lf 3522871)) (node (lf 127005875364007) (lf 5436465223) (lf 62129722695729) (lf 3457383)))) (node (node (node (node (lf 4630814725) (lf 3252619) (lf 4630814725) (lf 4630814725)) (lf 1044931881915957412) (lf 12396716465226540220432) (lf 811059)) (node (node (lf 97316511015053) (lf 117660629778496) (lf 97316511015053) (lf 97316511015053)) (lf 106114751766697) (lf 123709622493337) (lf 1720444884831944766)) (node (lf 100615582834823) (lf 35738222026805) (lf 17114587351) (lf 3293463)) (node (lf 15101075617) (lf 1153027620231053472) (lf 16175145129) (lf 3342661))) (node (node (node (lf 2617434119) (lf 3539327) (lf 2617434119) (lf 2617434119)) (lf 7315267629) (lf 5839151123) (lf 2023639)) (node (node (lf 14161207443) (lf 131955623329876) (lf 14161207443) (lf 14161207443)) (lf 3691405331) (lf 68725987057755) (lf 9445881518900173848766)) (node (lf 1261021641035644936) (lf 139101174472885) (lf 9445746397716005191888) (lf 3309861)) (node (lf 95119098552453) (lf 127008023044231) (lf 1957999) (lf 3490133))) (node (node (node (lf 22541129293831) (lf 117657945423896) (lf 22541129293831) (lf 22541129293831)) (lf 4228243471) (lf 121510599237829) (lf 8523849851)) (node (node (lf 99516071190675) (lf 139654083887216) (lf 99516071190675) (lf 99516071190675)) (lf 103915996995749) (lf 15101305045) (lf 17248952545)) (node (lf 14698111123) (lf 69823216672815) (lf 129757540286628) (lf 3211569)) (node (lf 30239724199943) (lf 7315628109) (lf 140203773452495) (lf 3408225))) (node (node (node (lf 1207006484530069517) (lf 1474612) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 62126769446959) (lf 122610110881943) (lf 1711436586065559612)) (node (lf 30238247673875) (lf 1107986125593821334) (lf 12913153249393756520526) (lf 3457285)) (node (lf 1318945) (lf 12819292335) (lf 8781695141208057757862) (lf 3211583)) (node (lf 1035923583082487942) (lf 7449862223) (lf 13577312605488510795824) (lf 3228009))))) (node (node (node (node (node (lf 141838207991812) (lf 3285391) (lf 141838207991812) (lf 141838207991812)) (lf 57727112241189) (lf 14966972615) (lf 141303419363505)) (node (node (lf 918828891648401540) (lf 105565330604086) (lf 918828891648401540) (lf 918828891648401540)) (lf 35737416572945) (lf 8191327264458147414166) (lf 141304224653533)) (node (lf 47832446984211) (lf 94905178124558541550665754) (lf 15101321435) (lf 3178761)) (node (lf 1297071879269580816) (lf 1581121) (lf 62129454243881) (lf 3408193))) (node (node (node (lf 13221568645) (lf 3391869) (lf 13221568645) (lf 13221568645)) (lf 385069) (lf 123709085556881) (lf 2023635)) (node (node (lf 7674638256168252850316) (lf 139650862661696) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 132503030833297) (lf 6376104027) (lf 141304358985919)) (node (lf 118209782145171) (lf 68723839311917) (lf 53332690051105) (lf 3473689)) (node (lf 15100813457) (lf 117111747289221) (lf 1639378441399271468) (lf 3195211))) (node (node (node (lf 10134560903) (lf 116557896908816) (lf 10134560903) (lf 10134560903)) (lf 15906250925) (lf 14430134419) (lf 16577781975)) (node (node (lf 29138736029715) (lf 131955757547606) (lf 29138736029715) (lf 29138736029715)) (lf 12282388627) (lf 68725718556749) (lf 141304359002305)) (node (lf 119307817394325) (lf 139100905971885) (lf 9445746396616225063072) (lf 3408169)) (node (lf 99517413499013) (lf 181425459019852) (lf 69826572574767) (lf 3473751))) (node (node (node (lf 9740061023700435124228) (lf 139648178307096) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 16040468655) (lf 990909030104334484) (lf 17114833147)) (node (lf 10268876933) (lf 103366241058964) (lf 16980353237) (lf 3187075)) (node (lf 990895282450497676) (lf 12953575611) (lf 57731273252903) (lf 3506485)) (node (lf 10847144912193109417990) (lf 15906480325) (lf 1144046262788145326) (lf 3539297)))) (node (node (node (node (lf 9798992004) (lf 3441009) (lf 9798992004) (lf 9798992004)) (lf 10920688686960707141640) (lf 16040714383) (lf 8892402629997261095088)) (node (node (lf 11745239183) (lf 123157516910646) (lf 11745239183) (lf 11745239183)) (lf 91882494582086001678942224) (lf 9076798001593970114710) (lf 1153060609606779068)) (node (lf 10256777044238822162438) (lf 12819325107) (lf 15101321423) (lf 3211535)) (node (lf 1581217) (lf 1441187619047604256) (lf 15638257833) (lf 3522881))) (node (node (node (lf 13221666949) (lf 3539325) (lf 13221666949) (lf 13221666949)) (lf 1433773) (lf 1080987069898670224) (lf 2056371)) (node (node (lf 5570224147) (lf 1884262) (lf 5570224147) (lf 5570224147)) (lf 8855301943827497320616) (lf 16846151899) (lf 141304358756543)) (node (lf 118209782145159) (lf 12953559227) (lf 1585320401457348640) (lf 3195163)) (node (lf 1351717) (lf 1630279) (lf 139104396091597) (lf 3342667))) (node (node (node (lf 13355835527) (lf 131951059927056) (lf 13355835527) (lf 13355835527)) (lf 15906349229) (lf 51132995510293) (lf 17248887001)) (node (node (lf 46730922074117) (lf 131956428636256) (lf 46730922074117) (lf 46730922074117)) (lf 33538661834773) (lf 123709890978005) (lf 141304358904033)) (node (lf 972865490711117960) (lf 1564735) (lf 15906709701) (lf 3522857)) (node (lf 810742502202318980) (lf 14631420108) (lf 13503584176538181550126) (lf 3277149))) (node (node (node (lf 84122371432581) (lf 116559507521576) (lf 84122371432581) (lf 84122371432581)) (lf 16040583343) (lf 1540282755446358086) (lf 17114816699)) (node (lf 117108257235077) (lf 1396146124410372118) (lf 53332690034775) (lf 3260675)) (node (lf 12819112079) (lf 140200686117047) (lf 13208337187768711561254) (lf 3424567)) (node (lf 100616656707719) (lf 15906480269) (lf 62129856946225) (lf 3359079)))) (node (node (node (node (lf 4630585349) (lf 3359091) (lf 4630585349) (lf 4630585349)) (lf 10920940892388331913224) (lf 62128917192781) (lf 1007699)) (node (node (lf 927837190414786694) (lf 139650191573046) (lf 927837190414786694) (lf 927837190414786694)) (lf 106114751783057) (lf 123709622509721) (lf 69827243532351)) (node (lf 10268893319) (lf 16845856923) (lf 17114587355) (lf 3277077)) (node (lf 15100813465) (lf 1153027620231151792) (lf 1974505) (lf 3227973))) (node (node (node (lf 1543577607) (lf 3441023) (lf 1543577607) (lf 1543577607)) (lf 1417261) (lf 6107603027) (lf 1126035161941164210)) (node (node (lf 14161191059) (lf 117661971955796) (lf 14161191059) (lf 14161191059)) (lf 3959857203) (lf 9224371956933029675162) (lf 9445881521099734106302)) (node (lf 18143619768329) (lf 16980091067) (lf 141302345490649) (lf 3326241)) (node (lf 1315075283132653572) (lf 1468229558850871302) (lf 15906480301) (lf 3391829))) (node (node (node (lf 7305658333200028598407) (lf 105563317338136) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 4228259887) (lf 1531274456545656852) (lf 16510681304)) (node (node (lf 10182981044251920580612) (lf 138553901154406) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 1387141674136125460) (lf 16980353243) (lf 17249050817)) (node (lf 1532059) (lf 69823350956087) (lf 129757943185604) (lf 3260715)) (node (lf 30239321546759) (lf 7315529805) (lf 140203907735759) (lf 3318163))) (node (node (node (lf 684626317392527492) (lf 139649252048936) (lf 684626317392527492) (lf 684626317392527492)) (lf 35737416622121) (lf 119311441748167) (lf 68726792364093)) (node (lf 14295670933) (lf 855784546461073558) (lf 69825498701903) (lf 3350935)) (node (lf 999903581619568782) (lf 12819325111) (lf 131407143297191) (lf 3391803)) (node (lf 127005338427527) (lf 6376005711) (lf 62129454063665) (lf 3506535)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3449251) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 8560081976655523119240) (lf 132506252353743) (lf 679987)) (node (node (lf 114910844559503) (lf 123158187999296) (lf 114910844559503) (lf 114910844559503)) (lf 97318390276241) (lf 14564368537) (lf 1720444884026638398)) (node (lf 118207768879239) (lf 68723839311931) (lf 17114587343) (lf 3326231)) (node (lf 10805780625) (lf 1153027620096835744) (lf 1941613) (lf 3227975))) (node (node (node (lf 4764917767) (lf 83572547584016) (lf 4764917767) (lf 4764917767)) (lf 4094009381) (lf 14430150867) (lf 2023607)) (node (node (lf 12013756563) (lf 138552693194836) (lf 12013756563) (lf 12013756563)) (lf 12282405043) (lf 68725718605909) (lf 9408965512754617893054)) (node (lf 1261025489527685128) (lf 12953559213) (lf 8302034753247350751392) (lf 3227943)) (node (lf 11611218085) (lf 117661570228358) (lf 69826572574823) (lf 3539285))) (node (node (node (lf 22541666164743) (lf 123155503644696) (lf 22541666164743) (lf 22541666164743)) (lf 7449600047) (lf 119311307415701) (lf 8389615707)) (node (node (lf 117108257235091) (lf 139654889193596) (lf 117108257235091) (lf 117108257235091)) (lf 103366241173668) (lf 15101305037) (lf 17248952513)) (node (lf 846764701211852940) (lf 11732417495893935570990) (lf 129757942939812) (lf 3375413)) (node (lf 56628540203047) (lf 14027432133) (lf 140203773452463) (lf 3440993))) (node (node (node (lf 9731940485) (lf 116560312827956) (lf 9731940485) (lf 9731940485)) (lf 35737416605737) (lf 119311441649815) (lf 1711436585126035516)) (node (lf 47830433718291) (lf 1107989974220062870) (lf 12913288357932669026382) (lf 3514795)) (node (lf 35736342700049) (lf 140200551833775) (lf 9076843046387410583718) (lf 3277119)) (node (lf 1035927981531652230) (lf 14027448519) (lf 13577312605488242360368) (lf 3178861))))) (node (node (node (node (node (lf 1106053) (lf 3309935) (lf 1106053) (lf 1106053)) (lf 26940786663433) (lf 16040714439) (lf 141303419347121)) (node (node (lf 1216014783430656015) (lf 1490998) (lf 1216014783430656015) (lf 1216014783430656015)) (lf 62126769446953) (lf 9076798002144061571222) (lf 141304224653501)) (node (lf 47832446984199) (lf 12819341499) (lf 123710025162959) (lf 3211529)) (node (lf 1297089473536073744) (lf 35738356260897) (lf 1621357445551800360) (lf 3440961))) (node (node (node (lf 11074117765) (lf 3416479) (lf 11074117765) (lf 11074117765)) (lf 483373) (lf 132505178579089) (lf 2023603)) (node (node (lf 7674638256168252850312) (lf 1736788) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 106114751733905) (lf 6376087635) (lf 141304358953199)) (node (lf 12282159239) (lf 68723570810925) (lf 53332689952801) (lf 3490073)) (node (lf 15101075617) (lf 13758931077) (lf 16980517101) (lf 3244363))) (node (node (node (lf 11208302727) (lf 117657408552976) (lf 11208302727) (lf 11208302727)) (lf 12684992677) (lf 14698569875) (lf 16577781943)) (node (node (lf 46730922074131) (lf 138552827412566) (lf 46730922074131) (lf 46730922074131)) (lf 12550824083) (lf 12839366271999406669900) (lf 17249067249)) (node (lf 720660063086346376) (lf 16980091061) (lf 1859683) (lf 3424553)) (node (lf 12148121765) (lf 1695949) (lf 69826438291535) (lf 3490135))) (node (node (node (lf 84122371432583) (lf 98967321215016) (lf 84122371432583) (lf 84122371432583)) (lf 12819226791) (lf 990910679573102740) (lf 16980599003)) (node (lf 12147957909) (lf 1499191) (lf 16980353229) (lf 3195139)) (node (lf 990895282853150860) (lf 140200686117051) (lf 61029808136231) (lf 3522869)) (node (lf 100617059377319) (lf 13758931085) (lf 1144045712428351662) (lf 3195235)))) (node (node (node (node (lf 1089541) (lf 3457393) (lf 1089541) (lf 1089541)) (lf 10920940892388331929636) (lf 8781650092566125265038) (lf 9445818464106941382832)) (node (node (lf 13892722831) (lf 126456051843126) (lf 13892722831) (lf 13892722831)) (lf 106114751783081) (lf 123709622509781) (lf 1139548160517701820)) (node (lf 10268893331) (lf 12819325083) (lf 17114603743) (lf 3358995)) (node (lf 1843361) (lf 1441187618913386528) (lf 16175145191) (lf 3547567))) (node (node (node (lf 13221798021) (lf 3359103) (lf 13221798021) (lf 13221798021)) (lf 1532077) (lf 1080987069898653840) (lf 1859795)) (node (node (lf 82814444134824463330082835) (lf 1966192) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 8855234388183685070992) (lf 14967070875) (lf 140204578824415)) (node (lf 1253401) (lf 139101174472891) (lf 1585320401457250336) (lf 3211553)) (node (lf 29140078370853) (lf 56630687948871) (lf 139104396091565) (lf 3178833))) (node (node (node (lf 11208417415) (lf 139647641436176) (lf 11208417415) (lf 11208417415)) (lf 15906218125) (lf 1531274456545771588) (lf 140753999036632)) (node (node (lf 46732801155093) (lf 138553498501216) (lf 46732801155093) (lf 46732801155093)) (lf 29140480991253) (lf 15101305051) (lf 141304358772929)) (node (lf 155037179535378) (lf 35738356244535) (lf 15906709669) (lf 3162411)) (node (lf 1368103) (lf 1679437) (lf 140203907735783) (lf 3293533))) (node (node (node (lf 92918464454789) (lf 117659019165736) (lf 92918464454789) (lf 92918464454789)) (lf 16040452239) (lf 1540282755446358038) (lf 16846119099)) (node (lf 117110136316053) (lf 1396149973036613654) (lf 69825498701915) (lf 3293443)) (node (lf 855771900466610318) (lf 12953575599) (lf 13208364209916567142438) (lf 3473719)) (node (lf 127005875314855) (lf 8707854109071898083468) (lf 62129856716849) (lf 3408231)))) (node (node (node (node (lf 2483200005) (lf 3391859) (lf 2483200005) (lf 2483200005)) (lf 97318121824421) (lf 62128917192721) (lf 1007667)) (node (node (lf 44532435656713) (lf 1572928) (lf 44532435656713) (lf 44532435656713)) (lf 132504104607919) (lf 14564384921) (lf 1720444884832075870)) (node (lf 12282175639) (lf 9224227824150620029082) (lf 140202699579599) (lf 3211543)) (node (lf 12953329809) (lf 1153027620231151776) (lf 16175145129) (lf 3260741))) (node (node (node (lf 2617319431) (lf 3473791) (lf 2617319431) (lf 2617319431)) (lf 3288703013) (lf 5704933395) (lf 2089207)) (node (node (lf 10403111059) (lf 123159530176596) (lf 10403111059) (lf 10403111059)) (lf 3557187603) (lf 1810525) (lf 9445881521099733975230)) (node (lf 18143619751945) (lf 106115557138605) (lf 123709890961569) (lf 3178789)) (node (lf 1315079681447600132) (lf 127008023109831) (lf 139104127393965) (lf 3424597))) (node (node (node (lf 1122313) (lf 1245208) (lf 1122313) (lf 1122313)) (lf 7449485359) (lf 119311307530437) (lf 17181769944)) (node (node (lf 10182981059645083369476) (lf 139653412798566) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 1387137825643986964) (lf 123709890928845) (lf 141304224686305)) (node (lf 1794203) (lf 69823350956079) (lf 129757943185572) (lf 3309867)) (node (lf 56628540153895) (lf 6241755205) (lf 140203907735727) (lf 3342687))) (node (node (node (lf 756683911430455428) (lf 100067638165556) (lf 756683911430455428) (lf 756683911430455428)) (lf 62125695688745) (lf 119311441748119) (lf 1711436586065690716)) (node (lf 117110136283269) (lf 1107989974220161190) (lf 69825364451415) (lf 3416479)) (node (lf 999903581619536014) (lf 140200551866551) (lf 9076870068535266394310) (lf 3178813)) (node (lf 127005875298439) (lf 7449747535) (lf 13577312605488510992464) (lf 3539303)))) (node (node (node (node (lf 9463472261) (lf 3187075) (lf 9463472261) (lf 9463472261)) (lf 1044928033423917192) (lf 123709085573265) (lf 1666398938913718322)) (node (node (lf 6493974569610265067656) (lf 126456722931776) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 132503030833321) (lf 15101272217) (lf 14093884496544365527102)) (node (lf 118209782161559) (lf 68723570860085) (lf 9371954918371161194702) (lf 3375385)) (node (lf 12953329817) (lf 1613893) (lf 68727060930637) (lf 3293511))) (node (node (node (lf 4765048839) (lf 92368640737296) (lf 4765048839) (lf 4765048839)) (lf 7315234853) (lf 14698586323) (lf 17114783975)) (node (node (lf 14161240211) (lf 139652204838996) (lf 14161240211) (lf 14161240211)) (lf 12550840499) (lf 53332555767885) (lf 17249067261)) (node (lf 1261025489527668744) (lf 139101174472877) (lf 9445746397716005191840) (lf 3309863)) (node (lf 99517145063557) (lf 126457663250566) (lf 62129856897103) (lf 3359063))) (node (node (node (lf 22541666164741) (lf 126454038577176) (lf 22541666164741) (lf 22541666164741)) (lf 11879702695) (lf 990910679573217476) (lf 8389615675)) (node (lf 12147925139) (lf 103366241173652) (lf 16980386013) (lf 17248821441)) (node (lf 990879889287708812) (lf 11732696719620923932718) (lf 1892455) (lf 3391797)) (node (lf 56628540137479) (lf 15906513101) (lf 131407143362735) (lf 3473761))) (node (node (node (lf 95117487743109) (lf 123157382692916) (lf 95117487743109) (lf 95117487743109)) (lf 62125695672361) (lf 118211661586583) (lf 141304224768237)) (node (lf 30238247673863) (lf 9076653868811560468630) (lf 12913288357382577635406) (lf 3547567)) (node (lf 53328528744465) (lf 17114325175) (lf 9076870068535266164902) (lf 3326271)) (node (lf 1384489) (lf 14966989007) (lf 13577312604388730732592) (lf 3309933))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x237e1d784f108d9 0xbd617a862705f9 0x1c8c17ec81d0fb9 0x130409c852d0fbb) (w 0xd0c17248e1819e 0xbe20e2c0f1038a 0x6fc17248e3857a 0x196c34d41bf81e2)) (q (w 0x239e219846e91cb 0xd9e1b383710465 0x11ca1b8c6150d35 0x4f438f87010f7e) (w 0x23ae06782d491d3 0xce416f48ed8566 0x23c641887be91df 0x1c7c479c8310ed1))) (q (q (w 0xacc09c82eb11eb 0x209c41248f7819e 0x19dc47dc7db11f3 0x17402f800491fb) (w 0xd6c0e882e891ff 0x1cdc3a981b50456 0x1b8c37486e50dd6 0x18c42bc4901800a)) (q (w 0x40c09c49038c4e 0x241e2de8698920b 0x199c484c5a70d11 0x2436478871e9217) (w 0x185c175490f88de 0x1bf441a87710d36 0x24463e187c70df2 0x32489c61d08dd)))) (q (q (q (w 0x1184016891581c2 0x18ac230491788be 0x199434449198d12 0x247621984509237) (w 0x247e08c8641090d 0x248606d80eb0019 0x12142438645077d 0x2496418882e9247)) (q (w 0x45400649279046 0x18942454929821e 0x23e44054485890a 0x246a245c5f70cee) (w 0x1b4c44e492b8d7e 0x1b7c451492d8daa 0x1a22496c92d119e 0xdbc119492f8c42))) (q (q (w 0x64c0a5493186ca 0x24d624e88a69267 0x127c455493790ae 0x1a3249dc8571273) (w 0x1eca49ec6650d8a 0x25063df893f9062 0x228a4a1c8270f09 0x22924a2c6cb0d7e)) (q (w 0x25164a288dd0daa 0x1a324a3c8210f49 0x20c43ec49498cca 0x14bc4a6c82f1297) (w 0x1c0440a861e929f 0x254635f864e902b 0x22724a9c81d0ec1 0x25560a581951266))))) (q (q (q (q (w 0x255e28d83730d6d 0x25663f988110f89 0xbd24adc8f30eb9 0xdfc17c495d86fe) (w 0x209c3da495f8c86 0x1efa4b1c7db12c3 0x2596236894b9296 0x1e2c4b3c7e30fc1)) (q (w 0x1d7a4b5c52f12d3 0x20743db496d9286 0x25c630a869692df 0x1a2a4b9c82b0cf5) (w 0xd5434d49758cca 0x25e6418878292ef 0x422396c8210e59 0x23cc3c147178e2e))) (q (q (w 0xe344bec2e912f7 0x26060c4816e92ff 0x8ca4c1c62705bd 0x6240b849858536) (w 0x262615982d6930f 0x262e31b863b1191 0x1a424c6c8311011 0x1bc438d498f8b4e)) (q (w 0x1c6e3ec852e8de3 0xf143ab87d50f55 0x18ec32949918456 0x194a4cac8a91327) (w 0xb0416f49978c7a 0x266e071800c9333 0x1a324cec1b905c9 0x1bd43ac499f8676)))) (q (q (q (w 0x190c17c47598456 0x268e1b8846c9343 0x26961b581ed05e9 0x8ca4d3c3470d19) (w 0x146c48f49a98cd2 0x39c074887c923f 0x26ae272846090fb 0x26b626984e30799)) (q (w 0x8ca38ec6f50e39 0x209c3af49af8482 0x139c2d686909363 0x1eec3f187649367) (w 0x114c4dbc2d7136b 0x26ee24b88a89373 0xbd24dec34705bd 0xddc11949bf83ce))) (q (q (w 0x25e64bc882e86ef 0x25b41c749c1871a 0x27163f187ba9387 0x271e31b86bf0ca1) (w 0x12124e4c6330911 0x20c43f649cb8a12 0x273e330869a939b 0x2746312863305f5)) (q (w 0x114a4e9c4d50799 0x1d5c11549d58c3a 0x275e31b86528eaf 0x269a4c6c98d105d) (w 0x56c25a49d989be 0xdc4237415b888e 0x276e1478220888f 0x27760cf80e70299)))))) (q (q (q (q (q (w 0x324dec2bd1379 0xe724efc11b0222 0x22a24f0c19f0682 0x25ec1c549e3876e) (w 0x279e1d4800c93cb 0x245a4f4c9531051 0x27a433d49eb935a 0x266e07b899a93db)) (q (w 0x155a4f7c96d05a9 0x19c24f8c1ad0b3a 0x12b611884ad0d46 0xba4351c8f31045) (w 0x27ce32d83550cf6 0x27d61ee83df0aa9 0x13ac4bb49f78856 0xba407c86171246))) (q (q (w 0x1c043b4882f05de 0x248e1aa838d0f06 0xe4a4fcc35505d1 0x324fdc26704be) (w 0x27fe07289fd81b2 0x28061aa89e505d1 0xe2c4a1c9431049 0x1d7c41387449407)) (q (w 0x2114145838e940b 0x1d1c40e8786940f 0x282e1f285b89413 0x1014257c4af0a3d) (w 0xe3a506c17702de 0x19bc31a49ef93de 0x284637f882c941f 0x172c1e289471005)))) (q (q (q (w 0x200e21e89ea8b97 0x268a4f5c053077a 0x1be437e88350f8e 0x13cc174876d0ee2) (w 0x20743e149a386aa 0x285623688351427 0x268c30b861d12ee 0x62c0bb49a389e6)) (q (w 0x1dcc5088678942f 0x286633286b29423 0x20d43b6c81d0ed9 0x287634d82e91437) (w 0x1d4c50fc81b0dd1 0xe7c2aa4a21800a 0x16e2512c59d1447 0x289e2aa85590496))) (q (q (w 0x16e4122824b0445 0x5660ac81649453 0x8ca515c6710c69 0x20743a34a2d868a) (w 0x83c518c80d145f 0x28b61998a2c9467 0x287c3d34a3585be 0x19e250fc3c5000a)) (q (w 0x6c1084a378b3a 0xbe418886709473 0x14aa51dc2c50c6a 0x167c26188fd91fa) (w 0x28fe31686bc947b 0x290637b88250cf5 0x289a521c8fb0cf5 0x4840064a458752))))) (q (q (q (q (w 0x292615982d2948f 0x11b2525c2bd05c1 0x16742aa4a4d89e6 0x113c5128676949f) (w 0x1efc38087b31046 0x2896279865b08da 0x5e2528c4a10ca9 0x25fa529c313061a)) (q (w 0x55c25a497f86aa 0x55c26a84b494ab 0x29662d8855694af 0x296e16386690c69) (w 0xe9c0de800d0466 0x29762d885550aae 0x28252fc2b305d1 0xd241194a618106))) (q (q (w 0x139c4e94a63866a 0x16dc01683ee93a7 0x2cc1e68233001a 0x59c0b1815702aa) (w 0x56a532c9d314c6 0x1f41e6800d0cce 0x56e4e98a650106 0x8cc006802b04a1)) (q (w 0x59c0b186690166 0xf7c1f0809d0d1e 0x254531815b0856 0x1a6a04ec9d304d2) (w 0xc3c1c140b3929a 0x1bca0adc17702e2 0x181c50543838dea 0x155c1118559048a)))) (q (q (q (w 0x91c11943e18382 0x238c17082df06ea 0x37c0064607857a 0x1bd616186348de7) (w 0x282e41c89670a55 0x208a532c36b05f1 0x1f8c3e34a6791e2 0xe82535c77114d3)) (q (w 0x1e8c536c6e50f22 0x37c4cc4a6f878a 0x8ca538c00d1333 0x3c44de4a738586) (w 0x19ec1c388e494eb 0x1f6441188350a5a 0x1efc3e187010df2 0x130432d843308da))) (q (q (w 0x29de1aa8a5e8f87 0x29e616981ad0ab1 0x19ea53dc6670c69 0x23ec2984a7d8cb6) (w 0x29fe31c865091f7 0x25a41c54a818ae2 0x25942964a838a5a 0x2a1630e844e92cb)) (q (w 0x1edc37c88290ced 0x11b2544c451150f 0x280c33d4a8b8866 0x2a364b6838a9407) (w 0x290c2964a8f85aa 0x2a4e4a5852c9523 0x19e254ac4910c9d 0x1e1437b8825149e))))))) (q (q (q (q (q (q (w 0x2a5e143838c949f 0x8ca54cc4050779 0x250c33c4a9b8cda 0x280254ec323071e) (w 0x2a7e15981810646 0x11cc550ca6b05d9 0x13cc551c1030566 0x2a9e2d08678954b)) (q (w 0x21e2554c5ed0cf1 0x1ca2555c8851546 0xcf449847298dfe 0x2abe1ce839b155b) (w 0x105c2974ab1831a 0x2ad64b788289567 0x16741cf867708aa 0x114255bc5570ab2))) (q (q (w 0x20a43dd867b0c2a 0x1d843b286f90dfa 0x2ae60c683968f77 0x2aee37586e90009) (w 0x2af637c87b708a1 0x19ec16a88290c3a 0x6b42ae4abf8f76 0x25045264ac18b3a)) (q (w 0xe52561c43308a2 0x5ca562c26704be 0xd5454b4ac782aa 0x225c44388af0302) (w 0x18409e4a9790d6 0x2ec05f81789593 0x1282565c6710c6a 0xba2566c44b0a42)))) (q (q (q (w 0x1be43b487b7150a 0x2a1641188290e02 0x183401783dd0755 0x110c5074acf8aae) (w 0x16a411983cd141f 0x2b3c2aa4ad18b56 0x33c1918abe959f 0x2b562ce860c95a7)) (q (w 0x2b5e29886770822 0x168a56cc3d90ced 0xf143d186e50ffa 0xf6427784f515b7) (w 0x19ec33b852d064a 0x1bdc37e88250fc2 0x196c1c687850f16 0x1f8456b4add8982))) (q (q (w 0x1e2c37b86fd104a 0x1bca37ec4c10f0a 0x72c5384ad78056 0xe2c18c855910f6) (w 0x60456e82730dfa 0x19cc1c286e10bd2 0x2b4c1cf85210d26 0xbe237ec65b0982)) (q (w 0x2b760f98a7194e6 0x16ac32a847d110e 0x15cc2b886390aaa 0x1bf41a68355073e) (w 0x15cc2ba857100a6 0x1a4c33983850dc2 0xbc456846fd8a42 0x2b462d581f315ba))))) (q (q (q (q (w 0x2b3c12f821703f1 0x2a1433b859d0aae 0x14c0e7888706aa 0x196c2b985750ae2) (w 0xe1437084c10896 0x85e29086930ce6 0x341d583c91475 0x28ee2aa8557005e)) (q (w 0x11f423a821715a2 0x15c402986390caa 0x1b8422583b70ae6 0x14843498673070a) (w 0xaf416e42178dfa 0xbf617e87468dfb 0x2b3e1098a858a62 0xb0c568c3110c69))) (q (q (w 0x2b7e0f9823315ba 0x84c3a6c6ff0e99 0x1dce37f877295c3 0xb040064ae385d2) (w 0x2b9e16f81bf15cb 0x215a574c1eb0465 0x21ea10bca81042e 0x2b7c1258ab7019e)) (q (w 0x10c432a847d1476 0x15cc2b880530c72 0x112c32d86930ce6 0x11f423a8a3a95d7) (w 0x19dc2ce8a3b8caa 0x113c3db86f91052 0x15c4029863915d6 0x196c34986730ae6)))) (q (q (q (w 0xd3434c4aeb8896 0x2bb613985ed0726 0x92c23e847515bd 0xe7c2aa85590caa) (w 0x15cc2b8863915d6 0x5540b14aeb8982 0x2626067898882c7 0x1be43b0888710f6)) (q (w 0x16740d686771052 0x130432d85550ab2 0x2bc637f876695df 0x11540d687bd1312) (w 0x196c43d80cf156e 0x221c577839f0982 0x2886510822a95df 0x15cc2b88aeb15dd))) (q (q (w 0x72c5724aeb90ae 0x1bf2572c2e505be 0xf941d54aef838e 0x156457ac02515e7) (w 0x2bde0e083e10aae 0x19c41188a3b03f1 0x111416083c90c6a 0x155c017800d0756)) (q (w 0x5e251dc0530aaa 0x12b433884b30246 0x7e4118826904ce 0x2b7a256c6930ce6) (w 0xb0431a84ad024a 0x71c0e5800d088a 0x225a256c6390ab2 0x7e411685b90dba)))))) (q (q (q (q (q (w 0xf9422a80c31496 0x1edc256839f0aa6 0x2bdc33b88290df2 0x15cc2b880530b3a) (w 0x2a0426086730896 0x85e57582170cb6 0x85c2ab81c11475 0x15c431c869315d6)) (q (w 0x85e339844b0ae6 0x18420b8a850419 0x6044578843050e 0x97c051889710d6) (w 0x1b1c11984ad84d2 0x18d451d866d0d96 0x111416083dd07ce 0x71c00683ab00f2))) (q (q (w 0x155c01781ad0382 0x12ce02981cf0aaa 0x8cc1f683df0959 0x1b2c363866d0b72) (w 0xb0431a88b3039e 0x72c0068079088a 0x19cc02981ad038e 0x16e436388b2895b)) (q (w 0xb452581f9045a 0x12b42ac83e50756 0x19cc02984b315ee 0x185c3dd82d4895b) (w 0x2b4c19180cf0967 0x1b2c43d88970f77 0x22ca51dc4c11166 0x12b451d4a858d96)))) (q (q (q (w 0x15cc2b88639042e 0x2a04260844b10ae 0x12b63a9822a842f 0xf1251dc61b05d1) (w 0xcac11947a78f4e 0xd0c19882328657 0x19f2575cae715a7 0x185433d4af99286)) (q (w 0x1bdc3da8825089e 0x203e408880e95f7 0x14c42ff8afd8fbe 0x18b413386bc95ff) (w 0x145452a4b0183f2 0x945144a558cd6 0x8cc2228a5a9607 0x296e0e181bd001a))) (q (q (w 0x22c4582c6bf1165 0x1d7c4138720960f 0x2c2e01783aa9613 0x15c431c8b070ca1) (w 0x221c1438922960f 0x28a491c86b115e 0xbc1ee83e700f2 0x17fc37f881280f3)) (q (w 0x1db44fc46ff8f1a 0x1db64438a970f0e 0x92c31a8adf0562 0x2c3644b81cf0cfe) (w 0x323b6c76d112d 0x1db456f82c50392 0x2a2587c1cf0562 0x15541ee807902da))))) (q (q (q (q (w 0x83402b80611086 0xe343c386f90e8e 0xbe41208249069a 0x6b40e7863915be) (w 0x1e644b886b050e 0xb7c0618a2308a5 0xacc37b887b0f6a 0x2a5c3b687850c3a)) (q (w 0x199c1e68079110e 0x2c3458786350d02 0x73c31c88970302 0x11f423a86d10daa) (w 0x2c1c54086390caa 0x15cc42b83b7042e 0xb7a03cc0530ae2 0x1e4457416d848e))) (q (q (w 0x27e203cca810da2 0x18e452d468192b6 0x1e40f5857300a6 0x1d1e06782d680f3) (w 0x1942511c6d10ca1 0x1b444574a5b8daa 0x18e42b88651152f 0x19a45298634961b)) (q (w 0x2f605e82c894a7 0x12d431a83130465 0xf34342867f0b66 0x7ac0298a5d0aae) (w 0x11e423a85710ae6 0x18e42b883b70caa 0x2c3e52c83cc94bb 0x210a588c61712ed)))) (q (q (q (w 0x1e452e4b13882e 0x29762b886390ca2 0x2c3a58ac7870719 0x68c0bb4b178886) (w 0x18d43338b0e9633 0x1db62f4876d0562 0x8cc58dc5b30aad 0x294c3b681f3163b)) (q (w 0x15cc58b81cf0c72 0x297452d8079076e 0x15c442b8217160e 0x62c04e476d8c72) (w 0x14843b68269012a 0x2562f483b700a6 0x11f423f812b1245 0x2c3a04ec053039e))) (q (q (w 0x15cc04e80950a26 0x6042f48079076e 0x85c5838a5b112e 0x297431c857110ae) (w 0x185c34d4079961a 0x2764b08720812b 0x1223fcaf703f1 0x22c2372c6e50dc6)) (q (w 0x114203cc21700f2 0xb7a10bc6f70f6a 0xaf456986fd15ae 0x1ed6478875c8edb) (w 0x1c943a4c8110e91 0x1453686e29247 0x294e48684708dc7 0x15c4290863914a1)))))))) (q (q (q (q (q (q (q (w 0x11c203cc0790896 0x29761598a519542 0x13cc3e14a6d8206 0x2b5e07c84728f87) (w 0x4e23b6c1f30ed9 0x7e257bc451013a 0x3fc09e4aeb95d6 0x2c360cb8392960f)) (q (w 0xf323bdc77b06b9 0x20743914b0f82ae 0x4e458bc7870e47 0x13cc5498a4c963f) (w 0x2c8633286b49527 0xbba591c4331499 0x285c4214b25869a 0xb5a593c409080a))) (q (q (w 0x32c0d8813f1612 0x1bac374800511fe 0x60443d822b0ea6 0x1bae15982ec8dd3) (w 0x22a203cc079114d 0x12dc230475389e6 0x13441e648ff8186 0x118c23083e309a3)) (q (w 0x2cae27084d09653 0x2c4006802d08be 0x124421e84871652 0x1d4c0298639076e) (w 0x12444544b2d89d6 0xd441ab86e8965f 0x20bc52683710c3a 0x2cc608080fd0f7e)))) (q (q (q (w 0x14bc1a68417164d 0x2c9e3c187d9071a 0x10c4598823515bd 0x1c043df8a4d08e6) (w 0x6042b983ad164e 0x2c9e0f7886b050e 0xd441ab83210dd1 0xe3c02e80c5059a)) (q (w 0x1e0c09e8139071a 0x11cc3df87010e3e 0x21ac1438b2701f2 0x7bc1d6818110f6) (w 0x1bd2374c053077a 0x225a593c2330cfe 0x1ba44574b318daa 0x18e424888a91662))) (q (q (w 0x2a0403c8b2d0da2 0x15c431c865510ae 0x17be2f7852e8dd3 0x139448b843d1151) (w 0x268c443491780a6 0xeb448b8aab1667 0x1ba403c8b2d039e 0x245e42b8a810daa)) (q (w 0xeb444389a31151 0x21e4552889a9557 0x245c2488aab110a 0x215c0e783ad0dd2) (w 0x1ba603c8a810daa 0x21e61db849113d5 0x1ba654086e91609 0x245e0f58a2d15cd))))) (q (q (q (q (w 0xef4248843d1651 0x7e415e8a3493d7 0x7cc5998896946b 0x27ac1db88a9146a) (w 0x266c36a81cf075a 0x1e43748b0500a6 0x21aa4f5c1ff1502 0x1ba44cd89eb122e)) (q (w 0x2baa374c05300f2 0x14c4cd81ef03d6 0x2ca60e5800c93d7 0x21aa596c6350882) (w 0x18741764b3593d6 0xea42ac4b3788e2 0xb0459dc00d1673 0x2cb259ec99b05c2))) (q (q (w 0x15c42b98b3d05b6 0x2cda59ec63900a6 0x22ba59bc7690f7e 0x1c043c1838f050e) (w 0x22a40c08103166e 0x19c436586c7112e 0x18e41d68651167a 0x1ba442b8571039e)) (q (w 0xf2c18c8231166a 0x7cc4438053077a 0xedc2488802966b 0x2b92401c053166a) (w 0x200e02988031336 0xe3c59acb170279 0x2826504820c967b 0x91c119830b1659)))) (q (q (q (w 0x7e415e8a4b05be 0x18e44cd89eb1006 0x280a401c57300a6 0x1e24cdc65b06aa) (w 0x14c3b648039006 0x19e44f882d28edb 0x27c63ae882313d7 0x4fa501c37f0d79)) (q (w 0x279452f4b2d8196 0x2d062488654967f 0x224a43cc87900f1 0xef2463c8c7154a) (w 0x3e45064b4380a6 0x2d1617482ed069a 0x1174006815302c1 0xc645138a4508b6))) (q (q (w 0x1c043ae882313d6 0x102432a8b450ed2 0x1b740c68b43078e 0xacc5528a9f1136) (w 0x15c402985210c72 0x196c34980790ae6 0x215c3748879118e 0xef2463c3ad039e)) (q (w 0x231c44349eb8812 0x2a7e522800c918f 0x19ea552c0810149 0x1d7c41282d50c2e) (w 0x1e141c54b458dee 0x1cae40f872a968f 0x18e40298b410779 0xc8c59f4b498ae2)))))) (q (q (q (q (q (w 0x2cdc38089f0967f 0x22a419182b30206 0x2cfc1a686bd0cb2 0x15c40e78639075a) (w 0x215c0c085730aea 0x2b524f8c405076e 0x208c1c7867904e6 0x185459b87010f06)) (q (w 0x23243708a6d0206 0x2d241fe83b713e2 0x15c40e78521075a 0x231c03c86e90aea) (w 0xc8c42b8181110e 0x2a1444b86e91162 0xdac50648c7918e 0x11cc4a5852e93e3))) (q (q (w 0x27c405b8a9e94db 0x15c4290836b02ea 0x101420483c70ae6 0x12440c68053077a) (w 0x18e436586dd0caa 0x231c03c86e90ae2 0xea423240b7912e 0x2a161d4846693e3)) (q (w 0x19c254fc6e91161 0x2b7c17c822f0d4a 0x22a2352c62d0c56 0x1d7c16a861d08e2) (w 0x1c8438086f70f7e 0x1a9407c81390e3e 0x6042b98639075a 0x21e45a183cb0646)))) (q (q (q (w 0x1ba446380b7153e 0xea45234ad590ae 0x19ec31584b708ca 0x11c44234a478cb2) (w 0x9c16980a30c3a 0x14c404c8559035a 0x341d48465096e 0xe3c02b82730242)) (q (w 0x1e143ed8761027a 0x1bdc37c87bf0e42 0x208c41288290e02 0x6041d680f9148e) (w 0x30c352862b0646 0xf2c20483fd15aa 0x15c402986391686 0x231c03c86e90ae6))) (q (q (w 0x21e405b8a9f10ae 0x18d422b8a268df3 0x1b8435e82f10caa 0x29e2380c3850a42) (w 0x29e237bc6f70ebe 0x18342ce86790c2e 0x1e0c411838f04e6 0x213a3afc3230eba)) (q (w 0xd3414281770316 0x1e123b0c38b071e 0x11c407c87610dee 0x155451b86150c2e) (w 0xc8c3c28827104a 0x29c00f800c8def 0x1d840c58121014a 0xe3c142884f04e6))))) (q (q (q (q (w 0xc8c43a88c90dee 0x6043af88310f7e 0x1bde07c8176803f 0x12dc16a80c308c9) (w 0x2934296861d0862 0x209441387db09e6 0x278c416878f0ece 0x9cc306859d0cf2)) (q (w 0x20c43df8323071e 0x7c32d81810ebe 0x148437483850dc2 0xff420483b7118e) (w 0x15d442b8079080a 0xeb402985710ae6 0x7c32d8a4f153e 0x15c402983ad0dc2))) (q (q (w 0x1ba429085750ae6 0xedc20483fd080a 0xc8c4638857070a 0x1be4380401f953e) (w 0x15c431c801f0d8e 0x1e437485750ae6 0x7e4638405078e 0x1ba643784f310e9)) (q (w 0x1c0622082c50c69 0x231c00f86f913ce 0x1e42b980530c72 0x1e60a980c0803f) (w 0x7c43d46f981c2 0x2dc43d401f9006 0x1af200fc803003e 0x231c43d40b786f2)))) (q (q (q (w 0x1944401801f03de 0xef200fc5710c72 0x7e029801f10f2 0x18e43afc49d0ca9) (w 0x14c23b0c01f0ae2 0x644053476792d2 0x26ec59988b29007 0x28d40f988970d7e)) (q (w 0xeb40e786d5122e 0x24842b886390caa 0x21ec458801f00a6 0x20962b886390ca2) (w 0x195243cc0bf0891 0x15c431c88c7892e 0x1b40504917803e 0x2c6c2248b2693c7))) (q (q (w 0xeac01780090aae 0x28de2248634946b 0x8cc0e682c30012 0x15542ac867f0b66) (w 0x7cc16588b1146a 0x14c1de83cb078e 0x20940f78573122e 0x18e432885710c72)) (q (w 0x231c1de48258ae2 0x18e43af8824946b 0x1d0a412c01f0ae2 0x1da63b48a479062) (w 0x245c41281cf1555 0x293e22089aa904b 0x209453ccb310ca1 0x1942412c5710c72))))))) (q (q (q (q (q (q (w 0x15c431c8825160a 0x1bde27586f6904b 0x236a412c8251161 0x52254fc8a50dba) (w 0x2a341694aab8312 0x54c1788a36951b 0x1a940c48987141a 0x21e431a46a58812)) (q (w 0xc3c05e867110f3 0x5da187ca0d02e2 0x10143524a378312 0x195424b83bd0796) (w 0x15c402986390ebe 0x19cc00f85210ae6 0x62418746a5904a 0x125c1de83cb0812))) (q (q (w 0x1484029875f0caa 0x14c51a430f8596 0x18e4352830f080a 0x19cc00f85730ae2) (w 0x10f4243430f904a 0x28ae1648a2a8d4b 0xc5618a83130c69 0xc540ba830d15a1)) (q (w 0x45c08784491456 0x5041de83cb0812 0x18e43b08655092e 0x7c2b9857100a6) (w 0xc3c16588250ce6 0x14c2408a988283 0x19e20a0c30f0282 0x1f4a187c5a1064e)))) (q (q (q (w 0x13fc240c3c5128e 0x1d8603e89e289ff 0x90c1a5c3090695 0x251e052816702be) (w 0x251c04085b90aa9 0x19cc4ff87610756 0x112c36586c70596 0x19b405b494782f6)) (q (w 0x278e038800c816f 0x3e40b8814702a6 0x7e442082b314a2 0xeb40e7826706fe) (w 0x21024ffc05313fe 0x5dc07c811714ba 0x1024274894713fe 0xf1c1e5840507fa))) (q (q (w 0x14c1d681cf077a 0x10cc22586730a42 0x13a60c1817b1152 0x34494815302e1) (w 0x10141fe84090ec2 0x7c27481408ec3 0x13a641285710ae6 0x14c1de81910ec1)) (q (w 0x1e2c1c74947803e 0x1f8629887e10fc6 0x1304421828b082e 0x27fe45788250646) (w 0x27fa515c285071d 0x50436384e9128e 0x251e535847089d3 0x50436584e9112d))))) (q (q (q (q (w 0x18e43af889889d3 0x504365801f0ae2 0x14c4f549ff89d2 0x60c3b0884493d7) (w 0x1e0c5034a3582f6 0x3e459b88310ec2 0x2cfc1a6818902ee 0x1d7c45d83bd146a)) (q (w 0xc8c02983ad039e 0x7c2b8863913d6 0x27fc27481410d8e 0x28fc4af4761904a) (w 0x1d7c444811706fe 0x7c2ba85710c72 0x50627481410ec2 0x18e40a0875f1169))) (q (q (w 0x2a64274801f0ae2 0x15c431c88c700a6 0x7e20a0c87b003e 0x99c1b5839115ce) (w 0x27ec575439180a6 0x5dc08b84e98672 0x17a437081930722 0x101449086730a42)) (q (w 0xe4602983bd0812 0x10cc1c88a25153d 0x13a21c8c4c1075a 0x13a602989210326) (w 0xb7c195c3370655 0x226c27482bd03e6 0x50449085730722 0x14c48b801f0ae2)))) (q (q (q (w 0x72c1704391904a 0x5dc316892909d3 0x8cc13381890d7a 0xb044f140b7816e) (w 0x90c0fc82e10446 0x248405b822d048e 0x2b9c58082de816f 0x15d41c8876d016e)) (q (w 0xef420484051242 0x7c31c85710282 0x27ea05bc053122e 0xb7c15e81f90326) (w 0xce4029892115ce 0x5043af80b71132 0x2de00f86390ae2 0x18e42b8875f114d))) (q (q (w 0x27cc4454391803e 0x1edc22784331192 0x1564414839f103a 0x1b84306859d0cfa) (w 0xac431682db0d7a 0xb6e18c83850ce6 0x18364908b2905c1 0xeac51386c71595)) (q (w 0x7cc16d860d0012 0x73c118825f04ce 0x10241e5875f0ae6 0x2dc57283910982) (w 0xef41e3840507fa 0x50400f8921122e 0x15c42ba85210ce6 0x2de412863900a6)))))) (q (q (q (q (q (w 0x2b7416dc0bb0891 0x8cc18583070c6a 0x18e415e8a4b048e 0x2b9405b847f0ae6) (w 0x50449083bd0796 0x14c31c89170ebe 0x19cc00f85730ae2 0x17e200fca81104a)) (q (w 0x9dc05bc697131a 0x256c16a41418b8a 0xe344bd82ee8723 0x15c631c864e88ff) (w 0x19522b9c3e50aad 0xff429e460d893e 0x1db651882128ec3 0x22cc364801f1155))) (q (q (w 0x2c7c1c747b79502 0x245e21e8462904b 0x1282490c11705f1 0x184c34f497b876e) (w 0x18642b4469f8ad2 0xe5c14a832a93d7 0x153c16e49ff8736 0x18843138a078d16)) (q (w 0xd9a512c6570ca6 0x28c61cb839d0542 0xb724c9c4931325 0x914345862d0482) (w 0x28fe04680a6946b 0x17f2525c5bd0d2d 0x297634b898d931a 0x194a535c81d1069)))) (q (q (q (w 0x1b6c3284a818932 0x2a7e31c858f1533 0x18e42c5854b0af9 0x99412182ae9597) (w 0x264a568c39b072e 0x140424149938dbe 0x291c3df4ad58886 0x239c4a084508f7f)) (q (w 0x291e03088429283 0x1f1c2b787e30fe9 0x1fd62c586508f8f 0x2b7e196833d0465) (w 0x1e4a573c50f0d6d 0x256423847939042 0x18e43fa4aeb8ade 0x14402982fa8feb))) (q (q (w 0x2c9e20385e49603 0x2cce2e385c91321 0x15e259bc6190ad9 0x13dc4c84b3f8a96) (w 0xf542d0835906b6 0x17e434c869707ea 0x207440488350bfa 0x15bc3f687f11062)) (q (w 0xfd62de865b03ae 0x2b7a3f6c63d0ca9 0x2d0e1cd839d06d2 0x1f1e2de87c708d9) (w 0x1fc25a4c6130ad1 0x24fc4174a6b94d6 0x24fe32d8a5c905f 0xe5c1ce82a31261))))) (q (q (q (q (w 0x1fce40887f28547 0x151252ec5090a85 0x15442314b4b89ba 0x52c0108148969b) (w 0x18e42c58654969f 0x2d4e2c7865696a3 0x2d425aac0e705c9 0x97c1cd4b57893e)) (q (w 0xcdc195893116b3 0xe74150893096b7 0x2341384b5d872e 0xcac5ad8931052a) (w 0xb7a138cb5d066e 0x1b7c3fa4b5b8c5a 0x2cde59b847096bf 0x8ca5b0c4df0d19))) (q (q (w 0x55418b4b6386c6 0x1a9624786a4862f 0x2d96010802305c9 0x26ba5b3c5a70d15) (w 0x1242be49af84c2 0x118e077846296d3 0x1ad2543ca87089d 0x18c416e4b6b8c52)) (q (w 0x2dbe31882e096db 0x125b8c2650d69 0x2d6417b43838706 0xa244274b5986d2) (w 0x165432b4b7391b6 0xdde1be837696eb 0x2dde1a685bb0d69 0x1ad45bcc26b05ed)))) (q (q (q (w 0x2dee321866506fa 0xaf4471826705f5 0x2dfe4bc869c96fb 0xb825c0c64711c5) (w 0xd3417a416d82da 0x16f42fc4b83839e 0xa1c142884c970b 0x1e363c7878c970f)) (q (w 0xdec17a826902ed 0x2e2612f82f48f1f 0x181a156c2410559 0x1b7c4cb460796fa) (w 0x22bc144884296fb 0x2e362ca86509717 0x1a725c7c04f05ed 0x20743f84b9194d6))) (q (q (w 0xcfc19782328fe3 0x2e4e2a58576903b 0x2e261b48b890735 0x2a6a4a0c4331281) (w 0x2e5635d86b70bae 0x1964175834d0d6d 0x167c5374b978c2e 0x2e6e08b895e9733)) (q (w 0x2a6c11983790d6d 0x1ae431086ba973b 0x1aee31e88e28d73 0x2f2471c63b1529) (w 0x18f432840bd8626 0x2a5631d8b408627 0x2692477c0e711dd 0x18f449049a5824e))))))))) (q (q (q (q (q (q (q (q (w 0xd161a28a349243 0x2d7251ac64715b9 0x65c1384add832e 0xfd62c283f484e3) (w 0x12377c6ef0009 0x1bb400246e78dce 0x7637d801c800b 0x2ba020c7030081)) (q (w 0x1c4405746ed8e1e 0x1bee3a7822a815f 0x8aa381c7510455 0x1dd4182422b8eaa) (w 0x1c3e3d183c4860b 0xf12388c7a50789 0x1eac1e2474f8f52 0xf163d683c48ea3))) (q (q (w 0x15223aac7eb0a91 0x1fa42a447758fce 0x1e8e40b861e8a93 0x1bb230fc8190c3d) (w 0x209c05746ed9062 0xc164138304815f 0x723d1c8270f45 0x1f8c393401d9022)) (q (w 0x1bee40f86fa8e4f 0x1b9a387c81f0e1d 0x208438146e79042 0x1c4641087108e07) (w 0x1ce23bac8210ee9 0x206c39e47399036 0x1e5640d87948e7b 0x1fea3cec81b0f39)))) (q (q (q (w 0x20143cb47a59036 0x1640280048f2f 0x1d3a115c8050455 0x1f54384474f900a) (w 0x1c2e3ea870a8e13 0x1e62399c7d50e65 0x1f543cf47998faa 0x1ea63ea87ce8f3f)) (q (w 0x1d42377c7d50ddd 0x1e043bf47518faa 0x1d063c087408eff 0xbd239ac7810e69) (w 0x16641f04781946a 0xadc15a8a2087c3 0x1eae16c82d50362 0x15f23d6cb450f09))) (q (q (w 0x1f560f787cf8c8e 0x20ec3f1c77305d5 0x70416082e08fcf 0x1fae1bb89a08fd3) (w 0x239a3fdc4410019 0xa845b148059222 0x20461ce8397052a 0x207414a83690735)) (q (w 0x10d450f48179022 0x27422a4819886e 0x275416a481b827e 0x26a240fc9b112c2) (w 0x2086348868d048a 0x2882259c4b3157d 0x1ada413c1d303b2 0xa5411948318cca))))) (q (q (q (q (w 0x3ec55d42a18542 0x27561a683929353 0xf124e7c4ef139d 0xc5a51ac413082a) (w 0xa1c1c74abf857e 0x144c2218a569683 0x1ca44094a578cce 0x111409180c096bb)) (q (w 0x2d8e06f81530582 0x1c625cfc2a11081 0x2e860868719800a 0x2e8e3a887ff0b49) (w 0x13bc4e7894d0a59 0xaec17549cf8972 0x29925d3c0fb174b 0x12e42274ba98256))) (q (q (w 0x12e4277852c9757 0x190428d8830975b 0x2ec63208830975f 0x2ece1b583731129) (w 0x1b1428d83731761 0x1600287149763 0x118238ac1d70ad9 0xfa43464bb581ea)) (q (w 0x2ee60ea82ec976f 0x27a5ddc3730731 0x10542984bbd8102 0x26a607f89a8977f) (w 0xca25e0c4c10a61 0x8ac3be47778eee 0x1212181c30306be 0x197c33d435f8a32)))) (q (q (q (w 0x2f1632086bc9787 0x2f1e12a82570d31 0x1eba5ddc18d1775 0xb7a5e4c41b0e1e) (w 0xdfc4184bcb857a 0x2f3e12a82e8979b 0x2f0a11cc2390cf9 0x1406b4bd1863a)) (q (w 0x17c066813e800b 0xfe41fd856881af 0x190428d86b697a7 0x23725eac66506fe) (w 0xd341744bd78a36 0x1f3406384ca97b3 0x2f6e3d3874f1576 0x2f761a886630d35))) (q (q (w 0x1a5a5efc59d0d11 0x2f8627a852f07ee 0x325f1c3510715 0x1745834be5805e) (w 0x2f9e00b8210960f 0x2b606380ad08a1 0x85211cc23b0471 0x2f825f4c13f1246)) (q (w 0x4ac17f4beb8c26 0x2fbe331869897db 0x2f8a5f8c6c11291 0x9f43ab4be3863a) (w 0x7cc2bc4bf384ea 0x1df41b04bf58ba6 0x2f765ee899086c3 0x4fa5fbc435089d)))))) (q (q (q (q (q (w 0x2dfc1c64bf9962e 0x249458882ea96ff 0x16ec34b4b1191e6 0x2ff61d6848497f7) (w 0x23c210818b0141 0x2ffe334868a8143 0x8425fccbf90719 0x196c5484c019246)) (q (w 0x30163b987f69807 0x1d42603c3811729 0x1e9a604c4f509de 0x2eaa605c4f509de) (w 0x18bc2464bab886a 0x10f42488460981b 0x304628d88b2981f 0x1a72609c83b0d39))) (q (q (w 0x25a42964c158b76 0x306635f8974982f 0x306e10989230279 0x9c44ff826d0655) (w 0x14b2138c19715ba 0x18b41704c1d8982 0x30863ee852e983f 0x308e246862f0af9)) (q (w 0x210a612c33905c9 0x23cc1754c2784e2 0x2be41c74c298f06 0x2c4257cc3250b42) (w 0x9ac0fc4b1186aa 0x2c52615c57d0aee 0x1e0c1c64b158e46 0x11fa616c3551622)))) (q (q (q (w 0x258c2284c2f83ae 0x249434c4c318a5a 0x30d613685e29867 0x269a5dbcbb71831) (w 0x11140064c37896e 0x14b44a686969873 0x30ee32d8696929b 0x13862d684e11235)) (q (w 0x29614c808d0149 0x246e2eb83810d69 0x30f631b86c70c9d 0x14ba61fc4010bc9) (w 0x1e643ff4bd397a6 0xba23ffc5a30742 0xbb2620c35303ba 0x1bbc4d48c4383be))) (q (q (w 0x15a2622c757095a 0xfde5e983f707e6 0x15e25e9c5110905 0x1a4c3dbc5770f6e) (w 0xc8c33c4c478c6e 0x312e20383be9893 0x313631d84970ca5 0x122e2de865b0915)) (q (w 0x275a627c6d30ca5 0x190c5904c518d92 0x3156023800c98a7 0x315e24f863d189d) (w 0x17f262cc8390d39 0x47c0a44c5b901e 0x29a441c869898bb 0x318602483be98bf))))) (q (q (q (q (w 0x31425b4c04716d1 0x1b2c4eb4c63893e 0x319630a846e93af 0x319e296894b08dd) (w 0x1a2a634c11f090d 0x29044194c6b8b66 0x15d40fd4a418cb6 0x2c82636c05304d6)) (q (w 0x1b40a64c6f8d8a 0x31ce36a865298e3 0x122263ac06d13bd 0x52a63bc11f13a2) (w 0x2bfa62acb4f18aa 0xefa63cc28b082e 0x122463dc487080a 0x3263ec63b088a))) (q (q (w 0x4540a54c7f80da 0x1a72640c0670322 0x2bf42984c838b7a 0x1140a64c858bfa) (w 0x23ec33e4c878292 0x32260e382e491f7 0x322e2d581c70aad 0x18cc347855308c9)) (q (w 0x19422a9c2df0c5a 0x153c3454c8d8b1e 0x15dc00f8578991f 0x324e5348c589923) (w 0x2e3264ac54b0aad 0x1b40a34c978d8e 0x152c2aa4c9981ca 0xe7c2ce8c9b8b16)))) (q (q (q (w 0x23e457d867d193b 0x2de61368b78993f 0x484650c1270019 0x329607b84e89947) (w 0x2b2a653c43d0911 0x2e3c35d4ca983ee 0x2e325c7c2bd0c7a 0xa845584cab8da2)) (q (w 0x139449e4cad865a 0x2cc2964caf8682 0x162c2a58c908167 0x25642b44cb18c72) (w 0x24bc6554cb388e6 0x25642b6492f8b4e 0x2b766568adc92b3 0xe5c35c826515bd))) (q (q (w 0x32b6558818d06e6 0x13a265ac6371061 0xa841c94cb781e2 0x1b2c35b4cb9832e) (w 0x6ae0d588169977 0x1bca40bc34315dd 0x10e463346f381e2 0xe3a577c4bb09da)) (q (w 0x114211cc3250472 0x11c2253c4a5094e 0x152c31a4cbd8206 0x330615982d4997f) (w 0x1182661c6df0a7d 0x1a32662c45f005a 0x60409c4cc78682 0x13cc1aa89109993))))))) (q (q (q (q (q (q (w 0xe2455486989997 0x333636a899e9553 0x1ae2667c9b505a9 0x9bc0bb4cd18bae) (w 0x66429e4cd38d72 0x335e0e082e499ab 0x1ae23b0c5070ec1 0x5da66cc5d50a16)) (q (w 0x92c0e64cdb8806 0x337e1a0869099bb 0x1ae2670c50f0d71 0x1a2a2eac5d50a3a) (w 0x338e2d98665067e 0x1f22672c7390369 0xe0457347e38fc6 0x339e36986370cca))) (q (q (w 0x195a4ecc6d313b1 0x64c1cb4ce98b32 0x121c202848899d7 0x18ec248848699db) (w 0x2d863698b6099df 0x33c640a875d05a9 0x33ce0c88073028d 0x1f0265ac6bf1969)) (q (w 0x6240a64cf5903e 0x33e6365865099ef 0x145c6774cfb8c6e 0x33f6614838a8a2f) (w 0xa141c64cff8646 0x340e32d89769a03 0x341624f86df0cad 0x341e31b86c90c9d)))) (q (q (q (w 0x15c2684c2b30f45 0x162c3274d0b8b16 0x343e57882d69a1b 0x344636486370ca1) (w 0x344e2418051090d 0xee609483b90909 0x18ec21e84911a25 0x345e19188ec9a2b)) (q (w 0x195268cc63b118d 0x1b6c3274d1b8c76 0x155a68ec63b0926 0x1b246864d1f8b4e) (w 0x16d40e64d0d8c72 0x348e0c7853e9a43 0x193a692c629188d 0x1ada693c6250a9a))) (q (q (w 0x18dc61ac6b3186a 0x268e0eb89a29a53 0x2aca695c4f31a05 0x3a44d54d2d82fe) (w 0x18843158d129357 0x34c608a81469a5f 0x2ffa699c44108c1 0x93c2dc4bff8b4e)) (q (w 0x34de2a585589a6b 0x1ae2667cccf08a5 0x2a9a69cc3ff0802 0x63c29e4aa7864a) (w 0xd541754d3b89ba 0x34fe0818d3d8566 0x12d26a0c24d0b71 0x110c68944b5899e))))) (q (q (q (q (w 0x32fe31c8cbe9a87 0x17f26a2c5930ca9 0x203c2fd4d47850e 0x352e31b86549a93) (w 0xb92609c7731825 0x29641d58687005a 0x70454a85590aae 0x35364a7869c8d0f)) (q (w 0x353e21380830151 0x263a6a8c09d0275 0xc645b34d53868e 0x1844200860a9aab) (w 0x35662ec860a9aaf 0x356e2218513090d 0x33762ac8cdd0aa9 0x5226aec1ef043d))) (q (q (w 0x192417f4d5f8342 0x280e3218a029ac3 0x194a6b1c6bf0ca5 0x7bc17d4d65893a) (w 0x35a607782e09acf 0x1924023804918ed 0x35ae31e875e98ef 0x288a6b6c0e90291)) (q (w 0x36c1704d6f8b1e 0x9240e64d718382 0x35d622e85589ae7 0xbb26bbc3230715) (w 0xde455f4d799226 0x121c1dd8c38957f 0x3261cc645090a 0x2ac5104d7b81ca)))) (q (q (q (w 0xba462082ed069e 0x19242ca88c69afb 0x27cc2928a1c918f 0x28061aa865b1402) (w 0xb726bfc2650bc9 0x2c8a6c0c1c1057e 0xa3c4c24d83875e 0x174c149860a930b)) (q (w 0xbda6c2c69114c6 0x18fc2bb4d878c8e 0xf6c25283c49b13 0x1bd632386f49b17) (w 0x36361ac835b1321 0x7326c7c4990c9d 0x15541238d91805e 0x18a46cac5571b27))) (q (q (w 0x1b442d3898f0d12 0x36662a587d49b2f 0x13046cdc65b1299 0x32406883829b3b) (w 0x36862608afa9b3f 0xbaa629c37718a5 0x23c447981031226 0x93418382329b47)) (q (w 0x2f4a6d2c68d0d12 0x156a5e9c6410886 0x16346cc4da78b6a 0x41c5dc81b49b33) (w 0x1d5c25686ef0e72 0x36ae11f867c9b53 0x36b6137840d0bc5 0x26c41938dab05a5)))))) (q (q (q (q (q (w 0x18b45ac4dab91f2 0x36be1f983b496b3 0x36c61aa84f3088d 0x2fe26afc49f1abd) (w 0x24825fcc061050a 0x15442314db3869a 0x7cc59f44639ad2 0x25c64b8846e8aa3)) (q (w 0x52a59fc061027d 0x18cc1704c7798ee 0x36d62cc86509ad3 0x2c6a550caa108dd) (w 0x2e442b54db7838e 0x36e624b8b509723 0xd546ddca1b0d31 0x36fe2cc86549b7b))) (q (q (w 0x31426e0c63b092e 0x13ac5254dc38926 0x196c27986969b8b 0x2476260891c9b8f) (w 0x155c2ac83e51451 0x372e20383bc9b93 0x1ac0a34dcd8af2 0x7c41de4dcf8236)) (q (w 0x374e2e78c469ba3 0x344267cc59919f1 0x12fc5df4dd58b32 0x375e31e8db4977f) (w 0x1a326ecc4a10fd9 0x326a6edc31909ca 0xa4451f4ddd88b6 0x377e1ff8544947f)))) (q (q (q (w 0x15426f0c3d30995 0xb0c18b45518c8e 0x32363638c8c862f 0x374a6f1c39f1935) (w 0x16543274dd38b1e 0x196c416867a9bcb 0x37a626084b29bcf 0x1a226f5c0710299)) (q (w 0x139c5854ded89ce 0x18a434885570aaa 0x9cc4f04def96ce 0x37ce1a08b669be3) (w 0x33ba69ac3ed1a69 0x1b146714cef887a 0x338e31b8d628d8b 0x3242646c63f1919))) (q (q (w 0x10f428b4c918c72 0x32ee31b8cba8a2f 0x31f2497c6d1125d 0x19945db4c7d8016) (w 0x6ae36c81aa976f 0x2be25fcc17d17f1 0x16643434af98506 0x358e2c88d848d0f)) (q (w 0x10b621783c70859 0x10be2bd86230afd 0x35c22bdc637192d 0x1afc5db457f8582) (w 0x325e2ca8d96976f 0x35c625c84bf0789 0x215a6a9c4df1aa5 0x1d5440a4d85948e))))) (q (q (q (q (w 0x365e3618a18902b 0xb62152c2a50c21 0x40c4a049b5936a 0x199c26a89a69beb) (w 0x37de2cd8a22934f 0x37be36885a71bdd 0x118a6fcc3e50d21 0x127432986250c4e)) (q (w 0x23cc4788d7888c7 0x1fa607187e89bf7 0x155c585c3e31615 0x169c49785551bfb) (w 0x38062cd83129bff 0x239a5e6c6431799 0x86a486c139121a 0x28ec2b54e038b32))) (q (q (w 0x381607e846e9477 0x381e03581ed043d 0x1c4638887d309f9 0x1f4e1e284bd089d) (w 0xbb2704c3830dc6 0x113a705c1050576 0x23e44b084c515b2 0x1b9438980d295b3)) (q (w 0x383639b81b681a7 0x522638c0eb18e1 0x10ba707c11301b6 0x1a8431a4e118bba) (w 0x43c00646a78d4e 0x385620b88ae9c27 0x280615983231401 0x28626efcddf0a7d)))) (q (q (q (w 0x252c4734e178d7e 0x34a4a5c4c10a56 0x34e0818105020e 0x386621184dd0a81) (w 0x2e8a70dc37315cd 0x8ee2fb85fd0476 0xe224a7c94f1495 0xd541598c299852)) (q (w 0xba401d810a9c3b 0x14c242410b85d6 0x1242424e1f809e 0x263434e4045808a) (w 0x198427b8696931b 0x5c60cc81709c43 0x2642711c7a10769 0x23aa712c4f709f2))) (q (q (w 0x107c1e64e27856a 0x2f32715c4251c53 0x16cc3444e2d8d86 0x18be31784649c5f) (w 0x38c629783d30a59 0x38ce31d86d10c9d 0x216a71ac5990fd9 0x88271bc491093a)) (q (w 0x216271cc06b03da 0x234a45ac8b5092e 0x380271dc5c30b8e 0x1cfc0f14e3d8da2) (w 0x1d3c3e64e3f8dde 0xb4a6f0cde11c83 0xa044c84e4392da 0x38dc45a42819792)))))))) (q (q (q (q (q (q (q (w 0x38de48182fa916b 0x15e2722c0cf151d 0x391e2a581ef0b1a 0x194382c6e50e09) (w 0x1cee377873a9c93 0x82c0098e4b836a 0x1cc0a5420b8e8e 0x18dc44a4e4d833a)) (q (w 0x385a727c3130ca2 0x124c6274e518c6e 0x13b425c8c30989f 0x18dc31c88d69ca7) (w 0x395e081890c9cab 0xe2c1c7834f17e5 0x396e30d856a9cb3 0x1dcc72ec9cd05da))) (q (q (w 0x398636283669cbf 0x17241ad8dbb14bd 0xf8c6fc4dbb83ba 0x884011821a9bf3) (w 0x93c12681669cc7 0x1c3c3e584c69ccb 0x30e41df8484898f 0xb5400b8e4a8e1f)) (q (w 0x7242ae47cb85a6 0x1c5e37387169c97 0x15f2115c22b06c1 0xd8632281f10776) (w 0x399e27884ed0f4d 0xbe4734c1e714e5 0x1faa735c63d05ea 0x13a2734c2f51cd2)))) (q (q (q (w 0x191c6b34e6d81d6 0xacc08182ea9acf 0x39c63238e469cdf 0x15e2739c0490779) (w 0x1e741da4e758b12 0xef42c04e778f4e 0x39e60eb8a5e8b03 0x241a73dc3ab0ab9)) (q (w 0x1ca409d4e7d8cb6 0x2ff65fe856e9cff 0x1ad2740c5a11321 0x40c6fd4e838c7e) (w 0x3a1e08184729d0b 0x388a744c0610425 0xeb456b4e238706 0xb41d54ad785fe))) (q (q (w 0xbb430e8cbc9d17 0x155c6c885549d1b 0x3a4607281469d1f 0x28da637c63f18dd) (w 0x28da749c051009a 0x34a74ac04f0096 0x30b2069c44f0032 0x30b627981810206)) (q (w 0x3a5e2798ccb08e5 0x121a74cc4930779 0xc843ac49d193a2 0x25b41c44e9b8636) (w 0x171c6cf8d8a92db 0xb5433c8a7d03be 0x23e452f869912ee 0x1e1447989251362))))) (q (q (q (q (w 0xd5415983890f06 0x1eea74ec3230cb6 0x1c140314e9f8982 0xecc0838b368e0b) (w 0x3a860c0838c966f 0x3a8e32e84bd0ced 0x3a96321837f15cd 0x1c5a753c62705b9)) (q (w 0x14c1df4ea98192 0x3ab62e089909d57 0x39ba757c2d1071d 0x1f9c34e49e593ca) (w 0x40c1aa8ccb1226 0x82c09f4eb189e6 0xbac05587ca8417 0x77c1598e7905aa))) (q (q (w 0x196c1918a77154e 0x23e441d8af10ee6 0x3ace1aa8e7d1066 0x3a5c48985671439) (w 0xd5475884f31996 0x305c1c74e978206 0x244448987e6982f 0xd540818d030fcf)) (q (w 0x244e50a8a4a9223 0x1ad275ac0670295 0x25e41c44eb786e6 0x1341df4eb99cfa) (w 0x31160628c449d77 0xb5275ec9a90959 0x13cc7434ebf8632 0x3b0615a82d29d0f)))) (q (q (q (w 0x1a5a761c2b905d1 0x2fda762c4f50b8e 0x1bec3fe4ec7897a 0xb1409086f89d93) (w 0x26a409c44418882 0x3b2e1a88bee8df3 0x28d25d0c0ad1741 0x75455d4ecd8eb2)) (q (w 0xa1c1c44ecf895a 0x14bc25d8a349da3 0x4041c14ed38a5a 0xc7c33c4ed581fa) (w 0x264276bc9910cbe 0x196c5254ed98826 0x3b7651a852e9db7 0x13226bbc1811aed))) (q (q (w 0xf5c76fc74f0f9a 0xe401b8e8c9dc3 0x4ac3524e8d8206 0xd443ab46a58c92) (w 0x10cc56c4ee386ae 0x3b9600483aa95b3 0x2a12773c1b11201 0x73c2b74ee981e6)) (q (w 0x3bb61a98da89dd7 0x292c777c6130ad5 0x1c47484ef18b7a 0x3bce0838aba9d23) (w 0x2cda672cce50959 0x8041694b3783be 0x1dcc578838914be 0x1c6408542018f1a)))))) (q (q (q (q (q (w 0x1c6601283aa8217 0x34026b6c19f1ad9 0x34455d4d018306 0x174080813a9deb) (w 0xe401f82129def 0x143c7164ef9876a 0x3bee371844e9c5b 0x3b541c183b308e1)) (q (w 0x2fde2528bf69dfb 0x1f4e3cd83a10fa5 0x1a5a77fc0610429 0x3c0e3478f018cb2) (w 0x1a6236bc6d71aa5 0x543714d5386aa 0xfe400a8a6e9e0b 0x5ba783c4710276))) (q (q (w 0x129c7834f0982aa 0x114422983d711ce 0x159c34e4f078866 0x196c56c83c49e17) (w 0x252786c4f709f2 0x1dfc1ae4f0f870e 0x17741c08b208eff 0x38b44594f118c7e)) (q (w 0x28e43714e2d910e 0xe7251ccf0503ae 0x264236cc33b0db2 0x422789c3af03a6) (w 0x35c4537871d0006 0x320a084c4b907ae 0x15f238ecef11706 0xda41194b8383ee)))) (q (q (q (w 0x3c5617c836386c6 0xb625f3c01117cd 0x3aa278bc1af0642 0x6bc4804ea981a2) (w 0xfcc29749018566 0x173c2a58d889e33 0x1e5c1d04d898b12 0x1e5e1eb84c90f9a)) (q (w 0x16923e6c3411109 0x12f43d34f1b87b6 0x137c4554f1d898a 0x3b0618f8ec09e3f) (w 0x3c8601e80ab0e2d 0x1b8a2b3c5670bed 0x3c8e228845307ae 0x221a440cdf31101))) (q (q (w 0x103435e4df3979a 0x9c6b94f2582ee 0x35ce02b8212804f 0x3c9e1cb8b891039) (w 0xbac0eb86951029 0x1294264469585da 0x152c2e78e748993 0x75c2b748158c7e)) (q (w 0x18fc2ee8d968adf 0x39d62c485549b2f 0x7325d2c1051749 0xa1c2ff4f298b66) (w 0x39d62a58e749e57 0x21720dbc23f036d 0xbd2796c1930336 0xd4c3ab4f2f824e))))) (q (q (q (q (w 0x1dde37d87769e63 0xd9a799c18d1141 0xd9c1cb4337866e 0xe7414d83669e6b) (w 0x16ac2ab4f37872e 0x1f2a79cc597037a 0xdfc7344f3b9b56 0xf041e184fc9cd3)) (q (w 0x24c44c2839289fb 0x3cfe4c2839a9e7b 0xe046684f4186ce 0x3d0e1c0823299a3) (w 0x214a7a2c5b312e9 0x3d2643b8f47819e 0x19f27a5c07d0061 0xe42384f4d8646))) (q (q (w 0x3d3e30b82d28073 0x34da7a8c0731085 0x8dc1c44f538b1a 0x1d5a7aac2d30f96) (w 0x21fa7abc31b0642 0x13f27acc85d019e 0x3d3c33d44fd8fae 0x334e1c08cd28faf)) (q (w 0x1bf27a7ca631291 0x7047a94f5b8382 0x130426287109ea7 0xcf47a04f5d894a) (w 0xcb63678f37065a 0x3d3a19ec08d013d 0x16409e4f378d86 0xa4c14f823280b3)))) (q (q (q (w 0x3d3e0aa82329e83 0x298c0b381610102 0x3d866d68a369ebf 0x8ca196c18f0659) (w 0x205c1bac37b06ea 0x3d9600d8f229ec7 0x3d9e28a851d0799 0x2aca37ec1b90df9)) (q (w 0x28b43464f698306 0x114c7b282d69ed7 0x3dbe1628d669edb 0x17f27b2cf6505b1) (w 0xfcc1e24f718b82 0x14bc5d68e311daa 0xfce2798131019a 0x58479ec1551e79))) (q (q (w 0x3dce058800c82c3 0xe4c1f582a70109 0x3cf4498816102ba 0x5860f68f2e810b) (w 0x24c21f5c06b1a61 0x33ac1ce8d318536 0x31c066838299d7 0x3dd61f5800c9e7b)) (q (w 0x3b7a69bc1c11a6d 0x19861d78a4b0cc2 0x191c6cc8b271c8d 0x8fe11f82d29c8f) (w 0x3b7e1ba8ac70465 0xe827bbc5c50bf1 0x1c0c3bd4f798036 0x3dee035800c8ef7))))))) (q (q (q (q (q (q (w 0x6d20f0c25903c1 0xa3c56f4f7d847a 0x18f408b86069eff 0x164c6e6857c9f03) (w 0x3e0e59385789b9b 0x36fa7c2c37d1b49 0xc27c3c4690942 0x3e1a7c4c55d1a6a)) (q (w 0x17f27c3c63d0896 0x9b45934f8b95fa 0xfcc2364f8d85ea 0x10cc534896711ce) (w 0x3e3e2508c7287e7 0xdec1ba8ad30df9 0xaf456981e705ee 0x1bf643d8f5b0c7a))) (q (q (w 0x3bc24a4c6bf1291 0x1f1453487f31072 0x373e0c48dce9f23 0x8cc14f8e730441) (w 0x1f541368b27080e 0x18c417a85931206 0x3e4e31e82fb0586 0x29fa7cac2351321)) (q (w 0x6f458d4f978b26 0x6fc4ce80849f33 0x174c2bc40858672 0x8cc54d8abe933b) (w 0x114c04e8904957f 0xa4c111409d8866 0x25664ac8cbc9f37 0x3e76119829d014d)))) (q (q (q (w 0x3e7e2798ccb11cd 0x25843938a691e0d 0x2d227d0c76b0ee2 0xd1c5aa4b498b7a) (w 0x3e8e2d9823296ab 0x28b46c08b6d1639 0x2c7610f822304be 0x166c6c0c6db0cad)) (q (w 0x3e6e2cd8f9a9f4b 0x3e9e2c985dd188d 0x88a7bdc0711ef5 0x2bcc2ab4fa98c9a) (w 0x39c56982e49f57 0x88c10f825f1f5b 0x16640e0857f1ef6 0x3ec63c688129f5f))) (q (q (w 0x3ece34c85bb0af1 0x2c727dac3b30705 0x15fc7bd8b1d8382 0x2a662cd8a988aff) (w 0x388a5e3cbc71eed 0x39fc3e44f77807e 0x166c36886569cff 0x351631c8d449f6f)) (q (w 0x3e5c1f08af50aad 0x7042cc854b1a6e 0xf9454c85b895eb 0x15642ab8627049a) (w 0x16645b782e105ca 0xb45794d378382 0x4ea579c5590aae 0x9cc7014fb980ae))))) (q (q (q (q (w 0x3e841778eb9039e 0x22c445983550206 0x22bc44b888710ae 0x194418c86df115a) (w 0x2bcc3118b6d1532 0x16646ea8d370186 0x2a662258af50382 0x188c3138af305c1)) (q (w 0x12843698a9895eb 0x70457a86550ca2 0x1bf4234844b0b32 0x6e411946fd9f5e) (w 0x2b4c16f82e5057e 0x380e746813c9533 0x13c420983af14d9 0x3eee2608af69f5f))) (q (q (w 0x3ef644f86cb11ad 0xf32740c59f1d01 0x21ea26ec4cf09ba 0xdcc65d46fd8dfa) (w 0x3efe24f8ce89977 0x4c6a84fc18da6 0x2c5409e4d5188a6 0x17862f086bc9f87)) (q (w 0x348a7e2c3ab144d 0x301c5ce4fc789be 0x1fcc41c869e980f 0x171c23687c514d2) (w 0x3e9234fc3af09f2 0x2bd43284fc9893e 0x15e27e5c5990382 0xafc1194dd19ba2)))) (q (q (q (w 0x3f3e5168b669f9b 0x234444e84a113ad 0xe5c2d989309fa3 0x256c7374fd38d16) (w 0x22444adc35511da 0x3dea7eac8db10c2 0x127c0a58d5f01b2 0x16ec2174d5f8342)) (q (w 0x3f5e0f78f929ef7 0x32ce27c83af1965 0x389a7ecced50789 0x9ec41d899115e2) (w 0x3ae473e869f046a 0xc8c219834d06ea 0x3f6e3dd84bd098a 0x3f760818fa11cdd))) (q (q (w 0x36b60bb8dad0d79 0x3bb279dc9b11e75 0x36ac17582d317a2 0x1f043b98af111f2) (w 0x3bb615983230f92 0x3d563c68af11ea9 0x367a406c9531019 0x1d4416a8549166e)) (q (w 0x1e8c56c87f314d2 0x13e427b89b11e1a 0x20143b5876f0ee2 0x10cc32d835505d6) (w 0x3c1a2a4c2b30646 0x1d944788727138a 0x254e47687a38eba 0x152c59bc1ef1b99)))))) (q (q (q (q (q (w 0x24ec3f64dcd8c7a 0x3ed45754f078b32 0xbdc65981cf078a 0xb54158861b056e) (w 0x22b42de8fdb0f46 0x49c0068dcd001e 0xc8c23488af0242 0x33c31e843301f2)) (q (w 0x1bf43dd84bd098a 0x221a575c5211e0e 0x3e437e8aeb0a92 0x36640288dcc95d7) (w 0x2bae57588b29b9b 0x16742298ab51891 0x2ad62ac8557073e 0x4c40f87210275))) (q (q (w 0x29bc67a4f078036 0x32cc1e28f071dfa 0x2ad42a5888f0b7a 0xb6430d82b7035a) (w 0x1e8c26284bd05aa 0x32ce4298f490f76 0x2ad267ac3751cd5 0x3f6c0de82f90c62)) (q (w 0x33c32d84331dbe 0x391c456878f0dfa 0x18f4457893b0f1e 0x14d445985990fda) (w 0x1b2429087ed0a72 0x22b23c7c5990db6 0x2d4444388af1d66 0x32ca55ac6fd093e)))) (q (q (q (w 0xc8c16584330a92 0x1d5430f4cb38cb6 0x3acc0838f551b3e 0x3247a482b306aa) (w 0x196c19182cb0866 0x20ec3c28aa88c3f 0xb547aa89b1105a 0xacc1aa8107020a)) (q (w 0x221c3aac65b0646 0x2ad47ea8cb30c3e 0x1bf4191859903fe 0x254e08189529553) (w 0x357c4328ab5819e 0x2bac3c78aa9112a 0x1b6c36486fd0646 0xfe47bb478f9162))) (q (q (w 0x10cc23888e705da 0x29f453388e69553 0x22b2575c4c109e6 0xacc5544cb38b26) (w 0x20a47548abc9553 0x10cc3e18a7d007a 0x240a3e1c4c10646 0x7bc6b382f50d56)) (q (w 0x31e60c18c78957b 0x38540c1828b0fc1 0x357e58481388fc3 0x2baa783c3f91eb9) (w 0x2af23e1c3230f86 0x45c2504abd8b26 0x16643f684690896 0x166449c87ec9e1b))))) (q (q (q (q (w 0x1fb4234844b0942 0x3a427a4c78f0b32 0x1c45144f5d8312 0x15642ab800d07ca) (w 0x28a67038631058a 0x15ec73481bd12be 0x1e3c78685991166 0x3d2474f82e70f86)) (q (w 0x11a422584a10dfa 0x39a63c785990fda 0x22aa786c7a305a9 0x32c40fe4f498f1e) (w 0x88c10f8f9b0c0a 0x43c00680710386 0x16641c286e1022a 0x3dde12f81fc8c0b))) (q (q (w 0x24a27cdc223043e 0x4547cd8fb58386 0x152c7da8dc89fab 0x1b1c32a81431faa) (w 0x16643c786050c6e 0x159a0a1cf491cd2 0x28d41e282ed0b3e 0x3cec6cf876b1016)) (q (w 0xacc26081ff0766 0x3d322b3c6fd0192 0x1dac47c8da11732 0x12cc06880c91552) (w 0x13b427884c10646 0x13c4276856711ce 0x344776847111ce 0x1b1c25988610192)))) (q (q (q (w 0x2bac0a1885310ca 0x130473483230866 0x3e437e8f491d3e 0x159e3e188948287) (w 0xec302cf551075 0x28047cf83551a56 0xc8c25980c90566 0x159c459878f8982)) (q (w 0x210a3e1ce9f03fe 0x30c67988af0fc2 0x130437e83230966 0x215c37e87c30d8e) (w 0x39a47a48e9f0286 0x29ba0a1c8b10dfa 0x2b7c1c947c38036 0x1f8667a89bf0536))) (q (q (w 0x37224dfc36b0326 0x16346ae4aa98a96 0x104413985fc95d7 0x37262e189909abb) (w 0x39a626284bd1321 0x22ac0a186df112d 0x6d400d8d509ddb 0x1f826a8c6fb0e6e)) (q (w 0xc644ea47e186d6 0xbb412c830293ab 0x3b242d14f3b9cde 0x3b260a188968b47) (w 0x2aa60e18aa91f35 0x1b744308117137d 0x3d2608b8856937f 0x1b2c7aac4f31165)))))))))) (q (q (q (q (q (q (w 0x3d467a881469f37 0x3f5c32d8a4b10bd 0x105c41c8f5110ca 0x252c0618a6902f6) (w 0x3e6c4a088e718ce 0x1304365843308d2 0x1c47d48b4e9f6b 0xb141c9800d048e)) (q (w 0x33d417c81930536 0x13cc5d98865134a 0x269631e82e70d96 0xe4c12385991451) (w 0x64c73582f90536 0x28a631e86dd06d6 0x196c6e385eb1511 0x3b22735c4c10866))) (q (q (w 0x3447044a299452 0x258456c84510192 0x244c1d78833007a 0x3f5c32d885f1496) (w 0x3ed44d28a2910ca 0x10cc23489bf1e92 0x130476486cb0dfa 0x166455449a59dda)) (q (w 0x454087800d00e2 0x6143998756937f 0xd643e084171b56 0x239c633894b06b6) (w 0xacc2798733900a 0x3e44df885310ca 0x22bc26081430866 0x3b2436586dd134a)))) (q (q (q (w 0x3d42514c6fd1dda 0x252c061817b082e 0x1304219894118ce 0x167c4b08efa9297) (w 0x23f629588fd0fb6 0x30c0688f511c2a 0x39ac2954aa98982 0x1ecc4b089250fb6)) (q (w 0x39ae260843308a2 0x64c44381071551 0x196c73580c90866 0x3e6c459894b9296) (w 0x3b2436e86cb0dfa 0x10cc3994aa99dda 0x1cce15984f30982 0x2a4c6ce85bd1b5d))) (q (q (w 0x13042198417030a 0x1e8439788fd09e6 0x1ccc0838d9f0dce 0x13cc73580c901a2) (w 0x2aa442988650cb6 0x13044d288af1452 0x3bb40a186fd0866 0x22c476486dd0d96)) (q (w 0x40c3f08890830b 0x13cc4a08f3301f2 0x1cbe06784c111b6 0x14c23f0c4f31cd5) (w 0x376247ec17f082e 0x275447649a58b32 0x65c4d288951cde 0x1f8447e884f054e))))) (q (q (q (q (w 0x1dcc57887db0e5e 0x130422887bd12c2 0x148421984690896 0x61445880cf025e) (w 0x1bf476486cb0dba 0x1c720a1ceed0286 0x1f1453487f31072 0x1cbe21183aa830b)) (q (w 0x34aa4d2c379158d 0x14aa493ca7d124e 0x15124b1c45112c6 0xc6447649d58846) (w 0x49c31e8b369453 0x2b1e0a18e009553 0x221c59bc1030a91 0x3f2437e8857112e))) (q (q (w 0xc8c4a94daf958e 0x229444a8953819e 0x1bf45638daf10ca 0x3f2442b4ac79f92) (w 0x239c78384509b5f 0x1d9447889c5197a 0x40c4768e6b8eba 0x1a4c2198323110e)) (q (w 0x50c37e80cf1c02 0xc9c7d08f3a9d93 0x22141598103156a 0x38046d780cf1d92) (w 0x2b1c34981430dfa 0x164c32b4ac79162 0x3b260a18dd69b5f 0x1522776c1431f7d)))) (q (q (q (w 0x218443288530c3e 0x152230fc6fd03fe 0x2194429861f0eaa 0x1bf40ff8eed10c2) (w 0x166449d864e8a93 0x152431b85210286 0x15247df88548a93 0x152656381431d92)) (q (w 0x50c2a48fbf10c5 0x187e2878d228a93 0x221a3aac15702bd 0x2b1e37e8323156a) (w 0x348e08184331cd5 0x39bc17682591aa1 0x3e8418f83271312 0xacc0818ab50f46))) (q (q (w 0x10cc7648ac7110a 0x1bf42a480cf03fe 0x1f441eb84c8910b 0x1d6457b809d1cae) (w 0x3e847378353070e 0x40c55a83210636 0x22144518dd71126 0x10cc2908549019e)) (q (w 0x36d204ec1430dfa 0x15262b384c98c6e 0x1e3c264c4c91165 0x1bf40a188ab0a92) (w 0x348c476454983fe 0x33c74f888d166e 0x27437e83230a92 0x27645888971d92)))))) (w 0x50c04e82a91561 0x553 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,3099287203109908037636),(14,128450877253388956818538501),(15,127006949040225),(19,98967322140813),(28,12617964804666367746055),(32,125730867955240634914242567),(34,999917878961578119),(44,10330320810210796642311),(60,945853788350218387),(66,869294245227528340),(74,1720444882952634419),(78,9298023797193781731413),(80,1085481319381696648),(82,8892267488468502978700),(86,12544200348019135275027),(87,126033542186047456325828627),(89,38387896215219308503482400),(91,314473646385444452012183502896),(94,100067639189659),(105,6896247072506069346548771553730581),(107,10330559509787811454981),(132,1967624014094070781518445977722886),(133,6287759921559154487898967522721796),(160,314473646385435442613234032681),(161,9482761453908519477333),(172,8117414171976418877580),(173,628940642424331266672850813070),(176,104465886945415),(177,990895284665188492),(182,99517749108884),(184,8302034716959037333646),(194,849282180840613479260470698078),(213,1139534413736370321),(219,1315111018065862660),(223,103366241099909),(226,12148121733),(240,10846969271807239315462),(256,1072075721353374567144484126761),(261,3434695890948789961608119174969504589171277830),(267,1878051627853299732),(277,4648863265240792809516),(284,114859759342597481028755488),(285,7464233777429770646554098381996108),(287,11363685274753373192237),(312,140750441848977),(320,2271852729299684337512623165022254),(336,106115355779217),(337,1153054008711544992),(338,77380144848956864553394321),(340,9298244473575522885717),(342,8855301943827497287845),(365,981902380739747991),(378,104465886920854),(382,2892073),(385,4648867771589669011500),(386,126035017979635242799349786),(391,14020088513050473570349),(393,17181769911),(394,1108009767241474203),(395,1126004373065261239),(405,106115557138606),(406,140202833617065),(411,1148524020670898357),(414,6494042131851214160008),(418,1153060604975915181),(421,9298023808193998979227),(431,972895730905170070),(432,8560329705974398263431),(433,106115691372716),(435,140200686117036),(440,1720444882952806462),(442,12819292332),(443,140200551833772),(449,224851335888900),(456,1400652473018236948),(476,999917878962151559),(482,224306412503116),(496,9482761485249768923272),(501,761196308224704647),(505,1062190940680720776838831611925),(506,2576175538829538314154138227048489),(507,886471457437845056170932953120),(534,131956429430928),(535,1071984270166769830),(544,14295687315),(547,115465033918152339079282710),(561,1153049612007153817),(575,19647332212727234408218646),(576,192970331111500),(578,999917878962077846),(581,314474553079800153585719410768),(595,1531276106215890964),(598,217707194990636),(599,9371954918370892693659),(601,4612100396326377136148),(602,9224385468831423414426),(611,3542193746401240399948),(612,17181253758),(616,1139532216055480524),(622,15101305038),(624,9445881522748665798861),(628,99517748904069),(638,1837537923642941517),(639,4649007398023202455628),(651,1148536116775346326),(680,1071984270166646959),(681,76472675617387814373859476),(695,108202919607636518030991401),(696,140753059504344),(697,1044959372122824868),(701,2089201),(703,1139538261221646489),(704,609138438938087858917432672390),(721,4132561606655657492524),(741,33854018585810625662386222),(746,1153061708514320574),(752,77078245480477032680243375),(759,106389641590200916993515552),(770,7768323829144260923841402208665606),(771,1107986125795016852),(774,135255501316249),(783,1153061707440685272),(791,1022438075987951764),(816,519972560664925654146586429932761724321863),(832,11400659830442998251558),(835,9482765988851678093481),(842,68629671273075783077151244293436153878),(847,38387232159450403762200638),(849,3121463),(850,1013431976379195575),(851,9482775003198496850098),(860,1153061708313116862),(861,104465887043734),(866,140204712665261),(875,139104395993269),(876,9335065917328211706016),(881,342311506039324676),(882,213856219611140),(883,216055242866692),(884,9371909852130196578344),(885,1396146124611698710),(886,124824616366432827151122451),(887,222652312633348),(888,3318039),(889,12147925126),(890,9224412492627606724791),(891,855771899660853271),(892,119996218021148796307800068),(893,213858904293420),(894,92914571714612),(895,11843318661460032880688),(896,9224480046622218576019),(897,216057927548972),(898,885524789128048197636),(900,3318025),(901,3318029),(903,67103352950438941372235908),(904,4649011904371877331020),(906,108202698242201285109932073),(907,1992356458997280194564),(908,116561924366473),(909,1855536379099480096),(910,7748766888976957276835357435682910),(913,3449113),(915,3514649),(916,3547417),(917,3186971),(918,3219739),(919,8892344070006422151300),(921,172884213875423350627441355611356409298966),(922,3350817),(924,3252517),(925,161079661477892),(926,3252519),(928,3350823),(931,11363577184513824161817),(932,3481897),(934,3547433),(935,220458121805900),(936,222657145061452),(937,117656267792479),(938,990912325283381388),(939,222105241501740),(940,224854020571180),(943,135255501217945),(944,68010194893611054185111712),(947,1445708812874547232),(948,2548009),(950,13614165527149926465544),(953,3547447),(954,26374619235),(955,2361457992901419450412),(957,2361467000100808409132),(959,15089724917309073965102),(960,1040435979809554582),(966,3547457),(969,3219781),(970,3252549),(971,4575224926977527422980),(972,3318085),(974,3252551),(975,3318087),(977,11400479697451006214164),(978,3252585),(979,217709342736460),(980,3318109),(981,762589200042650530363560067078),(982,11843372695856515293204),(986,2810165),(987,9076870068535266394238),(989,4612100396326712680473),(991,2810153),(993,405366852517666853),(995,2576145825548512402429170057527334),(997,762589200042668544762002423814),(998,1139514621787897910),(999,8560329705973257527462),(1001,1010261835363606417278461640708),(1002,8560329705973257527465),(1003,114859316620739711664037924),(1006,2892057),(1008,38388006967742993730805780),(1009,1544768760739938326),(1011,115759333124481663594061846),(1012,117110136447123),(1013,1148518522240204950),(1014,15571026103),(1016,3449191),(1017,3481959),(1018,2097383),(1021,117112149426308),(1023,4132561606656395673604),(1025,7674638252319962153096),(1026,38386863152510234679238678),(1030,3023157),(1031,3481969),(1032,9445602263833748177041),(1034,140203907670182),(1035,12282405037),(1036,3136320334185749331972),(1037,27808430103891370167140360),(1038,139101174472878),(1039,15384967400829514850324),(1040,9445872497403912134830),(1042,19647258394216945212899348),(1043,31131979875570177766735876),(1047,3137877),(1048,9445881522749001416894),(1084,619044376919506660841263349915),(1086,84122639433780),(1088,77380587633843586009530420),(1114,119302783664152),(1123,132505581052057),(1135,12618036870511105556559),(1136,309514329740841444447195701270),(1137,140753059373269),(1138,1720444885033271358),(1139,1540282755446382614),(1140,28412966809682178847457288),(1141,11363577188362316300313),(1142,11363577188362450542617),(1143,106115020243097),(1144,3383639),(1145,3383607),(1146,2547993),(1147,25691961310803128658108438),(1148,3416445),(1149,37782916796576829731733536),(1150,12987016787981905371153),(1151,972894631594008597),(1152,51510160846302823079829717666335080452),(1153,1071984270166614182),(1154,10330568524683647590420),(1155,14093884496544566927422),(1156,1153060609606951132),(1157,1153060609002799323),(1158,28412966877236173258014740),(1159,1265563178176757782),(1160,38388006882169101775986713),(1161,314473646385412919117069566022),(1162,117107988676740),(1163,972895731307806868),(1164,77380587570808037050065044),(1165,9445881521099734130863),(1166,12544348973408069525524),(1167,1148536666665402521),(1168,104465887019161),(1169,2433305),(1170,3383679),(1171,314474552489432276284576596023),(1172,10268893316),(1173,140204713017564),(1174,141295566454848),(1175,16980517084),(1176,12953575596),(1177,972883632652992648),(1178,14563876948),(1179,14563311640),(1180,14563876960),(1181,14563409944),(1182,1148557007965921468),(1183,314474553079809160784370073648),(1184,3468402264857574031380),(1185,3121473),(1186,141295700901952),(1187,1400667318371532822),(1188,140204712886460),(1189,179606952588319523976172979775140001264380969663242293),(1190,38387896273767753061204000),(1191,314473646385412920766806753312),(1192,1148557009711071448),(1193,37782141979267693317365785),(1194,7969682573058013659200),(1195,9445881521099733917889),(1196,2109625644049759195788039638269977),(1197,314463067251302467504370524185),(1198,140200014823574),(1199,140200014921878),(1200,3416405),(1201,29319919527918515348176916),(1202,29319919527919614859722784),(1203,3514721),(1204,2892097),(1205,1445708813008764960),(1206,1391648023146627120),(1207,3449173),(1208,115465033918161135642271766),(1209,1927609368179343420),(1210,1153061709319864508),(1211,14093884496543291547703),(1212,3137857),(1213,69823731201487537983512728),(1214,1445689568937787430),(1215,38385793097219529056239648),(1216,855768601864618126),(1217,135802303979668),(1218,106115355779241),(1219,999883789940473998),(1220,11363577185613537116185),(1221,16576921686),(1222,314470926191642825358326612016),(1223,1153060609002799292),(1224,3320765255823988736044),(1225,15101255873),(1226,17181638742),(1227,17181638839),(1228,12617949331),(1229,38388006873149807557795872),(1230,74357830281905344559308966),(1231,9445872513898734166197),(1232,1148522370866495638),(1233,314467903397401868480129982505),(1234,1148539963320828054),(1235,140754468692149),(1236,1787959290313760772),(1237,1139529467276443801),(1238,14832804046),(1239,105015844151461),(1240,3416373),(1241,1153060609002676412),(1242,1535760461839237140),(1243,1535756613347213332),(1244,25692699239112873404039188),(1245,14563876950),(1246,139100503318676),(1247,9298239977127083712663),(1248,1724914395571945504),(1249,1391648023012311072),(1250,3514709),(1251,17114833128),(1252,9076770979995400429718),(1253,1013428677844189334),(1254,3383655),(1255,4685909893919564873760),(1256,74357129233564150579642518),(1257,16980353230),(1258,77380144799410672119685280),(1259,17114529985),(1260,139104999973045),(1261,8560158541147924643976),(1262,972883634532065416),(1263,100615582834820),(1264,1153060605781213337),(1265,761192459464155270),(1266,215421214167891416914290016281),(1267,117111210000518),(1268,3121461),(1269,13208364209916567248966),(1270,1391681012522254396),(1271,19647258416744840497987604),(1272,990909030103941253),(1273,314474552304843223513463930918),(1274,127558517137613),(1275,8855482114753982767310),(1276,11437553318590417354790),(1277,869298093920936096),(1278,84122639843460),(1279,9445602264933125587089),(1280,38388006895667805359087654),(1281,1148555359906676919),(1282,2531625),(1283,77380587633865576779522226),(1284,11843025890646184722440),(1285,1724931989905834064),(1286,628941247698974383220416757902),(1287,9076816018191838306482),(1288,1400688211777126460),(1289,3449175),(1290,1724930340168548422),(1291,999903580948406414),(1292,9445881522749001547998),(1293,3137847),(1294,38387896201690914952200230),(1295,3320765255821304053764),(1296,2140029502323630850052),(1297,139104731668712),(1298,1153060607324815541),(1299,9298240004618700030148),(1300,11364045576467592421401),(1301,11806208974137992675345),(1302,139100905971886),(1303,3449129),(1304,9445881489759759761553),(1305,13614165527149926465572),(1306,1837530776884428881),(1307,999903581149773966),(1308,6003850765341709875540084108967942),(1309,886458763938104537795170590758),(1310,37783433377471237355864141),(1311,7674633757517434462344),(1312,1724948484660625468),(1313,1589839396126556220),(1314,76171182117836391251017861),(1315,79167588868105),(1316,1387141674270367780),(1317,14093884496544566927454),(1318,12618144956902162448454),(1319,1139529467275935891),(1320,26297162157928486757777430),(1321,1265559329550417942),(1322,140202498285778),(1323,16980336855),(1324,1139538264241840292),(1325,139104731594945),(1326,9445746394417134698656),(1327,1396149973036736550),(1328,7674768860557446594696),(1329,16980091054),(1330,1107991623487602838),(1331,3121495),(1332,3514711),(1333,3137895),(1334,29319919505397767626555414),(1335,405366852517666820),(1336,9076653868811292082326),(1337,100617327853740),(1338,139100503318661),(1339,11437553318590417379366),(1340,139104731594816),(1341,9335160511064878760114),(1342,1711437685778513980),(1343,17181769959),(1344,140753998979285),(1345,29319919527907518889558048),(1346,990910679572709509),(1347,37783433354950489835978820),(1348,37783433354950489835978772),(1349,1540282755446382662),(1350,19647332235247982129479712),(1351,19647332235247982129446932),(1352,37783433305411993916112928),(1353,38386973855493775927328800),(1354,15571017941),(1355,17249050736),(1356,99517480640660),(1357,140204578291884),(1358,37783433354935644281241632),(1359,16175128801),(1360,28412966863738020437475350),(1361,28412966809694825110355993),(1362,7674638263316085088398),(1363,14020088513050473668653),(1364,8523413693229625057431),(1365,118757524684948),(1366,12953575613),(1367,140750441808032),(1368,17181450416),(1369,12987016787982039646225),(1370,3210116307782828728345),(1371,574472488588319747308102787092),(1372,140750441922748),(1373,218254266122244),(1374,9482774998797564321942),(1375,1148521271220617388),(1376,127556503052325),(1377,38386973855493776128655380),(1378,1153027620096827559),(1380,10330361346455935041553),(1381,15503769766),(1382,977398777084911701),(1383,2109610786955640634247433762897928),(1384,633897844481704544924962390160),(1385,12685058222),(1386,9076811514592278274246),(1387,6937193211099269804917620864696407),(1388,15385147574503235821645),(1389,4132561614353581309996),(1390,17181450385),(1391,12953559214),(1392,15975348768584749072392),(1393,1950092727203282982),(1394,103366240927878),(1395,9445881521099733999806),(1396,1040433780048076967),(1397,1040432130579267720),(1398,7748358370275519310749349790457905),(1399,4612122917624860639254),(1400,3547445),(1401,1044959372592316565),(1402,1112516665537896612),(1403,27808430166941764950343700),(1404,4612194975767178092576),(1405,15385147558010427047996),(1406,3023201),(1407,279807093712985204193264795680),(1408,1107994922022486151),(1409,623994324093810174514926264453),(1410,17249050750),(1411,10330424401798990340103),(1412,2531609),(1413,121510263562405),(1414,869299194305052817),(1415,13826097307),(1416,15237582613718174720022),(1417,79172421296209),(1418,1265547233580154912),(1419,2629913),(1420,8191223667918795579534),(1421,1139538264241578148),(1422,1139538261221646472),(1423,1445673074249875476),(1424,9445881522749001547966),(1425,12618144956902162473030),(1426,1396220891536605206),(1427,1144046262788087982),(1428,99516876472454),(1429,139103053717710),(1430,10330415389651463372805),(1431,14564368470),(1432,17249050688),(1433,38387490413869084560539692),(1434,1445673074249875464),(1436,1044959372659425413),(1437,8560307180826013089926),(1438,19647258394216945212899336),(1439,10330361346455935025169),(1440,11806425149670160670752),(1441,1153027619761291424),(1442,15385147558008749203476),(1443,1873533183275270176),(1444,108203546882508916916019270),(1445,9445746394416664912032),(1446,8597155632980245651604),(1447,972865490711134341),(1448,1892568),(1449,140753663484120),(1450,139100368961689),(1451,15503990937),(1452,77380513828852892863684768),(1453,138001327235220),(1454,3023129),(1455,15503990977),(1456,139104999973052),(1457,14429888659),(1458,103366240837765),(1459,1153060609606951100),(1460,9076843046387410083975),(1461,9445881518900173889726),(1462,124807187701924),(1463,124806717800596),(1464,77380661420849018577494191),(1465,9372026932528314458153),(1466,17181843672),(1467,9445881521099733065791),(1468,1108016912255041711),(1469,9445881522744773197999),(1470,123709555220663),(1471,38387453479834795660148768),(1472,1040435979809628310),(1473,74357498236005667501957255),(1474,111225861386506744800010288),(1475,1080943079768596521),(1476,9445602261084432236694),(1477,131951059410985),(1478,17181884657),(1479,104465887043719),(1480,314470019275912684102266372134),(1481,1108016365787996358),(1482,77380661402831873436532908),(1483,767600205018338591858888204310),(1484,37783101318059662709923844),(1485,140200014921881),(1486,9445881518899099713708),(1487,7121280982050014674960),(1488,6896247072203837765527830072967172),(1489,4575283472122610548780),(1490,1396163717401862163),(1491,1396149973036507155),(1492,1108003718786638002),(1493,1531277205727518788),(1494,12987079838376621940768),(1495,1153061709319692478),(1496,140204712845505),(1497,106115690905654),(1498,990910679573217461),(1499,140204712763580),(1500,11437229051169969717255),(1501,1153061705292939440),(1502,6494033124651959435400),(1503,12987016787981436035104),(1504,12987070831176964505632),(1505,1711436584052031547),(1506,9408965508355497582782),(1507,945897415875457571913424764975),(1508,4132476041012858945552),(1509,103366375415956),(1510,1153061709319749815),(1511,11437229051170506792998),(1512,1711436584052072507),(1513,1148538315999994054),(1514,1153061709319692471),(1515,1135029716073300092),(1516,1396220891536703526),(1517,2515249074903823188992562502352900),(1518,7748194933777994114737284432904236),(1519,1153060609606778989),(1520,115465402853049207104331808),(1521,11806488233050628382752),(1522,108312969494662),(1523,10920940888539839766533),(1524,257506036793989633953746812936),(1525,115465402853036562720612384),(1526,9076766462650871070886),(1527,1720444884026376251),(1528,1148557009375428796),(1529,1819489987478298665),(1530,74357830281905344559374511),(1531,1531276106215891012),(1532,2398355975300804935697),(1533,1720506457818873950),(1534,7261652348774667755357265938145318),(1535,1153060609002537147),(1536,10367538566328553340936),(1537,38388006895683750760775712),(1538,2941239),(1539,9445881518900375175340),(1540,1824027674583752780),(1541,1783495277937418316),(1542,9076820523440733208726),(1543,120960709206164),(1544,14967038078),(1545,1400689310483333182),(1546,1720506457818644542),(1547,29319919527907518755242016),(1548,140204713017532),(1549,257506036793998641153001570312),(1550,12987070831177568526368),(1551,138000857333908),(1552,1265564827913945120),(1553,609136625549340423124380074134),(1554,106115020128404),(1555,140750441848848),(1556,19647332235249081641205782),(1557,609136625549358428175966994566),(1558,38386973832963681350451225),(1559,255035295425001063863829135382),(1560,29319919527918515347783700),(1561,1860056473280561214),(1562,633902378359595187678180262094),(1563,1153060609606459485),(1564,8523395679932774531204),(1565,1720444885033402462),(1566,140203907678424),(1567,1144046262788169902),(1568,11437445232199360462895),(1569,11437445226701466550279),(1570,421967249968925371922678417641454482661380),(1571,1148548762434330850),(1572,14020088513050138124341),(1573,131407076188294),(1574,17181630617),(1575,139104731537623),(1576,17114603736),(1577,9445881522748464226476),(1578,7969745628951496278162),(1579,139103321907353),(1580,1927610466885681214),(1581,15680241429891131244592),(1582,7969961814378463568020),(1583,1544804499364626494),(1584,126457663250569),(1585,17114603673),(1586,1540298698834763798),(1587,29319919527919614859411478),(1588,74357129233564152391721113),(1589,1153060609606516909),(1590,131404995559591),(1591,9408979019154983493822),(1592,7969808679346279424133),(1593,139104731463873),(1594,824242854582952073),(1595,65289927183388373549236359),(1596,34156139369260889183625233),(1597,609136020532996765652402487430),(1598,1035946675980648595),(1599,689131017068421254),(1600,118757524643975),(1601,14093884491596093440062),(1602,279807698175895011507852148768),(1603,972865490711117959),(1604,103366241132692),(1605,1085495068713197741),(1606,17114734823),(1607,9445872513899606540453),(1608,1071984270166999137),(1609,1544804498559189054),(1610,129757943226532),(1611,1139543211641307304),(1612,720660063086321797),(1613,15839584452),(1614,15503040581),(1615,15385624957713340080188),(1616,100615448576132),(1617,12282159236),(1618,117110136520837),(1619,9076770979996407218326),(1620,127006882062471),(1621,16980558065),(1622,140754602934465),(1623,140204712829121),(1624,15973802081),(1625,15637749862),(1626,140204712902846),(1627,12148162693),(1628,869299194305134737),(1629,140204511576257),(1630,12617964804669589348377),(1631,137454457340082),(1632,1387141674270367764),(1633,8302034753247350628512),(1634,990910679573217413),(1635,1153060609606779073),(1636,10330613566177009647636),(1637,103670074941846170930438166),(1638,1139548159443738805),(1639,25692699239116721896177684),(1640,1153061708514443439),(1641,9445881505701805949078),(1642,8302034753247350751377),(1643,103366241099924),(1644,9445881516150522241214),(1645,8191295734861366821014),(1646,8560307171481238175876),(1647,1153060608667254977),(1648,1153061708313141438),(1649,17114833112),(1650,2140029502325107499012),(1651,140204712927407),(1652,17181638825),(1653,9445602263832808652953),(1654,9076770979996205965462),(1655,122060220833942),(1656,36875853429412795251048468),(1657,761192459732680849),(1658,100616858050710),(1659,118757524668552),(1660,140204242903209),(1661,17114661057),(1662,19647332235249081641074710),(1663,309504657153557798708773650454),(1664,11806353092076256960529),(1665,14093884498192558989367),(1666,127558449897625),(1667,140203303641304),(1668,15385134050509878386741),(1669,17181761752),(1670,140203236532440),(1671,1950087779065298964),(1672,17114661089),(1673,9076798002144061571207),(1674,122060220833927),(1675,93091900179186579986096153),(1676,15571017881),(1677,15571026135),(1678,132506722246871),(1679,1139543212446990500),(1680,8744680027829260558468),(1682,1148555909662572775),(1683,1153051811231981765),(1684,77380661420845722727334094),(1685,115457101809195093984813111),(1686,12987016787982039588881),(1687,1130525566757953671),(1688,106115691323561),(1689,990910679572709523),(1690,138554573168781),(1691,1135030813303578772),(1692,1153061706366836926),(1693,1013431976446263501),(1694,11437553318590417379350),(1695,93696436884977388666396697),(1696,1135039063399170237),(1697,9076798003793396162695),(1698,15503917225),(1699,111225344864159681416273961),(1700,15680241429891399680048),(1701,17114661080),(1702,38387453493361538668937248),(1703,8892253978219376681096),(1705,14093884496544365289527),(1706,1153060609606950973),(1707,9445818463007429746864),(1708,77380144848956864486310063),(1709,1108005919353659542),(1710,13577744987886713684072),(1711,1391629878721429524),(1712,7932955736241568268438),(1713,77380587593334832286630057),(1714,140753998880921),(1715,1040432131183288470),(1716,116010624778388),(1717,127557644509337),(1718,972894630453649558),(1719,139104731668711),(1720,1837521980522930254),(1721,10921089541962830520358),(1722,8560307183028324827285),(1723,96718677692073663508422681),(1724,103374594981762691779313686),(1725,84122639941766),(1726,51509674085803495879067913687473897476),(1727,1144046262788145329),(1728,132506722246872),(1729,103367843513969610435764303),(1730,83572547723273),(1731,1040435979809603750),(1732,140203907670214),(1733,1837528577726980174),(1734,38386715538020300621275180),(1735,1153056760108163285),(1736,887308094182588581),(1737,71335183664430754255143077),(1738,8707908162161957306536),(1739,9408979015306290380975),(1740,127006882062505),(1741,38388006954232195318513696),(1742,38388006954232195318456352),(1743,1842018980395655174),(1744,15385147560759206117436),(1745,15237433991081979469849),(1746,9445872513898734149806),(1747,1017926228882333860),(1748,51509349549918676902354817181729046532),(1749,15385147558008279416877),(1750,5172633493308612027649046307143830),(1751,140752992272553),(1752,945889557857517472536567668758),(1753,100617260572735),(1754,17181884585),(1755,1139538264241643693),(1756,15503909017),(1757,4686022490505305563183),(1758,11474446838077608960055),(1759,16510550185),(1760,14429790361),(1761,17114603735),(1762,14094316844858177626215),(1763,14093884498193632993367),(1764,314470926228473253213881352236),(1765,131406002446470),(1766,1040449173949063319),(1767,824251650810216583),(1768,4990062092083231716643599101255849),(1769,140203907670242),(1770,17114603689),(1771,17181368489),(1772,8560298174179735691416),(1773,1153060609606721597),(1774,1062976520485282005),(1775,9445746396616225054880),(1776,37480131907821365780660300),(1777,15839584325),(1778,140753999110360),(1779,1945624866401779772),(1780,4612122914324513988628),(1781,7969754636150751002757),(1782,1153060609606910157),(1783,1139543212446875836),(1784,1153060605781024817),(1785,1153061709319749686),(1786,28413151353713248679698452),(1787,139104731668649),(1788,1153060606586691772),(1789,15237433991081509568534),(1790,8707908162164105052357),(1791,1139543212446990548),(1792,140753663090857),(1793,6937351691901245574968838457573383),(1794,12617996332616565071891),(1795,8560113501852780404871),(1796,6896328775944088573372302132035588),(1797,1396163716931960851),(1798,1747425245675167748),(1799,7969961813278951940243),(1800,9408884439712303276198),(1801,84122774061188),(1802,131947905556497),(1803,1148557009711120606),(1804,9445818456959444689056),(1805,9445881521099733999809),(1806,38385793119740276307787798),(1807,999917878961823879),(1808,1720444884026613847),(1809,3763487110841554223108),(1810,38386900045993434027507756),(1811,11363577188362718978073),(1812,1013429776953213073),(1813,123709689569425),(1814,139103321440310),(1815,1153060609606779053),(1816,1585320401457225760),(1817,1139543212446908631),(1818,14497013929),(1819,74357719601440899416244374),(1820,8560113505701406646407),(1821,1080990362929848399),(1822,139104395649193),(1823,30829305680793252013326340),(1824,191870819483724),(1825,1445688469291941924),(1826,210469454010749894714980565017),(1827,9372026980360896495785),(1828,1475820599486753849348),(1829,1062977068563013765),(1830,972870438513459345),(1831,140753058644022),(1832,140204713033950),(1833,29319808824936074953621524),(1834,16576921702),(1835,28412966877248818111520788),(1836,122113313990051685577596960),(1837,13208364209916566986790),(1838,1022632168259496368033604354070),(1839,1072180899670766655730818007062),(1840,140204712665279),(1841,1044931881915957381),(1842,1067474069577007252),(1843,1783478785128718412),(1844,37782363340203724858834988),(1846,99517748945029),(1847,11437373172956055117849),(1848,130857387352233),(1849,117661570228361),(1850,132506990731460),(1851,3763541157889266212870),(1852,11437445230550093045801),(1853,8707908154466382413956),(1854,14093884498193834369086),(1855,1544748417559986184),(1856,37783101318059662709833774),(1857,9445881521099197178046),(1858,15237433991081509568537),(1859,103367843486942513972305945),(1860,89464347790445215167488017),(1861,116561924366485),(1862,103374594950219900188172295),(1863,8707908162161353261224),(1864,761196308224721029),(1865,999908531435151495),(1866,999903582089322631),(1867,314473646016451012195346997273),(1868,1013429226996031622),(1869,1842007985816510510),(1870,314474552710761667876400570416),(1871,4612122914324849532953),(1872,11806353092076257017881),(1873,1711436585126027349),(1874,1153061709118447799),(1875,135802303979684),(1876,25691666153874806527926278),(1877,126457663250599),(1878,279808000370424894123485380652),(1879,96716463884617087231197205),(1880,38387453493357689371549721),(1881,38388006967746290789048373),(1882,7969714099905612619911),(1883,9445881521099734106305),(1884,314474553079777614144354091056),(1885,126457663250575),(1886,17531453733450004876681220),(1887,1387212592636117012),(1888,1387177408666705956),(1889,1396149973305188390),(1890,14093884496543895789647),(1891,1531292598890307652),(1893,1720444884026400827),(1894,34155733477832074415423532),(1895,143617668984422448746939432964),(1896,11806425149670295044137),(1897,123323420671532149682978848),(1898,1842020078028251140),(1899,7707625167041774001019491640000556),(1900,279803768650400363507559546924),(1901,14093884498193834369118),(1902,123323420617480157860151328),(1903,8191178623127905370262),(1904,4575224926977527496773),(1905,1819524072808636460),(1906,116561924366483),(1907,421971237652912726670297120053787606794246),(1908,120960776315013),(1909,13208620918393929523270),(1911,13208422760010325221414),(1912,945894393560867997995703713830),(1913,14647106637931078631428),(1914,14647097629632178044934),(1915,10330568516986596392967),(1916,807226369962101599172454383657),(1918,1012738319093439253095324467204),(1919,89464347790445215033270289),(1920,1720513054888542302),(1921,945862663279975253389777682526),(1922,342311506039349254),(1924,855786744276238478),(1925,115457101710114251841454119),(1926,215427258723170985817275547668),(1927,115457101669565911605338145),(1928,1153061709319823535),(1929,2089311044680134223620899460161575),(1930,9076667379610442629270),(1931,11363487112520941248532),(1932,12986944728737727963168),(1933,1639378441399410732),(1934,1783494178157273166),(1935,16980353120),(1936,2619680866042317545476),(1937,102761830983042176242466820),(1938,631424986976067851716553605270),(1939,77380587377136758183690390),(1940,9335119953376042066052),(1941,111225344855152482161532969),(1942,106113677393944),(1943,104465886920839),(1944,14905261980171605827628),(1946,9445881489759759859872),(1947,1148557008301686958),(1948,132506319167657),(1950,1842018978516606982),(1951,9445602264933461205152),(1952,132503634845865),(1953,140200551858348),(1954,1153061709319471277),(1955,6715299436706505596949),(1957,7231862348606625349765),(1958,14020088505352482988085),(1959,11678351515),(1960,6235720156976914792464),(1961,127006747828393),(1962,139644487065687),(1963,1819489987679658030),(1964,8264952076524132671509),(1965,103366375415977),(1966,92919001432197),(1967,9335043388883304874129),(1968,72544367756494956485877910),(1969,12819292341),(1970,56498437013491441516640049734204145670),(1971,17114587340),(1972,12987016787982039916561),(1973,9445872513898734067886),(1974,6896781861998466909948631010394118),(1975,1040432130579153043),(1976,111225344837137533896097839),(1977,83023128215684),(1978,6235720156976780558468),(1979,1035927981732978822),(1980,178125984538661),(1981,1044962120431878255),(1982,1315084628981489668),(1983,106115557105833),(1984,100617461899412),(1985,5152341178370962201361576002699430),(1986,77380661434362018496241847),(1987,8264965596672621731925),(1988,623994323909180582197724250245),(1989,13023910283276955811888),(1990,76775645059154057809412246),(1991,76473634897633538903384216),(1992,103670075013913113367658534),(1993,76775312905161943320674454),(1994,6382978816356022435886),(1995,17181761705),(1996,1139538264241578153),(1998,515039277813558408573271261320),(1999,38386973832974677137874966),(2000,11474266673745844420628),(2001,139104127238318),(2002,132506252411049),(2003,1148544913740521641),(2005,8560307180278472016004),(2006,99517480599705),(2007,34155954870289456265691158),(2008,3023169),(2009,7748489605220487460358430080843838),(2011,139104395919529),(2012,1261083213888143380),(2013,309514329408786528776199782420),(2014,1157551556527964224),(2015,140752589234329),(2016,139103321792665),(2017,19647332181193240051105800),(2018,76171182117836391183908996),(2019,1153060607929073880),(2020,132506252026009),(2021,140751716917417),(2022,99517816225964),(2023,9445872513900143354030),(2024,67707742059729473814396992),(2025,9445872513896922185888),(2027,9371986438618401284246),(2028,27204041026120535947534340),(2030,26297272802364132197343252)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2613087,get4 s2613087 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2613087 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x50c2a4c93b19d1 0x13cc4df894a8acf 0x258456c87d28f1f 0x41c41983af1b3e) (w 0x217c3998edb1226 0x1f84068878f10a6 0x13cc6eb8f97115e 0x50c37e84330cb6)) (q (w 0x159c154809d070a 0x2ae2154c1430992 0x2ad41758319069a 0x221c15981031f42) (w 0x33c04e81431bae 0x27645886fd0552 0x50e1d983af143d 0x3db2154c3ad1ef5))) (q (q (w 0xe32264c9b112c2 0x1cda2b3c1830516 0x6d425c81510e56 0x41405783210636) (w 0xb5416b84510006 0xacc4d889610992 0xc840da47338866 0x1e5a0dac2d505ae)) (q (w 0xb5c22984510036 0xbac3b589b112c2 0x239a00dc2b30866 0x25ac2b3478f8fc6) (w 0x3e723cbc4170306 0x394c76e47d1947e 0x10cc19083870eb2 0x1f0401c813a8fa7)))) (q (q (q (w 0x114201cc1010e42 0x3b8a3f1c4531dc2 0x3f478248858dde 0xecc52848938202) (w 0xd4c510494b83be 0xd3c79849bf869e 0xcbc4988f3e947f 0xcbe0c98ceb067e)) (q (w 0x6e27b83550035 0x38ba55cc4df1e6d 0x3d141194ac78cca 0x269666989a514c6) (w 0x196418c860512ed 0xd541598909131e 0x298c7a08d588c0b 0x3d046ab4335866a))) (q (q (w 0x165c2d3833517fe 0xb0c4ce8232866b 0x191c1ba82ff0c62 0x25847b2881e8b2f) (w 0xe3c3c2898f9362 0x1f2457888ec966f 0x395c473878f070e 0x2ffe08182b3019e)) (q (w 0x26c43ac832111d9 0x1c846b8834f06a6 0x332427888f715ee 0x1b4c4554cd38302) (w 0x6a691c09d19d7 0x13cc5824d518206 0x212a6abc09d1a46 0x45c38e8cf31fae))))) (q (q (q (q (w 0x29a441c87c50fe6 0x2a5e54b809c8f8b 0x38e26acc1bd1c0d 0x36414e800d0b32) (w 0x33d47eb884b1eba 0x11a408b81850f8a 0x2a5c7b4888710ae 0x1f64691809d0d7e)) (q (w 0x225c6ab88e711e2 0x35620c2c09d0daa 0x3566035814b0c9a 0x1afc2348fd71159) (w 0x36cc4c64e2f813a 0x3420b828b058a 0x3d740c48dcf1ea2 0x3646ac800c9b67))) (q (q (w 0x33d40c48f5d1b66 0x348c6ab8e2f0b7a 0xa2c7c58f689ab3 0x356442b4db3882e) (w 0x27436888af110e 0x1b5444b818501f2 0x27435f88b3013a 0x1dcc69e8896830b)) (q (w 0x6146ab88e70f92 0x356604e86d50dfa 0x62407c80c31ea1 0xd546ab8a970f2e) (w 0x373e0c28d591a46 0x1541488b271961 0x20ca02ac1f10442 0x10cc717cc830992)))) (q (q (q (w 0x15271cc3550566 0x3d7400688ad0112 0x1cc726864d1c72 0x373c7a8884301b2) (w 0x1afc54b87970312 0x3e46ab809d0da2 0x348c6ac8105020e 0x215c0c283550dfa)) (q (w 0x32c44198c1480ab 0x15444b40d98992 0x1afc459809d0daa 0x1b4c7c34055813a) (w 0x1545ff8891025e 0x27436886fd1aae 0x3bc40f08c82830b 0x28d420987411cee))) (q (q (w 0x1f6c591852f1c62 0x258447889cd124a 0xd5c3e941e18f66 0x24943f2831b012a) (w 0x1c7c394898f0992 0x3c8c00a813f0e42 0x2ffc0ff81e108a6 0x4040c284331ca6)) (q (w 0x33c0c0890d01fa 0x1bf46918d5700aa 0x6147c38894830b 0x27435f86d317fe) (w 0x1bf46ab8055025e 0x154598809c80ab 0x6167e38f5880ab 0x78649d8fb7115d)))))) (q (q (q (q (q (w 0x6244558f1f0a7d 0x13ac279893b030a 0x33c02a809d0596 0x1542a441858dfa) (w 0x2a0a3a0c6fd019e 0x210c5b381830632 0x41c6cf8cf31ae2 0xd547cf869f01f2)) (q (w 0x38f46fb88870c42 0x10cc7cb88af115a 0x1bf40618055013a 0x181234fc741030a) (w 0x3e7c083833513a6 0x1a7c4308e3d10a6 0x32402a809d03fe 0x1d040c286fd019e))) (q (q (w 0x34f43e28886866b 0x3e447387c90ee6 0x36cc421819d1ea2 0x11a47cb88ad0b7a) (w 0x1bf4061869300aa 0x215c19a8741030a 0x7820c2c6fd019e 0x78642b809d025e)) (q (w 0x22ba19ac313110d 0x13ac7e346059c7a 0x181630288868d3f 0x7843028d5117fd) (w 0x2740c286730dfa 0x1816302809c83c3 0x10cc3a0c0d91159 0x41c1aa84f30566)))) (q (q (q (w 0x2a2a3e2cf9f020a 0x1f044198a771e16 0x6140ff87330ed6 0x3e7c083835509e6) (w 0x1f1430286fd03c2 0x61437e81e10c0a 0x221c02a8dd683c3 0x6c08185488c0b)) (q (w 0x61402a809d0ce6 0x22b204ec6050dfa 0x4147178cb30ae2 0x2ffc3c7893b020e) (w 0x61402a8433013a 0xd5437e82b303c2 0x38e43a0409d8c0a 0x13cc7cf8107020a))) (q (q (w 0x18141598355013a 0x1bf4219818503c2 0x339c6d28ae6813b 0x27604e88b2830b) (w 0x27431b80551b69 0x78605e8878813b 0x15262fb8afd0a5d 0x2ffc067843319a5)) (q (w 0xcbc44b45718206 0x17de4988396865f 0x18165588d31072d 0x3c023a0c341031a) (w 0xc6411e868d1666 0x2bc441c88ed1312 0x12e425f87c914d2 0x25042378359096e))))) (q (q (q (q (w 0x33c21984f30f1e 0x2bc451447c58566 0x11bc25b87c90d1a 0x21e606784331282) (w 0x1d02514cbfb1921 0x181254bc89700aa 0x12fc22846058336 0x333c3b28a39138a)) (q (w 0x28e6159843305aa 0x83c480c1b11201 0x28e418c839504e6 0x1d1473c834d06b2) (w 0x41408384c90ed6 0x2bf60eb82b30866 0xd3410987691cf1 0x51c139839700ae))) (q (q (w 0xd0442b89e1033e 0x2a8407c8afd0186 0x10cc279886b03ae 0x8dc77347698566) (w 0x39e4109821106b2 0x52c3b5874500ae 0x41408381930992 0x75c159843301f2)) (q (w 0xc1eb8a6e93c3 0x2584264845108a6 0x2a843b583af09ee 0x27844a582ed14a2) (w 0x24ec159843310ae 0x41c4a549e183ae 0x1d246f882129297 0x3e402b82ed0ede)))) (q (q (q (w 0x215c0cf8149029a 0x21ac0eb89e10186 0xacc54b87691276 0xe5c13088208ed3) (w 0xd045b049e19562 0x2c8e3fa88ca95fb 0x22b24dbc9b708a1 0x56a3b4c7690fea)) (q (w 0x56e2ef840b081a 0x9b41378a0d1595 0x225a5fdc5e504d6 0x11a456647698ed2) (w 0x11bc07c871c982b 0x32ce47889cd124a 0x11a431e8acd18e5 0x214c31e8c731276))) (q (q (w 0xe5c1b58886959b 0x1da45668341033e 0x1f345b388908ed3 0x225a566c6210c7a) (w 0x199475b47698ed2 0x102c73086b699a7 0xd0449e89d319a6 0x2194669c6370cca)) (q (w 0x67c79a4ce78ed2 0x339c45986c50682 0x102c41846c58ed2 0x225a3b4c6650d6a) (w 0x18b464746c58d8a 0xcec647c2e505be 0x21ea673c65110f6 0xd144984cf385be))))))) (q (q (q (q (q (q (w 0x51419d8397073a 0x339e6398ce710f6 0x21ec51281451fa5 0x339c3138cf30c42) (w 0x339c19d887a99cf 0x281a362c6c510ae 0xd141198669057e 0x281e0738c8e868b)) (q (w 0x2fea362c6c5112d 0x372c6154bfb82b6 0x2c6c5f2855499cf 0x261c76f81530b66) (w 0x162c2ef840d0816 0x2b2a4c3c1170a96 0x261c2f283bd04d6 0x7dc7c68ca8930f))) (q (q (w 0x1b124c3c117130e 0x5fc56446c59662 0xd0415083989593 0x1f14334834d1096) (w 0x21e4402817b02fe 0x33c27981031cae 0x21e60bf8b3e8f8b 0x2ace0bf8ab30fba)) (q (w 0x74c331877f1469 0x292c6418e210a56 0x273449287db1de2 0x10cc22887b312c2) (w 0xe62331c5bd09e6 0x19a42d98b9f1262 0x198c25b868d0d22 0x33c0c687cd1566)))) (q (q (q (w 0x1284329466389e6 0x1b1409784690896 0x3f723bfc5210daa 0x80c09d47cd819e) (w 0x2a843e489890e52 0x40c15988e70f46 0x239a598c0cf0866 0x1a5438f4b9f9cfe)) (q (w 0x6bc10187590276 0xd641ad82ed1312 0xacc3e68fa10f46 0x1a5606784330206) (w 0x2cc20d5c1ab148d 0x2cc644386958d2a 0x66c7934d2390d6 0x2e7c698c0f906d6))) (q (q (w 0x1c844b087e29aa3 0x6ac33984330276 0x34c427b84f9019e 0x112c25081ab1aa2) (w 0x194c067812f08d2 0x6ae43586d51a46 0x1b641cb836f0689 0x21ec328833b0336)) (q (w 0x4bc234844b1f1e 0x2a5c3bf81ab0daa 0xcfc6c841ab8d8a 0x169c5b385550aae) (w 0xd163318890867f 0x21a41a285e91599 0x1b1454b87c5111e 0x6ac31e86390daa))))) (q (q (q (q (w 0x198e0bd8fd2868b 0x224455982711081 0x12dc0618b671bea 0x21ec19d899f05be) (w 0x18f431386210daa 0xd140d586c509e6 0x30c331890c8db3 0x21a419d82df0206)) (q (w 0x13cc1a286d910ce 0x188436a86c5152e 0xd160d5863d0c4e 0x1b140d5863d1661) (w 0x2412331ca9710d6 0x21240bd80611802 0x30c0d682711fa6 0x75c19d82df05ba))) (q (q (w 0x1b6636a88cb10fe 0x267c51285371fa5 0x1b6443d87c58676 0x18e431386210daa) (w 0x21dc3e2888c8db3 0x188436a86c50db2 0x198c1a281ab0c7a 0x219c3e288708db3)) (q (w 0x18841a286630db2 0x6ae36a8a970356 0x26240e881af0605 0x1e8c17682eb156a) (w 0x33c08182b31f42 0x21e4491820e8607 0x30c138884f16e6 0x3a9c16f8b67035a)))) (q (q (q (w 0x75c18188830676 0x18f472a8875112a 0x1dfc31086270c6e 0x6ac36a86c5152e) (w 0x199470d8fd084e3 0x4bc234844b1166 0x9c40d586d50d8a 0xacc7d082ec8607)) (q (w 0x2342331c103068b 0xc0c310863715fa 0x6ae44b82710356 0x2f6a0a8c72b02a1) (w 0x2efc5d6805d0826 0x10cc09e8c670a5e 0x1f643e48729019a 0x9c627988e711e2))) (q (q (w 0x1e42181cde3089d 0x33c331415182a2 0x1b1613585e28cc7 0x14fa36cc49f18e5) (w 0x240416b472b8336 0x6ac2c18a5a8eff 0x8144c447c5912e 0x33c08186630f46)) (q (w 0x198e31c88ac840b 0x188c2c28dff115d 0x305432b47a38b06 0x1e8c435832f0daa) (w 0x6ac2c1844b0cc6 0x195a197c6d50f8a 0x6ac2c1832f1276 0xcfc448432f8daa)))))) (q (q (q (q (q (w 0x1b542c182cb040a 0x1884440420583fe 0x2d9c457433f8daa 0x1b54310833f0676) (w 0x188c3108585040a 0x1d02102c6630c7a 0x81419dc86b0daa 0x225c3e281ab065e)) (q (w 0x41c0ea8aa08357 0x15547948558840b 0xcfe027857c865f 0x31ba331c9850441) (w 0x1d06730881d0bba 0x14aa3d1c5dd0af1 0x20ec77847c58fb6 0x27344928ef0903b))) (q (q (w 0x21d67c1857c90cf 0x11443de8e5f0f65 0x13243f88e5a90ef 0x1a5c0e78833106a) (w 0x1884316865905fe 0x26247be88ec90ff 0x2c2416c47378e6e 0x8cc57487a29103)) (q (w 0x135434647a38c7e 0x16be2d7823289ab 0x38da441c3790465 0x25416b49238c8e) (w 0xc5e18b8232930b 0x267e06781811861 0x184252dc9790129 0x37f464d4a978482)))) (q (q (q (w 0x2d9a559c5950a96 0x169c31086231b2a 0x2ad665585950da2 0x3104705834f1b51) (w 0x6bc0d887731cf2 0x10cc22889b70f7a 0x155a566c1d70566 0x155a54bce8f152e)) (q (w 0xaa257ece8f0482 0xd4459942a9839e 0x2602598c69b0d2e 0xde47a1498182a6) (w 0x2cce2ca8dee86f3 0x32525b9cf170f55 0x3c3c6184bad8b12 0x11443d9892509e6))) (q (q (w 0x2bc416c89b70866 0x2f6e21984510f7a 0x1ca44b080d71e45 0x28a2600c83b1066) (w 0x2da514c6290cb2 0x1a44346859d0cb2 0xf457887aa816f 0x2b0c4a087bd035e)) (q (w 0x13cc219845117b6 0x2de2de80b6982b 0x14ea637c5e31641 0xdd43c04c958a1a) (w 0x34c62e28dc89a47 0x8cc1f882531321 0x199c33485b3079a 0xc8418d868d0d22))))) (q (q (q (q (w 0x40407e8b370632 0x16c441281ab0866 0x199434686890632 0x267c25b84bf1166) (w 0x10cc0d581811ca6 0x355e3348fa29aa3 0x13ac45985711be5 0x15c60d582871aa2)) (q (w 0x162c28e86c51641 0xc4c5e6837f12ba 0x388a362c637022e 0x8144db81050362) (w 0xacc5668a8b1282 0x14ac20986c5110e 0x1ecc4b088f10fb6 0x26de0d5843308a2))) (q (q (w 0xac42fc880d05a9 0x314c5bd85830b76 0x41451c480d8626 0x1d2445688e70b0a) (w 0x1d743b18f1111e2 0x221c159820505aa 0xd24531859d101a 0x12dc34686890632)) (q (w 0x22cc42b8665136e 0x15c40d582870866 0x298c60c4571915e 0x32d41c08b9d0b66) (w 0x15c427588b30c6e 0x32d41c08ab88ae3 0x2ffc27588ab1166 0x38b4455480d8356)))) (q (q (q (w 0x12dc0c2480d901a 0x221c2c588ad159a 0x315c33286371a0e 0x24ec45588b310ae) (w 0x6ac55a8571101a 0x40407e8b36830b 0xc5a2b8c433104a 0xc5e34785b306ea)) (q (w 0x1f6c1c683530fa5 0xe82406c31b0f0a 0xc08280af02a2 0x20344b084c908a6) (w 0x12fc72982b30636 0xacc4f784331862 0x5465828184815f 0x61642b86c5110d))) (q (q (w 0x1e3a362c5b11bd9 0x32d44d2834d01f2 0x215c0c486c51ece 0x199406781850566) (w 0x298c6358b9c830b 0x13ac70b8cb504da 0x22cc3328637030a 0x21ac5828151156a)) (q (w 0x28a459888d282a3 0xc64190868d0cb2 0x2f7478c8a4c830b 0x9d413e87c10fb6) (w 0x30040c28571131e 0x267c25f84b71ca6 0x243407e81010866 0x61627981ab0302)))))))) (q (q (q (q (q (q (q (w 0x1a6c71d87511dc5 0x6046008a290d2e 0xc64190868d0cb2 0x40407e82870ae2) (w 0x61472984b7097e 0x10cc0c0899f121a 0x1c5a0c2c1ab09e6 0x6c401e87731202)) (q (w 0x2f6c56189410f7a 0xc6c34684b708a2 0x6ac27984330632 0xc6405b88ac8d37) (w 0x15c425b85830b16 0x10cc0c0899f030a 0x6ac457828709e6 0x25dc32c869a816f))) (q (q (w 0x13243c288330712 0xd547cf8107020a 0x6ac27984330566 0x12e42098ba2830b) (w 0x11446a385f9097e 0x1d743d988091e2e 0x162c45685bd1966 0x61444383130b06)) (q (w 0x21ac4578287016e 0x6ac339843309e6 0xe3406b8884816f 0x616394878d050e) (w 0x1a6e080805d173d 0x1e3e15b80fd1e19 0xe2478b83570f55 0x25843c68af10072)))) (q (q (q (w 0x2e7a01cc7e30f7a 0x5dc20f80f91b0a 0xdd428680930a82 0x16c42d983cd0466) (w 0x2d8434886670cd2 0x4bc18c8f1f031e 0x152c456480d9156 0xf5c0078661065e)) (q (w 0x11442298f23073e 0xd5c5b98765138a 0x1f04419838908da 0x19cc219898f0f0a) (w 0x2f7a1ebc1ab050e 0x3e42de85f910fe 0xe2447388ad069a 0x1f0440585830b16))) (q (q (w 0x1e3c4c783d70f0a 0x10cc34d880d1e3e 0x6ac34a8887050e 0x160c2bb88ac87af) (w 0x3cac20083fd0b7a 0x16c440783cd0bf6 0x18a433384110b3a 0x2d842a086910f72)) (q (w 0xc6478f87e3031e 0xe414388ab0ce6 0xf5c27584f909ee 0x1a5414388870c7a) (w 0x6ac3398433115e 0xecc3e34039816e 0x2d820ecc58503b2 0xe244bb83190cb2))))) (q (q (q (q (w 0x41426487851066 0xacc2198805040a 0x221c34f81ab06aa 0x22ac42b828718ae) (w 0x6ac01c893b115e 0x21ac55a8151016e 0x11bc7718c928073 0x3442198ea90dde)) (q (w 0x2de27980cf0192 0xd452687bf0419 0x2da1ebc03d0076 0xed2264c5bd03b2) (w 0x39e4526869d0b86 0x1e8447988f1124a 0x8141c48d9f0f06 0x22b21dac2b306aa))) (q (q (w 0xb9c189858b0992 0x29da264c4f30866 0x17140e8869d1436 0xd5410286ef1eae) (w 0xb3419084c9110e 0x13cc06480d10866 0x22b46598742859b 0x162c0d78057042a)) (q (w 0x132408b81470b06 0x13cc06184330626 0x33c42b8189050e 0x13241da88868993) (w 0x10cc4578287059a 0xb3643581ab09e6 0xed673c8a1b1905 0x10441aa84eb1319)))) (q (q (q (w 0x16142de88870a7e 0xa1c62b81a10a8a 0x22ac42b8f1f115a 0x24ec685886b115e) (w 0x6ac01c80cf059a 0x39da01cc151156a 0x6c42098be90b0a 0x3c8c526852f1126)) (q (w 0x1ef43e487e508a6 0x12fc07e8321030a 0x1a6c729890d0ae2 0x13cc2198181133e) (w 0x3c6c6a44185850e 0x30c43fe8a350fbe 0x1bec3ac87d31ca6 0x19cc2198357070e))) (q (q (w 0x6ac18d832109e6 0x13265fd8cb0859b 0x2dfc4198529042d 0x16142de8c83131a) (w 0x35c46184217850e 0xb341c387590b86 0x15c63ac8edc859b 0x6742e1c9871961)) (q (w 0x1e5c10b8843115a 0x13cc349843308d2 0xb322fdc1ab115e 0xd4427984330642) (w 0x22b2166c1ab06ae 0xf40848d830b86 0x1d744788a4d11ce 0xb3466782d5182a)))))) (q (q (q (q (q (w 0xd5c0c489210562 0x11a417385fb069a 0xa1c27986930866 0x6ac457818510ae) (w 0x5ec26488ac8213 0x81405783b501f2 0x221c15983551f3e 0x21ac45782870212)) (q (w 0xe14219846909e6 0x22ac36986930356 0x171405b40af8da6 0x32406886ef1eae) (w 0x16ec62c40b78642 0x22b42378cb114d2 0xb4405b81d907ae 0x2de14384f30866))) (q (q (w 0x23c45268f2111cd 0x10cc05b83890f06 0xa1c27980d1019e 0x940118558816f) (w 0xb14023864d001a 0x51c0a482f50c62 0xd3408b81891242 0x6ac1738857016e)) (q (w 0x132205bc0cf0186 0xed407c88ad0312 0x215c44383551f3e 0x6ac1c28469016e) (w 0x13cc06786d30d26 0x22ac05788af10d6 0x2ad40a880390da6 0x2be0c08e568073)))) (q (q (q (w 0x79205bc05d0279 0x8f410682150b0a 0x1bbc1ab873f1dc6 0x404099838d071e) (w 0x334138878b0e96 0x6041f98c2d018e 0x13cc0d582870ce6 0xe601c887a8213)) (q (w 0x339a0a8c58b138d 0xd3473c4185800e 0x1a347888a6283b3 0x8f62c58d1083cb) (w 0x298c3468d570d21 0xb363b48c6e84e3 0x2c8a1dac4a11a15 0xeac19743d78abe))) (q (q (w 0x24822e1c00707e7 0x17ee1ba82330586 0x3d5a330cfb10711 0x17742a8469584f6) (w 0x1a7e2df8eac8d37 0x1cfe0c1896b071d 0x2a3a3a5c1af05a5 0x12c4224478f94b6)) (q (w 0x25416a40bf817e 0x1e0c3c289251362 0x25b416a40958712 0x1602258c2b306aa) (w 0x24e049809104de 0x39b22c0c63b189d 0x191c5fa47a1857a 0x1f1e3228c228f7f))))) (q (q (q (q (w 0x2afa3e9c64913a1 0x1b2c18947e395a6 0x56e2ed815a8ffb 0x24a406c5951bfd) (w 0x2064704409384d2 0x21fe1a38998904b 0x3d417284e50aa5 0x153432b4553868e)) (q (w 0x1a2424c862508be 0x1b4c540862109b2 0x2160c680848a9b 0x35ba18bca63062d) (w 0x2c0465448858c72 0x243625b8af69127 0x25064188d971b49 0x269c4b5c6c50799))) (q (q (w 0x199435f8c470bb6 0x25b62c5854b1166 0xe2486c90d1b49 0xdd45c7496d92da) (w 0x29d440b887f001a 0x188c406487f8072 0x9b4486480d9956 0x6042758e511062)) (q (w 0x6ac21988cb015e 0x40c35f86650c6e 0x20c44798b24921b 0x2bc66484eb0e3e) (w 0x3942057c1030356 0x37d443b84eb0b76 0x21de0eb81030866 0x394446685d71f9d)))) (q (q (q (w 0x37d443b84eb0b0a 0x1afc0eb80af0cca 0x19944868c370c6e 0x221c33289d90d7e) (w 0x21de2198c30815f 0x22cc43580af10ad 0x2be01c896d10fe 0x2bc4e38347140d)) (q (w 0x2be01c88b30d7e 0x38a2486c2650465 0x210c275854107be 0x63c3488bf9100a) (w 0xd5478f8347134e 0x40c7cf88ab0da6 0x85a1efc8870356 0x2b8a10bc43309e6))) (q (q (w 0x320c5c8883b0c36 0x112c406496d8b7a 0x351c18c866092ef 0x6542a18411144a) (w 0x25b449d88ab09d6 0x75c2c285bd042e 0x215c1aa87f5115a 0x25dc457828707be)) (q (w 0x2bc43f88870356 0x11a426446618072 0x3e7c07c8693070a 0xd543cb88430322) (w 0x22bc36988ab09e6 0x85c45649878356 0x198436988ab130e 0xf7c42b8977115e))))))) (q (q (q (q (q (q (w 0x6ac43f888706aa 0x2be43580af0072 0x1fd210bc4a116a1 0x271c45943df8da6) (w 0x21fe2c1809c8cc3 0x6ac05789878cc2 0x1a4433485ae931b 0x221a2d7ca630d1a)) (q (w 0x21fc234844b1bb2 0x8ca4c7c1ab025e 0xc5c31486691f32 0x263c3698334933f) (w 0x39ea4c7c1ab10fe 0x267c0de85b309ce 0x45c7ae8cf5045a 0x21fc225885709cf))) (q (q (w 0x2bc44381ab131e 0x3e7c00d8bfe931f 0x6ac339887b0206 0x29342b2885e8037) (w 0x1dac3e080d914be 0x7fc219809d0e66 0x41c27982b306aa 0x22b206ccf9f020a)) (q (w 0x132441988af1906 0x3640c48733101a 0x13cc7cf80f9020e 0xe14234844b0a42) (w 0xb9c1aa869303fe 0x33ac32b40d98356 0x6ac43f80d91276 0x2bc4c6898f0036)))) (q (q (q (w 0x261c0d5401b90f6 0x22ac3698fca81b3 0x6ac22581031f3e 0x21fc2bf88568e67) (w 0x263c4c687330356 0x78200dc0af0036 0x75471140af82ae 0x2c7452c871883c3)) (q (w 0x15fe2a581c11ea6 0x83a2b6cc050ad9 0x55c0b947198b0a 0x24944d889848e67) (w 0xe2a406c7830f0a 0x30c4de478f8f1e 0x21a40848890930b 0x186c5284109912a))) (q (q (w 0x3f0a434c10312b2 0x2cca4acc06102fa 0x22ca4c3c3470896 0x261c08481031f3e) (w 0x22ac4c288570356 0x3e02084c01b0072 0x42400d80390186 0x75c2c2896c930b)) (q (w 0x210c0c884c9115a 0xd541c288af0f2e 0x221c1aa880501f2 0x21ac0d584f308d2) (w 0x261445588b312ee 0xd1c64741098212 0xe400d80c30ca2 0x42608486bf0c6e))))) (q (q (q (q (w 0x60c20b87670acd 0x14741c085e08993 0x162c2ed8c468acf 0xd1c5ad45e18a96) (w 0x15023b3c0c313b2 0x107c2a04805831e 0x4243b3801a883f 0x24a40a440398072)) (q (w 0x17162e28b7e8213 0x380a3b3ceef120d 0x1e1c47988f10e46 0x304c62049078f06) (w 0x2d4a4b6c3550b92 0xecc38b49778da2 0x254631b89508e2f 0x6c01c80cf0df9))) (q (q (w 0x36401c498590ae 0x6ac43f833481b3 0x1e400649878072 0x18943138e9107d6) (w 0x3e7c328818901f2 0x261c06188ab10fe 0x6ac01c89850036 0x139c443407981b2)) (q (w 0x261401c844b10fe 0x3e47a843eb8356 0x13cc7cf87970312 0xd5406188ab115e) (w 0x36403c86d107d6 0x6ac4c280390036 0x6e01c89851f82 0xe6141827b0eb1)))) (q (q (q (w 0xbe203cc18902cd 0x2eb206cc6230c62 0x1a720d5c54b1b26 0x18c42dd82ff069a) (w 0xeb407c857d085e 0x23c44928a4d08de 0x1e8a1f5c4f30c8e 0xddc6c386310586)) (q (w 0x9b472344e783de 0x21fe067885e8f2f 0x89e113831b0f95 0x1f2e4538d8f1155) (w 0x3a82487c90f0271 0x357c16b480d901a 0x3c5a4c2c2b701fa 0xd5c7718f571386))) (q (q (w 0x6044c2880d0dde 0x203602f805d09e6 0x171677185c50ead 0x243e21d80fd121d) (w 0x3b8c2e2831b0129 0x17c40681af0dde 0x13cc487828700ba 0xc842e240958302)) (q (w 0x363a2e2c6950636 0x1b4c3e5480d8da6 0x38842b849859156 0x26c449287e51e2e) (w 0xd5c390871f0e52 0x2545bf813f06a2 0x3774250409589e6 0x15c64bb85a7192e)))))) (q (q (q (q (q (w 0x25614381810129 0xb647b381ad14b1 0xe3c3c289b1179a 0x22cc33286bf1bb6) (w 0xa1c44388a7012a 0x32c42dd8571115e 0x6c23485210302 0x2aca04ac58b0a96)) (q (w 0x169c64b85711b1e 0x15c62c586390da2 0x18e400d80951309 0x215c43d886b0b16) (w 0x261e36a8a7e812b 0x293a4c6cf8b0a5d 0x1f7409c498f81c2 0x2542c58a78933f))) (q (q (w 0x139466f40958c72 0x1d063a0893c934b 0xea459c802b08cd 0xe6414a8820927b) (w 0xe2c34a838c9043 0x59a4d3cee30d2b 0x5da4dbc07d01e6 0x29a4dec50d011e)) (q (w 0xffe047817707fe 0x3e4a4e1c5930625 0x37344e8c1ef157a 0x2544e1c9c308d2) (w 0x9861308232812b 0x3e5a04ac095110d 0xa0c77149d98daa 0x10bc4818ad693df)))) (q (q (q (w 0xdc434b834d0b76 0x191c27983eb0c2a 0x39c21b8c92511e2 0x27bc1c743eb8f2e) (w 0x143c4a047978716 0x18fe332863f0d86 0x269c3cb82251ead 0xb524a0c6ef0f2f)) (q (w 0xaa44b849a7856a 0x2032154ce871bf6 0x18fc45f480d8c72 0x6c26f858d101a) (w 0xf3475f8bb68c7f 0x1afc65a87690a2a 0x8dc1c7480d91a2 0x7924f7c32105b2))) (q (q (w 0x164c4c241e589ca 0x40c664801b0c72 0x40da4a07812a 0x12b439c873d03c6) (w 0xd3c08182b305da 0x6044f78e6f06a6 0xd3431f8639101a 0x23cc3c58e6f1a7a)) (q (w 0x1c8438f87271362 0x7fc081855f140e 0xaa20dac0950566 0x13cc08188f1124a) (w 0x6d60da889683c7 0x6d2154cf4f02e9 0x19820dac87b13b2 0x23cc69e863f8b16))))) (q (q (q (q (w 0x40c4558cc90e3e 0x198644b809507be 0xd64237843b0efd 0xacc17681d509e6) (w 0x1cf624c8d0a8e73 0x18e400d858b0f95 0x1dfe29086610daa 0x4ec36a8add148d)) (q (w 0x368a406c1030f97 0x26c447988f10e72 0x13cc40687210e3e 0x1da459547398206) (w 0x1b5431c88b30e82 0x23cc737834d114e 0x22ac39c87cb0e3e 0x6d400d810310d6))) (q (q (w 0x21ec3bf8661012a 0xc8414184b0812b 0x1986369873c836b 0x3eca04ac09510ad) (w 0x1ce631086290cb2 0x250239ec3a30799 0x314065813700ba 0x4040988940826f)) (q (w 0xbd23a0c0c50196 0x40405b477f80a2 0x1f2e0818db0816f 0xc4a406c1af1b51) (w 0x221a4a0c59313a2 0x3abc10a49c39386 0x198633088aa93a3 0x18e400d858b1309)))) (q (q (q (w 0x7cc2728316930b 0x24942c583711452 0x4dc435437189e6 0x1e0c0c0813d115e) (w 0x4de1b888970e3e 0x62c7af822d1a45 0x1d0444b4a07909a 0x14bc25b8e15140e)) (q (w 0x4dc07c81310a5a 0x30c1b887830fb2 0x270c04a888709e6 0x270c2348571130a) (w 0xdc636a87f4826f 0x6bc1064137826e 0x4dc00d88a68ae3 0x332c50d8446826f))) (q (q (w 0x111e27983551a7a 0x40c22389d9112d 0x208473289308e83 0x37ec0f08e86930b) (w 0x786279810311e2 0x2b2442181a31309 0xf341f881e10e3e 0x18ac33384651bf2)) (q (w 0x13941a089a50d1a 0x1d0444b86d510d6 0x30c2af8661088e 0x40c04a80c50196) (w 0xf7c45b4095826e 0xed20f0c0950036 0x226436a852108d2 0x4dc08181e1088e))))))))) (q (q (q (q (q (q (q (q (w 0x25643d801b012a 0xe3c1c5835117e5 0x786159880c826f 0x27420f2c66503c9) (w 0x27821dac78d0e9a 0x25445943df831a 0x198435f81e48cc3 0x7940a888be83cb)) (q (w 0x11ba04ac0950036 0x1c4c06a41518872 0x5c16940d58dca 0x2ac06a41e581aa) (w 0x198604a88568157 0x1c4e1ad81d114bd 0x1d06143828b107d 0x2ee2406c1111edd))) (q (q (w 0x7946604107820e 0x85450282d883cb 0x261629a8176907f 0x195a4d2c5951879) (w 0x2c24660446388c6 0x16240d549c38272 0x5da4e8c5a70357 0x2341ff816f095e)) (q (w 0x12be24e8c7287ff 0x2932502c43f0c69 0x220409f4a078c3a 0x286e2728cc69103) (w 0x1cf2512c45b0aa9 0x326c2e8845b1216 0x242e4bb85a71962 0x294417686190ad9)))) (q (q (q (w 0x118e24e84628adb 0x15b6434861d0ad9 0xb7a434c5dd1961 0x14746684a2981de) (w 0x15b6081856c9473 0xe447374a4d83ae 0x293e24e89968723 0x35ca528c49d0cad)) (q (w 0x107464a4a5b84e6 0x22bc2c288ac94eb 0xeaa545c86b14f3 0x220a197c32f078e) (w 0xe32441c5d51472 0x5ba51cc35704ea 0x185465943098612 0x38544264ab39496))) (q (q (w 0x2ae60eb8866956b 0x28fa232c0ef08c9 0x2afe1c7838b0506 0x51a561ce410995) (w 0x17c76a4acd80ce 0x2b8e02f8b2c95af 0xffa582c05f0425 0x10c44f842998532)) (q (w 0x27c62de8e2087ff 0xe0a58ec1051de5 0x2aca592c0cb018a 0x10fc52a4ab3924a) (w 0x1bbc58e8c4294ab 0x2cb61a78a3f095a 0x11ca598c0c5121d 0x381259bc1010766))))) (q (q (q (q (w 0xad41134b5b8876 0x2dce1448efe844f 0x31925bdc2650439 0x13cc0818e971996) (w 0x321c012800c971f 0x2af47274b91829a 0x1aac53f4abd8b26 0x1fb253fc90305ea)) (q (w 0x3aac17a4b9f892e 0xd34275869c9747 0x38ca5dcc2f50fa6 0x17445c94bcd8b2a) (w 0x2f6e0d38cc29727 0x242a5eec73d08bd 0x33c09c490b8da2 0x2fd60e88ece97bf))) (q (q (w 0x3525fcc59d1891 0x312206acabb1e3a 0x249441686990bda 0xb54258875d15e2) (w 0x14f25fdc65b0566 0xef25ffc50d19b6 0xbec2e8847d1602 0x7e2600c5790afa)) (q (w 0x7e62bc857700a6 0x882602c50f1959 0x3a3a609ce6300ea 0xbda124c5570492) (w 0xff41e64c15958a 0x308e08c814a87fb 0x33409f801508a9 0x1f6c4b087e50e52)))) (q (q (q (w 0x29562698a54986f 0x4609e80110271 0x15b60ef83b30ad9 0x1c8c5d380110705) (w 0x463c1878711e6 0x872614ca3f1851 0x8760e18559004a 0x321c421810f18fd)) (q (w 0x2052621c14d0292 0x1d2a029cd8900a6 0x2dbc59c474b864e 0x12ec1e248158396) (w 0xd400a88189673 0x4e409f845508a2 0x9e413d8bc8988f 0x222c00d888884f3))) (q (q (w 0x1d6440085a49117 0xc6443e82de8b4b 0x162c2ac48018596 0x1e04136892290fb) (w 0x2aaa3c0c22d03e6 0x1b6c4cb4aab822e 0x197c32e8e809793 0x314e1918388989f)) (q (w 0xe5a62bc2871d71 0x31960d38c5995be 0x1572635c17d1455 0xb540d6861717f2) (w 0xe425fcc32305b2 0x381c4f143918566 0x203640681ef043e 0xb324f1c59519b9)))))) (q (q (q (q (q (w 0x2eb2166c6370d7e 0x109469d4bad8b4e 0x131e1ed84c698df 0x42a240c48109f5) (w 0x42e15980c901a2 0x114227dc0c91de9 0x18dc67c4c7f886e 0x2e3636e8b8c9907)) (q (w 0x2fa25f7c35917dd 0x32f25f4c181050e 0x136c23347b58f6a 0x29760cd8a5c991f) (w 0x324e145817d071d 0x272a59fc17d167d 0x19ea4e5c4950232 0xc9451f4c95897a))) (q (q (w 0x32ce35f88e2992f 0x1bba661c2b319fd 0x1792663c0c7019a 0x332e2be857704d6) (w 0x207255cc5851571 0x20763b787730fe6 0xe761cb89af0739 0x323a65dc51b1975)) (q (w 0x1404689449b8936 0x333e30a8470991f 0xe32502c66b1409 0x19c0064cdb947e) (w 0x39bc002406780da 0x1b2430f4ba5974a 0x10cc3da88ec8c3f 0x250e4a18b408f6b)))) (q (q (q (w 0x2d341724cdd8cfa 0x28ae0c18a2a99bf 0x1f5e4d888f90fad 0x11842338d271231) (w 0x2d363128b4c9233 0x14c2675c6011935 0x75c3754cf58986 0x379267cc1030dd7)) (q (w 0x100c04f4cff8dba 0x100e0d1809f8152 0x40c5248b090279 0x344e31e8b8c9613) (w 0x1654693c5a90aa9 0x354614a8ade9a77 0x1c626abc1ad1491 0xc8c5464719850e))) (q (q (w 0x48c094800c9ab3 0x35be271845e9abf 0x1cf26b9c3cd0e7a 0x1b7c6744d838a32) (w 0x29ce5398f1499d3 0x150c26684d707f9 0x102c24143fd8a7e 0x1212266c6450aee)) (q (w 0x30aa2a1c4070816 0x100c1e6433f867e 0x2752201c4e309a6 0xfe473b464589ae) (w 0x167c733841893ab 0x1ec42e685f90bfa 0x3be43cf879d100e 0x11c40eb820707f2))))) (q (q (q (q (w 0x2d6c21d8e0b04b2 0x1740818005174a 0x164146420780be 0x1c0c377875b0202) (w 0xe3c1c582550eae 0x57c1a5816680b3 0xd2e36d8b7482bf 0xe2e20e86db0a75)) (q (w 0x1cf21fcc54b10f9 0x134c23044198a26 0x11c61d48f4a883b 0x52224dc0e90935) (w 0x39543db4513893a 0x1424387453b8a96 0x118401287fa8b9b 0x136c24d8c87029a))) (q (q (w 0x126e24f80e90342 0x1d5a13ac2751d41 0x300a387ca391812 0x17d45bf479d89e6) (w 0x39cc4ed45f59a9a 0x332c37085e5003e 0x1e7e20586390d52 0xd2a3d8c3551d71)) (q (w 0x249473e47b7893e 0x1ad656886b48ff7 0x17e2403c26d0465 0xbfa43ecb411f62) (w 0x15a40e783ad1392 0x20746bc49c98ad6 0x276e0eb85851f22 0x248a568c4971a89)))) (q (q (q (w 0x248e23e8781164e 0x28ea5d2cd5f1871 0x342a51dc7730fe2 0x9344034c038926) (w 0x183e18386110c1e 0x2c0a403c4091d75 0x70c2ab855907ca 0x21de26088769607)) (q (w 0x14aa602c6cb1809 0x30e62608a439486 0x5fc56484171841 0x18dc5b58c909843) (w 0x20b472f882296d7 0x2fe05f83149abf 0x10626bcc2891d11 0x28ec41a44198a32))) (q (q (w 0x2dd251dc6991076 0x18f45d44b758dba 0x364631d8b8c9753 0x2b7a3f3c7e711c9) (w 0x1f9a14bc2a3052e 0x332a3f3c4f30206 0x35444084d93878e 0xa5c1cd48119686)) (q (w 0x36564cf85309aa3 0x2f4e5e98d43077d 0x350e09586490919 0xef2634c64918d1) (w 0x120a029cd8900a6 0x362631d8491087a 0x324a6cbc8df1321 0x18546a9496992d2))))))) (q (q (q (q (q (q (w 0x114400c8a6e9b47 0xbcc2464019889e 0xeb42b44da98c66 0x10c621886190906) (w 0xd862a5858d06c1 0x36c60668819089d 0x33be68a8f7319dd 0x58a269c4d30ea9)) (q (w 0x58e14a82a115be 0xfba14ac66b1869 0xfbe041873d0b52 0x2862270c6c109c1) (w 0x199435b8da504da 0x33146778c0e8eab 0x340250cc43d0922 0x9b42f24cc586aa))) (q (q (w 0x36961aa838c9a03 0x37262a5858d1f31 0xa601483e70755 0x372e43d80e710ad) (w 0x13e477183db0ea1 0x30ec34c86790cf6 0x2bc4492882d1c42 0xbda6e6c65b0eba)) (q (w 0x4644994dcf8c5a 0xc1c12182609267 0x33b4630848884c3 0xa841b28f0898c3) (w 0x3bac5f643658316 0x121c2428633075a 0x9b417f4bed8256 0x154632381f30aa2)))) (q (q (q (w 0xc1e15e830705bd 0x2d418380bb1701 0x2f2c0588b80816b 0x2d431a830b0622) (w 0x2d615e854b0c8e 0x155c12680df05c5 0x152c0f98233038e 0xbea05dc0b5057a)) (q (w 0x191c05d82bd0162 0x155c12682e28163 0x4842a840bb838e 0x2d405880bb0466) (w 0x13a2058c2bd0a96 0x2ea05ac1cb15e6 0xaf42a581c715e6 0x7dc58087ce81bf))) (q (q (w 0x93615e854b0c8e 0xc1e2aa86010625 0x2d4058824d0019 0xf3205ac2bd0a96) (w 0x18d421f873d1a4e 0xef402882ff0622 0x322c11982bd0aea 0x191c05a854b0f7e)) (q (w 0x2f94183424d8ba2 0x9342be81f71676 0x191c05a80b10a96 0x340e58b3a849b) (w 0x152c2bc81f7060f 0xc4e32380b50162 0x71c05d84590ab1 0x2c9c35883770c6a))))) (q (q (q (q (w 0x1f3c028855105fe 0xaf42a5830703ee 0xc4c32380b50162 0xc1a05ac313049a) (w 0x2e0a05dc54b0162 0x16e2126c6470776 0x155c1e683330ba2 0xb45f283a705c6)) (q (w 0x1562016c54b001a 0x8cc507802d1652 0x15f42bb81f301be 0x2ec05882bd0c8e) (w 0xb62a580b5049a 0x7cc4ce86830b71 0x283c22182330c6a 0x2bcc1d382e3079a))) (q (q (w 0x340e585590aae 0x2c415e864701be 0xedc2a5824d0176 0xb62c580b5005a) (w 0x2d02058c44314f5 0x14140b840b5966a 0xf2c2f240bb82ae 0x71c6d340df8ce2)) (q (w 0x176c50283cc82e3 0x216400d885a860f 0x21b400d886e8627 0x18d435882fe8667) (w 0x13a639e855488b3 0x191c2c58a7f1601 0x35ba341c05103ee 0x34841fc47cf8c66)))) (q (q (q (w 0x162c2a5873d09d2 0xfb41f38c9a90db 0x2c9c118867087cf 0x135e26b83cc87db) (w 0x147a437c2c3135d 0x2eb24cec3c70792 0x26be2d38e751616 0x335c2bc81eb15a5)) (q (w 0x152c0e08af315ea 0x162c29d45918b22 0x281649b8c428a77 0x1d52507c1151599) (w 0x115226fc4df0d86 0x97461d4a7b9b62 0x26d42294a7f91ca 0x40c4a382ee936b))) (q (q (w 0x5540ba49478866 0x2b3631e8c7282ab 0x14ea580c6d51899 0x1424352453b8abe) (w 0x26f60cc89bc8d4b 0x299240ac0f71029 0x16245c94a658c7a 0x110e2218c8e8b13)) (q (w 0x1332238c0f308e1 0x98430744cd876e 0x46e08d8c768c1f 0x25620b1c1a302c5) (w 0xf4c6f04285850a 0x28160978a0492b3 0xa02323c6471801 0x19244e4427984f2)))))) (q (q (q (q (q (w 0x3d3456087d68503 0xc8c47c839f089a 0x57c1238166889b 0x39940af4167804e) (w 0x141440249c99a6a 0x2b6400c4805899e 0x3d4c0e08faa9583 0x180c1114b0b8a96)) (q (w 0x2c2c2c88557004a 0x16462a58f530382 0x20d40988a1308dd 0x13cc2de8a4b129a) (w 0x4f407f8f3c8c07 0x2f3c1074b29827e 0x136c24c861e966b 0x2e066e088a89677))) (q (q (w 0x34da5c1c8a70dfa 0x21ec3698b8301de 0x534011800c9707 0x6841728b93990e) (w 0x4bc18c89991b96 0x24a25d6c87b093e 0xd3444386bb0f42 0x2d444568eb90f62)) (q (w 0x2e0c4358287175a 0x1b6c44b88b1115e 0x22cc24f86df0da6 0x225a3d0c87b18c6) (w 0x196c51d835511de 0x6c45788b10b7a 0x22b445381d70f6e 0x18e42c1886b08c6)))) (q (q (q (w 0x195c7df88870c4e 0x1e844cb8653132a 0x21ec24f8c631166 0x3860708d3288c7) (w 0x27523d0c5951a39 0x11bc26284bd03ae 0x114408382ed197a 0x1c7c4b088f311e2)) (q (w 0xacc08184330e42 0x2b2c45648ef819e 0x32f40e781d7075a 0x10cc47988f105da) (w 0x382a4cac1030566 0x262479182031f42 0x17c4ca875d0f66 0x33c4778ef70276))) (q (q (w 0x6c45881030866 0x32f44ea846e8407 0x1b7c1cb48ef8206 0x17743f149958672) (w 0x8d428786c90d72 0x225c1aa8a3f1166 0x4f4663817b132a 0x38aa4eac34d0276)) (q (w 0x1b2457385410cd6 0x225c1aa88b30a1e 0x27546c281a5132a 0x1ca4101863910f6) (w 0x12f445588ef0f92 0x10cc25b84c1098a 0x40c097801b1162 0x25ca4cac8ad069a))))) (q (q (q (q (w 0x114457b89c5070e 0x2a6c11a8a3f198e 0x1ae45738b970bba 0xd54459850f0d92) (w 0x40c00d88b10866 0x225a4b9c639069a 0x41c4ca897316be 0xbb40eb88ad05d6)) (q (w 0x11a422582170206 0xbb40eb88ad025e 0x351445649738206 0x4bc23484a110d6) (w 0x8e459649958896 0x21ec04288970302 0x30c06680c7019e 0x1e344b088f908a2))) (q (q (w 0x96421987c90f82 0x25cc4ca84c110d6 0x22c408182eb05da 0x225a042c8ab0036) (w 0x15404e88b3195a 0x11bc2b284eb09e6 0x21ac2198085197a 0xbb44b989951156)) (q (w 0x160c68840558206 0x2161aa809d1166 0x18140cd8f7f0735 0x15404288970dbe) (w 0xbac1a6897310d6 0x317c65e40558206 0x1bf2042c5650ac6 0xe3202ac0550566)))) (q (q (q (w 0x331c5f98e59192e 0x1ca43c680b7120a 0x52c02485cc84b3 0x272c24a8195169e) (w 0x18bc2ac40498232 0xb0c79c8232892b 0x79c56945638c62 0xaf47ad8af505ee)) (q (w 0x62439945658382 0xa2c6d245cd8a2a 0xfa464d460582fa 0x354a399c3e30dfb) (w 0x306a4b9c5790b76 0x332a4cac06102fa 0x16145c249d5877a 0x12d60ab84b495ef))) (q (q (w 0x191a490c2c51241 0x248c739464783de 0x1fb43ea8663080e 0x1ff431882c31206) (w 0x75c1a2466383de 0x1b743fa43458206 0xef40288a0c8fab 0x2c9c203809304da)) (q (w 0xf1c0038fc48127 0x1ff62a58ccb1856 0x1c12481c3bd1855 0x1c16108820f0512) (w 0x24a506c6dd0545 0x276a596c7fd0326 0xaba4edc10309e6 0xe5c12186b516b2)))))))) (q (q (q (q (q (q (q (w 0x326a157c36d0736 0x173c5b5436d87c6 0x145435b46b58d8e 0x6c41c14b598cd6) (w 0xa40de815e96d7 0x152c4e48c9b0aae 0x152c5818b0a9393 0x2e164ce81769707)) (q (w 0x4fa507c191141d 0x33d256bc13915ae 0x13c427683c5146a 0x6045e04b979da6) (w 0x17040e9856a975b 0x170627989108ad7 0x2f2e18e82b919f9 0x464b38011172d))) (q (q (w 0x3a8423f878b03b6 0x76e0c0810304f6 0x4608180110f15 0x354a23fc103120d) (w 0x251c3b985611076 0x40c219808505de 0x63c5a5408586aa 0x20ec3c68cc48ac3)) (q (w 0x39cc5b48c2a920f 0x1304219844e9697 0x241e4838d2a979f 0x3662029c5e100a5) (w 0x1a4c1738abd08fa 0x13b421c8964957b 0xa962d582a492cb 0x20362c681bd1019)))) (q (q (q (w 0x91403a80251c95 0x203410d8aeb053a 0x163402884e7037a 0x1bd203ac1ef1b32) (w 0x19da273c2331536 0x1636261852b07aa 0xcb4157c811055d 0xd4c37d432d8d9e)) (q (w 0x203626d8cd48d9f 0x2cd214ac3cb0529 0x2bae0e887730e9a 0x142e281850b0799) (w 0xdbc498832b1911 0x2db46ba82e48657 0x2b7c0b1833c966b 0x25842f587c4867b))) (q (q (w 0x17ae26084511512 0x361c6b3807507d5 0x2d24525407583de 0x1b740c98d5087d7) (w 0x2d265c688ae8f8b 0x30e4208860f0f89 0x196c0c982a30632 0x18dc32588b309e6)) (q (w 0x22c445786dd1692 0x24d449c89bb0036 0xa8c5ba88ae8547 0x183e26084508547) (w 0x2aba325c0f31229 0x33c6f447c58dba 0x1b7414b87c4922b 0x7f23e2c8af052f))))) (q (q (q (q (w 0x6343e241fd84ce 0x1f16279887684cf 0xc7c12e803d1441 0x32406880b3064e) (w 0x196c3ce8d9d18ce 0x10cc27987c51526 0x1854059403d8982 0x12d212ec4f318ce)) (q (w 0xf643ff44b58a0a 0x1ffe643800c8f8b 0x3243bcb8918b1 0x22e2092c12d024a) (w 0x1b2c2f2412d819e 0xe8c2dc49358dba 0x162c2a583f90aae 0x10345524a93839a))) (q (q (w 0x2abe1168c3f0bca 0x24ba5a4c2c90161 0xbc39749af935e 0x155c0e58e8e8e5f) (w 0xf1c51385b90756 0x15dc11681f5077a 0x7d62a581f90af2 0x9bc5bac05102ed)) (q (w 0x101c5938d011d32 0x284c50382d29713 0x371c41d883515e2 0x24d430885e4940f) (w 0x8b41d583c707ba 0x155457e8e8f005e 0x26be48589ae87bb 0x4da600c31b1c4d)))) (q (q (q (w 0x191a09bca391eae 0x152c2c587bf0ac6 0x7dc3bf8ca88ac7 0x35645f2834d0c8f) (w 0xb443d82b1058a 0x18e444942b1835a 0x35dc61987828eff 0x3409082f9069a)) (q (w 0x22cc32d82b10efe 0x18042aa8557005e 0x32446e985bb0c72 0x21ec0c0858b0a96) (w 0x59a158c7f5005a 0x62c2aa855708ba 0x19ec41e859d096e 0x1e3447c8a2b1892))) (q (q (w 0x196c6e3883b1066 0xe1424e885110ca 0x229c3bfc87b0646 0xf8c03c4851916a) (w 0x6ac124802f0756 0x1fd430085550aae 0x112c2a5858b1922 0xc8c26084b30186)) (q (w 0x371a03cc02d10f6 0x16ec03c88651482 0x152c6e9858b1922 0x1304016887b0646) (w 0x22c4158885680f3 0xac442880791376 0x162c64885bb0ac6 0xb4458854b1ba6)))))) (q (q (q (q (q (w 0x229a03cc58b0fda 0xea437e42b18752 0x162c2a5893d148a 0x11362268afa87c7) (w 0x1fd2300c58b0fd9 0x148465486830dc2 0x1b82341c079070a 0x4443fa82f90d56)) (q (w 0x152c64885210c72 0xf32088c2c50b16 0x19ae33585e110da 0x128442d87010efe) (w 0x18e4341800d0222 0x32442dd8521005a 0x1e41c2858b0a96 0x2aa44a041118c02))) (q (q (w 0x1a0c08888b08d07 0x19ac06f41118a96 0x8b42a586390e02 0x19ae0168a93045e) (w 0x32a4028895d164d 0x8b4335800d03ee 0x44409784a11526 0x3244290802d0d06)) (q (w 0x180403c858b0a96 0x4462dc8e8e80a3 0x1164357801f0919 0x18d47e283c70bca) (w 0x3416284450aa2 0x144248824d024a 0x162c2a58c910c72 0xbe2028c60100f2)))) (q (q (q (w 0x139c1bb863308ee 0x162c2a586390d36 0x236474f88ba88b3 0x2a7432d88be891b) (w 0x1d0445881811d3e 0x9bc0518857091a 0x124422c85e51afe 0xf9c3008c91092e)) (q (w 0x162c29083c713ee 0x16d42ce80790a96 0xfe40e180231936 0xb443d8051074e) (w 0xe3c30b8e42891b 0x6044588323153a 0x6b42ce874110ae 0xb443d83f90386))) (q (q (w 0x332c2738449093a 0x7cc1d38c9b0b6a 0x1c1e383bd0afa 0x1e42a5858b0c72) (w 0x144004848d0792 0x282451545518c02 0x21341918d85170e 0x6b42a888d910e6)) (q (w 0xb443d83f90386 0x139c224849d039e 0xe9c64d85b51996 0xf1c1de857d03e6) (w 0x152c2c58639000e 0x2424683c900f2 0xbe22a8c60100a2 0x154405480a302d6))))) (q (q (q (q (w 0x139c1bb82ad0c66 0xef42be8ccb03e6 0x16d40e18023091a 0xe9c4fb8c9b07f2) (w 0x152c31c83c707ce 0x1e41c285210b16 0x10aa051c051000e 0x3a7c158416b8802)) (q (w 0x28c51388571162 0x14403c858b0a96 0x22a2156c02d10f6 0x20a44b7844f0866) (w 0x22c445384c11e9a 0x155c2ce82ad092e 0x289c522839f17ca 0x152c016887b0146))) (q (q (w 0x2430080790b16 0x248a028c051000e 0x38d46cc8683157a 0x1e62c5854b03de) (w 0x348a051cc6d1245 0x7be33f8cbf08ee 0x1fd45f285571636 0x14845a884a1049a)) (q (w 0x1e401683f30012 0xab62a5858b00a2 0xab464d85b303dd 0x332c1e3840b1b52) (w 0x1fd425080a30afa 0x3244290863916a2 0x1e4028858b0a96 0x16cc1238c1883df)))) (q (q (q (w 0x7bc4a884591636 0x19842c5854b1152 0x7be443802d00a2 0x2c6c2f281c9065d) (w 0x1e408b8d230f02 0x324401681ef138e 0x221c028858b0a96 0x1c0449e800c83df)) (q (w 0x8b4747867f0d0a 0x93421e84cd0bca 0xb403c849111c6 0x91e31c854b0b16) (w 0x144126c6611151 0x32cc12342ad805a 0x32440f78d6b055a 0x221c028858b0a96))) (q (q (w 0x1464438051135e 0xb471e89d11665 0x91e2b18e3483df 0x344c028c051112d) (w 0x33c48e42ad910e 0x2914335800c8563 0x24d459383c71952 0x1b2c36a858b0a96)) (q (w 0x191c1de432f8fea 0x7cc2ef826d1596 0xcbe5a88491065e 0x1d21dec9251b8d) (w 0x299203ac58b0cc6 0x37c31a8ba905b6 0xf1c1e58111045e 0xb431c8b79126a))))))) (q (q (q (w 0x324403a832f0d96 0x162c3fa86d50a96 0xf1c00389d485b7 0xfe4513824b039a) (w 0x162c2a586391936 0xbcc1788a3687cf 0x2c9c205840d0afa 0xe9c088822d126a)) (q (w 0x152c648802d0c72 0x1fd436586d50b16 0x1e042f2445980ea 0x11647e289df078e) (w 0x148401684a107ce 0x1d419786cb16a2 0x1fd436a854b1922 0x36a2197c2db0b16))) (q (q (w 0x28c2be8ccb0816 0x1b2c03a82db065e 0xab40288b510fea 0x162c2a586391922) (w 0x4bc10b4051910e 0x1fd436f88aa80eb 0x85e24988aa8147 0x196c16c89e90cf1)) (w 0x229c4598323019e 0x85c5a842ad912e 0x5b7 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,3099287203109908037636),(8,53337808911873974398702570825924681734),(12,102762089273523743618613324),(13,16979255381),(14,128450877253388956818538501),(15,127006949040225),(19,98967322140813),(20,14228693133),(22,15503646901),(28,1842034374364053553),(30,38388006895679902000259104),(32,125730867955240634914242567),(34,999917878961578119),(36,123709488218265),(40,15502942262),(41,140203907670230),(42,11437742481871408128025),(44,29233155003406809704853298819714185436689856610308),(51,84122438606985),(58,1040454673587929113),(60,131956898980009),(66,2576168108771450962651477491245081),(73,42207978933217037973738369961749438624),(74,9335092931777203462169),(78,761165517469425729),(79,7637744768020833730696),(80,1085481319381696648),(81,15503728736),(82,8892267488468502978700),(85,3099161103420054618116),(86,12544200348019135275027),(87,619044376919488645341228990619),(88,9335160511064878801074),(89,38387896215219308503482400),(90,279794096136858633875023380488),(91,10330568516987066195975),(93,1013430322749120654),(94,100067639189659),(95,9076816015442857910427),(105,6896247072506069346548771553730581),(106,309513120224451282288920018948),(107,10330559509787811454981),(108,124807321936022),(111,76776087835077566113726638),(112,120960776315027),(131,11437373169107428777991),(132,972865490711117956),(133,6287759928510736227634058669236230),(136,623994323909315712178925699240),(141,7969961814378463568007),(146,118209782145156),(150,8486457093106046279701),(155,122113314269277611119419424),(160,314473646385435442613234032681),(161,31133160660864922755940356),(168,1540282755714834454),(170,999903583431557262),(172,8117414171976418877580),(173,72241841050086835198623894),(175,623988277804270929959900577932),(176,104465886945415),(177,990898032773046412),(179,623988277804270927761212965012),(181,1080995317242536140),(182,99517749108884),(184,1017926228882399405),(194,4990064567963310287404147288637573),(213,8892393620046341374120),(218,38387564029689350561570836),(219,1315111018065862660),(223,103366241099909),(226,12148121733),(236,11437841569857290018857),(237,2535581004224998450827180892348441),(240,51509349549918677013035279974718914564),(241,1022608598670229528097451335705),(242,6247190149987231109247751772323846),(247,1139543212379766967),(250,41875671934270506810973515187249135784),(252,609138438975003871658447847592),(254,1035932929870848134),(256,1072075721353374567144484126761),(257,3210116305033915342873),(258,28412966863738020437499911),(259,151403595324414949517389321259228282931256862263994677491275005961),(261,3434695890948789961608119174969504589171277830),(267,14564384864),(270,8560307160485383684229),(275,93089686452797546451582982),(277,4648863265240792809516),(284,114859759342597481028755488),(285,7464233777429770646554098381996108),(286,17114652897),(287,11363685274753373192237),(291,132506654793897),(292,8707908162161353228429),(294,1139537713680515224),(300,71947000788486286987382497846445211673),(302,38386973855493774584840214),(304,12819341489),(307,1581168),(312,140754468700334),(314,96717644530288697423503385),(316,277325772619590373231521382449),(320,59487334344221021694586083048166318178),(322,2398355975300804952081),(330,77380661402831324217852123),(331,16174817440),(332,42207877481547381159018757182532493448),(336,106115355779217),(337,12953264240),(338,9445818460806795600017),(340,8191210148325296963726),(342,628937620109525488630088630297),(343,633902378211994187649061814432),(344,102763306790158905553362969),(358,9408979020254427988142),(365,15503908960),(378,104465886920854),(382,2892073),(385,12544848946634322255954),(386,126035017979635242799349786),(387,631423777792034362898995839154),(388,7010614031154278482062),(391,14020088513050473570349),(393,1139528367697231896),(394,1108009767241474203),(395,1139548159443656878),(405,106115691356308),(406,77078097879504493567467680),(409,1139528367697362984),(410,17181769782),(411,1148524020670898357),(413,16980123688),(414,66498041373285356730941576),(415,609136625549358428175966994583),(418,255041945365559174463708405780),(421,16175079640),(431,972895730905170070),(432,127008022798471),(433,106115691372716),(434,869292044929081486),(435,140200686117036),(438,129757876035789),(440,16980435137),(442,12819292332),(443,140200551833772),(444,17114325164),(449,224851335888900),(453,8892344075504718643407),(456,26296424243129542303227924),(462,9445602263833949544608),(474,8782540869556344792471200375939080),(476,999917878962151559),(478,15237582630763625193559),(482,224306412503116),(491,140752992338016),(494,42207836946444176293047526354150817957),(495,1153060607593291964),(496,9482761485249768923272),(497,9298240004068273201285),(499,628949711139086505842167939240),(501,945894393560867997995703713862),(502,76776087835077566113988807),(503,596753597899371894327016530065),(505,626467785914823264191076696196),(506,2576175538829538314154138227048489),(507,886471457437845056170932953120),(508,15503753380),(510,77379554490087315307290784),(511,990909025943068755),(513,66801010715975157009186952),(524,122609976647877),(526,986407079945846932),(527,77379554490089513927573649),(534,131956429430928),(535,1071984270166769830),(536,7261711771709979369254528056352851),(544,14295687315),(545,9076811514592278274183),(547,38386973832963681350492182),(550,8458339246683301429941987728334869),(561,15100747828),(562,8117526774614708363417),(568,959356890315292805),(575,11843201538727830822919),(576,3542202753600629358668),(578,999917878962077846),(581,314474553079800153585719410768),(586,8560280159230396498068),(589,15101239449),(595,1531276106215890964),(598,217707194990636),(599,1139545959950721177),(600,38385793119740276307787796),(601,4612100396326377136148),(602,137454054760658),(611,4021822604766240997454),(612,4169401060404111065105),(616,1139532216055480524),(617,986405427121127564),(618,1153060609606770876),(619,1013431426824708302),(622,15101305038),(623,1148557009711014110),(624,1148557009375371469),(628,8707908162163903733966),(637,1787975784867209222),(638,1837537923642941517),(639,4649007398023202455628),(645,140202833862860),(649,959354691829022868),(651,1148536116775346326),(669,15973802110),(673,1076479072627450006),(676,279807698323500492044639010848),(678,16980386005),(681,16980287669),(688,1153045214162190541),(690,8560244117788121538729),(691,1148555360443424943),(693,108203030288100962167283753),(694,3837386685925652897799),(695,108202919607636518030991401),(696,89462466222551896017911816),(697,1044959372122824868),(701,2089201),(703,9335097463418404642985),(704,16980386007),(708,1108018014988132550),(710,114860939934234693262360653),(712,8892375605649375404201),(715,72846340961463739788607638),(721,4132561606655657492524),(722,4575283464424686731308),(727,1153060609002799278),(736,38388006895679900658098201),(737,626467785914823264191076696199),(738,1000293939306747561356342763552),(741,33854018585810625662386222),(742,1148538314254655638),(746,1153061708514320574),(752,17114652879),(757,2535603291982294453978966109339668),(759,106389641590200916993515552),(762,2576145827361974932342054689685536),(763,1153027620096802976),(765,100616992293017),(769,21103969166862767283573406774688161813),(770,96718751551107551914565649),(771,1107986125795016852),(774,135255501316249),(775,12544348973407935283220),(783,140202833838296),(791,1022438075987951764),(799,16980435070),(802,77380144799408472895103136),(803,127006345191559),(805,14295408774),(832,11400659830442998251558),(835,9482765988851678093481),(842,122113314206227216940310560),(847,34156250045217882449068076),(849,3121463),(850,123709488275639),(851,9482775003198496850098),(858,9408924972660920139873),(860,1153061708313116862),(861,104465887043734),(866,140754468946125),(871,14351859657960319279148),(875,139104395993269),(876,1139545960756027545),(881,342311506039324676),(882,213856219611140),(883,216055242866692),(884,9371909852130196578344),(885,11437445226701668032534),(886,124824616366432827151122451),(887,222652312633348),(888,3318039),(889,12147925126),(890,9224412492627606724791),(891,855771899660853271),(892,119996218021148796307800068),(893,213858904293420),(895,11843318661460032880688),(896,9224480046622218576019),(897,216057927548972),(898,49183728013831020999323606781685448708),(900,3318025),(901,3318029),(903,53171695937605381092073609553877737504),(904,4649011904371877331020),(905,11437553313092724973609),(906,108202698242201285109932073),(907,255041944849045820856086970372),(908,89464680079549715785760804),(909,1855536379099480096),(910,7748766888976957276835357435682910),(913,3449113),(915,3514649),(916,3547417),(917,9445746397716005191873),(918,3219739),(919,8892344070006422151333),(921,15503958221),(922,3350817),(923,960734560909759639418044620804),(924,115461677083684206663426110),(925,161079661477892),(926,119861063303365),(927,29319919473864323226796049),(928,756683909819277361),(931,11363577184513824161817),(932,3481897),(933,11363757328498919055401),(934,3547433),(935,220458121805900),(936,222657145061452),(937,117656267792479),(938,9445881522749001416924),(939,222105241501740),(940,224854020571180),(943,135255501217945),(944,68010194893611054185111712),(947,7748766872050630666602952947908646),(948,9445881522749001294014),(950,13614165527149926465544),(953,3547447),(954,26374619235),(955,2361457992901419450412),(957,2361467000100808409132),(966,3547457),(967,314465182133603519358027694100),(969,3219781),(970,3252549),(971,122113314269304000203890720),(972,3318085),(974,38388006895682650913603616),(975,2865988802518729323575261849421583508533747809),(976,16175079639),(977,77077581330138582339649705),(978,3252585),(979,217709342736460),(980,3318109),(981,762589200042650530363560067078),(982,11843372695856515293204),(984,314474553079777614144219832368),(986,26297272838395678129823769),(987,16175079577),(989,4612100396326712680473),(991,8892375605650314944687),(993,405366852517666853),(994,504463086280081412),(995,70126220933327874010955926),(997,945889557857517472536567668761),(998,3210116308882340356121),(999,972894631259308211),(1000,62871005569952444725706888),(1001,8191327264456335212694),(1002,16175128769),(1003,15385147558008749203492),(1006,2892057),(1008,38388006967742993730805780),(1009,140199880671404),(1011,38388006895679900456771609),(1012,117110136447123),(1013,1148518522240204950),(1014,15571026103),(1016,3449191),(1017,3481959),(1018,2097383),(1021,15237582630763826569278),(1022,42208100642530242623556380148752629928),(1023,7969714099905478410372),(1024,815249399357276221),(1025,7674638252319962153096),(1026,140752589643984),(1027,15436669071),(1030,8302034751048126169233),(1031,3481969),(1032,1153027619761160337),(1034,127557644492933),(1035,12282405037),(1036,3136320334185749331972),(1037,27808430103891370167140360),(1038,93998668456996079970009126),(1039,15384967400829514850324),(1040,633901772789642017670159401105),(1042,841837008782219359177322577924),(1043,31131979875570177766735876),(1047,3137877),(1048,9445881522749001416894),(1055,257509664014224383754369138696),(1075,124826276857169123925016614),(1076,140203236122721),(1078,571994192466255513928947007620),(1079,860288146155643045),(1082,628947897750361596845895303334),(1083,9445602264933259804822),(1084,10330613552982870097937),(1086,2292184664666115886695800855928864),(1087,8486186877130551762965),(1088,18135842811238431282331656),(1089,1153061708514320556),(1090,16980517095),(1093,1139528367697477686),(1123,132505581052057),(1135,12618036870511105556559),(1136,309514329740841444447195701270),(1138,1720444885033271358),(1139,1540282755446382614),(1140,28412966809682178847457288),(1141,11363577188362316300313),(1142,11363577188362450542617),(1143,6936836651420926546700975831457798),(1144,3383639),(1145,3383607),(1146,2547993),(1147,25691961310803128658108438),(1148,3416445),(1149,37782916796576829731733536),(1150,12987016787981905371153),(1151,972894631594008597),(1152,6287861431433450082987026082316294),(1153,4990047236500344315688310736748678),(1154,10330568524683647590420),(1155,314474552489409746191140593681),(1156,1153060609606951132),(1157,1139543212379775073),(1158,131404123218092),(1159,3468379716618840866835),(1160,38388006882169101775986713),(1161,314473646385412919117069566022),(1162,4612122914324513988633),(1163,972895731307806868),(1164,9445872497405791477908),(1165,9445881521099734130863),(1166,12544348973408069525524),(1167,1148536666665402521),(1168,104465886814355),(1170,3383679),(1171,314474552489432276284576596023),(1172,10268893316),(1173,140204713017564),(1174,141295566454848),(1175,16980517084),(1176,12953575596),(1177,972895729965277320),(1178,1157556509699743918),(1179,14563311640),(1180,14563876960),(1181,14563409944),(1183,314474553079809160784370073648),(1185,14056927926662725967904),(1186,141295700901952),(1187,26297272838396777641328665),(1188,140204712886460),(1189,3800421137435417001991),(1190,38387896273767753061204000),(1191,314473646385412920766806753312),(1192,140204712984792),(1193,37782141979267693317365785),(1194,7969682573058013659200),(1195,9445881521099733917889),(1196,4575211414528975315022),(1197,314463067251302467504370524185),(1198,140200014823574),(1199,140200014921878),(1200,3416405),(1201,29319919527918515348176916),(1202,3579082731498989207584),(1203,3514721),(1204,13023910258534990946321),(1205,1153060609606762702),(1206,38387195225417763256680495),(1207,3449173),(1208,115465033918161135642271766),(1209,63475626845966233275256259222272745527),(1210,1153061709319864508),(1211,139104396042456),(1212,3137857),(1213,69823731201487537983512728),(1214,1445689568937787430),(1215,38385793097219529056239648),(1216,855768051907453070),(1217,135802303979668),(1218,77681785922458677255782542),(1219,139103792062657),(1220,11363577185613537116185),(1221,16576921686),(1222,279807698175895012607363776544),(1223,139102718173331),(1224,3320765255823988736044),(1225,15101255873),(1226,257511174986999934456344789009),(1227,17181638839),(1228,12617949331),(1229,38388006873149807557795872),(1230,1144037465621446861),(1231,1589788262325731348),(1232,1148522370866495638),(1233,314467903397401868480129982505),(1234,17114734808),(1235,1387141674538803220),(1236,1787959290313760772),(1237,1139529467276443801),(1238,14832804046),(1240,3416373),(1241,1153060609002676412),(1242,25692699239116721896062996),(1243,8117526762517664243845),(1244,25692699239112873404039188),(1245,14563876950),(1246,1013423728363749521),(1247,19647369106213181461676036),(1248,1724914395571945504),(1249,18135916674775919785852948),(1250,3514709),(1251,17114833128),(1252,343044507402270541491348465627749764300948),(1253,123709488152729),(1254,3383655),(1255,4685909893919564873760),(1257,16980353230),(1259,17114529985),(1260,139103724642473),(1261,314470925933356879279032705049),(1262,972883634532065416),(1264,9445872497404247769248),(1265,8892348564808010104964),(1266,215421214167891416914290016281),(1267,117111210000518),(1269,13208364209916567248966),(1270,1391681012522254396),(1271,96725429056282854917668884),(1272,14093884491596093415511),(1273,314474552304843223513463930918),(1274,127558517137613),(1276,11437553318590417354790),(1277,869298093920936096),(1278,84122639843460),(1279,9445602264933125587089),(1280,38388006895667805359087654),(1281,1148555359906676919),(1282,720660062951604240),(1283,2576175537922622588514282166984740),(1285,1724931989905834064),(1286,132504104698016),(1287,84122572824711),(1288,1400688211777126460),(1289,3449175),(1290,1724930340168548422),(1291,999903580948406414),(1292,122060556394709),(1293,1153060609606721729),(1294,38387896201690914952200230),(1295,3320765255821304053764),(1296,2140029502323630850052),(1297,139104731668712),(1298,8707908162164105093333),(1299,9298240004618700030148),(1300,959370086871089305),(1301,11806353092076122742801),(1302,139100905971886),(1303,3449129),(1304,9445881489759759761553),(1305,13614165527149926465572),(1306,1837530776884428881),(1308,11806488200064071442464),(1309,314473646274736963220564008998),(1310,37783433377471237355864141),(1311,1819489987813892140),(1313,37783433305411993916276796),(1315,79167588868105),(1316,1387141674270367780),(1317,14093884496544566927454),(1318,31435871731111196889522201),(1319,140751784042649),(1320,140753059356825),(1321,1265559329550417942),(1322,17114554581),(1323,16980336855),(1324,1139538264241840292),(1325,10921269704093625294886),(1326,9445746394417134698689),(1327,1396149973036736550),(1328,7674768860557446594696),(1329,16980091054),(1331,3121495),(1332,3514711),(1333,3137895),(1334,29319919505397767626555414),(1335,405366852517666820),(1336,9076653868811292082326),(1337,9076667379610174193814),(1338,9445818456959310561487),(1339,11437553318590417379366),(1340,131956831232041),(1341,841827035144207538489986850822),(1342,1711437685778513980),(1343,1720444885033271343),(1344,140753998979285),(1345,29319919527907518889558048),(1346,990910679572709509),(1347,37783433354950489835978820),(1348,37783433354950489835978772),(1349,131956831748201),(1350,19647332235247982129479712),(1351,19647332235247982129446932),(1352,37783433305411993916112928),(1353,623994323872363664041674342532),(1354,15571017941),(1355,633898146602654644319360024744),(1356,99517480640660),(1357,140204578291884),(1358,37783433354935644281241632),(1359,16175128801),(1360,28412966863738020437475350),(1361,28412966809694825110355993),(1362,7674638263316085088398),(1363,14020088513050473668653),(1365,118759537975444),(1366,12953575613),(1367,76775645059141412754555025),(1368,17181450416),(1369,1022593785491953435013056020567),(1370,1080943082923106385),(1371,574472488588319747308102787092),(1372,124826276857168573564903465),(1373,218254266122244),(1375,122113314206227216806109216),(1376,69292905609075866896504681360641376334),(1377,4575211414528975290444),(1378,1153027620096827559),(1379,1153061709319733421),(1380,10330613552982870114321),(1381,15503769766),(1382,139102718009527),(1383,2109610786955640634247433762897928),(1384,127008022798489),(1385,12685058222),(1386,9076811514592278274246),(1387,123622995624112820179902484),(1388,15385147574503235821645),(1389,4132561614353581309996),(1390,17181450385),(1391,12953559214),(1392,15975348768584749072392),(1393,10330415394599735599109),(1394,103366240927878),(1395,9445881521099733999806),(1396,1040433780048076967),(1397,130870057143776410199203876),(1398,7748358370275519310749349790457905),(1399,4612122917624860639254),(1400,3547445),(1401,1044959372592316565),(1402,1112516665537896612),(1403,111225861386506744732450857),(1404,4612194975767178092576),(1405,15385147558010427047996),(1406,8707908162161353302184),(1407,279807093712985204193264795680),(1408,139102650900633),(1409,9298240004618699743365),(1410,89464347790445215167488005),(1411,10330424401798990340103),(1412,215419702752330945951726510088),(1413,8560329698275535167620),(1414,869299194305052817),(1415,13826097307),(1416,15237582613718174720022),(1417,79172421296209),(1418,1265547233580154912),(1419,2629913),(1420,8191223667918795579534),(1422,1787976884513071108),(1423,1445673074249875476),(1424,9445881522749001547966),(1425,140752521576544),(1426,1842001386330562566),(1427,1144046262788087982),(1428,123622995615113317506555912),(1429,139103053717710),(1430,1557204060780262151245150008066377785797790943375198060697),(1431,14564368470),(1432,3468379728164182761491),(1433,139104395886780),(1434,8560266648430977654948),(1435,12618036868861837647879),(1436,15053106167432971141196),(1437,17114603733),(1438,19647258394216945212899336),(1439,10330469437794794242065),(1440,11806425149670160670752),(1441,1153027619761291424),(1442,15385147558008749203476),(1443,1873533183275270176),(1444,5132058764535590474860924780314770),(1445,4990047236500344315688310736748681),(1446,9113741029887247163540),(1447,972865490711134341),(1448,1892568),(1449,140753663484120),(1450,139100368961689),(1451,15503990937),(1452,1153061708849963198),(1453,1540282755445891091),(1454,3023129),(1455,15503990977),(1456,139104999973052),(1457,14429888659),(1458,103366240837765),(1459,1153060609606951100),(1460,9076843046387410083975),(1461,15089675365617135403014),(1462,124807187701924),(1463,124806717800596),(1464,77380661420849018577494191),(1465,89464680084040120937947153),(1466,8191250689517230866567),(1467,9445881521099733065791),(1468,1108016912255041711),(1469,72241877799447149084442760),(1470,123709555220663),(1471,38387453479834795660148768),(1472,11342651478),(1473,76171182117839139962790057),(1474,628941247699001404818180980878),(1475,1080943079768596521),(1476,628946084324707156608916447392),(1477,131951059410985),(1478,16510755009),(1479,38387195238940657437827097),(1480,7969880736940317376658),(1481,7969736621752241520786),(1482,77380661402831873436532908),(1483,123323420671532149682921504),(1484,37783101318059662709923844),(1485,140200014921881),(1486,9445881518899099713708),(1487,127557778727065),(1488,6896247072203837765527830072967172),(1489,8486430124843791212694),(1490,1040453574210543748),(1491,1396149973036507155),(1493,1531277205727518788),(1494,106390084249001693230407705),(1495,1153061709319692478),(1496,140204712845505),(1497,106115690905654),(1498,990910679573217461),(1499,140204712763580),(1500,945851479941213921694813511790),(1501,1153061705292939440),(1502,6494033124651959435400),(1503,12987016787981436035104),(1504,12987070831176964505632),(1505,1711436584052031547),(1506,9408965508355497582782),(1507,945897415875457571913424764975),(1508,132506252411063),(1509,37781330218942360132517910),(1510,139104395919575),(1511,12544348973408069525572),(1512,1711436584052072507),(1513,631423777459952433327488295118),(1514,1153061709319692471),(1515,1135029716073300092),(1516,1396220891536703526),(1517,1013431976714764481),(1518,8117549295912521187534),(1519,10330559516384881221654),(1520,115465402853049207104331808),(1521,11806488233050628382752),(1522,108312969494662),(1523,10920940888539839766533),(1524,2292169806059659504054935750869000),(1525,115465402853036562720612384),(1526,59487942833848150993293425239011426407),(1527,1720444884026351671),(1528,1148557009375428796),(1529,1819489987478298665),(1530,17531453724441157293981700),(1531,1531276106215891012),(1532,940927525705171359821822599188),(1533,2576175538828136249009048058765332),(1534,7261652348774667755357265938145318),(1535,68010194893606654997430422),(1536,11363577191111498047513),(1537,140752992346327),(1538,17114603713),(1539,9445881518900375175340),(1540,1824027674583752780),(1541,1783495277937418316),(1542,9076820523440733208726),(1543,120960709206164),(1544,14967038078),(1545,70124191552762044587573382),(1546,633899656173320000190058741935),(1547,29319919527907518755242016),(1550,12987070831177568526368),(1551,138000857333908),(1552,34155733495824480477560849),(1553,972895727750684808),(1554,106115020128404),(1555,140750441848848),(1556,1000275199001013014158245199894),(1557,609136625549358428175966994566),(1558,38386973832963681350451225),(1559,255035295425001063863829135382),(1560,29319919527918515347783700),(1562,633902378359595187678180262094),(1563,13023815693936053395461),(1566,140203907678424),(1568,11437445232199360462895),(1570,421967249968925371922678417641454482661380),(1571,6896712539471997906047565113270292),(1572,14020088513050138124341),(1573,131407076188294),(1574,17181630617),(1575,4612240023311276949550),(1576,17114603736),(1577,11806479192865823432752),(1578,7969745628951496278162),(1579,314474553079777614144354091049),(1581,15680241429891131244592),(1582,7969961814378463568020),(1584,74357424381469331744276617),(1585,17114603673),(1586,1153045212618539182),(1587,29319919527919614859411478),(1588,8191327264458147291289),(1589,11806208974137992618001),(1591,1013431976446238865),(1592,7969808679346279424133),(1594,824242854582952073),(1596,34156139369260889183625233),(1597,609136020532996765652402487430),(1598,1035946675980648595),(1599,1531274456545263635),(1600,118757524643975),(1601,17114341545),(1602,279807698175895011507852148768),(1603,972865490711117959),(1605,1085495068713197741),(1606,17114734823),(1608,1071984270166999137),(1609,11806425149670160539665),(1610,14020088513048997437500),(1612,720660063086321797),(1613,15839584452),(1614,15503040581),(1615,15385624957713340080188),(1616,100615448576132),(1617,12282159236),(1618,117110136520837),(1619,9076770979996407218326),(1621,16980558065),(1622,140754602934465),(1623,140204712829121),(1624,15973802081),(1626,140204712902846),(1627,12148162693),(1628,869299194305134737),(1629,140204511518913),(1630,12617964804669589348377),(1631,137454457340082),(1632,1387141674270367764),(1633,37781330218940160975044630),(1635,1824004580007124998),(1636,10330613566177009647636),(1637,628947897750361596845895565510),(1638,1139548159443738805),(1639,1540298698364862486),(1640,1153061708514443439),(1641,140754603188417),(1644,9445881516150522241214),(1645,122113313990048936328790048),(1646,309519165960660268824102510624),(1647,70427898945374173921714324),(1648,1153061708313141438),(1649,17114833112),(1650,2140029502325107499012),(1651,4990064567963310287404147288637574),(1652,123709555220649),(1653,1157557611426275524),(1654,9076770979996205965462),(1655,999917329071644804),(1656,36875853429412795251048468),(1657,103366039601204),(1659,118757524668552),(1660,93695551441256352915464217),(1661,17114661057),(1662,19647332235249081641074710),(1663,135256105222337),(1664,1144046262788145343),(1665,14093884498192558989367),(1666,127558449897625),(1667,140203303641304),(1668,15385134050509878386741),(1669,17181761752),(1670,140203236532440),(1671,1950087779065298964),(1672,17114661089),(1674,122060220833927),(1675,93091900179186579986096153),(1676,15571017881),(1677,15571026135),(1679,1139543212446990500),(1682,1148555909662572775),(1684,77380661420845722727334094),(1685,115457101809195093984813111),(1686,12987016787982039588881),(1687,1130525566757953671),(1688,38387564236874176417710124),(1690,138554573168781),(1692,1153061706366836926),(1693,132506319429828),(1694,11437553318590417379350),(1695,93696436884977388666396697),(1696,1135039063399170237),(1697,999917328870719671),(1698,15503917225),(1699,111225344864159681416273961),(1700,15680241429891399680048),(1701,17114661080),(1702,38387453493361538668937248),(1703,8892253978219376681096),(1705,14093884496544365289527),(1706,1153060609606950973),(1707,1387199398966386741),(1709,1108005919353659542),(1710,13577744987886713684072),(1711,115154243070420634778779670),(1712,7932955736241568268438),(1713,77380587593334832286630057),(1714,140753998880921),(1716,116010624778388),(1717,127557644509337),(1718,972894630453649558),(1720,1837521980522930254),(1721,981903480318476494),(1723,96718677692073663508422681),(1724,89464680084040121072164881),(1725,84122639941766),(1726,51509674085803495879067913687473897476),(1727,1144046262788145329),(1728,132506722246872),(1729,1004422578101199045),(1730,83572547723273),(1732,122060220833990),(1733,1837528577726980174),(1734,38386715538020300621275180),(1735,1153056760108163285),(1736,16174997697),(1737,628947897750361596845895557318),(1738,29319845686869884097708052),(1739,56826586148181901351099326660969087020),(1741,38388006954232195318513696),(1742,38388006954232195318456352),(1743,1842018980395655174),(1744,15385147560759206117436),(1745,14093884489945483583543),(1749,15385147558008279416877),(1750,5172633493308612027649046307143830),(1751,140752992272553),(1753,34156213156237184156049425),(1754,17181884585),(1755,1139538264241643693),(1756,15503909017),(1757,4686022490505305563183),(1758,11474446838077608960055),(1759,16510550185),(1761,17114603735),(1762,14094316844858177626215),(1763,14093884498193632993367),(1764,139103724478633),(1765,9999646744),(1766,765085332285319236583472726060),(1767,1130538759152394406),(1768,4990062092083231716643599101255849),(1769,140203907670242),(1770,17114603689),(1771,17181368489),(1775,9445746396616225054880),(1779,1945624866401779772),(1781,7969754636150751002757),(1787,139104731668649),(1792,140753663090857),(1797,1396163716931960851),(1798,1747425245675167748),(1799,7969961813278951940243),(1800,9408884439712303276198),(1801,84122774061188),(1804,9445818456959444689056),(1806,38385793119740276307787798),(1807,999917878961823879),(1808,1720444884026613847),(1810,38386900045993434027507756),(1813,123709689569425),(1816,1585320401457225760),(1817,1139543212446908631),(1818,14497013929),(1823,30829305680793252013326340),(1826,210469454010749894714980565017),(1828,1475820599486753849348),(1836,122113313990051685577596960),(1838,1022632168259496368033604354070),(1844,37782363340203724858834988),(1852,11437445230550093045801),(1854,14093884498193834369086),(1856,37783101318059662709833774),(1857,9445881521099197178046),(1858,15237433991081509568537),(1859,103367843486942513972305945),(1861,116561924366485),(1862,103374594950219900188172295),(1863,8707908162161353261224),(1865,999908531435151495),(1866,999903582089322631),(1868,1013429226996031622),(1869,1842007985816510510),(1870,314474552710761667876400570416),(1871,4612122914324849532953),(1872,11806353092076257017881),(1873,1711436585126027349),(1874,1153061709118447799),(1877,126457663250599),(1880,38387453493357689371549721),(1881,38388006967746290789048373),(1882,7969714099905612619911),(1884,314474553079777614144354091056),(1886,17531453733450004876681220),(1888,1387177408666705956),(1889,1396149973305188390),(1890,14093884496543895789647),(1891,1531292598890307652),(1893,1720444884026400827),(1894,34155733477832074415423532),(1896,11806425149670295044137),(1898,1842020078028251140),(1899,7707625167041774001019491640000556),(1900,279803768650400363507559546924),(1901,14093884498193834369118),(1905,1819524072808636460),(1906,116561924366483),(1908,120960776315013),(1911,13208422760010325221414),(1915,10330568516986596392967),(1918,1012738319093439253095324467204),(1921,945862663279975253389777682526),(1928,1153061709319823535),(1929,2089311044680134223620899460161575),(1931,11363487112520941248532),(1934,1783494178157273166),(1938,631424986976067851716553605270),(1942,106113677393944),(1943,104465886920839),(1950,1842018978516606982),(1955,6715299436706505596949),(1957,7231862348606625349765),(1958,14020088505352482988085),(1961,127006747828393),(1962,139644487065687),(1963,1819489987679658030),(1964,8264952076524132671509),(1968,72544367756494956485877910),(1969,12819292341),(1971,17114587340),(1973,9445872513898734067886),(1976,111225344837137533896097839),(1978,6235720156976780558468),(1979,1035927981732978822),(1980,178125984538661),(1986,77380661434362018496241847),(1988,623994323909180582197724250245),(1994,6382978816356022435886),(1995,17181761705),(1999,38386973832974677137874966),(2000,11474266673745844420628),(2002,132506252411049),(2003,1148544913740521641),(2006,99517480599705),(2007,34155954870289456265691158),(2012,1261083213888143380),(2013,309514329408786528776199782420),(2014,1157551556527964224),(2018,76171182117836391183908996),(2020,132506252026009),(2021,140751716917417),(2022,99517816225964),(2028,27204041026120535947534340)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2613087 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb6a197c3a70799 0x185c62443a780a2 0x155c16a859d08b3 0x27140d68af11056) (w 0x10cc22989b50f7a 0x5da23bc323019e 0xbcc17887f50a72 0x1124338863505e3)) (q (w 0xeac0888009045e 0xf1c1e58409080a 0xb424c8e9907ce 0x162c2bc81f70aee) (w 0x2c8a179c54b0c72 0x157c17984058dc2 0x32fa179c0a316a2 0x2406f844905e2))) (q (q (w 0x10340888fc5045e 0x7cc1e383cb0816 0x152c31c857d1996 0x37e24c802d0b16) (w 0x8b474783e50221 0x152c1f380df164e 0xbcc202802d0b16 0x37e0518b510abe)) (q (w 0x162c06f8d111155 0x37e4438051074e 0x446453801b1181 0x37c126849f1ad6) (w 0xb42c583a716a2 0x7ba06fc88700a2 0x169c4bb892f144a 0x320f7c58b0a96)))) (q (q (q (w 0xb0c18a81f70182 0x3063df82330b2e 0x59400681690c8d 0x6ac124844102ce) (w 0x328c06085ab0aae 0x117422d84570752 0x162c0f7854b0c72 0x26b2060c02d0146)) (q (w 0x21240c5815f0142 0x3124416878d18d6 0x16ac013802b0046 0x326c1fc89e30b3a) (w 0x2344191865b0182 0x1264438889d10ba 0xb443d858b1ad6 0x22c42a58dd30146))) (q (q (w 0x17ec7ac40a183de 0x31244168af105b2 0x234445b83230cb6 0x1622060c87b113a) (w 0x133c0aa83cd0812 0x57a0aac5370a66 0x3041ba8155031e 0x6b4013802b0466)) (q (w 0x278c69d859d0b56 0xb431c8c9b07f2 0x162c3df8dd30146 0x2840f788b10a96) (w 0x155c3978a96804f 0x63c016815e8057 0x16a4745802903de 0xb436d802b0b56))))) (q (q (q (q (w 0x32fa060c54b0b16 0x5720aac66f0956 0x55422486f50616 0x2405f80c10a6e) (w 0x8cc74583ab0586 0xa401585ab0b52 0xb431c84930db6 0x22ac2a5858b0f7e)) (q (w 0x2d4405180a1004e 0x9e028888701be 0x221c013824700f1 0xa658f8ea0804f) (w 0x3e5a015c1eb1c21 0x30243cb402d8d96 0x1e60a0899080a3 0x532050c4250a89))) (q (q (w 0x1d62051c51318ea 0x116416a40c1864a 0x1ef44e28af11056 0x69c19640df8646) (w 0x55624c8b7c8283 0x303a0b2c383172d 0x1b2c157416789ca 0x12740ce80a282d3)) (q (w 0xdac79740a381d2 0x1ecc2f583bc8357 0x13cc21982b1019e 0x18a474141ef8cb6) (w 0x371a0f9cdd30b9e 0x229444d891d105e 0x22c20fbce9f019e 0xedc2174247849a)))) (q (q (q (w 0x25e447242498ba2 0x1b7c6d7424d9aee 0x23bc746813a855f 0x12f447988f10e4e) (w 0x1eec3ae8765098a 0x10cc08180cf11da 0xac600d88b10646 0xbc60d6839f07f1)) (q (w 0xfcc1e680091691 0x170a004ce8f0b62 0x2c9c2f28c2b078e 0x124c6a242f38a96) (w 0xcb624982ae862b 0x321d3c7a111a1 0xf821dec3bb16c6 0x2c2c7a98687004a))) (q (q (w 0x162c2a586390ca2 0x546276815087c3 0x2d4a1f3c49916a1 0x28fc67e43f38dba) (w 0x10f4248845e880b 0x109607a8c248813 0x2fcc750442f90f6 0x2a645b78fa688af)) (q (w 0x350459a445981ea 0x152c2ab83f90746 0x117669286bc88b7 0x16222cc1c108b1) (w 0xe3c11b8759172e 0x1c9c4b3878305a6 0x1dac3b888f31362 0xc8c06580c50302)))))) (q (q (q (q (q (w 0x31246c5867a80b3 0x23e44788ccf0eb2 0x1c8438f823709e2 0x4f45848b3d11d2) (w 0xbb471f8037007e 0x27941a9834f00b2 0xacc0c081030646 0x225c45880cb018a)) (q (w 0x2542af802703fe 0x117201bc12f0596 0xfe31c85db0a3a 0x4bc16580951161) (w 0x8de1918cc080b3 0x332439089b100b2 0x225c0138103006e 0x1d641a981da806f))) (q (q (w 0xd3c02cc181172e 0x1e2c23f801112ce 0xd3c5e540118302 0x351422c84a083b7) (w 0x1484097846910f6 0x22cc01688b3006e 0x11667098148806f 0x272458187331f89)) (q (w 0x12cc0c480c30a96 0x19cc2c982cb0646 0x2e0a22ec8a10896 0x117443d845f8b26) (w 0x13047cb86c710c2 0x117601686730896 0x3234430875f1175 0x11762c9863908ba)))) (q (q (q (w 0x290a145c28b0e7d 0x32246c4bb0cba 0x59e0b3898f01e6 0x208c0e7892512e5) (w 0x12ae32d8a7d13e6 0x164c31c875f10ad 0x364c7e244cd914e 0x152c6588b030126)) (q (w 0x3b5a267c5930c72 0x64c26744e7861e 0x17a422589d90a42 0x99c42b84cd005a) (w 0x34145c688cc899f 0x2182299c5930c72 0x14ce31c8533171a 0x217429bc6df1b69))) (q (q (w 0x24c6e845458c72 0x3f140c983c71996 0x1514682854b1606 0x276431c85330bd2) (w 0x164c26784cd0896 0x2a7c43044cf805a 0x164c31c860d0a67 0x13e44198d028a8b)) (q (w 0x12ac3ba8f1d1a12 0x161c2a587f90f4a 0x157c1598323013a 0x9c2c981ff0c72) (w 0x3234459865b0866 0x164443d4551919a 0x2334460889d0aa2 0x133422585930a8a))))) (q (q (q (q (w 0x24a40b94545899e 0x1aa435080af0312 0x2c0c29d845f0d56 0x9c17386390a96) (w 0x2174266844b0b26 0x19cc7cb86e10d26 0x2be2a285e9099e 0x12dc2a8c18f1391)) (q (w 0x164c31c854b0956 0xacc33984cf0896 0x30c4598323004e 0x2fea2b1c4cd10f6) (w 0x22cc2b1857786aa 0x21ec19180270bd2 0x2e740de8af28ac7 0x12dc0c7850f1392))) (q (q (w 0x1334339844b0966 0x18e42c9887b0646 0x161e364854b1f4e 0x161c06184dd0aa1) (w 0x112c2c985630bc2 0x17a433984cf099a 0x112c22f8545015e 0x15142f48673099a)) (q (w 0x13745ab885489bb 0x2302057c4cf015e 0x22c400d831316ae 0x2be266844b015e) (w 0x1304191844d0965 0xd4c2788e80889b 0x1e143ed8c530a56 0x19742f985f1089a)))) (q (q (q (w 0x19ec5e8867d013a 0x113a26ec3230982 0x2bc44b782d305e2 0x117426e882d1052) (w 0xacc19189271166 0x10cc01384c10b26 0x323422f42f1899a 0x19cc22589271166)) (q (w 0x21ec26684c1004e 0x3dd226ec0af05e2 0x372c0c481bf1332 0xbc443d84dd0632) (w 0x26ec2678897015e 0xec08544dd9a8a 0x34f453b82d70077 0xacc1aa877315e2))) (q (q (w 0x6c4dd8d448217 0x137626684dd1162 0x24722a2c3211a61 0xc8c4b08f9f01a6) (w 0x10cc69589271066 0x17a422f40d38982 0x215406988b308ba 0xc4c4318027099e)) (q (w 0x216c05784cd0896 0xbc443d445d89ba 0x216c267885508ba 0x112c26e831310c6) (w 0x1f1a057c0af099a 0x7c61dd812903e2 0x2bc266844b07c1 0x1176292869c85e3))))))) (q (q (q (q (q (q (w 0x298a267c10b1075 0x1d5434684790056 0x18e435f866512a2 0x295c1e6402b8b26) (w 0x16b40f5824909bb 0x164c3688d630b5e 0x5ec5464249815e 0x54c52c816f035a)) (q (w 0x295c00683cd0246 0x9b413785df043a 0xc6453181eb04ca 0x1ce20a9c3610a96) (w 0x296434781ad099e 0x13742a583550b62 0x54c23485e503d6 0x1e5a0a9c2b306aa))) (q (q (w 0x1dcc3c1883b08ba 0x2b2c0e78a7711e6 0x54c1f883b70ea2 0x9244308cb10b76) (w 0x218c01588b306aa 0x164c26084bf0972 0xbc443d80af099a 0x2ba015c4b7004e)) (q (w 0xae015885d062a 0x54e05784931a19 0x54c459854b0955 0xc8c15985930c72) (w 0xac01382f110f6 0x1dcc01d8d3c82a7 0xd545008a7d105a 0xec174416f8646)))) (q (q (q (w 0xee3b982b305d6 0xac19184b3105a 0x2bc23482f110f6 0xc0a10ec027099a) (w 0x167430a803b0f7a 0x12cc10e8f4d0cf6 0xbc443d802b0646 0x9c26680af08d2)) (q (w 0x167430a83028077 0x1ef44168f4d0cf6 0x8d4672421d8646 0xfe42ab83e50b72) (w 0x2bc416981ad0a96 0xd4c1a786b5043a 0x5bc459803b069a 0x12cc068815310ba))) (q (q (w 0x164c0ff86730646 0x133415980af08d2 0xac01382f110f6 0x2c41868cb48077) (w 0xdb449541538a22 0x1e8c0a983cd0b62 0x2bc2c986390bc2 0x32fa0b7cdc90a96)) (q (w 0x113a10ec669058e 0x42c3de883b1b46 0x87457485790b76 0x6b41cf8be5088a) (w 0x18e42d88a591936 0x21ec2348593004e 0x152c01584cd05e2 0x22cc6e480af06c2))))) (q (q (q (q (w 0x92601d886302de 0x2f405c84eb02f1 0xf3441d80b10d3a 0x9bc2ef85bb0216) (w 0x2ba4119857904da 0x70c0068445043a 0x164c1738639035a 0x152c43d8469099a)) (q (w 0xd546e480af06c2 0x2c6013816f1166 0x2ba41198b7b0af1 0x16ec658885c8173) (w 0x18545318d5316c2 0x1dcc4b0883b089e 0x21d40e78a770ed6 0x9405c82310cd2))) (q (q (w 0xfe41cf8ee5001a 0x5bc45982490162 0x18e42a583611b92 0x1334057844b0b26) (w 0xac01382f110f6 0x1f1a015c03b10c6 0x34f453b80f9039e 0xae2f4802a8163)) (q (w 0x218c0158a2310c1 0x2b442c986390076 0x2c64609402b815e 0x11f423c857504de) (w 0x332c49a8d7f1a02 0x2c0c0168fc5078e 0x152c1b08db51962 0x217422585930c72)))) (q (q (q (w 0x21544ec84cd065a 0x2e340578b510056 0x36e4015863910aa 0x124c42e402b815e) (w 0x2cb201dcb51092e 0x1fd40fa80af8d96 0x18e42a5858b171a 0x19cc015802705ce)) (q (w 0x2d7c42e803b0896 0x34146c788588077 0x1d7c45b40b98dbe 0x162c05c885d017b) (w 0xee31c803b0173 0x12bc36c8b010221 0x112c60183128217 0x24b4085885d0172))) (q (q (w 0x18e41c2803b1162 0x9bc29a8b748077 0x1fd46738b2704da 0x2d4424987fd03ea) (w 0xb9c31c8693031e 0x21741f3802b004e 0x2e62f4858b0a96 0x217405c823d1165)) (q (w 0x172c1128ada8173 0x217405c85328217 0xc4c3698c028173 0x2e642e80b907ce) (w 0x4467498e951595 0x152c0fa89030d52 0x1afc01382e70c72 0x14ec355803f0d8e)))))) (q (q (q (q (q (w 0x1a4c2af8b230b16 0x2e45a88497093a 0x1b841eb403f8056 0x19cc01f803b0bd2) (w 0xfe15982008077 0x12941ed83fb0215 0x1952085cd030d32 0x23342c786391276)) (q (w 0x6c05e403b8076 0x346446040bd8c72 0xec458858b017a 0x42c624403b8172) (w 0xfc416883b14fa 0xea05ec3230cb6 0xd7a01dc0b916ae 0x2d943ff40b98232))) (q (q (w 0x277407383391c1e 0xdc4458410b833e 0x2bc3fa416f912e 0x152c2c58cb1171a) (w 0x19cc29082e70c72 0xac01d849d1b72 0xcdc4ff40af804e 0x2bc44b41799462)) (q (w 0x21b2057cb5102de 0xbca0b7c3070792 0xb9c31c85e10bbe 0x2a4a100c58b004e) (w 0x2bc42b421d845a 0x8f621f841c815f 0x2f2124c24515f9 0x33ac7e240bd86aa)))) (q (q (q (w 0x18e43fa875f0756 0x32c42c5854b0ce6 0x3f34353426d8076 0x51416f42c78bba) (w 0x32fc188830b02e6 0x174c11982bf017e 0x112416386e1133a 0x73432a87f50ebe)) (q (w 0xe14290802b0c72 0x32c42c5854b015e 0x44205fc3c90076 0x32fc33886b10d5e) (w 0x71c16484e90892 0xb9c05f822f0b6a 0x32c42c5854b004e 0xf1c08a800b0076))) (q (q (w 0x15cc1fc40bf8792 0x339c13680bf0223 0xac01382e70c72 0x162c2a588570ce6) (w 0x32c40c2803b1962 0xb9c31c854b0b16 0x2fe01d802b004e 0x1dcc01f8107137d)) (q (w 0x31c422c41458566 0x2fa0c2c1911902 0x22c205fc8571b72 0x9b605f858b138e) (w 0x13cc4dd8ba51151 0x56c003817b16fe 0x152c2c5833f1856 0xe141738639050e))))) (q (q (q (q (w 0x22cc01383550056 0x215c01d80af04da 0xb1e203840b0b76 0x1ba405cc4970171) (w 0x5ec0c8874116fe 0x22cc1aa838502b6 0x215c01d80af04da 0xb9c2a5833f0b76)) (q (w 0x162c2038639004e 0x2e1a163c2c70056 0x2312169c2731006 0x5ec5bf84f30172) (w 0x30ac02382d302b6 0x152c2c58acb067e 0x101c20082c710e6 0x18e42dd85d1081a))) (q (q (w 0xd54015838505ce 0x2bc13688b3004e 0xec65888570076 0x162c68c88568173) (w 0x34047498cca82b7 0x147c48188b1110a 0xac29082e70c72 0x215c013826d017e)) (q (w 0x32c42c5854b0172 0x2dfa05cc15b0076 0x5ec049415b8ea6 0x5ac02682d302b6) (w 0xeac64d85a71996 0x2d4424e88b10666 0x18e44818b4b000e 0x2fc015852105ce)))) (q (q (q (w 0x9c13688b306aa 0xf241e58857015e 0x16ec2c5854b0172 0x215c6dc803b1962) (w 0xee35f87548057 0x136046838102e9 0x1340ae80810fc5 0x130c47888ee815f)) (q (w 0x2d0466e843b0f06 0x2e5c19285a10706 0x60457781db00b2 0x2e602e805f0206) (w 0x1410382091c15 0x1d34478880f1992 0x1f643ef87730e52 0x17403080b90fca))) (q (q (w 0x162002c10300be 0x2d439483250fca 0x6040ed8005027a 0x1661aa825c800b) (w 0x22c205cc0f71509 0x16205fc8970b82 0x28202cc1030302 0x8c40fc40a1834a)) (q (w 0xf2465f83ed0ce2 0x152c0068fc50582 0x18e401382e70ffa 0x2c1c5df8a1e81ef) (w 0x259c27a8ba701ae 0x1e2c5bf88f30e46 0x3a842dd87830f0e 0x6041438cb1139e)))))))) (q (q (q (q (q (q (q (w 0x22bc45388ab06aa 0x9c015889710d6 0x3a8413e870e827b 0x24943c58bef0d3a) (w 0x6041aa871f0e4e 0xedc19f854282b7 0x4bc54f84a082bb 0x4420b5cb510056)) (q (w 0x7d2088c58b0a96 0x14d422f87fd1712 0x1fd468886d30a72 0xb9c31c84a102d6) (w 0x21ec015812f004e 0x2d4410b858b16a2 0x2c1c06b8a2082d7 0x1ca45f18a39174e))) (q (q (w 0x5d61aa878d0ee6 0xd341aa81f31165 0x124c44d41f3804e 0x126445541f5913a) (w 0x21ea0b5cb5102d6 0x27ec0fc42078aa6 0x24c2bc41f98af2 0x350417242098afa)) (q (w 0x72c57981110aae 0x1ff423a83bb01ee 0x9c17386390942 0x14845a8802b025e) (w 0x33ec2a587d502d6 0x21ec3fa86d50b16 0xafc48681f881ef 0xe4c16f82410c62)))) (q (q (q (w 0xb9c31c8339084a 0x116c22f41f9804e 0x164c43d8b510382 0x2fc02988b2842f) (w 0x229c24888a91216 0x22bc015816b004e 0x22ba029cb5104ce 0x5d441d40bf910a)) (q (w 0x196c4cd8699064a 0x374c2dd88b306aa 0x1304435854b1962 0x22c40158181004e) (w 0x22bc0b58053017e 0x26640f8800c8483 0x2cc18c84eb037e 0x22cc1aa865b1336))) (q (q (w 0x163c2508241191a 0x4bc0138181115e 0x1304290887b0056 0x2d4422580bf1162) (w 0x99c44b816b00a6 0x5ac290807480a7 0x21aa03ac02b08d2 0x1d42258897000a)) (q (w 0x5ac029855f19f6 0x22cc013802b0206 0x308461340058b16 0x21ec326886b112e) (w 0xac029816b16a2 0x63407a81f880eb 0xac09784a1112e 0x5ac2908b5110f6))))) (q (q (q (q (w 0x17043f3834d00ea 0x11a40b5800509e6 0x85c013802b0206 0x1602986730bd2) (w 0x14c33985e9042d 0x2c1c06b88188167 0x3a843c387230032 0x660c08751147e)) (q (w 0x10542cf8d490fbd 0x1e3475040bf977e 0x1d4400c8a3f0f7a 0x6041438af9017e) (w 0x14c43580f7112e 0x16ec013802b165e 0x140b580b31962 0x3cf437c401996a2))) (q (q (w 0x2a1a05fcb0701ae 0x8443c985f30742 0x21c0d6870d041a 0x1041e6825b0222) (w 0x30ac17783ad080e 0x407f805d03aa 0x9c17386390066 0x21ac658858b0a96)) (q (w 0x10d425183c30166 0x1d143b580190cba 0x14c01587db11fa 0xef4250400182d6) (w 0x31c06688248083 0x9d2088c60f010f 0x1de43ab832906a6 0x9dc2f8820e837f)))) (q (q (q (w 0x12a43bb852b03a2 0xaec07d86ed1992 0x22ca0e8c1bf0dde 0xc045f782330bba) (w 0x720eac5bb004e 0x1c2c03d81d100be 0x6b41e188fd037e 0x71c0ea81bf198e)) (q (w 0x168464d8557073e 0x20ac751867b0b3a 0x4443d987b9138a 0x1d143ed88330002) (w 0x14c43d87850e42 0x162c2a580270056 0x2cc435816b1962 0x6432e84350786))) (q (q (w 0x2eac64e8ea28003 0x64000896111f2 0x104615400182d6 0x148409782e70066) (w 0xca41a9897c8033 0x1de45fa8757037e 0x9ac0208aca803b 0x331c00e83010466)) (q (w 0x187421b80cd0032 0xbc0e3844f08aa 0x168464d8557073e 0x21ec09786390b3a) (w 0x9c0158b2f0a42 0x21ac658858b0a96 0x140598c9f12c2 0x665a8816b00a6)))))) (q (q (q (q (q (w 0x34d41f481590019 0x5c411980330396 0x1b8c1fc8c9b144e 0x31c066839f0bba) (w 0x183c22788b30186 0x6433b86150cb6 0x258447c8c9f0632 0x19cc2f4887b0056)) (q (w 0x32c42c5854b00a6 0x6600083c102d6 0x13d44598cfb112d 0x643ed8bad0a56) (w 0x14c01580010826 0x229a000c58b02d6 0x13040004019965e 0x5ac5a880050032))) (q (q (w 0x2edc0a983cc8003 0x17842ee8a2d0466 0x3dc6db813d1166 0x21ec31c854b1962) (w 0x14c2f4816b0a42 0x422588b10b16 0x112c43d83e1000b 0x4458801b1152)) (q (w 0x3dac5db84d0803b 0x128478885e1145a 0x148443d812f0cca 0x640b588b308d2) (w 0x1afc0158b51003a 0xce00088b11166 0x225c4ec8075130d 0x22c401984f300b2)))) (q (q (q (w 0x9c00e80190206 0x40b58b510056 0xce7588896803b 0x60461687d90bdd) (w 0x13cc01988971622 0x2fc6b840338206 0x56c5bf84f51816 0x16ec0c08355050e)) (q (w 0x12fc0028cb11136 0x9c019801910d6 0x14c00e8b510056 0x35fa002c37102d6) (w 0x2cbc2bf4041878e 0x21ec5a880050b26 0xac01383710066 0x3daa002c05302d6))) (q (q (w 0x22cc35f866510d2 0x7425b88b1000a 0x643d816b0002 0x174428c8c0d1921) (w 0x295c4d983cd12f6 0x23dc54780f90632 0x1b4444b818103e6 0x18e42f4858f04ce)) (q (w 0x640678b2f0566 0xac09782cb012a 0x124c45580270002 0x26c4393820a800b) (w 0x73c3b5877112fe 0x6d415987c70162 0x3fc07d80f9019e 0x4f200ec35511ee))))) (q (q (q (q (w 0x285c6094033965e 0x21d46bf8d0104de 0xeec019854b1962 0x162c00e801f12f6) (w 0x6041aa88f701f2 0x645978639112e 0x4bc00082cb012a 0x22bc01386930056)) (q (w 0x124c455863f000a 0x8b41188008803b 0x162c65882f30402 0x9c17386390a96) (w 0x744ec80010596 0x4bc1658095165e 0x1434980010056 0x2624988ab0c7e))) (q (q (w 0x162c658840b1995 0x1400484790a96 0x1a4c31c84931156 0x4bc33982470c7e) (w 0x1600082cb0056 0x2d42004c31b151d 0x36f469e4005800a 0x99c44b401d8cb6)) (q (w 0xce0c68296803f 0x22c2029c2490731 0x267c5e04059800a 0xac74f889680eb) (w 0x2d4203dc0590002 0x24d203dc07b0032 0x342c1f1815d043a 0x18e42a5858b1962)))) (q (q (q (w 0x4165802705ce 0x12446a283f3000a 0x21e43ee88fc812b 0x2b7c0298a9a8163) (w 0x1b2c2ee8cbb06e6 0x162c2a580010596 0xf742ab4053831a 0x162c2a580010596)) (q (w 0x6b4687882c8167 0x196c2ce8ab70cee 0x9c15988b30166 0x33c658858b0a96) (w 0x2ce26080010056 0xe4a016c02d00a5 0x6347e289310082 0x196c55b8b03037a))) (q (q (w 0x152c00288b30166 0xc642f48cb10b16 0x99c01580cf0966 0xb445384c10002) (w 0x16403d80951962 0x1061918576805b 0xb6454802d05b5 0x22cc191835519f9)) (q (w 0x12641578d07112e 0xb408180010566 0x14e2c980270056 0x33c48288f500a9) (w 0x9c0008053114e 0x2d02029c02d0056 0x5ba008c3230022 0x8b45658875080e))))))) (q (q (q (q (q (q (w 0x1c549822f0592 0x2c00082cb000a 0xb4234858b19ce 0x9c17386390a96) (w 0x210c0d18bbc8017 0xbb43b887271592 0x225c00581cf0096 0x2a4c11a82490022)) (q (w 0x32c4673800716d2 0x80c45383e71156 0xb2c173863903fe 0x11a400280010566) (w 0x9c015802d0206 0x462c5854b0bd2 0x38c4297830f1db1 0xd6c1ac88230fb2))) (q (q (w 0x196c0f184f30fce 0x14c4558aef006e 0x42c5801110d6 0x9c015802d0206) (w 0x742f68a108023 0x40c1918e1d1a7e 0x2cec45940538cb6 0x377c28183cc80f7)) (q (w 0x2ef204ac0a10a7e 0x2240278a9306ca 0x339c005800716d2 0x5fc65888971086) (w 0x162c1f388ab0302 0x7fc10188a70a96 0x416582e70c72 0x11a4002802b004e)))) (q (q (q (w 0x440bd85e9005a 0x7ac20682a8800f 0x332c1a6879f155e 0x36d415382090126) (w 0x225c42186930fce 0x6040bf80371962 0xac01386390a42 0x5ec0168469000a)) (q (w 0x229a005c54b0b26 0x225c158805300f6 0x157c00588ab0a6e 0x401580270c72) (w 0x21ac00885e9005a 0x1600288b1000e 0xb42e0889704ce 0x1e013802b00b2))) (q (q (w 0x2e193823f0cf1 0x1b6c6c782b1114d 0x22bc45588970b1e 0x18e42af800704ce) (w 0xb4000802b004e 0x22ba000c8b3000a 0x60028001191a 0x17e42ff83d30d3d)) (q (w 0x195410c87d0800b 0x3471582310116 0x2e454c86251ad2 0x136c07a8bb5047a) (w 0x1e0d284990fd2 0x1604453801b1151 0x196c54e40118a9a 0x38040428886804f))))) (q (q (q (q (w 0x1b6c1338897013a 0x24ec00088ad0bd2 0x6c458865b0a42 0x126445384931152) (w 0x2fe2015cdd51166 0x2bc447c881f073e 0xb6191883b1066 0x168453780df08a5)) (q (w 0x4840068e25001e 0x151c67882b501b2 0x13e4191865b0866 0x11dc7bc82ac806f) (w 0xdc7658e810f2a 0x58476d84f90f4e 0xb473e834d06ae 0x33c3dd84bd098a))) (q (q (w 0x221c2c183850b7a 0x229c32d809d010a 0x3d8c2b2402d9166 0xdc016887a806f) (w 0x2742c18085110e 0x196c4538001115a 0x3e8402a402d9166 0x221c43d8103019e)) (q (w 0x225c36f8dd71f96 0x22c401588af005a 0x124c45488a70036 0x375424c85211276) (w 0x225c75988b08057 0x3f246828011115e 0x22cc00088ad08c6 0x38d444385991baa)))) (q (q (q (w 0xb444b40378056 0x22c431d86df1152 0x4432a8657115e 0x16640158dd51f4a) (w 0x210a016c03710ae 0x20ec3c68605000e 0x3e9445785bd1aa6 0x196c00088ad0056)) (q (w 0x22cc016854d1162 0x38d444340079baa 0x1e015800700a7 0x1c43d8eb300a5) (w 0x3e944578001115a 0xb42a688b10056 0x225a003cdd51166 0x1e015800719d2))) (q (q (w 0x1e003803710ad 0x330a015c4db01c1 0x180c3f0402d86aa 0xde32d84c10866) (w 0x16f44b68ecd1a99 0x75c38c405386aa 0x1661a786ce80ab 0x21ea042c63b15a9)) (q (w 0xff46c4408b8672 0x140c14a40938926 0x3b6a04ec0010c6e 0x13ac65640a19416) (w 0x23c1e640b38d96 0x37e20c8a188173 0x245a070c6151299 0x258456040f78752)))))) (q (q (q (q (q (w 0x147479241118866 0x3d607a887a827b 0x301a0a9c5070715 0x12ec4b241598a36) (w 0xad412a8d9682b7 0x12ec6bb838f0c3a 0x23c43c582d513de 0x1c7c39389b1168a)) (q (w 0x5760c083230e42 0x58627183a308cd 0x12ca073c0e710f5 0x1aec43d416b8646) (w 0x5742618b4482df 0x167c47d41718e42 0x14445e941bf882a 0x48c4f341d18796))) (q (q (w 0x756160887a8247 0x5760c0815d027d 0x78e32e84bb1521 0xbd20f5c6c70ba9) (w 0x65408b892118aa 0x5cc6378b0e832b 0xdfc5ac4173937a 0x7ce1a1887a83e3)) (q (w 0x21ea0dcc1b910f5 0xb8443d41f985ba 0x7160e2887a8403 0x21ea077c0ef10f5) (w 0xb9443d420985c6 0x3c6078887a8417 0x21ea06dc0db10f5 0x3ac43d40e381c6)))) (q (q (q (w 0x83615e887a81d7 0x21ea107c2bf10f5 0x70443d42118662 0x71e0e3887a8383) (w 0x7320e5c1cb10f5 0xd1c43d41cd8596 0x866303887a842f 0x21ea10ecad310f5)) (q (w 0x2db443d416d82da 0x8fe5b7887a845f 0x21ea120cb6310f5 0x205c43d4247984e) (w 0x96e666887a8493 0x21ea12eccb710f5 0x1b5c43d426b9306 0x9be3f1887a84db))) (q (q (w 0x21ea13ac99910f5 0x2bd443d42959f5a 0xaa65aa887a852f 0x21ea156ca2910f5) (w 0x205443d42af9002 0x57e165815e8563 0x21ea15dccdf10f5 0x322c43d42bd88ca)) (q (w 0xb06379887a857f 0x21ea163cae510f5 0x307c43d42c9994a 0xb4e6b4887a8597) (w 0x21ea16dc32b10f5 0x42c43d42dd966a 0x5e60bc887a8217 0x21ea0c2c18510f5))))) (q (q (q (q (w 0x2ed443d40af815e 0x114c30e874685bf 0x22e200ac0150026 0x2f1c27342e18002) (w 0x23941fd848085c7 0x51a172c65b0d32 0x3d2a175c39b14b6 0x1c4c75e42f181ca)) (q (w 0x2402179c2b305da 0xd64179430186b2 0xbce0d881af14be 0x7760ee827b12fd) (w 0x30246b88c37177d 0x3a6c377805309ea 0x3fc0da8f570636 0x273c0678e4501f6))) (q (q (w 0x1e34028405391ee 0xb8400d88c2836b 0xb863d68b4084f7 0x2f72181cb790bc5) (w 0x1562183c48f087a 0x13cc433430b847e 0x30618e80c0861b 0x136057804d0439)) (q (w 0x3862057c4c3037d 0x6c45841bf831e 0xc4e31382008623 0x280218ac6211211) (w 0xc4c329431b83ae 0x28ec3f98eee863b 0x29dc2de83298ede 0xd5451d432b86aa)))) (q (q (q (w 0x2d3418e432d83ae 0xc760778d6514a2 0x1a2c4e9856714c5 0x182a198c6650d12) (w 0x298a199cb2104c2 0x16542d383330bae 0x39e2199c66516ce 0x2ae2194c1d70652)) (q (w 0x16144118d5f0dee 0x5a219bc5bd03ae 0x3e417541698c7a 0x156c127803085d7) (w 0x9dc7b841c98392 0xce608189c2849f 0xcfe2d581c70ab9 0xd0e478892512e1))) (q (q (w 0x105c2ff8b5d10f1 0x16f46cd42898512 0x2dc592434789e6 0xd6e5cb80b795ae) (w 0x23c44e689eb08d9 0xd7e27885bf075e 0x38c441c8e211585 0x11bc63387d914d2)) (q (w 0x3ebc27985bd0686 0x13cc2de834286c3 0x19943568f848687 0xdc63668cd886db) (w 0xc3a1c0cb2b17b9 0x196c5788dcd105a 0xe2e26d82de8707 0x85a01dc6370075))))))))) (q (q (q (q (q (q (q (q (w 0x3c0c30b831911d6 0x110c1df43ab8d2e 0x21631d8493010a 0x2121dbc64917d9) (w 0x2cca042c0010796 0x34c18843bb842e 0x18546e2843081a7 0x44418843bd8b7a)) (q (w 0xefe06182088223 0x26604b8099071d 0x26221e0c50d083d 0xef422842f385e6) (w 0x2b8c3778136877b 0x273449287668787 0x23fc33d43c78b7a 0xf2e32e8c948793))) (q (q (w 0xf4e07d80ff0dc9 0xf5e45f801b1191 0x1f941e98af10e6d 0x1d6067853100ea) (w 0x6e422801b108d 0xf4e065805f1101 0x1e6425f83a11371 0x4dc15b80ad086e)) (q (w 0x220402e83d30786 0x4e44d88785138a 0x60416c87650e4e 0x7060e0886a826f) (w 0x351c4c681b51025 0x6bc09b41b5850e 0x1d445bf8ee30b8a 0x12e40da84130a46)))) (q (q (q (w 0x6041438585097e 0x30c209bc0cf0b7a 0x1c8c62340e181c2 0x1443c2878712c2) (w 0x321420a841301c2 0x1da45ac896a81c3 0x6d635f86370cca 0xacc0ee835500a5)) (q (w 0x88c43540538302 0x3ac0e5820a83bb 0x88e3188cf281d7 0x36e06d81d50401) (w 0x42a1edcb131569 0x3ad2085c8a9092e 0x2f3c18841a98352 0xf863168cf287bb))) (q (q (w 0x83c10586cb0739 0x2dc41ca43e399e6 0xf8a1b3c3670466 0x127415d43958326) (w 0xab4319826b0ebe 0xab66df886a84d7 0x4540488985190d 0x71c16d800d0466)) (q (w 0x83c1ce81d501d6 0x2460c9820b19e6 0x10c16d8b851f89 0x3ac0068115028e) (w 0x1b541358b930c9a 0x83c0ea839d0122 0x42c234819319e6 0x28341ca820b0446))))) (q (q (q (q (w 0x21aa021c08b0326 0x39c021409180d6 0x3ae00088ac8087 0xe5a085c93913ad) (w 0x1ef418c877303b2 0x93a0a3c4510966 0x12b41ed8aeb1026 0xc9c18f82d11462)) (q (w 0xacc2c285e90632 0x19f41e58b9883b3 0x1f244168bcf11be 0x88e26084330f7a) (w 0x39e4176834d05d5 0x76411187730e9a 0x51c06184fb01a2 0x221c15981d71296))) (q (q (w 0x1b2c021819f02d2 0x320c43585850bd2 0x3ac219810b0982 0x320c435410b8546) (w 0x127c4cb8886828f 0xf6c05041699156 0x221c2f484f31022 0x415188ad1166)) (q (w 0x67c0b484c10216 0x1e6c1d08bce82d3 0x20cc20a8d9f12c2 0x244c52580a10766) (w 0x13cc32d84c10866 0x22cc07587e101a2 0x766151810b0086 0x5a436f82239156)))) (q (q (q (w 0x42e08588b282d3 0x1e0ec80071155 0x19ec1fa83af1cd1 0x2b7c1318337061e) (w 0xe5c1cd831904e6 0x36ec194834d06b2 0x21ac0c9865b0b7a 0x1b7c0218169000e)) (q (w 0xa8c1118d050b06 0x1e00088ad0216 0x1b2c329410b9702 0x22a431d84971166) (w 0x13ac49f4169800e 0x6a402283db1716 0x24cc63e8b4f001a 0x2a2c2de81930232))) (q (q (w 0x125c00088ab115a 0x64e43582a30bd2 0x161476d8a6b0add 0x64c0b441a98b7a) (w 0x264c00388a90216 0x31f2003c0071152 0x42e24b80010226 0xc444548b011161)) (q (w 0x31844994007800e 0x18ec24b80010232 0x26aa0b4c43d0227 0x22c42578625093a) (w 0x229a0c9c007114e 0x2f9c16b4007800e 0xecc70583010e0a 0x6a440e87430eba)))))) (q (q (q (q (q (w 0x28ec15984f3061a 0x16142de81d70cb6 0x43c5c841d990d6 0x15540cf8d6d01d2) (w 0x12746df85990c46 0x36fa0cfc59d000e 0x1c24e84610c4a 0x208c33b84b701d2)) (q (w 0x2552111c0070326 0x22a40358dc7022a 0x3740768cef001a 0x1c24e8193070a) (w 0x3cb46f5810880d7 0x376003849d025e 0x1ac06e84f31701 0x88c4928edb09d6))) (q (q (w 0x64c32d85bd033e 0x3760aa888680d7 0x1a076c0071156 0xf24660410982d2) (w 0x3b6a08ac9b111f2 0x20cc176856f08d6 0x16142de876b0fde 0x189408a415583ae)) (q (w 0x2a041cb831902aa 0x42445488ab0dbe 0xacc194834d1e5a 0x1274021812f01da) (w 0x16f40c9865b000e 0x3b6035886b0b0a 0x4bc0ec81131151 0x10c076819300d6)))) (q (q (q (w 0x10f40ec88a88227 0x64c003812f0226 0x10e02180ed00d6 0x28c1ed8b8b127d) (w 0x42445484f3110e 0x21ac2c280ed0086 0x1c0c985bd00d6 0xa8c00088ad0bd2)) (q (w 0x1ae2cc886a8087 0x12744eb80431165 0x87c4354007800e 0x167c261848a8087) (w 0x2ae00b80aa81db 0x2122084c92505c9 0x2172089c83d0302 0x3b1a0aac17d0306))) (q (q (w 0x67464c4169873e 0x6766fb886a8327 0x2720cfc0011f79 0x14641dc409d8d92) (w 0x7c632181f083b3 0xb32089c1550225 0x19040e841558002 0x1b603682f083a3)) (q (w 0x34a20ccc1990781 0x3074188421f8002 0x9ae56c83108447 0x15aa151c1a31021) (w 0x7bc18842cd8b0a 0x566320815883df 0xaba127c585049d 0x1f420142af8646))))) (q (q (q (q (w 0x2560d2809485a3 0xc420d2c32317f5 0x65c19e403d807a 0xa2e20b828a85b7) (w 0x782026c18b0099 0x60401441e18362 0x5606680148053 0x21aa172c2b31851)) (q (w 0xa6c43542eb8b36 0xa7614e886a8537 0x21aa14fc29f10d5 0x6e443541bb8376) (w 0xa3e147886a8373 0x21aa153c2a710d5 0xa4c43542ab8556 0xa46148886a8527))) (q (q (w 0x21aa039c07310d5 0x1bc435407180e2 0x1a6034886a80df 0x21aa0f3c1e710d5) (w 0x6f443541e983d2 0x70e0e1886a837b 0x21aa0f6c1ed10d5 0x884435421b8436)) (q (w 0x7ee0ff81fa8443 0x1da0e6c1ff0399 0xc8c0b8407783fe 0x7fe188836082e3) (w 0xbc6175849f1b01 0xbd41c981e715bd 0x50a180c12b06d6 0xf7465e8bc107a2)))) (q (q (q (w 0x3343de87c90fca 0x76c7dd8259018e 0x6040818aef0866 0x4ec00982d684b3) (w 0x1bc054413b8196 0x32054c07f053a 0xbd438082d783da 0x9ba186c63d01b2)) (q (w 0x3c40e282cb0ace 0x331c63f86ee838b 0xd4c58a8b28866f 0x199c1a084d4867b) (w 0xa7c149823286b3 0xd862608f4c853f 0x12520a9c49302a5 0x27f2010c0230042))) (q (q (w 0x8e62e8b4f0236 0x10f46538ced1745 0x1ab4329411b8c92 0x31a42448eab05ea) (w 0x33b431b8001023e 0x1ab470f81fa872b 0xbec4d0806b06fa 0x408f8997173e)) (q (w 0x1ac68c437d8c6e 0x87c2a186b2872f 0x87e31b851b0232 0x40e885171ae5) (w 0x48c48b41d1887a 0x1d4458e82e48247 0x19742cf82e58f4e 0xe76191867b0cfa))))))) (q (q (q (q (q (q (w 0xaea0f0c34f03c1 0xabe18c82af0c66 0x382c62081e100a9 0x1d8c479874905d2) (w 0x7860eb82b30eba 0x16ec30d8bd91789 0x23cc4e6856f0e2a 0x1ac6a542bb83ae)) (q (w 0xee663d8ca685d3 0x13ac24483ad0351 0x10f431d8d150252 0x13ac0e78bfc8353) (w 0x2734492871d1772 0x1d0c10943c18b7a 0xf4603586568793 0x30ba1eec06b0fd9))) (q (q (w 0x270434c43e3850e 0xee621e83b887cb 0xf262c288670791 0xf9e0ee8f770085) (w 0xbd417d886f0441 0xbee0f382328443 0x1fac1bb82c305ea 0x257416282d686ef)) (q (w 0x1ac32842c592be 0x3521f6c6e107d3 0x3564a580d10192 0x269a1c1c5bd0705) (w 0x2dac1e243f3863e 0xfd6740859f1d82 0x9f45f98a3f1d85 0xecc5298ef687f3)))) (q (q (q (w 0x6c441f43fb8202 0x3b2c41343fd80be 0xe243c18925078e 0x16f42c282871dc6) (w 0x85409a83c28713 0x26c43a487270f0a 0x6bc78b87630eca 0x16141fe86ef0712)) (q (w 0x75c1954135850e 0x6e40ee42158b0a 0x11e0f480470466 0x86a017c02f0399) (w 0x19141e64047808e 0x20414e82508373 0x6f42ab4081837a 0x1c400641bd8b66))) (q (q (w 0x92c0ee41cd8122 0x6ec16b4245848a 0xe41e242218442 0x34bc62584828073) (w 0x190435b86b90c56 0x137c362850a8497 0x15a2128c6650d86 0x2d641e642d78762)) (q (w 0xc12195c6cd06e2 0x1c0c0a7865f0572 0x53e146875b0e5a 0x92a146c1cf0435) (w 0x202125c3730a36 0x20141e640818b66 0x1e9c2cf867c8573 0xb5a182cf1d0796))))) (q (q (q (q (w 0x2e6430986e30b7e 0xf2c33e867b0b3e 0xb5e47c84c11b42 0x31921b8c2a71619) (w 0xdce0d3839b051e 0x5240a6810f0399 0xe6e10781f88713 0x121431583ad0575)) (q (w 0x7ea15dc641090e 0xd346d6426984d2 0xeb65a08ed102f6 0xb1a1d8c22f15e5) (w 0x55c02642c18582 0x12c134404d8a2a 0x36ac3e2836082af 0xb1e1ec85a284d3))) (q (q (w 0x16600980591c19 0x1d2a195c1bf0655 0x2f4416343c38566 0x23e426083611b42) (w 0xc7c5e142c78646 0x331c07d8cc886c3 0xfe466d40fb8dde 0x1b341bf832a878f)) (q (w 0xc8c01f432b8c86 0xde414e8aa4807f 0x1adc359808f0802 0x1bc00643d9986a) (w 0x70c23843fd80d2 0x100e1f883cc8803 0x62c6a780b9014d 0x29c21083cc814f)))) (q (q (q (w 0x29ca053c2ab1a9e 0x2e614d828f0256 0x5561bb822d02a9 0x552004c2b50011) (w 0xbea0aac36d08f6 0xbe417a82350586 0x26442db8402856b 0x8cc53182350d1e)) (q (w 0xbd431682c303ce 0xd341a8835705f2 0xec0aa8ce2846b 0xbee25b81559166) (w 0x35345bf84130071 0xe462d878886db 0x14627a852300a2 0x445685bd06da))) (q (q (w 0x60400484bf0972 0x15141b64403819e 0xbea1b6c0090f1e 0x295c11a44038806) (w 0x100c11ac6490256 0xbec25f84b9096e 0x100e1cb885685f7 0x28fa17dc8af05f6)) (q (w 0x1ca457880fb13de 0x125c61144078f1a 0xea205c18900e6 0x52206c8b31822) (w 0x1e144d489b112c2 0x264434a8029067a 0x35c43a887a70072 0x33c00484bf0972)))))) (q (q (q (q (q (w 0xacc0c08e450642 0x107625b840c8053 0x12e4004805106d9 0x24941d54051897e) (w 0x1f943ec859d15e2 0x13d4209852f0a92 0x1f0c16c43ab8b7a 0x1e1420fc9b1103e)) (q (w 0x35c43a88e9b0f2e 0x16f402883570756 0x12fc25c84b7111e 0x1460008181019e) (w 0x12e401484f506d9 0xd540c080cf097e 0x210a028c0510053 0x100a205c8570816))) (q (q (w 0x22bc17d841d00a2 0x29e0c580a680a3 0xfda17dc63b0339 0x1f943fb883b17d6) (w 0x3a6c20f8b4687ef 0x108625f84b91ae2 0xf32028c2fb00a1 0x182c31485d913ea)) (q (w 0x169c4848a570c22 0x160c36885af0526 0x22bc014840285f7 0xa644384b7081a) (w 0x94c1f28659062d 0xdb427a84210072 0x12fc25c84b70012 0x215c2de80cf046a)))) (q (q (q (w 0x2e7c4578155115a 0xbec00085830052 0x12dc25c84bf00a2 0x60c0c0840a8013) (w 0x1e343cb40098012 0x2b0c26583f70f52 0x2600488a68053 0x102450c8a571b05)) (q (w 0x1022004c4b70012 0x1064204405181be 0x14625b805081bf 0xd3c14180171889) (w 0xe3c6208a49046e 0x1e343b98af11aee 0x229a00bc2b30646 0x8d602881558982))) (q (q (w 0x2600482fb9162 0xad61a682b51dc5 0x217a18bc37514e1 0x125c011436d81d2) (w 0x347c01785548047 0x16542d389090c52 0x1b44017c5af045a 0xf9602888a6845b)) (q (w 0x22c2011c11f0045 0x62401143f7883a 0xdf431983948807 0xdf624b863b023e) (w 0x4de1fb813710ad 0x85409b8403110d 0x241f288af07ee 0x2f3209bc0eb046a))))) (q (q (q (q (w 0x12dc1164395892e 0x2411a81371162 0x4de0358d1a8013 0x22aa040c3490101) (w 0xd262c082358012 0xfde59f8b1718d5 0x16a405285e70c11 0x20e0c584270106)) (q (w 0x1f4a052c1090eb9 0x4ac24287611d56 0x42628484930002 0x214c7a383f71081) (w 0x3a7443f84b08807 0x2147158b870806 0x14f419180010212 0x63c45985090926))) (q (q (w 0x12dc3d084930c3e 0x8d41f283491162 0x272c3b080488807 0x12dc20181a10926) (w 0x108c2b04049846a 0x54c36d8085079a 0x29447641538926 0xc8c430889106aa)) (q (w 0x2947598886814b 0x63c084815308d2 0x223c0678040814b 0x424052885f11a6) (w 0x1060a98001031e 0x324c42780851c55 0x225447689b10f0a 0x236c43281090a7a)))) (q (q (q (w 0xc8c30f8509031e 0x10602081530926 0x52c0a6811d1af5 0x1040d0810b039a) (w 0x131411a84930092 0xf941a488b1097a 0xc5a004c009096e 0x36417a81bd03ce)) (q (w 0x1262c088b08083 0x2262052c4b701bd 0x18ec00480a519fe 0x227426088a2814b) (w 0x2f340528cff01b3 0x672052c63b0012 0x37e31d84b7045a 0xcc06cc0d91131))) (q (q (w 0x24052849101be 0x37c5c680d88067 0x2425b80331432 0xa2442140338c76) (w 0x1a441b7859d1042 0x12dc1a08271031a 0x18ec36a864f0b06 0x103a052c0cf115e)) (q (w 0x10b428c817708fa 0x20841e6826304ca 0x1a441b785b10732 0xd041ac8271031a) (w 0x373a06cc6d5096e 0x9c41b4868d158a 0x4261b48c1481bf 0x225c45380d90149)))))))) (q (q (q (q (q (q (w 0xfa4004803300a2 0x2444b86d50c76 0x6bc5198af6814b 0x75c1948d8d04fe) (w 0xfc41f485bd0b0a 0x16c408483cd10a6 0xd64000885f04e2 0x1a442ce868d0c5a)) (q (w 0x12e425f86d50682 0x12dc052885910c2 0xcc02888970c76 0x1b5406f40338012) (w 0xce01988aa814b 0x6206cc1551161 0x1a40fe401988d2 0x6b41b8821b03ba))) (q (q (w 0xa9c47689890632 0x14406c88aa80d3 0x2f5c65640338066 0x36636583e880a3) (w 0x22ac019841d05f5 0x1f403782da8067 0xc0206fc18d136e 0x141c1834109831a)) (q (w 0xa6c1b1411d8a02 0x124c09b41539686 0x1b7c249872a82ab 0xcc2848033096e) (w 0x225a019c009112e 0x24019819d800e 0x192405c81088013 0x2efc61b80748067)))) (q (q (q (w 0x25342778c09146a 0x27b466040758cb6 0x14b461b89a88173 0x12b43ab8c0911c2) (w 0x30dc07f84068213 0x105c47e8d950fca 0x3fe06781810992 0x1e5c5df8c090a59)) (q (w 0x1c9c394878b0fca 0x25843ed88fc837b 0x43400180ad00ca 0xe01a87090de2) (w 0x26c44b080151741 0xd400187970f0a 0x6040de813f17be 0x26b40b14003819e))) (q (q (w 0x561b2809b011e 0x358201ac64112ad 0x201c6a1863302ae 0x33b46ad838080cb) (w 0x1940bb408f887a 0x17f41e0880880cb 0xc842d2409b8b7a 0x18ec36a83e8815b)) (q (w 0x63414d85f6821b 0x43444b413f9562 0x55e1ba8040821b 0x215c45680530005) (w 0x64457800108d2 0x22cc24988ab0012 0x1fec3ae4003821a 0x210c1b88069069a))))) (q (q (q (q (w 0x1d5c3ac807502fe 0x36ec18c831f064e 0x1ac01988870172 0x22c406785bd0cb6) (w 0x229c42b88ad112e 0x42200cc0010922 0x2e46dd831f064e 0x6445740338cb6)) (q (w 0xe141f640198012 0xc249863b0032 0xe45984931156 0x1db200cc6d515b9) (w 0x14e127827703a6 0x33c0c0828701c1 0x2c400c884280d3 0x16f40348897019e))) (q (q (w 0x12444538857115a 0x29ea00cc00114f2 0x17402f89611732 0x264412780531016) (w 0x3b424584f509de 0x4ac03240758142 0xcc275888706d6 0xce45680cf1b3a)) (q (w 0x10d4032c2cd1321 0x25843f884510c32 0x149c76d8833106a 0x1d420984150066) (w 0x22c448a831f064e 0x1a444b81970032 0x33c2de80b11086 0x453c8857115a)))) (q (q (q (w 0x664578491114e 0x2bc43b981d705e5 0x124c00c88aa8143 0xe00480031166) (w 0xcc400cc5b306f1 0x2e635f863b175e 0xf62070c6bf07d1 0x3fc60888430316)) (q (w 0x221a076c8af0d26 0x2ec444b80ed17aa 0x400486650d7e 0x124445380030c76) (w 0x36444b40ed90ae 0x229c07688b11d3e 0xc248863b10ae 0x3643dd81f481db))) (q (q (w 0x217445b80b9119e 0x18ec004846901da 0x36600184930922 0xa82076c51b1959) (w 0x1b2c01a8bbb0cda 0x2c444b83191086 0x2e44588e9f122a 0x215c45388af019e)) (q (w 0xc06c88ab0922 0x46a001c0090926 0x4da01ac36b0256 0x4a404740b18006) (w 0x3da047c63b02ce 0x76400640d981e6 0x426365824a81ff 0x42201ac0010069)))))) (q (q (q (q (q (w 0xc04741098002 0x1fdc41d83bc811f 0x2b3444380a10f7a 0x229c03480cf112e) (w 0x18ec00485bd011e 0x22bc45688570006 0x1a600080b114f2 0x1a603480b91165)) (q (w 0x6a41dc864b0245 0x22bc00088ad0c76 0xd4443408f9162 0x29f201ac8b3011e) (w 0x23e0c083231286 0x4ac1b586190501 0x25843f888870c1e 0x20ec41988350142))) (q (q (w 0x105401985271db6 0xc7c193818d00ea 0xd445380cf122a 0x22cc2de808f112e) (w 0x215c0008a79115a 0x424019c8b1115e 0x209c1768886806b 0x3dc1b082cf024a)) (q (w 0x32c47988f90fae 0x1e0c3c280c3018a 0xc8c57c8b4105c2 0x3e401a88970302) (w 0x215c00088ad03a2 0xd601988b1115e 0x229c3dd8109112d 0x1a44588033006a)))) (q (q (q (w 0xc00488570162 0x69c0a983728067 0x141c26b811c806b 0x1a40cd809280d3) (w 0x221a034c0850dbe 0x1a444b82150d4a 0x22b445788b31156 0x35741cc40698002)) (q (w 0x19ec1a6831914ba 0x20b432d819b0652 0x4405088b11026 0x29e436f8997110e) (w 0x22b445785bd10ae 0x160445540758002 0x14241db40858066 0x2d1475c87ef069a))) (q (q (w 0x221c04288b10646 0x1d444b8215050e 0x16f403488a7019e 0x22ac45688af1166) (w 0xcc001800910ae 0xe00080b114f2 0xcc0018dc31155 0x8a019c3970007)) (q (w 0xfc6f340238342 0x3201fc3550646 0x2c4c0c88c81169e 0x1a401188aa80d3) (w 0x854443811f0136 0x29e408584971166 0x225c1438001115a 0x22c2011c8af000e))))) (q (w 0x87c1d686bf0646 0x247c15d862b0f06 0x125c31d8c110232 0x22bc00088ad14f2) (w 0x221c3498007112e 0xc019802306fa 0x7 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,231),(1,16107888693),(2,61146779985817827149733313980473409580),(3,1581209),(4,14429167669),(5,114859316620756203868667949),(8,2072801),(10,959372835381493905),(11,71947000852864610377033683888094052377),(12,140204713025727),(13,1139528367697166352),(14,38388006954214600514904086),(15,917568),(16,8560280159230396276869),(19,38388006945207401125904416),(20,11602052046341262713414290620600988475323058659360),(21,123709555384467),(22,38388006751547119590703126),(23,9445872508950930694185),(26,1153045212618481704),(27,314474553079777631738218061849),(28,34155475169369098644045873),(29,140204712902876),(30,4685909891720541544480),(31,38388006873149807222235177),(32,76473634933649139836305448),(33,1044926384022028328),(34,999917878961578119),(35,70124560519167615516966952),(36,15101255804),(38,1148538311436017716),(40,77380661429839175602913404),(41,34155991790795351010910216),(42,89464680079549716725309476),(44,19647369106217581253271561),(50,59485244978705468047337422854929350697),(51,84122438606985),(53,1908776),(54,882795697186939013),(55,79723788017704),(56,84121834528808),(57,84122371432488),(59,648593671881523241),(60,1416263396679288185676760571178955476727857193),(61,15101239422),(64,139099831935016),(65,633902075796035834800162578577),(67,841837008782219359177792462854),(69,12953559092),(72,84121834545192),(74,9445881507354093748369),(76,11806281034482084618249),(78,140203840512219),(79,7637744768020833730696),(81,117110270533777),(82,9335160507764598866103),(83,1085487366695616552),(84,7674624745369370665000),(85,3099219650765100589062),(86,307042075775556673538621874222),(87,4612194978516762591264),(89,17114341471),(90,279794096136858633875023380488),(91,123622995624119417853706265),(93,1013430322749120654),(94,314474553042879622396837797929),(95,1012754948353597334298070089753),(96,1842040971433844782),(105,4685909891720541642807),(106,1393936786697375604102686555968974218789584917),(107,10330559509787811454981),(108,118761685950597),(109,90170222338100),(110,123709353893942),(111,8117526765265436581928),(112,140204713099304),(113,117107988783156),(115,10268876852),(117,102),(118,140754602877121),(119,117108257234996),(120,10000310324),(122,14295408692),(125,8215069165220513699564082417418244),(127,972895730904744068),(131,11437373169107428777991),(133,14429659283),(136,126035018114759726174216270),(137,1008889889078911009),(138,8458299659202765941071749430304821),(150,8486457093106046279701),(154,1416251144851671784596857271950946092357664774),(157,93097618525725993520513029),(158,77078245480468785201938582),(159,140750441906216),(160,9408947495056700874935),(161,31133160660864922755940356),(162,71946230002444430340019658803351011332),(163,17114341416),(167,38091780371973020922820858725877978409104140550160),(168,1540284404982276118),(170,15101255720),(171,76473634933645290807410728),(172,1153061708514386092),(173,4612122917624860950560),(174,20771276762515151198313905717109751816),(175,623988277804234894565006475317),(176,118761551667348),(178,7139717699650942798592492047482884),(180,1531332183590658133),(181,4612100396326712680468),(182,97868145918004),(183,104465886789684),(184,5699666614769359649473808560234516),(185,68010268680573601973452945),(186,71947041447388937276398729787085160473),(188,9445881489757880590388),(194,972861642084851764),(201,84122707042437),(202,1013428676166344857),(204,1153045214430617745),(206,1253440),(207,141295700721728),(210,314474553079606475708776751124),(213,106115154362503),(218,17114833086),(219,1315111018065862660),(220,633898146196763218805744320672),(221,95118829854760),(223,1153054010859307213),(224,11073388584),(225,11074052136),(226,9408947476910664884276),(227,11611185204),(228,8338811121961370976389),(229,11074052148),(230,84122438541352),(234,12013690932),(237,4611978784842451255318),(238,1044931881580167208),(240,765081100233190251251412410409),(241,4612122919274396745760),(242,6247190149987231109247751772323846),(244,96218475716648),(245,140203907473598),(246,100616522227752),(247,38387564173822132971020313),(248,140754602909879),(249,12684992564),(251,5152261935697389953410177455005721),(252,103366039732276),(253,1035923583015108649),(255,2576173062949459788438932363149334),(256,97867541938228),(257,3210116305033915342873),(258,28412966863738020437499911),(259,16980287540),(260,846774597487591476),(261,103365100077108),(262,12282388532),(263,12550823988),(264,12685107252),(266,38387564200831634094071849),(267,16980090932),(268,1107986123714625588),(270,12685000756),(272,4990047221991278904733776944889896),(273,12986944728738264948768),(275,93089686452797546451582982),(277,4648863265240792809516),(279,124807187562548),(283,11363757335096324431892),(284,114859759342597481028755488),(285,7464233777429770646554098381996108),(286,120411020501140),(287,124805576818740),(288,14429610036),(290,1067480666646577192),(291,140750440792080),(292,12282339380),(294,314474552489441271389002047513),(295,13577312601638340780073),(296,140204713099489),(300,2535556245424212833295324724666393),(301,1139548159443738676),(302,11946467380),(304,12819341489),(307,1581168),(308,4650222623862814055677757141932133514748510212),(309,1878068120661958733),(310,139104395993140),(311,140199410892852),(314,12617670708),(316,277325772619590373231521382449),(317,1139537163924963430),(322,2398355975300804952081),(325,4169401061503622676497),(326,1044931881579380775),(327,106114751782952),(328,97318524297256),(329,132503030849576),(330,95668518723636),(331,1112516665537757236),(332,42207877481547381159018757182532493448),(334,97318390079528),(335,132503634845736),(337,140750441865361),(338,9445818460806795600017),(339,106114751537192),(340,139099228020788),(341,132503030603816),(342,16510550056),(343,38718146905118767168106451865201778740),(344,127557644099636),(346,1000329907432677502557889224744),(348,1153045213625303244),(349,68626567846555880484360726887426089001),(350,8117526774614708133940),(351,1085495068713132084),(352,12617564212),(354,1148518520360828968),(355,8458074323586069912256351123652652),(356,117109934825524),(357,137999716352052),(360,66801010715975157009154181),(361,116009483796532),(363,567650473512517738383430365653110370746372),(366,8560266648430977515572),(367,990910679573217332),(369,34897589233779776128167662907326635397138034032693),(370,122516109028208143424992784200576392331268),(372,17114529832),(373,16175145000),(376,132506251894824),(382,2892073),(385,74357793419941843433873586),(386,119697676230356389088313404),(388,7010614031154278482062),(389,1044942876696543284),(390,75565722894674268269871144),(391,14020088513050473570349),(392,8322211925),(393,135800693096500),(394,1153060609405624540),(395,1107986125325435030),(397,314474552710815711071929016361),(398,1153040266158088244),(405,1148550411231936695),(406,314473646274736963220765335593),(407,119860593467525),(409,1153061709319946481),(410,17181769782),(411,122416283436329223074136068),(412,26296350433634148407255060),(413,16980123688),(414,8295715997347285644825613551476744),(415,1085495066699866164),(417,124826276857168573766492182),(418,255041945365559174463708405780),(419,314474553079777631738553622560),(421,16175079640),(429,58491711198744486430295590488705859609),(431,124825760307802113252712527),(434,869292044929081486),(435,633902378359595161836838142124),(438,1035945022283628568),(441,1153045212618539048),(442,12819292332),(443,1148518521837371432),(444,17114325164),(449,6267579042081445938625939830702133),(452,972865490711117864),(453,1013428677710069812),(456,26296424243129542303227924),(458,139104395911321),(459,14429659176),(461,103366643712052),(462,4237311747681490503694134105015292247201382404),(467,1144046810932691040),(469,344402311670019635759952373353976365842457),(472,8560244116687334580276),(474,8782540869556344792471200375939080),(477,139104395886644),(479,846774597486805013),(481,11363757329598632009769),(482,224306412503116),(483,8194885855194566839236139753455648),(484,314470925933343347038734303240),(485,1711436583985127484),(488,17181638696),(489,18135842833758628912242693),(491,1144053407936053374),(493,131951059804241),(494,14497013800),(495,1153060607593291964),(496,138001326964788),(497,279805581116707001826910928918),(499,70126183859667699789512744),(500,17181884456),(501,945894393560867997995703713862),(503,596753597899371894327016530065),(505,1387177408666705940),(506,419248647526212509642303481267949611925510),(507,2398346968101550194705),(508,122112945055167462204842022),(509,31133049957863237821300743),(510,80274080735272),(511,990909025943068755),(512,959346444350824488),(514,1000275199001013014157976666134),(527,1032469196731246293509327986708),(535,117110941712436),(544,14295687315),(547,38386973832963681350492182),(550,126039076547078578135113781),(555,1000352269387117550816654073881),(561,15100747828),(575,11843201538727830822919),(582,4612122919274396909628),(589,15101239449),(595,1531276106215890964),(601,4612100396326377136148),(602,137454054760658),(611,4021822604766240997454),(612,4169401060404111065105),(617,986405427121127564),(624,1148557009375371469),(627,63140865403075486146672815893079564334),(637,1787975784867209222),(638,1837537923642941517),(639,4649007398023202455628),(649,959354691829022868),(678,16980386005),(691,1148555360443424943),(694,3837386685925652897799),(696,89462466222551896017911816),(701,2089201),(710,114860939934234693262360653),(738,1000293939306747561356342763552),(742,1148538314254655638),(762,2576145827361974932342054689685536),(783,140202833838296),(791,1022438075987951764),(805,14295408774),(832,11400659830442998251558),(847,34156250045217882449068076),(849,3121463),(860,1153061708313116862),(883,216055242866692),(885,11437445226701668032534),(887,222652312633348),(893,213858904293420),(895,11843318661460032880688),(904,4649011904371877331020),(907,255041944849045820856086970372),(909,1855536379099480096),(913,3449113),(915,3514649),(916,3547417),(922,3350817),(925,161079661477892),(926,119861063303365),(932,3481897),(934,3547433),(935,220458121805900),(936,222657145061452),(939,222105241501740),(943,135255501217945),(953,3547447),(957,2361467000100808409132),(966,3547457),(974,38388006895682650913603616),(976,16175079639),(979,217709342736460),(981,762589200042650530363560067078),(984,314474553079777614144219832368),(986,26297272838395678129823769),(987,16175079577),(989,4612100396326712680473),(997,945889557857517472536567668761),(998,3210116308882340356121),(999,972894631259308211),(1011,38388006895679900456771609),(1017,3481959),(1030,8302034751048126169233),(1031,3481969),(1037,27808430103891370167140360),(1042,841837008782219359177322577924),(1043,31131979875570177766735876),(1048,9445881522749001416894),(1075,124826276857169123925016614),(1083,9445602264933259804822),(1086,2292184664666115886695800855928864),(1089,1153061708514320556),(1093,1139528367697477686),(1123,132505581052057),(1135,12618036870511105556559),(1138,1720444885033271358),(1139,1540282755446382614),(1140,28412966809682178847457288),(1144,3383639),(1145,3383607),(1148,3416445),(1149,37782916796576829731733536),(1150,12987016787981905371153),(1155,314474552489409746191140593681),(1159,3468379716618840866835),(1160,38388006882169101775986713),(1161,314473646385412919117069566022),(1162,4612122914324513988633),(1164,9445872497405791477908),(1165,9445881521099734130863),(1168,104465886814355),(1170,3383679),(1172,10268893316),(1173,140204713017564),(1176,12953575596),(1179,14563311640),(1181,14563409944),(1186,141295700901952),(1187,26297272838396777641328665),(1188,140204712886460),(1189,3800421137435417001991),(1191,314473646385412920766806753312),(1193,37782141979267693317365785),(1196,4575211414528975315022),(1197,314463067251302467504370524185),(1200,3416405),(1201,29319919527918515348176916),(1203,3514721),(1204,13023910258534990946321),(1210,1153061709319864508),(1215,38385793097219529056239648),(1216,855768051907453070),(1221,16576921686),(1222,279807698175895012607363776544),(1223,139102718173331),(1224,3320765255823988736044),(1225,15101255873),(1226,257511174986999934456344789009),(1229,38388006873149807557795872),(1233,314467903397401868480129982505),(1234,17114734808),(1238,14832804046),(1240,3416373),(1245,14563876950),(1250,3514709),(1254,3383655),(1259,17114529985),(1261,314470925933356879279032705049),(1264,9445872497404247769248),(1266,215421214167891416914290016281),(1272,14093884491596093415511),(1276,11437553318590417354790),(1281,1148555359906676919),(1282,720660062951604240),(1283,2576175537922622588514282166984740),(1287,84122572824711),(1289,3449175),(1290,1724930340168548422),(1293,1153060609606721729),(1294,38387896201690914952200230),(1301,11806353092076122742801),(1303,3449129),(1306,1837530776884428881),(1309,314473646274736963220564008998),(1310,37783433377471237355864141),(1311,1819489987813892140),(1315,79167588868105),(1316,1387141674270367780),(1318,31435871731111196889522201),(1319,140751784042649),(1322,17114554581),(1328,7674768860557446594696),(1331,3121495),(1332,3514711),(1334,29319919505397767626555414),(1335,405366852517666820),(1338,9445818456959310561487),(1340,131956831232041),(1342,1711437685778513980),(1343,1720444885033271343),(1344,140753998979285),(1345,29319919527907518889558048),(1348,37783433354950489835978772),(1354,15571017941),(1358,37783433354935644281241632),(1360,28412966863738020437475350),(1361,28412966809694825110355993),(1363,14020088513050473668653),(1365,118759537975444),(1366,12953575613),(1368,17181450416),(1369,1022593785491953435013056020567),(1372,124826276857168573564903465),(1373,218254266122244),(1375,122113314206227216806109216),(1379,1153061709319733421),(1383,2109610786955640634247433762897928),(1387,123622995624112820179902484),(1389,4132561614353581309996),(1390,17181450385),(1391,12953559214),(1392,15975348768584749072392),(1395,9445881521099733999806),(1398,7748358370275519310749349790457905),(1399,4612122917624860639254),(1400,3547445),(1403,111225861386506744732450857),(1404,4612194975767178092576),(1405,15385147558010427047996),(1407,279807093712985204193264795680),(1410,89464347790445215167488005),(1411,10330424401798990340103),(1417,79172421296209),(1424,9445881522749001547966),(1426,1842001386330562566),(1432,3468379728164182761491),(1435,12618036868861837647879),(1436,15053106167432971141196),(1437,17114603733),(1440,11806425149670160670752),(1447,972865490711134341),(1452,1153061708849963198),(1453,1540282755445891091),(1465,89464680084040120937947153),(1467,9445881521099733065791),(1471,38387453479834795660148768),(1477,131951059410985),(1479,38387195238940657437827097),(1481,7969736621752241520786),(1482,77380661402831873436532908),(1485,140200014921881),(1494,106390084249001693230407705),(1497,106115690905654),(1501,1153061705292939440),(1503,12987016787981436035104),(1508,132506252411063),(1512,1711436584052072507),(1517,1013431976714764481),(1520,115465402853049207104331808),(1524,2292169806059659504054935750869000),(1528,1148557009375428796),(1531,1531276106215891012),(1535,68010194893606654997430422),(1536,11363577191111498047513),(1538,17114603713),(1544,14967038078),(1547,29319919527907518755242016),(1550,12987070831177568526368),(1552,34155733495824480477560849),(1563,13023815693936053395461),(1566,140203907678424),(1574,17181630617),(1575,4612240023311276949550),(1576,17114603736),(1579,314474553079777614144354091049),(1585,17114603673),(1596,34156139369260889183625233),(1602,279807698175895011507852148768),(1609,11806425149670160539665),(1616,100615448576132),(1617,12282159236),(1621,16980558065),(1623,140204712829121),(1628,869299194305134737),(1633,37781330218940160975044630),(1640,1153061708514443439),(1641,140754603188417),(1646,309519165960660268824102510624),(1648,1153061708313141438),(1657,103366039601204),(1659,118757524668552),(1660,93695551441256352915464217),(1662,19647332235249081641074710),(1672,17114661089),(1675,93091900179186579986096153),(1676,15571017881),(1686,12987016787982039588881),(1692,1153061706366836926),(1693,132506319429828),(1695,93696436884977388666396697),(1696,1135039063399170237),(1706,1153060609606950973),(1707,1387199398966386741),(1711,115154243070420634778779670),(1717,127557644509337),(1720,1837521980522930254),(1723,96718677692073663508422681),(1724,89464680084040121072164881),(1726,51509674085803495879067913687473897476),(1730,83572547723273),(1735,1153056760108163285),(1736,16174997697),(1753,34156213156237184156049425),(1761,17114603735),(1763,14093884498193632993367),(1765,9999646744),(1797,1396163716931960851),(1806,38385793119740276307787798),(1810,38386900045993434027507756),(1813,123709689569425),(1816,1585320401457225760),(1817,1139543212446908631),(1828,1475820599486753849348),(1836,122113313990051685577596960),(1838,1022632168259496368033604354070),(1854,14093884498193834369086),(1856,37783101318059662709833774),(1858,15237433991081509568537),(1859,103367843486942513972305945),(1861,116561924366485),(1871,4612122914324849532953),(1874,1153061709118447799),(1881,38388006967746290789048373),(1884,314474553079777614144354091056),(1890,14093884496543895789647),(1898,1842020078028251140),(1901,14093884498193834369118),(1905,1819524072808636460),(1908,120960776315013),(1918,1012738319093439253095324467204),(1929,2089311044680134223620899460161575),(1950,1842018978516606982),(1962,139644487065687),(1968,72544367756494956485877910),(1971,17114587340),(1988,623994323909180582197724250245),(1994,6382978816356022435886),(2000,11474266673745844420628),(2007,34155954870289456265691158),(2012,1261083213888143380),(2028,27204041026120535947534340)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2613087 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x3acc0d2812d10bd 0x3644001402386aa 0x1a62ca8a948067 0x2272019c033112d) (w 0x32ac45840758f42 0x1a431d88a71d3e 0x1a43d088aa80d3 0x3a7c458406990ae)) (q (w 0x1a40014085914e 0x2f446a40338066 0x1a418d88b080d3 0x165471988b3110e) (w 0xe5c24b85e90002 0x1d2047c8c7033a 0x1e844464075800e 0xe54458803f118e))) (q (q (w 0xe9c1cb808f00ea 0xcc24b89a5011e 0xdca001c0090006 0x1e2004c13f155a) (w 0x196c27984bb0986 0x249440782e28067 0x1c8438f872511f2 0xd7473e40758cb6)) (q (w 0x208c578892507e6 0x1df432d84e7105a 0x13e448940798e9e 0x184570408f875e) (w 0x2b5c00281871026 0x8a4112827703a6 0xf142c2807900ea 0x2dca030c74f0e62)))) (q (q (q (w 0x114c0c38a6f0362 0x1d2439389c515ae 0x10cc06787630eca 0x1d63a78731078a) (w 0xb6415b81b11575 0x18433a807505aa 0xfec1a281ef0b0a 0x12f43d38433019e)) (q (w 0x1f0477e4061898a 0x3ae4771841f0366 0xb5416c8039056e 0x33c19183831802) (w 0xe61e287510866 0x24944728a7f0ef5 0x25c0c3407589ee 0x4e203ccad70426))) (q (q (w 0x104c38d409382e2 0x1bfc1c7409786be 0x23c438888e68137 0x345c3da875d075e) (w 0x24a050c3110646 0x2c0a740938302 0x95c4d888f9018a 0x387400e876b0722)) (q (w 0xacc0818d3f06aa 0x19e2005c65b0646 0x7632d8a7d098e 0x2b7a04cc78d0131) (w 0x2c6558813f051e 0xca05cca150d2d 0xdec14c40338cea 0xc41d2842a817b))))) (q (q (q (q (w 0x2a403f81bb013e 0x167447d4031853a 0x27e360883080ff 0x8dc52480ab0809) (w 0x23cc4d881070786 0xacc72c87830f0a 0x9f416340a98646 0x2a0c60b87db04aa)) (q (w 0xc4419184c10446 0x23e41348afa81ef 0x13040b580d10646 0x43604483648213) (w 0xfa208dc50f0655 0xd340da411d8c7a 0x48e52788a6823f 0x45c3168f611405))) (q (q (w 0x42758b9b06fe 0x4ae0d883d2824b 0x4b609c83430e3d 0x4de42c80071131) (w 0x1bbc02f81b117d1 0x243c08081350b8a 0x17e2798585025a 0xab2096c6df07a1)) (q (w 0xfaa09ac63d0932 0x167c4e689251c4a 0x2d0454e87830b42 0xd5c1a8865b050e) (w 0x24ec1ee413998ae 0x235419d889e827f 0xf6c4a7414f8002 0x1a340bd81a30cb2)))) (q (q (q (w 0xd0427286d513c2 0x22a445588b109e6 0x54c4a280b082a7 0x2c60018897029e) (w 0x2c445e833b1131 0x2c600188a90622 0xd0427286d507bd 0x221a0a7c00111aa)) (q (w 0x29445588b313b6 0x1b5450d8caf0c42 0x22a4458834109ca 0x215c0a780b10006) (w 0x6a003c897000e 0x2acc15187d91a5a 0x1b544ed84f31116 0x6e000827b0b0a))) (q (q (w 0x1b5400d8cd307ad 0x22f445b8899026e 0x22a418880b1000e 0x33da003c8af0006) (w 0x3e40ab401b839a 0x38c4014843903fe 0x210c3ec80810a5a 0x16f41888db31566)) (q (w 0x2e3c44384f30302 0x192c1ff800c8053 0x10407c812703fe 0xa42fa834d0882) (w 0x13cc0c085bd09ca 0x18f40358b8f110e 0x3ac4558b8f110e 0xc6408f8cfc8053)))))) (q (q (q (q (q (w 0x221c4a482b30206 0x22a401484e51166 0x10600381810006 0x10431e80e11165) (w 0xc45480070052 0x2b1c1bc81b48083 0xa402088d10d7e 0xc454800709ca)) (q (w 0x1f4018815e8053 0xa4458403181e6 0x263c074801a8053 0x22a4188893710ae) (w 0xe2200dc0030052 0x3a424e80418312 0x6e014801b10c6 0xd445a080ad15ed))) (q (q (w 0x1e0c404841506ae 0x13cc1a1898d16fe 0x16140c082870b7a 0x256447881508053) (w 0x2d0460b809b0f06 0x24ac18c84eb0b3a 0xc4445989490076 0x6047d78029050e)) (q (w 0xa6075858509ca 0xed451a883b13e1 0x40402f8133164a 0x13cc0c085bd131a) (w 0x21f201dc2870b0a 0x2c8418c859d0b76 0x1afc4a4892b06fe 0xa1c45988870c6e)))) (q (q (q (w 0x161401481030076 0xc45484e501d6 0x22c400381810036 0x2aac44740299156) (w 0x144a01dc001088e 0x235c01d80f90312 0xdb424e89190d7e 0x1394455800110be)) (q (w 0x221c0748aaa8077 0x24dc10a805f90ae 0xc44003801b0076 0x1e01480031152) (w 0x22cc07486bf1231 0x24dc00384e510ae 0xc45480290622 0xc4445340079162))) (q (q (w 0xf7200dc0031152 0x1c00d40298942 0x3a40204007915e 0x1c00888b08037) (w 0xea40108f88800f 0x22a2008c0f30386 0x7b40d540218006 0xb4201dc441001a)) (q (w 0x10615380df07fa 0x3a1c09d81510285 0x13cc5ad82b30206 0x1104020803a8103) (w 0x34b44218081110e 0x23e450989670b1a 0x20d441c872915e2 0x225c6e3883b1066))))) (q (q (q (q (w 0x22ac2de865b09e6 0xee003802101d6 0xec44b81471165 0x2afc23f8b248077) (w 0xb12020c3230672 0x1fc2ae40819942 0x440e183a9096e 0x1002008c67300d6)) (q (w 0x20400883db07fa 0xf1402088870882 0x60400383230ea2 0x13cc45984f109da) (w 0xc8c0c080af0042 0x221a008c0070076 0x1a4c75986e1023a 0x592020c3850ce6))) (q (q (w 0x1f9406580c5166e 0xc8c00b83390f92 0x89c11540178302 0x2cdc5ad82550506) (w 0x2bc44788d77071e 0x6043f287d90f1a 0xc203fc0170646 0x62c220808107fa)) (q (w 0x14b425b80070ce6 0x22cc00b888700fe 0xa2c07588430082 0xc8c1c280210022) (w 0x22ac01d8181000e 0x2cc4594011915e 0x1c8c05b401789e6 0x2bc018c787078a)))) (q (q (q (w 0x225c19181811682 0x5e27684f1002e 0x1eac1d7813108e5 0x12ec294824f07ea) (w 0x19ec5ad8b3706b6 0x203c4b3830f0cf2 0x1ca457888f91426 0x20cc41a88371072)) (q (w 0xee32d8edb1076 0x2bc0f18b310285 0x2b74421407f8256 0x1b2c03f817f0103) (w 0x3f6203fc03b1166 0x123404b812b015e 0x210c1ed817f1842 0x1fc52688870546))) (q (q (w 0x29e401d88b30d96 0xd1a01dc0170002 0x2c140a140338066 0x9dc392890f0e92) (w 0x264478980b7164a 0x1fe1d783b3078a 0x167c57f82731775 0x21da052c4c3082a)) (q (w 0x40c4438bb3031a 0x29403f8aef01f2 0xc6401988b30d96 0x1fe1d78327063e) (w 0x5417b812703f5 0x32e41c982310586 0x56000863d06d6 0x10e43f9858d00c9))))))) (q (q (q (q (q (q (w 0x208c3ec86150c32 0x1bac7428aa10ede 0x221c159810303ae 0x5ec0bf8843002a) (w 0x453c83af00fe 0xc9c18f8319002e 0xf6c02940658076 0x29415189911b0a)) (q (w 0x25c01988b30d96 0x221c18c812f02b6 0xce0008a79149a 0x5ec0bf80151085) (w 0x19452688870066 0xec18c831f064e 0x5600b800114f2 0x25c05781e30061))) (q (q (w 0x225c19181811682 0x29e40758017002a 0x4401080070002 0x24da008c8af1156) (w 0x22ca00ac0110896 0x6c42b401785d2 0xc60ce88568037 0xc44568041002d)) (q (w 0x5400880070002 0x67400888568067 0x2bc3a880a88077 0x41c6be40418646) (w 0x14941ce882d0ee6 0x8dc52481b10082 0xacc0eb81e10786 0xc8c22584ed00be)))) (q (q (q (w 0x2ac5504041850e 0x105451e4053840a 0x14c30a843905ca 0xf0c11b8a490362) (w 0x221c15981d703c2 0x10414588430146 0xc8c0b083cd07e2 0x215c074823d050e)) (q (w 0xec00388a901d6 0x112c00880031156 0x464578033002a 0x136c24c8bdb112d) (w 0x1b7c00440158022 0xdca004c0031136 0x4b444b40338dbe 0x232201dc0110932))) (q (q (w 0xc4618eb31676 0x10600380110002 0x13e469f86a30039 0x187c46b891109ee) (w 0x7619185210002 0x74759861f1165 0x10426d84990896 0x76003803b0022)) (q (w 0x126400e83dd110d 0x2cec432401d8022 0x442f8eb300a7 0x17c09a885280bf) (w 0x1c01d801d0936 0x2e2c109401d8022 0x3b6c45980951b0a 0x225c3a4883b0dbe))))) (q (q (q (q (w 0x75c67c876f0ee6 0x54275802101d6 0x4426d8499000e 0x4bc000801d14f2) (w 0x314470e88b2802b 0xc8c14380410206 0x4424c8007002a 0x37444b4015803a)) (q (w 0xbfa01dc0150022 0xf3439e81cf0f9e 0x10627585050792 0x11ac2d0882710cd) (w 0x2d40958783018a 0x324c1fb8139004e 0x4bc4218d8502fa 0xc8c62b8351050e))) (q (q (w 0xf3402b8a60804f 0x5cc05d80411c56 0x136c0938bff0112 0x315c1a68027031e) (w 0x3403d82870646 0x3ac443863d1dd2 0x1c00a803b0042 0x4424c802b09b6)) (q (w 0x56000801d14f2 0x4400a849b10ad 0x13dc0be800a8023 0x2e0818911005a) (w 0x229a008c011115d 0x222200ac8ab006e 0x275c46b401d8052 0x232c45c889f03de)))) (q (q (q (w 0x275c45940278002 0x840138015112e 0x1c001812f0942 0x22aa00ac0310022) (w 0x540088673010a 0x355c1f34027800e 0x20b40398a0f15e2 0x237c0c183051086)) (q (w 0x1e143e086ef157e 0x30c06480d109f6 0xacc4a5816b089a 0x1304219832305ce) (w 0x39419781c88057 0xddc2e6813d00e2 0xdfc162862d0c62 0x1b840c48b9b022e))) (q (q (w 0xac44383350c7a 0x4453885700d6 0x541c280110ce6 0x9c45488ab000e) (w 0x1daa015c0eb0006 0x5146be87f705ae 0x75c0f0894b0786 0x32421983230566)) (q (w 0xde260816b01a2 0xee27981251165 0xd341bf8c571165 0x283c0c9800d1242) (w 0xec1458843022e 0x5ac0618037110e 0x3ac45388570982 0x22ac454802b14f2)))))) (q (q (q (q (q (w 0xc00a8323004e 0x5600880070002 0x74c1e2873500f1 0x2bb471280750bfa) (w 0x1d344928ab3101e 0x167c18c831f0e52 0x1ef43d987b90b42 0x1842288a890966)) (q (w 0x196c2de818d011e 0x9e1a285850866 0x4bc01181030141 0x8e3dd84bd098a) (w 0xae237871708d9 0x15c200ac015115d 0x28ac6be83f900c6 0x1e143b587450e0e))) (q (q (w 0x75c08486ef0dce 0xc8c21982b31296 0xde06880c91d3e 0x5201dc011114d) (w 0x1b7c01a40098012 0x18b469c8302806b 0x3a941bf85410d72 0x18f400086c90a1e)) (q (w 0xd343e688868083 0xc444b8033006a 0x2601d80150012 0x240108203110d) (w 0x9c45940338076 0xcc31e88970282 0x1c067802101d6 0x2401d80150a42)))) (q (q (q (w 0x8c44340098062 0xe2011c5210002 0x23c3dd84bd098a 0x102013c4330cb6) (w 0x1eec25b88b3031e 0x3ac01180eb004e 0x2400a80110076 0x221a008c021000e)) (q (w 0x3ac2908eb3027e 0x1c00a80090022 0x8c49d80168047 0x5e00a85210022) (w 0x24ec443819510ad 0x3ac7598eb9069a 0x5400383230a42 0x4400b8009050e))) (q (q (w 0x22cc6318856800f 0x22bc00a8011000e 0x75c3408236800f 0x134c05340098566) (w 0x34ea008c06f00fa 0x7ac1e6873d0c5e 0x5636381f106fe 0x5e24c834b000d)) (q (w 0x1c011c5e9003d 0x363c26c8314804f 0x2f411083168067 0xd61fe82ab03ba) (w 0x29a441d87cb1155 0x9c69f87710ee6 0x13945f840398042 0x27a01dc9e50632))))) (q (q (q (q (w 0x60401d834d1ece 0x18dc45888ab09c2 0x8401380071166 0x22fc31b83328077) (w 0xe4003803b117a 0x29547dc80a68077 0xce43b281130e4e 0xc8c081812f046e)) (q (w 0x13c47ca8b948083 0x264724405f89d6 0x23a453681df0f92 0x50c02f8aa308e6) (w 0x295402fc3cd079e 0x2bbc1a6835303d6 0x22b40c08cc303b6 0x10406580c51156))) (q (q (w 0x400388b30c6e 0x9c19180210206 0x7ac5ac805e8083 0x32c062834d06a6) (w 0x18dc66181db15de 0x22dc45f81810126 0xec19180411172 0xe40818027000e)) (q (w 0xe644380010042 0x34fc32d81150ed5 0xbac019403b8646 0xe445388b1000e) (w 0x189401d88b28067 0x8424c8d8f187a 0x229c013800705d6 0x6e2019c0390066)))) (q (q (q (w 0x136c0c784b514ea 0x12646c786210c4a 0xbac01c80331112 0x256a019c11d000e) (w 0xc4201cc3110646 0x9c019888712a6 0xb2019c11d0042 0x1b4445888870206)) (q (w 0x9c01080070066 0x604005888c805b 0x9c2f488b1005a 0x1c01986db0da2) (w 0xcc36388b30042 0x1b44458400b800e 0xc32016c0070066 0xbe4377862d001e))) (q (q (w 0x3b1413c400f856a 0x29a43c68839071e 0x50c53684730f92 0x196c04980cb018a) (w 0xc8c3ce84c303c6 0x106279824d06a2 0x3e407e8101001d 0x3ac31e85e90082)) (q (w 0x9341a680070016 0x84013802d09e6 0x4bc0018e9f003a 0x1b6c005802d05ce) (w 0x22ac01380070066 0x3e00380330db6 0xd465180f30021 0x4bc08980290882)))))))) (q (q (q (q (q (q (q (w 0xbac005863d02f6 0x1b6c363800f0006 0x22cc01380070066 0x2e00380330d8e) (w 0x84007cb8f110d 0x22aa008c02701d6 0xc4445888a70a9a 0x221c312803a803b)) (q (w 0x22ac36d84991502 0x840138011003a 0xe44534011800e 0x840138011110e) (w 0xf3439e8d3a8023 0x442bd88b2803b 0x13940174011800e 0xa600580070da2))) (q (q (w 0xf140d785c7140d 0x3b5437787570286 0x4041ab83510986 0x1e740f1812b01fa) (w 0x22c41918041049a 0x17a401484f30302 0x84075800b000e 0x1b6c6c74029804e)) (q (w 0xa4016c5951156 0xa6008863d000e 0xc7c19386fb0f5d 0x171c48a83d50836) (w 0x2a244b1817f0b92 0xf426081f70cb6 0x22641888433019e 0x1a4c0008003113e)))) (q (q (q (w 0x99c01084f30052 0x229a017c0070bd2 0x60407b80298052 0x2c27980070bd2) (w 0xae2017c021005e 0x66421485950106 0x445588430db6 0x171c1d780b88067)) (q (w 0xcc003403589f2 0x12dc1fb802f0d26 0x2c06783230966 0x840148311004e) (w 0xbe21383ee8053 0x78a014c0291165 0x30c00a403389da 0xa41bf81eb135a))) (q (q (w 0x291a00ac0070022 0x26b400a815d005e 0xf341e784e11162 0x841bf81f103d6) (w 0x1b1c01380eb0016 0x229c00380110052 0x4431e802c8017 0x2e453800b000e)) (q (w 0x44003811b1155 0x9c01083111d3e 0x792005c0290016 0x16546b540118566) (w 0x76314801c802b 0x229c00589370035 0xc7aa88a88037 0xa600588568043))))) (q (q (q (q (w 0x19644d88d550021 0xecc50e81050ed6 0x268c1aa844713f2 0x2c45482b31166) (w 0x1b4400d81d70006 0x8401380eb000e 0x48c44340119162 0x1c00880290da2)) (q (w 0x1a446b40119162 0x8600385e90002 0x9c010831b1165 0x5444340218ce6) (w 0x1c00880210052 0x24dc00389a50036 0x22aa008c8a70016 0x216200ac011002e))) (q (q (w 0x4445580150f6e 0xaa008c00b000e 0x113406984f30f82 0x1c17584331166) (w 0x5ac06880c901d6 0x2c45483110982 0x1c2bd80110006 0x29f4533802a802b)) (q (w 0xc8c21988b309e6 0x13040b580d10192 0xc00588a90622 0x3ac01b80eb0022) (w 0x540b580070bd2 0xc45483110982 0x22ac013857b0022 0x35401f4015800e)))) (q (q (q (w 0xa417882b30012 0x10cc01a8015000e 0x44188865b004e 0xe001800b1152) (w 0x22cc0018bc9110d 0x540038029093e 0x5424f89a501d6 0x2ce2001c0070052)) (q (w 0x644ba40078986 0x81c45840099062 0x3c455400b8006 0x276c457400f915a) (w 0x5611785568023 0xaf200bc5bd0659 0xa542b3873d135a 0xb2c169831314aa))) (q (q (w 0x203200cc00301de 0x38c100401b9c56 0x18c415f402183aa 0x860018020804f) (w 0x5b2014c3d515b5 0x2182015c00301ea 0xbe429885f002e 0xb7c12080ff1359)) (q (w 0x124406c8003087a 0xab407a8312806f 0x22a201cc0030382 0x35042ab4037806e) (w 0x19cc185823f0746 0xee07a80030016 0xc2ca80270055 0x220c00e891a804f)))))) (q (q (q (q (q (w 0x1b1c52a802704de 0x83c1b3401d8006 0x22c0e38cf307c2 0xc36580f5085e) (w 0x8441498046804f 0xe416e8003043a 0xac40e08021001a 0xb7401d800300d6)) (q (w 0xc03580390382 0x215c0c48a048043 0xc483844b01ea 0xf6001838a8057) (w 0x22ac36d831d10ad 0xf201fc0030056 0x3c016803d8c4a 0x8401f87e70002))) (q (q (w 0xb61aa80370016 0xb424c800f126d 0xb601b80010896 0xba015c02b0015) (w 0xac4558a790936 0x196c01080370002 0x22ba015c02d0016 0xbbc3b9883b1cfa)) (q (w 0xbe005810303ae 0x212c07a823d0035 0x232c488828509d6 0x1f9c0818001005e) (w 0x6e00183550016 0xac00d8499001d 0x8401b8001005a 0x6e4d288b2801f)))) (q (q (q (w 0x4c0db805b0e75 0x28bc70580550426 0x26c3c1878711e6 0x210c58981831456) (w 0xa1c3af82af030a 0x22cc45780ef0c6e 0x29e40eb844b10ae 0x6c00580030002)) (q (w 0x4e01b8021001e 0x4c455849b00a5 0x43c5c94013801e 0x3bc0c480190292) (w 0x4009885f11ae 0x72009c003001e 0x24dc00940198c6e 0x6445940138896))) (q (q (w 0xc940024019801e 0x1f644048b410a5a 0xa1c0eb8e850f06 0x3ebc1f183531d02) (w 0x26a002c1810206 0x1e29180070182 0x337457f80c11469 0xd4c7408005000e)) (q (w 0x22bc1438faf07c6 0x60457781db14f2 0x6408180010016 0x1601b80210026) (w 0x22aa003c8f31cb9 0x3c00288b31676 0x164438001115a 0x14011400b8062))))) (q (q (q (q (w 0xe401d82dc801f 0xc00781c100d6 0x22cc31b80268027 0x2c0028011112e) (w 0x22b4009800f006e 0xf4329400b8002 0x225c45584990dbe 0x1644380050016)) (q (w 0x3d42208ca10431 0x1431e820d0592 0x1c41f340058006 0x7a414a400b801a) (w 0x36c00580910086 0x462c28016801f 0x2ae427a85230475 0x18c40b640138b7a))) (q (q (w 0x5200bc003057e 0x7040ee8243048a 0x2ddc64240158006 0x189c0c184170992) (w 0x23e41e540198c5a 0x8243ed869f0632 0x2be4642859f069e 0x31e426480190a62)) (q (w 0xc2608183082e 0x14c427780288033 0x1e9a00dcbe10a5a 0x19da00ecd71017e) (w 0x1f94416883b0036 0x196c4cd832502ea 0x28fc22b401b8302 0x2c1c07d8bd10472)))) (q (q (q (w 0x30dc3c6872911f2 0x860c087e50fb6 0x229a011c3111151 0x34c0184027800a) (w 0x9c2bd88b30053 0x221c2ca8d191152 0xe6a015c8af10ae 0xc2a016c0030422)) (q (w 0x77400680f1004a 0x904016829f008e 0x82a012c0030382 0xeec458402f8762) (w 0x6a01bc003000a 0x94250401b8982 0x14840e08297055a 0xc0028595025e))) (q (q (w 0x90c1df881a804b 0x18441cf8631148e 0x16ac19f82bf054a 0x22a42088159038e) (w 0x8412c86c7175a 0x165400088ad1166 0x9400d84c10302 0xdc00f8003004e)) (q (w 0x43200dc8870056 0x24c400683930252 0x22c13a81c70396 0x6c45740258006) (w 0xc002802e8037 0x70403582170057 0x2e4a017c0031162 0xc15480e70312))))))) (q (q (q (q (q (q (w 0x22a442b810b092e 0xde01388b10622 0xa44548c4d10ad 0x17a429086930dc2) (w 0x25840b44039870a 0x1f6c2df89910aba 0xd4c1a7859d0b3e 0x132463c8531190a)) (q (w 0xee2608af9082e 0x6b43f2874d00a9 0x105c01d8531007b 0xee2c282870982) (w 0x1ac0e08001001d 0x442007c8570006 0x94c3c284f1189e 0x2d0466e8c170066))) (q (q (w 0x283c1608319043a 0x130401d88430067 0x22b400180e7050e 0xee0008d191152) (w 0xe3402a80590425 0x46415d87830e86 0x29e445681d71822 0x26ec00182870bd2)) (q (w 0x15c567403f9152 0xc0c2814d07b6 0x14c401e80188083 0x13042f483db1086) (w 0x1043268033050e 0x22cc01f8dcb0312 0xa1c33980390076 0x22b40eb84c115f2)))) (q (q (q (w 0xc00085e914f2 0x6c01b800f10ae 0x1ac015400f804e 0x8ca00cc0030382) (w 0x97c025804f0612 0x77400a804304c2 0x6406d800b0122 0x5ec00081c100d6)) (q (w 0x11403b400b8006 0x146c0a58b4f00ce 0x125c08586e10232 0xe142f48521189a) (w 0x714197401582f6 0x39c02681cb00da 0x24a44c0402b8006 0xde4046802b001a))) (q (q (w 0x283c16081f3043a 0x18dc421800301ce 0x5445480291166 0x3c0c1801b0016) (w 0x2e01380370ce6 0xa4412083fd03b9 0xa5c32a821d0942 0x140e0806b0032)) (q (w 0x2c42b400f8006 0x68c0bc400b8062 0x2c44340158006 0x4430b897e8017) (w 0x35e2014c1d7050e 0x2eb2015c8fd05fa 0x3c1ed884312d2 0x4bc2f48521005e))))) (q (q (q (q (w 0x6418c800b0036 0xa4459400f804e 0x146c004402f8302 0xbc45886bf042e) (w 0x60401483111316 0x1400788a70046 0x26001801b0016 0xf1c06b8b0701f5)) (q (w 0x6043c2876b0e42 0x17419e86fa805f 0xe8441287910f36 0x2fdc5e880cd018e) (w 0xbc4b088f9094e 0x2efc298841309fe 0x96457c8021183a 0xa40eb82870982))) (q (q (w 0x3c45380090302 0x22b4002800b0036 0x225a004c8870002 0x2400180190116) (w 0x1c944078012801f 0x72009c5850e3e 0x16141d584bf0972 0x5ec4f0401d896e)) (q (w 0x12dc04586d5003a 0x12fc00988b10006 0x1b5412340138972 0x4c01580031162) (w 0x453c81d7112e 0x32e2009c0270bd2 0x22c0c68025005a 0xd3444b88a91086)))) (q (q (q (w 0x130432d802b1476 0x75c4ed85bd0026 0x17a40008a79004e 0x4e00088ad0006) (w 0x7e200ec05111b9 0x96c348862d0a9e 0x25144c58651003a 0x12dc26083110046)) (q (w 0x210a00ec0030116 0x22cc36580150056 0x742f4800114f2 0x75c0098027112e) (w 0x275c07684a0802b 0x540cf889f11ae 0x1484002800f0026 0x2c097801b0002))) (q (q (w 0x832004c8870012 0xc0b7400b8006 0x4e0018248801f 0x9b200ac00304b9) (w 0xc137401b8006 0x860018296803b 0xcfa012c00308c5 0xc0e040298006)) (q (w 0x1b6c01083e88007 0xb600488aa8057 0x24ec1a5402f8f6e 0x22bc004802f10ba) (w 0x239c27e8824805f 0x29a406680c71e7a 0x3e841d783b312c2 0xbbc4a3876b0ee2)))))) (q (q (q (q (w 0xb2018c1d70206 0x6c45840338f42 0x258413580868037 0xbbc1d9876b1f42) (w 0xaa01bc103128e 0xb41758003000a 0xd40eb80368057 0x1445388a90866)) (q (w 0x22b432d8355005e 0xcc00d802b0002 0x334400e401b805a 0xa47458016803b) (w 0x143c00281bf003a 0x6c2ca86db1166 0xb200bc01f005a 0x5c457401b82aa))) (q (q (w 0x9442b4017910e 0xb200fc02d003b 0x4445640258092 0x6c00b80250cb6) (w 0x264c44b401b8002 0xa3200dc02d0036 0xd543d8803704e6 0xd41f486df112e)) (q (w 0x22b401084330632 0x403588a90032 0x9c00f80230cb6 0xb400b80050006) (w 0x4407540038036 0xc01380230cb6 0x35e2008c0170036 0x16f404080070e86)))) (q (q (q (w 0x1b7c4568a7903ae 0x7444b80010206 0x17a400180111152 0xe00d802d002e) (w 0x1ac0168d111165 0xc45940118006 0x646e1802c8033 0x28fc06b83368037)) (q (w 0x2a9c38f87b3070e 0x12dc6af80070cf6 0x33842a086590b76 0x63c1a68e2b15ce) (w 0x2654018856d1086 0x143c14388a90206 0x27400188a703ae 0x94445885e914f2))) (q (q (w 0x400d801f0d92 0x18dc00280170022 0x22b4004802d0032 0x301444b40018002) (w 0x221c01680190002 0x400983748003 0x32001c001001e 0xc0938121002a)) (w 0x10016 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h28 h36 h44 h58 h59 h64 h78 h79 h92 h100 h114 h122 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have u124 := (R (R (R Z4111 u36 36) u60 60) u100 100)
  have good : Claims4 f s2613087 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3817,(R u1 Z3 1),(R u1 Z3 1)⟩,Z990,(R u101 Z1987 101),Z2887⟩,⟨⟨(R u78 Z287 78),Z4046,(R u78 Z287 78),(R u78 Z287 78)⟩,Z1196,Z2214,Z3188⟩,⟨Z521,Z1447,Z2409,Z3341⟩,⟨Z796,(R u79 Z1599 79),Z2646,Z3613⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3868,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1040 u92 92),Z2047,(R u121 Z2935 121)⟩,⟨⟨Z401,Z4075,Z401,Z401⟩,Z1222,(R Z2271 u100 100),Z3239⟩,⟨(R u79 Z550 79),Z1511,Z2435,Z3433⟩,⟨(R u78 Z816 78),(R (R (R Z1735 u33 33) u36 36) u50 50),Z2768,Z3651⟩⟩,⟨⟨⟨Z113,Z3902,Z113,Z113⟩,(R u85 Z1103 85),(R u121 Z2100 121),(R u121 Z3037 121)⟩,⟨⟨Z455,Z4124,Z455,Z455⟩,(R u121 Z1271 121),Z2341,Z3292⟩,⟨Z598,(R u78 Z1542 78),Z2485,Z3506⟩,⟨(R u114 Z924 114),(R u37 Z1873 37),Z2813,Z3718⟩⟩,⟨⟨⟨Z158,Z3936,Z158,Z158⟩,(R u85 Z1157 85),(R Z2166 u122 122),(R u57 Z3117 57)⟩,⟨(R u78 Z492 78),(R (R Z1338 u92 92) u122 122),Z2372,Z3314⟩,⟨(R u78 Z720 78),(R Z1579 u15 15),Z2600,Z3566⟩,⟨(R Z957 u17 17),(R u101 Z1935 101),Z2852,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3826,(R u65 Z21 65),(R u65 Z21 65)⟩,Z999,(R u101 Z1997 101),Z2906⟩,⟨⟨(R u79 Z331 79),Z4054,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1201,Z2220,(R Z3205 u122 122)⟩,⟨(R Z533 u15 15),(R u85 Z1481 85),(R u79 Z2415 79),Z3357⟩,⟨(R u79 (R u78 Z804 78) 79),(R (R Z1628 u28 28) u64 64),(R u114 Z2674 114),Z3617⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3876,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1050 21),Z2057,(R u121 Z2939 121)⟩,⟨⟨Z405,(R (R Z4104 u36 36) u100 100),Z405,Z405⟩,Z1226,(R u37 Z2291 37),Z3245⟩,⟨(R u79 Z556 79),(R Z1521 u14 14),Z2450,Z3439⟩,⟨Z820,(R u114 Z1758 114),(R u114 Z2791 114),Z3666⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3909,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1108 85),(R Z2112 u97 97),(R u121 Z3041 121)⟩,⟨⟨Z469,Z4132,Z469,Z469⟩,(R Z1282 u81 81),(R Z2353 u14 14),(R u124 Z3296 124)⟩,⟨(R Z614 u92 92),(R u78 Z1546 78),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3512⟩,⟨(R u114 Z928 114),(R u101 Z1891 101),Z2824,Z3724⟩⟩,⟨⟨⟨Z173,Z4018,Z173,Z173⟩,(R u85 Z1167 85),Z2170,(R u121 Z3138 121)⟩,⟨(R u78 Z498 78),(R (R Z1363 u28 28) u59 59),Z2376,Z3321⟩,⟨(R u79 Z753 79),Z1584,(R Z2615 u59 59),Z3572⟩,⟨Z968,(R u101 Z1939 101),Z2859,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3830,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1013 u28 28),Z2011,Z2911⟩,⟨⟨(R u79 Z343 79),Z4061,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1214,(R u124 Z2252 124),(R Z3210 u122 122)⟩,⟨Z541,(R u85 Z1488 85),Z2420,Z3403⟩,⟨(R u79 Z808 79),Z1636,Z2680,Z3632⟩⟩,⟨⟨⟨Z87,Z3881,Z87,Z87⟩,(R u85 Z1066 85),Z2064,(R u121 Z2943 121)⟩,⟨⟨(R u65 Z434 65),(R (R Z4112 u36 36) u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1235,(R u101 Z2320 101),Z3252⟩,⟨Z566,(R u78 Z1532 78),(R (R Z2461 u44 44) u64 64),Z3472⟩,⟨Z897,Z1784,(R u114 Z2796 114),Z3691⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3922,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1128,(R (R Z2140 u44 44) u58 58),(R u124 (R (R Z3100 u92 92) u122 122) 124)⟩,⟨⟨Z479,Z4140,Z479,Z479⟩,Z1305,Z2361,(R u124 Z3301 124)⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),Z1557,(R u114 Z2583 114),Z3519⟩,⟨Z941,(R u37 Z1906 37),Z2838,Z3749⟩⟩,⟨⟨⟨Z181,Z4025,Z181,Z181⟩,Z1180,(R (R Z2194 u44 44) u59 59),(R Z3155 u117 117)⟩,⟨(R u78 Z502 78),Z1378,Z2387,Z3326⟩,⟨(R u79 Z772 79),Z1588,Z2630,Z3578⟩,⟨Z972,Z1958,Z2871,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3841,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1031,(R Z2033 u36 36),(R u57 Z2926 57)⟩,⟨⟨Z372,Z4068,Z372,Z372⟩,Z1218,(R u124 Z2261 124),(R (R Z3233 u59 59) u64 64)⟩,⟨(R u79 Z545 79),Z1500,(R u79 Z2426 79),Z3427⟩,⟨(R u79 Z812 79),Z1656,(R u124 (R u114 Z2688 114) 124),Z3639⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3885,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1078 21),(R u57 Z2076 57),(R u124 (R u121 Z3027 121) 124)⟩,⟨⟨(R u65 Z446 65),Z4117,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u57 Z1248 57),Z2330,Z3261⟩,⟨(R (R Z588 u28 28) u44 44),(R u78 Z1538 78),Z2480,Z3491⟩,⟨Z920,Z1809,(R Z2803 u117 117),Z3712⟩⟩,⟨⟨⟨Z146,Z3929,Z146,Z146⟩,(R u21 Z1140 21),Z2152,Z3105⟩,⟨⟨(R u78 Z486 78),Z4163,(R u78 Z486 78),(R u78 Z486 78)⟩,(R (R Z1314 u28 28) u58 58),Z2367,Z3306⟩,⟨(R u78 Z650 78),Z1566,(R (R u114 Z2591 114) u122 122),Z3525⟩,⟨Z946,(R u37 Z1911 37),Z2842,Z3758⟩⟩,⟨⟨⟨(R Z191 u100 100),Z4035,(R Z191 u100 100),(R Z191 u100 100)⟩,Z1190,Z2201,(R (R Z3180 u58 58) u64 64)⟩,⟨Z512,(R Z1390 u92 92),Z2399,Z3333⟩,⟨(R u79 Z776 79),(R u79 Z1595 79),Z2642,Z3603⟩,⟨(R Z983 u81 81),(R u37 Z1969 37),(R Z2881 u64 64),Z3794⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3820,(R u1 Z5 1),(R u1 Z5 1)⟩,Z992,(R u101 Z1988 101),Z2889⟩,⟨⟨(R u78 Z288 78),Z4049,(R u78 Z288 78),(R u78 Z288 78)⟩,Z1197,Z2217,Z3193⟩,⟨Z522,(R u21 Z1449 21),Z2411,Z3342⟩,⟨Z797,Z1601,Z2647,Z3614⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3873,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1041 u92 92),Z2051,(R u121 Z2936 121)⟩,⟨⟨Z402,Z4077,Z402,Z402⟩,Z1223,Z2276,Z3240⟩,⟨(R u79 Z551 79),Z1513,Z2437,Z3434⟩,⟨(R u78 Z817 78),(R u114 Z1755 114),(R (R Z2776 u50 50) u53 53),Z3661⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z3906 u36 36) u100 100),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1104 85),(R u121 Z2102 121),(R u121 Z3038 121)⟩,⟨⟨Z459,Z4126,Z459,Z459⟩,(R u121 Z1274 121),Z2343,Z3293⟩,⟨Z600,(R u78 Z1543 78),Z2486,Z3508⟩,⟨(R u114 Z925 114),(R u37 Z1875 37),Z2814,Z3719⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3938,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u85 Z1158 85),(R Z2167 u122 122),(R u57 Z3118 57)⟩,⟨Z495,(R Z1339 u122 122),(R u78 Z2373 78),Z3317⟩,⟨(R u78 Z721 78),Z1580,Z2601,Z3568⟩,⟨(R Z959 u17 17),(R u101 Z1936 101),(R Z2855 u117 117),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3827,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1001,(R u101 Z1998 101),Z2907⟩,⟨⟨Z332,Z4055,Z332,Z332⟩,Z1202,Z2221,(R Z3206 u122 122)⟩,⟨(R Z534 u15 15),(R u85 Z1482 85),Z2416,Z3378⟩,⟨(R u79 (R u78 Z805 78) 79),(R (R Z1629 u28 28) u64 64),(R u124 (R u114 Z2675 114) 124),Z3618⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3878,(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R Z2058 u100 100),(R u121 Z2940 121)⟩,⟨⟨(R u1 Z408 1),(R (R Z4105 u36 36) u100 100),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1227,(R u101 Z2307 101),Z3246⟩,⟨(R u79 Z557 79),Z1527,(R (R Z2456 u44 44) u64 64),Z3441⟩,⟨Z823,(R (R Z1760 u97 97) u100 100),(R u114 Z2792 114),Z3668⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3911,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1109 85),Z2117,(R u124 Z3086 124)⟩,⟨⟨Z473,Z4134,Z473,Z473⟩,Z1288,(R Z2354 u14 14),(R u124 Z3297 124)⟩,⟨(R Z616 u92 92),Z1548,(R u121 (R u114 Z2516 114) 121),Z3514⟩,⟨(R u114 Z929 114),(R u101 Z1895 101),(R Z2829 u53 53),Z3742⟩⟩,⟨⟨⟨Z175,(R (R Z4022 u36 36) u100 100),Z175,Z175⟩,(R u85 Z1168 85),Z2188,(R u121 Z3143 121)⟩,⟨Z499,(R (R Z1364 u28 28) u59 59),Z2382,Z3322⟩,⟨(R u79 Z755 79),(R u79 Z1585 79),(R Z2616 u59 59),Z3574⟩,⟨Z969,(R u101 Z1940 101),Z2862,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3832,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1014 u28 28),Z2019,(R u57 Z2923 57)⟩,⟨⟨(R u79 Z346 79),Z4063,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1215,(R u124 Z2255 124),Z3211⟩,⟨Z542,(R u85 Z1490 85),(R u79 Z2421 79),Z3412⟩,⟨(R u79 Z809 79),(R Z1653 u92 92),(R u124 Z2682 124),Z3633⟩⟩,⟨⟨⟨Z88,Z3882,Z88,Z88⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u57 Z2067 57),(R u121 Z2944 121)⟩,⟨⟨(R u65 Z437 65),(R (R Z4113 u36 36) u100 100),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u57 Z1239 57),(R u101 Z2322 101),Z3258⟩,⟨Z567,Z1533,Z2462,Z3473⟩,⟨Z900,Z1785,(R u114 Z2797 114),Z3707⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3924,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1129,(R (R Z2141 u44 44) u58 58),(R u124 (R (R Z3101 u92 92) u122 122) 124)⟩,⟨⟨(R Z480 u14 14),Z4150,(R Z480 u14 14),(R Z480 u14 14)⟩,(R (R Z1310 u28 28) u58 58),(R u78 Z2362 78),(R u124 Z3302 124)⟩,⟨(R u79 (R u78 Z645 78) 79),Z1558,(R u114 Z2586 114),Z3521⟩,⟨Z943,(R u37 Z1907 37),Z2839,Z3752⟩⟩,⟨⟨⟨Z184,Z4030,Z184,Z184⟩,Z1182,(R (R Z2195 u44 44) u59 59),Z3158⟩,⟨(R u78 Z503 78),Z1381,Z2388,Z3327⟩,⟨(R u79 Z773 79),(R u79 Z1589 79),Z2636,Z3579⟩,⟨Z980,(R u37 Z1959 37),Z2872,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3854,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1037 u92 92),(R Z2034 u36 36),(R u57 Z2927 57)⟩,⟨⟨Z382,Z4069,Z382,Z382⟩,Z1219,Z2262,(R (R Z3234 u59 59) u64 64)⟩,⟨Z546,Z1501,(R u79 Z2427 79),Z3428⟩,⟨(R u79 Z813 79),(R Z1657 u92 92),(R u124 Z2691 124),Z3641⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3886,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1080 21),(R u57 Z2080 57),(R u124 (R u121 Z3028 121) 124)⟩,⟨⟨(R u65 Z447 65),Z4120,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u57 Z1251 57),Z2332,Z3262⟩,⟨(R (R Z589 u28 28) u44 44),Z1539,Z2482,Z3495⟩,⟨Z921,Z1811,Z2806,Z3713⟩⟩,⟨⟨⟨Z147,Z3930,Z147,Z147⟩,(R u21 Z1143 21),Z2154,(R u57 Z3106 57)⟩,⟨⟨Z488,Z4164,Z488,Z488⟩,Z1319,(R u78 Z2368 78),(R u124 Z3307 124)⟩,⟨(R u78 Z651 78),Z1571,(R (R u114 Z2592 114) u122 122),Z3546⟩,⟨Z953,(R u37 Z1913 37),Z2849,Z3759⟩⟩,⟨⟨⟨(R (R Z271 u5 5) u14 14),(R (R Z4038 u36 36) u100 100),(R (R Z271 u5 5) u14 14),(R (R Z271 u5 5) u14 14)⟩,Z1191,Z2203,(R (R Z3181 u58 58) u64 64)⟩,⟨Z515,(R Z1391 u92 92),(R Z2404 u15 15),Z3334⟩,⟨Z777,(R u79 Z1596 79),Z2643,Z3608⟩,⟨(R Z985 u81 81),(R u37 Z1972 37),(R Z2883 u64 64),Z3795⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3823,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z993,(R u101 Z1995 101),Z2894⟩,⟨⟨(R Z296 u69 69),Z4050,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1199,Z2218,Z3198⟩,⟨Z528,Z1470,(R u79 Z2412 79),Z3351⟩,⟨(R (R Z798 u14 14) u15 15),Z1606,Z2654,Z3615⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3874,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1044 21),Z2052,(R u121 Z2937 121)⟩,⟨⟨Z403,Z4078,Z403,Z403⟩,Z1224,(R u37 Z2278 37),Z3241⟩,⟨Z554,Z1515,Z2439,Z3436⟩,⟨(R u78 Z818 78),Z1756,(R (R Z2778 u50 50) u53 53),Z3663⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3907,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1106 85),(R u121 Z2106 121),(R u121 Z3039 121)⟩,⟨⟨Z462,Z4129,Z462,Z462⟩,(R u121 Z1277 121),Z2346,Z3294⟩,⟨Z604,Z1544,Z2487,Z3509⟩,⟨Z926,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2815,Z3721⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3939,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u85 Z1159 85),(R Z2168 u122 122),(R u121 Z3132 121)⟩,⟨(R u78 Z496 78),(R (R Z1340 u92 92) u122 122),(R u78 Z2374 78),Z3318⟩,⟨(R u78 Z722 78),(R u79 Z1582 79),Z2604,Z3569⟩,⟨(R Z962 u17 17),(R u101 Z1937 101),(R Z2856 u117 117),Z3764⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3828,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R Z1010 u28 28),(R u101 Z2000 101),Z2908⟩,⟨⟨(R u79 Z334 79),Z4056,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1205,Z2222,(R Z3207 u122 122)⟩,⟨(R Z538 u15 15),(R u85 Z1484 85),(R u79 Z2417 79),Z3384⟩,⟨(R u79 (R u78 Z806 78) 79),(R (R Z1631 u28 28) u64 64),(R u114 Z2677 114),Z3619⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3879,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1060 85),(R Z2062 u100 100),(R u121 Z2941 121)⟩,⟨⟨(R u1 Z421 1),(R (R Z4107 u36 36) u100 100),(R u1 Z421 1),(R u1 Z421 1)⟩,Z1230,(R u101 Z2316 101),Z3247⟩,⟨Z558,(R u78 Z1529 78),(R (R Z2458 u44 44) u64 64),Z3443⟩,⟨Z883,Z1765,Z2793,Z3670⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3914,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1111 85),Z2135,(R u124 Z3095 124)⟩,⟨⟨Z474,Z4137,Z474,Z474⟩,Z1294,Z2356,Z3298⟩,⟨(R Z617 u92 92),Z1553,(R u114 Z2579 114),Z3515⟩,⟨(R Z930 u81 81),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R Z2832 u53 53),Z3746⟩⟩,⟨⟨⟨Z178,Z4023,Z178,Z178⟩,(R u85 Z1170 85),(R (R Z2191 u44 44) u59 59),(R u121 Z3144 121)⟩,⟨Z500,(R (R Z1365 u28 28) u59 59),Z2383,Z3323⟩,⟨(R u79 Z758 79),Z1586,(R Z2618 u59 59),Z3575⟩,⟨Z970,(R u101 Z1941 101),Z2863,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3833,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1015 u28 28),Z2025,(R u57 Z2924 57)⟩,⟨⟨(R Z349 u69 69),Z4064,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1216,Z2256,Z3227⟩,⟨(R u79 Z543 79),(R u85 Z1493 85),(R u79 Z2424 79),Z3417⟩,⟨(R u79 Z810 79),(R Z1654 u92 92),(R u124 (R u114 Z2684 114) 124),Z3635⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3883,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1076,(R u57 Z2070 57),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u65 Z441 65),Z4114,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u57 Z1242 57),Z2325,Z3259⟩,⟨Z570,(R u78 Z1536 78),Z2467,Z3475⟩,⟨(R (R Z906 u17 17) u50 50),(R (R Z1788 u33 33) u36 36),(R u114 Z2798 114),Z3708⟩⟩,⟨⟨⟨Z139,Z3925,Z139,Z139⟩,(R u21 Z1131 21),(R (R Z2143 u44 44) u58 58),(R u124 (R (R Z3102 u92 92) u122 122) 124)⟩,⟨⟨(R Z481 u14 14),Z4152,(R Z481 u14 14),(R Z481 u14 14)⟩,(R (R Z1311 u28 28) u58 58),(R u78 Z2365 78),(R u124 Z3303 124)⟩,⟨(R u79 (R u78 Z647 78) 79),Z1560,(R (R u114 Z2588 114) u122 122),Z3522⟩,⟨Z944,(R u37 Z1908 37),Z2840,Z3756⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4033,(R Z189 u100 100),(R Z189 u100 100)⟩,Z1187,Z2198,Z3178⟩,⟨(R u78 Z504 78),(R Z1388 u92 92),Z2390,Z3328⟩,⟨(R u79 Z774 79),(R u79 Z1591 79),Z2639,Z3591⟩,⟨Z981,(R u37 Z1960 37),Z2878,Z3791⟩⟩⟩,⟨⟨⟨⟨Z61,Z3861,Z61,Z61⟩,Z1038,Z2045,(R u57 Z2928 57)⟩,⟨⟨Z389,Z4070,Z389,Z389⟩,Z1220,(R u124 Z2265 124),(R (R Z3236 u59 59) u64 64)⟩,⟨Z547,Z1504,(R u79 Z2428 79),Z3430⟩,⟨(R u78 Z814 78),(R Z1658 u92 92),Z2753,Z3645⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3895,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1081 21),(R u121 Z2093 121),(R u124 (R u121 Z3029 121) 124)⟩,⟨⟨(R u65 Z449 65),Z4122,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u121 Z1265 121),Z2335,Z3263⟩,⟨(R (R Z590 u28 28) u44 44),(R u78 Z1540 78),Z2483,Z3501⟩,⟨(R u114 Z922 114),(R (R Z1813 u97 97) u100 100),Z2811,Z3715⟩⟩,⟨⟨⟨Z149,Z3931,Z149,Z149⟩,(R u21 Z1144 21),Z2158,(R u57 Z3111 57)⟩,⟨⟨Z489,Z4167,Z489,Z489⟩,(R (R Z1336 u92 92) u122 122),(R u78 Z2370 78),(R u124 Z3308 124)⟩,⟨(R u78 Z718 78),(R Z1574 u15 15),(R (R u114 Z2593 114) u122 122),Z3563⟩,⟨Z954,(R u101 Z1932 101),Z2850,Z3760⟩⟩,⟨⟨⟨(R u78 Z284 78),Z4039,(R u78 Z284 78),(R u78 Z284 78)⟩,Z1193,Z2205,(R (R Z3184 u58 58) u64 64)⟩,⟨Z516,(R Z1392 u92 92),(R Z2406 u15 15),Z3337⟩,⟨Z794,Z1597,Z2644,Z3610⟩,⟨(R Z988 u81 81),(R u101 Z1985 101),(R Z2884 u64 64),Z3810⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3824,(R u65 Z19 65),(R u65 Z19 65)⟩,Z995,(R u101 Z1996 101),Z2900⟩,⟨⟨(R (R Z324 u5 5) u15 15),(R (R Z4053 u36 36) u100 100),(R (R Z324 u5 5) u15 15),(R (R Z324 u5 5) u15 15)⟩,Z1200,Z2219,Z3199⟩,⟨Z532,(R u85 Z1475 85),Z2413,Z3352⟩,⟨(R (R Z801 u14 14) u15 15),Z1609,(R (R Z2669 u50 50) u60 60),Z3616⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3875,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1046 21),Z2053,(R u121 Z2938 121)⟩,⟨⟨Z404,(R (R Z4103 u36 36) u100 100),Z404,Z404⟩,Z1225,(R u37 Z2287 37),Z3242⟩,⟨(R u79 Z555 79),Z1518,Z2444,Z3437⟩,⟨(R u78 Z819 78),(R u114 Z1757 114),(R u114 Z2790 114),Z3665⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3908,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1107 85),(R u121 Z2109 121),(R u121 Z3040 121)⟩,⟨⟨Z463,Z4131,Z463,Z463⟩,(R u121 Z1280 121),(R Z2351 u14 14),(R u124 Z3295 124)⟩,⟨(R Z612 u92 92),(R u78 Z1545 78),Z2488,Z3510⟩,⟨(R u114 Z927 114),(R u101 Z1889 101),Z2823,Z3722⟩⟩,⟨⟨⟨Z172,Z4017,Z172,Z172⟩,(R u85 Z1166 85),(R Z2169 u122 122),(R u121 Z3137 121)⟩,⟨(R u78 Z497 78),Z1341,(R u78 Z2375 78),Z3319⟩,⟨(R u78 Z723 78),Z1583,Z2613,Z3570⟩,⟨Z967,(R u101 Z1938 101),(R Z2858 u117 117),Z3767⟩⟩⟩,⟨⟨⟨⟨Z35,Z3829,Z35,Z35⟩,(R Z1011 u28 28),Z2009,Z2910⟩,⟨⟨(R u79 Z335 79),Z4058,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1213,Z2250,(R Z3209 u122 122)⟩,⟨(R u79 Z539 79),(R u85 Z1487 85),(R u79 Z2418 79),Z3401⟩,⟨(R u79 (R u78 Z807 78) 79),(R (R Z1632 u28 28) u64 64),(R u124 Z2678 124),Z3620⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3880,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1062 85),(R Z2063 u100 100),(R u121 Z2942 121)⟩,⟨⟨Z429,(R (R Z4110 u36 36) u100 100),Z429,Z429⟩,Z1231,(R u101 Z2317 101),Z3251⟩,⟨Z565,Z1530,(R (R Z2460 u44 44) u64 64),Z3470⟩,⟨Z894,Z1782,Z2794,Z3689⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3917,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1112 85),(R (R Z2138 u44 44) u58 58),(R u124 (R Z3099 u122 122) 124)⟩,⟨⟨Z475,Z4139,Z475,Z475⟩,Z1296,(R u78 Z2359 78),Z3300⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z1554,(R u114 Z2580 114),Z3517⟩,⟨Z936,Z1905,Z2837,Z3747⟩⟩,⟨⟨⟨Z179,Z4024,Z179,Z179⟩,(R u85 Z1171 85),(R (R Z2193 u44 44) u59 59),(R u121 Z3150 121)⟩,⟨Z501,(R (R Z1366 u28 28) u59 59),Z2385,Z3325⟩,⟨(R u79 Z771 79),(R u79 Z1587 79),(R Z2619 u59 59),Z3577⟩,⟨Z971,Z1957,Z2869,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3835,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1016,Z2031,(R u57 Z2925 57)⟩,⟨⟨Z371,(R (R Z4067 u36 36) u100 100),Z371,Z371⟩,Z1217,(R u124 Z2259 124),(R (R Z3232 u59 59) u64 64)⟩,⟨(R u79 Z544 79),Z1496,Z2425,Z3424⟩,⟨(R u79 Z811 79),(R Z1655 u92 92),(R u114 Z2686 114),Z3637⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3884,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1077 21),(R u57 Z2074 57),(R u124 (R u121 Z3026 121) 124)⟩,⟨⟨(R u65 Z443 65),Z4115,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u57 Z1245 57),Z2329,Z3260⟩,⟨Z576,Z1537,Z2474,Z3488⟩,⟨(R (R Z908 u17 17) u50 50),Z1808,Z2799,Z3710⟩⟩,⟨⟨⟨Z141,(R (R Z3928 u36 36) u100 100),Z141,Z141⟩,(R u21 Z1133 21),Z2145,(R u124 (R (R Z3104 u92 92) u122 122) 124)⟩,⟨⟨(R Z484 u14 14),Z4153,(R Z484 u14 14),(R Z484 u14 14)⟩,(R (R Z1312 u28 28) u58 58),Z2366,Z3304⟩,⟨(R u79 (R u78 Z648 78) 79),Z1562,(R (R u114 Z2589 114) u122 122),Z3524⟩,⟨Z945,(R u37 Z1910 37),Z2841,Z3757⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4034,(R Z190 u100 100),(R Z190 u100 100)⟩,Z1189,Z2200,(R (R Z3179 u58 58) u64 64)⟩,⟨Z505,(R Z1389 u92 92),Z2394,Z3331⟩,⟨(R u79 Z775 79),Z1592,Z2641,Z3598⟩,⟨Z982,(R u37 Z1961 37),(R Z2880 u64 64),Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3866,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1039 u92 92),Z2046,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z400,Z4072,Z400,Z400⟩,Z1221,(R u124 Z2268 124),(R Z3237 u59 59)⟩,⟨Z548,Z1507,Z2429,Z3432⟩,⟨(R u78 Z815 78),Z1712,Z2767,Z3649⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3900,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1083 21),(R u121 Z2096 121),(R u121 Z3036 121)⟩,⟨⟨(R u65 Z450 65),Z4123,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u121 Z1268 121),Z2340,(R u124 Z3291 124)⟩,⟨(R (R Z591 u28 28) u44 44),Z1541,Z2484,Z3505⟩,⟨Z923,(R (R Z1814 u97 97) u100 100),Z2812,Z3716⟩⟩,⟨⟨⟨Z155,Z3933,Z155,Z155⟩,(R u85 Z1156 85),(R Z2164 u122 122),(R u57 Z3112 57)⟩,⟨(R u78 Z491 78),(R (R Z1337 u92 92) u122 122),(R u78 Z2371 78),(R u124 Z3309 124)⟩,⟨(R u78 Z719 78),(R Z1577 u15 15),Z2594,Z3564⟩,⟨Z956,(R u101 Z1934 101),Z2851,Z3761⟩⟩,⟨⟨⟨Z285,Z4041,Z285,Z285⟩,Z1195,Z2211,Z3186⟩,⟨Z520,Z1393,(R Z2408 u15 15),Z3339⟩,⟨Z795,(R u79 Z1598 79),Z2645,Z3612⟩,⟨Z989,(R u101 Z1986 101),(R Z2885 u64 64),Z3816⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
