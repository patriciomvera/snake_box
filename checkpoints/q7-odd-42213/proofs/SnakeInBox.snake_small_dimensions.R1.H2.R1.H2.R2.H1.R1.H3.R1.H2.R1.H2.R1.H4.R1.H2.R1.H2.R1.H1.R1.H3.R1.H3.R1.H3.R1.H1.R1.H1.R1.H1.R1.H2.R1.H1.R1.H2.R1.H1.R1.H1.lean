import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2720984 : Store4 := (node (node (node (node (node (lf 155655) (lf 3288702993) (lf 121510733455517) (lf 3227941)) (node (lf 26939175854089) (lf 69823216705567) (lf 1153045214564843680) (lf 3391845)) (node (lf 720660063086346376) (lf 1044949476249747652) (lf 13429788191944442740780) (lf 109961766567966)) (node (lf 725166411895472272) (lf 6107603027) (lf 17114816731) (lf 725166411895472272))) (node (node (lf 13221568645) (lf 99517816152213) (lf 69825498701911) (lf 3350935)) (node (lf 46732801122323) (lf 11953940561512800755716) (lf 1062977070778040516) (lf 3391859)) (node (lf 837756402579759250) (lf 100344827939109294114897932) (lf 140203773255855) (lf 2080894)) (node (lf 11745419399) (lf 1531274456545656852) (lf 2089087) (lf 11745419399))) (node (node (lf 13355835527) (lf 991257) (lf 123710025195679) (lf 3293515)) (node (lf 99516071190661) (lf 56630687899719) (lf 9076843046387410583718) (lf 3441021)) (node (lf 8117288054694580748428) (lf 7449862223) (lf 2056439) (lf 139653010145376)) (node (lf 12483674284) (lf 1108007568553951430) (lf 141304359002337) (lf 12483674284))) (node (node (lf 10268778629) (lf 68723570810909) (lf 53332689952801) (lf 3539287)) (node (lf 5838725143) (lf 1035945575865450695) (lf 15638257893) (lf 126454038577176)) (node (lf 53328528793629) (lf 53331750395977) (lf 16577781975) (lf 53328528793629)) (node (lf 3288719399) (lf 51133398294557) (lf 3449251) (lf 3288719399)))) (node (node (node (lf 1204359) (lf 1466419) (lf 139103322218701) (lf 3195179)) (node (lf 7674638247921714299016) (lf 140200551768223) (lf 194620404039779) (lf 3359079)) (node (lf 87971199107208) (lf 1044949476249747592) (lf 138554371571884) (lf 126454441230366)) (node (lf 12148121765) (lf 14430150867) (lf 1711436586065690716) (lf 12148121765))) (node (node (lf 7231862348606289805445) (lf 99517749035156) (lf 69825498701855) (lf 3293509)) (node (lf 46732801187861) (lf 125908377215173) (lf 1062977070777794724) (lf 3375481)) (node (lf 18143888236565) (lf 14027432077) (lf 139654017433774) (lf 125357748158536)) (node (lf 126455515504774) (lf 117112082825364) (lf 1720444884026638398) (lf 126455515504774))) (node (node (lf 7305658333200028598407) (lf 12819341499) (lf 140202833862863) (lf 3490127)) (node (lf 117108525670533) (lf 12027664488512367419398) (lf 7047274597) (lf 3359103)) (node (lf 52231030431771) (lf 14966989007) (lf 2056419) (lf 139653278580836)) (node (lf 4094009381) (lf 1108007568553853078) (lf 141304291885280) (lf 4094009381))) (node (node (lf 13490069641) (lf 139100906021045) (lf 1585320401457250336) (lf 3277149)) (node (lf 87421443301511) (lf 1646665) (lf 136904835899593) (lf 86871887822876)) (node (lf 53328528777233) (lf 6510223433) (lf 140754200477928) (lf 53328528777233)) (node (lf 7449600047) (lf 53332555767837) (lf 3211529) (lf 7449600047)))) (node (node (node (lf 2483101701) (lf 12550840499) (lf 139103053717661) (lf 3178801)) (node (lf 10403094675) (lf 46734412161093) (lf 59930162274341) (lf 3506535)) (node (lf 50029859676187) (lf 1794253) (lf 7449927727) (lf 1638472)) (node (lf 99517413499013) (lf 14430134419) (lf 1711436585126035516) (lf 99517413499013))) (node (node (lf 2617368583) (lf 516119) (lf 69825364418639) (lf 3408201)) (node (lf 99516071190675) (lf 117111747289221) (lf 13208364209916567371846) (lf 3473785)) (node (lf 51129505521685) (lf 15906480269) (lf 1657385142991847472) (lf 117661971955796)) (node (lf 127555161342116) (lf 52232641470535) (lf 141304358887615) (lf 127555161342116))) (node (node (lf 40133852209157) (lf 16845856923) (lf 140202699579599) (lf 3473749)) (node (lf 7822230220957683957892) (lf 127007486189767) (lf 7047274569) (lf 3473791)) (node (lf 88521357615255) (lf 13893165199) (lf 1859763) (lf 138555109113976)) (node (lf 12685025453) (lf 104576584825608357357961242) (lf 3187075) (lf 12685025453))) (node (node (lf 918828892453707908) (lf 139100905971869) (lf 141302345490593) (lf 3408225)) (node (lf 118208171532423) (lf 12101532526851584983048) (lf 1941613) (lf 116558702215196)) (node (lf 123705863954589) (lf 123709085573321) (lf 2056315) (lf 123705863954589)) (node (lf 16040468655) (lf 68725718556749) (lf 3293467) (lf 16040468655)))) (node (node (node (lf 4630814725) (lf 33538661834773) (lf 53332690034775) (lf 3522871)) (node (lf 1220629) (lf 55530236715013) (lf 13134568226422339960868) (lf 3408241)) (node (lf 102815008792731) (lf 6241787981) (lf 69826438291503) (lf 1867876)) (node (lf 1368103) (lf 1531274456545771588) (lf 1153060609606910172) (lf 1368103))) (node (node (lf 11208302727) (lf 4228177943) (lf 105785658228184424664121374) (lf 3162443)) (node (lf 117110136283283) (lf 1026937276964839556) (lf 128108608413863) (lf 3219847)) (node (lf 103914654638235) (lf 7449747535) (lf 1007667) (lf 136353804124246)) (node (lf 163831125229612) (lf 1540278906820018198) (lf 9445881521099197104318) (lf 163831125229612))) (node (node (lf 10268778631) (lf 68723570860085) (lf 9371954918371161129118) (lf 3408215)) (node (lf 5838675991) (lf 127007083520135) (lf 66527500738633) (lf 1179664)) (node (lf 8191210140627843104910) (lf 1712209) (lf 16712130791) (lf 8191210140627843104910)) (node (lf 12684992653) (lf 53332555817045) (lf 3293443) (lf 12684992653))) (node (node (lf 96217938927759) (lf 1135011022429847708) (lf 141302345375905) (lf 3514795)) (node (lf 18143619768341) (lf 128106595147973) (lf 8389501005) (lf 138548935098396)) (node (lf 88521223381137) (lf 941365585509941392) (lf 8523833435) (lf 88521223381137)) (node (lf 12819226767) (lf 105181121517887267174711324) (lf 3490079) (lf 12819226767))))) (node (node (node (node (lf 141838207991812) (lf 1369121227842879504) (lf 123709890928845) (lf 3309861)) (node (lf 26939175837705) (lf 8523341871) (lf 1153045214430625952) (lf 3424613)) (node (lf 720660063086346376) (lf 936859236700815496) (lf 139104127590605) (lf 116558836432926)) (node (lf 1351717) (lf 5704933395) (lf 17114816699) (lf 1351717))) (node (node (lf 11074117765) (lf 103915996881045) (lf 53332690001951) (lf 3547567)) (node (lf 46731190542357) (lf 11953940565911115702276) (lf 1062977070778040484) (lf 3424627)) (node (lf 981886983818403986) (lf 14027432133) (lf 139654017630414) (lf 116561655005256)) (node (lf 15503581351) (lf 121510330671253) (lf 1720444884832075870) (lf 15503581351))) (node (node (lf 11208417415) (lf 1531963) (lf 123710025162959) (lf 3342667)) (node (lf 117108257235077) (lf 47833655336967) (lf 9076870068535266164902) (lf 3473789)) (node (lf 8117414157133615939732) (lf 7449731087) (lf 2023651) (lf 126459138850916)) (node (lf 3288703013) (lf 999917328870719638) (lf 141304358969569) (lf 3288703013))) (node (node (lf 110511187370117) (lf 68723570745373) (lf 1585320401457348688) (lf 3391835)) (node (lf 5838659591) (lf 963883583378350214) (lf 136904835915977) (lf 136349643374616)) (node (lf 53328528793625) (lf 5436448841) (lf 2039929) (lf 53328528793625)) (node (lf 4228259887) (lf 68725718605853) (lf 3482023) (lf 4228259887)))) (node (node (node (lf 9798992004) (lf 434227) (lf 139103322218653) (lf 3244331)) (node (lf 7674638256168252850312) (lf 105015844126878) (lf 15504023779) (lf 3408231)) (node (lf 87971199090824) (lf 1044949476249731208) (lf 1957999) (lf 138549069316126)) (node (lf 12148056197) (lf 14698586323) (lf 1711436586065690684) (lf 12148056197))) (node (node (lf 1105927) (lf 846776247694688404) (lf 69825364451415) (lf 3227975)) (node (lf 46732801122309) (lf 117111478853765) (lf 1892455) (lf 3408249)) (node (lf 33537051025429) (lf 14832738501) (lf 7449976913) (lf 126457259802696)) (node (lf 15637733541) (lf 990909030104334484) (lf 141304358985967) (lf 15637733541))) (node (node (lf 1122313) (lf 12685107355) (lf 140202833862815) (lf 3375445)) (node (lf 117110136348821) (lf 12027736546106405347334) (lf 66527500755045) (lf 3383707)) (node (lf 86441664369572614550798358) (lf 16040730831) (lf 2056403) (lf 136354877866086)) (node (lf 7315234853) (lf 9076798001593970114710) (lf 141304291852512) (lf 7315234853))) (node (node (lf 13490135177) (lf 139100906021021) (lf 1585320401323032608) (lf 3211615)) (node (lf 118208171548823) (lf 44535120453701) (lf 16712016101) (lf 98966515908636)) (node (lf 53328528744465) (lf 53331750363153) (lf 17181909238) (lf 53328528744465)) (node (lf 11879702695) (lf 68725987057741) (lf 3178773) (lf 11879702695)))) (node (node (node (lf 4630585349) (lf 12148170899) (lf 9298167940976811278492) (lf 3211569)) (node (lf 10403111059) (lf 55530505183301) (lf 13134568226422340206660) (lf 3309933)) (node (lf 10404224882845128286226) (lf 1794255) (lf 8523735119) (lf 1736788)) (node (lf 125906229502117) (lf 981902380739747986) (lf 141304224653501) (lf 125906229502117))) (node (node (lf 4764917767) (lf 319511) (lf 52232641437727) (lf 3424585)) (node (lf 117108257235091) (lf 125908377182341) (lf 13208364209916567371814) (lf 3506553)) (node (lf 51131384602653) (lf 1695823) (lf 1657384043480219696) (lf 126458065109076)) (node (lf 127554490237064) (lf 52232641372183) (lf 9445881521099734106334) (lf 127554490237064))) (node (node (lf 40133852274697) (lf 9224227824150620029082) (lf 122609976598687) (lf 3490133)) (node (lf 1237015) (lf 113812943986823) (lf 66527500755017) (lf 3506559)) (node (lf 105014166282391) (lf 16040845519) (lf 1728691) (lf 139654620758136)) (node (lf 15906250925) (lf 14967087323) (lf 3195139) (lf 15906250925))) (node (node (lf 25840603766799) (lf 139100905906333) (lf 141302345474257) (lf 3440993)) (node (lf 711652314142883974) (lf 12101532530700077023240) (lf 8389501029) (lf 123155772080156)) (node (lf 88521357598865) (lf 123709085556937) (lf 8523849851) (lf 88521357598865)) (node (lf 12819226791) (lf 51132995575837) (lf 3326235) (lf 12819226791)))) (node (node (node (lf 9463472261) (lf 29140480991253) (lf 69825498701915) (lf 3391803)) (node (lf 15944596496403) (lf 55531042086981) (lf 130307766132933) (lf 3457393)) (node (lf 120407194837147) (lf 6241755205) (lf 140203773452495) (lf 1884262)) (node (lf 6912598055) (lf 1531274456545771540) (lf 1153060609606910140) (lf 6912598055))) (node (node (lf 13355786375) (lf 1396149972701069334) (lf 105785658223678075989245982) (lf 3195211)) (node (lf 86321931657349) (lf 1630279) (lf 9076870068535266394310) (lf 3375485)) (node (lf 103914386186381) (lf 6375989319) (lf 811091) (lf 125359358771296)) (node (lf 1433773) (lf 1540282755446259734) (lf 9445881518900173848766) (lf 1433773))) (node (node (lf 110511187370119) (lf 68723570860061) (lf 9371950412022486253726) (lf 3424599)) (node (lf 2080563219) (lf 127008023109831) (lf 8121032777) (lf 1245208)) (node (lf 8191210140627843072142) (lf 53331750412361) (lf 16712130775) (lf 8191210140627843072142)) (node (lf 15906349229) (lf 68725987057755) (lf 3326211) (lf 15906349229))) (node (node (lf 96217938911367) (lf 1135011022027194524) (lf 1153045214564942032) (lf 3228003)) (node (lf 10330320810210796666888) (lf 128107132035271) (lf 8389500973) (lf 139648446742556)) (node (lf 123705863938201) (lf 1008921229322190992) (lf 8523833403) (lf 123705863938201)) (node (lf 16040583343) (lf 123709890978005) (lf 3522847) (lf 16040583343))))) (node (node (node (node (lf 1106053) (lf 11879702673) (lf 139103322218709) (lf 3326247)) (node (lf 114910844690577) (lf 8523341855) (lf 1859683) (lf 3457381)) (node (lf 87971199107220) (lf 8560226109437932765320) (lf 139104127590573) (lf 123155906297886)) (node (lf 55528894275589) (lf 6107619411) (lf 2072701) (lf 55528894275589))) (node (node (lf 13221666949) (lf 103366241173668) (lf 69825498701903) (lf 3178821)) (node (lf 46730922074117) (lf 117111747322053) (lf 1044961022799544484) (lf 3506547)) (node (lf 981886983952621714) (lf 14832771277) (lf 139654017630382) (lf 117661166649416)) (node (lf 15503515783) (lf 120960574963908) (lf 1720444884832075838) (lf 15503515783))) (node (node (lf 13355901063) (lf 4228358203) (lf 140202833862871) (lf 3490125)) (node (lf 117110136316053) (lf 56630687948871) (lf 9076870067985174806694) (lf 3506557)) (node (lf 8117414157133615890572) (lf 100949364644900102929432590) (lf 2023635) (lf 136354743648356)) (node (lf 4094042157) (lf 1108007568553951382) (lf 141304224751841) (lf 4094042157))) (node (node (lf 13490004101) (lf 11658617006051033448476) (lf 1585320401457348640) (lf 3440987)) (node (lf 87421443301523) (lf 1035941177416278150) (lf 16712016103) (lf 138548666662936)) (node (lf 53328528793617) (lf 6510223437) (lf 25233924200) (lf 53328528793617)) (node (lf 7449485359) (lf 53332555767885) (lf 3547567) (lf 7449485359)))) (node (node (node (lf 1089541) (lf 483379) (lf 139103053717709) (lf 3309867)) (node (lf 1812111379) (lf 139650796044462) (lf 15436906723) (lf 3424615)) (node (lf 1269787) (lf 181425459019852) (lf 8523735143) (lf 1474612)) (node (lf 15369412773) (lf 14295916691) (lf 1711436586065559612) (lf 15369412773))) (node (node (lf 2617319431) (lf 103366241058964) (lf 52232909938719) (lf 3342663)) (node (lf 83417800140907063963435012) (lf 125907571875973) (lf 57731273482279) (lf 3424633)) (node (lf 51131384569883) (lf 15906480325) (lf 1657385143260479568) (lf 138551887888456)) (node (lf 15637717129) (lf 120960574849172) (lf 141304358985951) (lf 15637717129))) (node (node (lf 40133852209159) (lf 12819325083) (lf 140202699612375) (lf 3391829)) (node (lf 117110136283269) (lf 12027736550504854511622) (lf 57731273498697) (lf 3408255)) (node (lf 86441664369572614550765582) (lf 14966972615) (lf 2056371) (lf 138553901154406)) (node (lf 7315365933) (lf 6376104027) (lf 141304157634784) (lf 7315365933))) (node (node (lf 86321394720901) (lf 103915996946589) (lf 123710025212065) (lf 3318163)) (node (lf 118207768879239) (lf 12101532530700077023300) (lf 15638241481) (lf 1277980)) (node (lf 10625473221738958618640) (lf 5436416017) (lf 16712122600) (lf 10625473221738958618640)) (node (lf 12819243183) (lf 53332555702301) (lf 3227925) (lf 12819243183)))) (node (node (node (lf 2483200005) (lf 102266662445202) (lf 9298154428528259072156) (lf 3375413)) (node (lf 12013756563) (lf 55531042054213) (lf 13134568226422340206628) (lf 3285391)) (node (lf 10404369013426366930962) (lf 14631420108) (lf 8523735087) (lf 1753174)) (node (lf 125906229436549) (lf 1744981) (lf 141304224522429) (lf 125906229436549))) (node (node (lf 4765048839) (lf 4228276263) (lf 69825364418591) (lf 3457353)) (node (lf 99516339626131) (lf 954875284611965060) (lf 13208337187768711561254) (lf 3539321)) (node (lf 85837127663781805736280084) (lf 5436465223) (lf 1007715) (lf 136353669906516)) (node (lf 127555161342088) (lf 1540282755446358086) (lf 9445881521099734106302) (lf 127555161342088))) (node (node (lf 9739988966106397196292) (lf 1548349) (lf 140202699579551) (lf 3539285)) (node (lf 47830433718291) (lf 127008023060679) (lf 8121032805) (lf 3539327)) (node (lf 8191075032088930599054) (lf 16040714383) (lf 1126035161941164210) (lf 139654889193596)) (node (lf 12684992677) (lf 9224371956933029675162) (lf 3227907) (lf 12684992677))) (node (node (lf 43432789811215) (lf 851282596235411612) (lf 123709890896033) (lf 3473761)) (node (lf 963857191810515078) (lf 12101532530700077006856) (lf 7315693645) (lf 125354795368476)) (node (lf 123705863954585) (lf 123709085524113) (lf 8389615707) (lf 123705863954585)) (node (lf 11745419407) (lf 68725718556701) (lf 3522845) (lf 11745419407)))) (node (node (node (lf 10000343173) (lf 4094074901) (lf 53332690034719) (lf 3178813)) (node (lf 46730922074131) (lf 55531042021381) (lf 128108474179749) (lf 3482023)) (node (lf 120407194820755) (lf 7315497029) (lf 140203773452463) (lf 2031736)) (node (lf 6912532487) (lf 1531270608053633044) (lf 1153060609606779068) (lf 6912532487))) (node (node (lf 10134610055) (lf 434201) (lf 123710025195735) (lf 3244363)) (node (lf 99516339658901) (lf 47834058006599) (lf 9076870068535266394278) (lf 3391869)) (node (lf 103914654638229) (lf 7449731143) (lf 811059) (lf 126458870415456)) (node (lf 1532077) (lf 12617996332616565440534) (lf 9408965512754617893054) (lf 1532077))) (node (node (lf 13490004103) (lf 33538661785629) (lf 1843297) (lf 3473751)) (node (lf 5838659603) (lf 127007486173319) (lf 136904835916005) (lf 123155503644696)) (node (lf 1318945) (lf 5436465225) (lf 17114783975) (lf 1318945)) (node (lf 15906218125) (lf 53332555816989) (lf 3350935) (lf 15906218125))) (node (node (lf 113811198828687) (lf 1564735) (lf 1013431976714698912) (lf 3342691)) (node (lf 88520954929301) (lf 114912455614601) (lf 68726792429645) (lf 98966650126366)) (node (lf 123705863938193) (lf 1728595) (lf 17114833147) (lf 123705863938193)) (node (lf 16040452239) (lf 139103322218715) (lf 3326241) (lf 16040452239))))) (node (node (node (node (lf 1204357) (lf 97318457409680) (lf 123709890928797) (lf 3162411)) (node (lf 6493974569610265067656) (lf 140200551866527) (lf 6913040483) (lf 3506533)) (node (lf 84122707067016) (lf 1044945627757707400) (lf 130307430383788) (lf 125354929586206)) (node (lf 1315079681447600132) (lf 5839151123) (lf 68727732019293) (lf 1315079681447600132))) (node (node (lf 13221798021) (lf 103366241173652) (lf 53332689936415) (lf 3227973)) (node (lf 46731190509573) (lf 125907840344261) (lf 1062975421309026468) (lf 3252619)) (node (lf 1286173) (lf 15906513101) (lf 131407076245678) (lf 123158724870216)) (node (lf 127005338427527) (lf 120960574963860) (lf 1720444884831944766) (lf 127005338427527))) (node (node (lf 13356032135) (lf 94905178124558541550665754) (lf 123710025162911) (lf 3359055)) (node (lf 99516339626117) (lf 56630687883271) (lf 1908841) (lf 3539325)) (node (lf 1302559) (lf 14027448519) (lf 2023603) (lf 138553766936676)) (node (lf 7315267629) (lf 1108003719927611542) (lf 141304291885304) (lf 7315267629))) (node (node (lf 10268844169) (lf 103916399665309) (lf 12986944728738600452128) (lf 3490139)) (node (lf 118207768879251) (lf 1035945575865442438) (lf 15638257865) (lf 139648178307096)) (node (lf 53328528777241) (lf 5436448785) (lf 140754200477928) (lf 53328528777241)) (node (lf 7449468967) (lf 68725987057749) (lf 3383707) (lf 7449468967)))) (node (node (node (lf 1409359877) (lf 417811) (lf 121510330736797) (lf 3326251)) (node (lf 10134659219) (lf 1613893) (lf 1876069) (lf 3457383)) (node (lf 32437673631771) (lf 1695949) (lf 7449927759) (lf 116560312827956)) (node (lf 15369281669) (lf 14698602707) (lf 14020088513050138345532) (lf 15369281669))) (node (node (lf 4764803079) (lf 516135) (lf 69825364451359) (lf 3375433)) (node (lf 86321931657363) (lf 125908377247941) (lf 61029808365639) (lf 3449251)) (node (lf 33537319477269) (lf 15906611405) (lf 1657385143260479536) (lf 139651399532616)) (node (lf 96768164659336) (lf 1761367) (lf 141304358887647) (lf 96768164659336))) (node (node (lf 40133315338245) (lf 12550824091) (lf 140202699612319) (lf 3424597)) (node (lf 6641530511650192507012) (lf 118211393167559) (lf 8121032807) (lf 3441023)) (node (lf 86441664369572064459407374) (lf 16040714439) (lf 1859795) (lf 139653412798566)) (node (lf 11879686309) (lf 8255168603) (lf 3162371) (lf 11879686309))) (node (node (lf 112710479126669) (lf 139100905971885) (lf 141302345490641) (lf 3375457)) (node (lf 118208171532435) (lf 99135754491495030974873608) (lf 16712016073) (lf 109961632350236)) (node (lf 88521357631641) (lf 6510223377) (lf 17181909224) (lf 88521357631641)) (node (lf 11879702671) (lf 68725987057693) (lf 3522841) (lf 11879702671)))) (node (node (node (lf 4630683653) (lf 1482805) (lf 1826911) (lf 3506487)) (node (lf 7748434236364146507923) (lf 46734143692805) (lf 13134550210374361710628) (lf 3375473)) (node (lf 87421711769747) (lf 5436448837) (lf 69826438291535) (lf 1835104)) (node (lf 1026919682631049348) (lf 51132995510293) (lf 139104127525053) (lf 1026919682631049348))) (node (node (lf 10134560903) (lf 4228276247) (lf 69825364353055) (lf 3490121)) (node (lf 117108525670547) (lf 1026932878649892996) (lf 13208364209916567142438) (lf 3187075)) (node (lf 88521223397525) (lf 6376005711) (lf 1007699) (lf 139652204838996)) (node (lf 127555161325704) (lf 1540282755446358038) (lf 9445881521099733975230) (lf 127555161325704))) (node (node (lf 84122371432583) (lf 33539064504349) (lf 140202699514015) (lf 3359063)) (node (lf 47830433718279) (lf 118210990497927) (lf 7047258185) (lf 85771570872336)) (node (lf 8191210140627843104918) (lf 8781650092566125265038) (lf 17114800375) (lf 8191210140627843104918)) (node (lf 15906218149) (lf 1810525) (lf 3252619) (lf 15906218149))) (node (node (lf 113809185431687) (lf 1135011022429913244) (lf 141302345474209) (lf 3490145)) (node (lf 1253401) (lf 114912455614661) (lf 7315693613) (lf 126454307012636)) (node (lf 123705863954577) (lf 1008921229322191048) (lf 8389615675) (lf 123705863954577)) (node (lf 16040452263) (lf 68725718491165) (lf 3440927) (lf 16040452263)))) (node (node (node (lf 11074084997) (lf 11363464594523139899412) (lf 53332690001999) (lf 3326269)) (node (lf 46731190509587) (lf 11953868503918762827780) (lf 130307497435301) (lf 3359091)) (node (lf 120409073901723) (lf 7315628109) (lf 131407143362735) (lf 2064508)) (node (lf 1324114368627269638) (lf 12544200348022960848916) (lf 1139548160517701820) (lf 1324114368627269638))) (node (node (lf 11208351879) (lf 991285) (lf 140202833862875) (lf 3260747)) (node (lf 117108525703317) (lf 56630151028807) (lf 8781695141208057757862) (lf 3416479)) (node (lf 121508719763613) (lf 5302181903) (lf 1666398938913718322) (lf 138553498501216)) (node (lf 1532079) (lf 135804653068439) (lf 141304359002361) (lf 1532079))) (node (node (lf 84122371432581) (lf 68723570810925) (lf 53332690051105) (lf 3490135)) (node (lf 2080563207) (lf 127008023044231) (lf 128108608659657) (lf 125354526933016)) (node (lf 18144022470673) (lf 6510223439) (lf 17114783959) (lf 18144022470673)) (node (lf 1433647) (lf 68725718605909) (lf 3416479) (lf 1433647))) (node (node (lf 927837190414786694) (lf 8523341883) (lf 1153045214564941984) (lf 3375461)) (node (lf 88520954912905) (lf 128107132035269) (lf 68726792429613) (lf 1294366)) (node (lf 123705863905425) (lf 5839167571) (lf 16980599003) (lf 123705863905425)) (node (lf 1450033) (lf 139103053766869) (lf 3178789) (lf 1450033))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xed23abc2c10769 0x8b23acc2c5083e 0x646063819104da 0x1d6e063818b0459) (w 0xa143aec5730b4d 0x1d861bf83b68ebf 0x1d8e2c485370731 0x17842f186c10ca2)) (q (w 0x135c24c86830d0a 0x169a2f0c4f3052a 0x139c18245e38a6e 0x1d9635f8680860b) (w 0x11441e047678d32 0x1b2c32b47698abe 0x1af23b6c62f0ed7 0x1dc6338876f8d7e))) (q (q (w 0x1dd623287738b12 0x2223bbc50d0b49 0x1c618a807100ee 0x1de2a2854b0b65) (w 0x22609b80910241 0x4de2cc854b074d 0xe6a3bcc57d0b31 0x157c1e2477b86fe)) (q (w 0x1b223bfc0eb0efb 0x1e0e35d87818d96 0x1e161bf80e10771 0xf0e1e185450791) (w 0xea21e4c443059e 0x1a623c3c0cd0556 0x1e2629685890ede 0x1c7c3c5c5c50e2d)))) (q (q (q (w 0x1e3e0ba81088f1b 0x1aa23c8c4870961 0xe9a3c9c6c90d96 0x13bc2b74795818a) (w 0x192a3ccc5c50f2f 0x14fa3cdc6570d96 0x1c7a34fc5e70d3e 0x1e7e390879d8b7e)) (q (w 0x16723d0c6b90c75 0x1b2c33747a38afa 0x11a43d3c6c90f4b 0x1eae2e1856e8f53) (w 0x17042be826f0b39 0x1ebe2df85668f5b 0x1bfa3d8c4cf0a61 0x42438b87b382ea))) (q (q (w 0x1ede16b80488f6b 0x19723dcc79f0e39 0x125a3ddc68f0d3a 0x1afc32647bd8a76) (w 0x1c623e0c6710f7f 0x1c623e1c71d09d6 0x12823e2c71109da 0x1e9432b47c789da)) (q (w 0x177c338846a8f4b 0x195c1da47c98c9a 0xb5426047cb8bce 0x19de33c86768f9b) (w 0x1f4636987cf88ce 0x168a3e9c2d5078d 0x1abc32747d58ae6 0x1f5e29b85a28c9f))))) (q (q (q (q (w 0xa941d247d9876a 0x1f762be859a8fb7 0x11143efc2d70785 0x1e8e2e087a28fc3) (w 0x1f8e084816f0dd9 0x1bc23f2c6cb0d75 0x89a375c6eb018a 0xa941d646f18a8e)) (q (w 0x1fa60b781548fcf 0x1fae1eb84f10b3d 0x1a243f6c6cb0d2d 0x183433686408fdf) (w 0x15aa3f8c1b9061a 0x84c11347f38ab6 0x1f623fbc0b90feb 0x15b219fc33f0686))) (q (q (w 0xb5c005434389de 0x6e42ee860e8fb3 0x1fe61c483a68c1f 0x1dfa3fdc2710b39) (w 0x2fc387477f88aa 0x16a2375c6eb017a 0x10441d3470f8a1a 0xc1c19183088ffb)) (q (w 0x1a1434e86508fff 0x125c401c39d1003 0x201e26a86de900b 0xe82404c5e30739) (w 0x19e4329480b8f92 0x203e0bd8716901b 0x1c12408c4710b39 0x1ab2409c17b02de)))) (q (q (q (w 0x1efc35548158d5e 0x206621e87de902f 0x1a2240dc4470785 0x15e42d3481d8d96) (w 0x20862bf83d4903f 0x15aa306c60d0371 0x112c24048238aae 0x1fb4364482582ea)) (q (w 0x14342d487b10fdb 0x139c0d281b4904f 0x1fee20587fa9053 0xeda415c8170ac9) (w 0x1abc360482d8bc6 0x20c62ac856c905f 0x1422419c0bb0215 0x12e44184835865a))) (q (q (w 0x196e357865a8973 0x20de1da88318d9e 0x19cc319c6af0c65 0x20ee2be85b29073) (w 0x142241ec6a70ba9 0x20fe25084a503ae 0x21060e981d7036d 0x9bc0e048438a12)) (q (w 0x154c2ca83aa908b 0x2112423c229045a 0x20f431e484584d2 0x118a41ec30d0006) (w 0x1dc42c647738ee6 0x212e353863c9093 0xed2426c5350929 0x1afc318484f8842)))))) (q (q (q (q (q (w 0x214e17688518c9a 0x128a42ac5030941 0x9cc0e048578a06 0x934146426b84d6) (w 0x176a126c15b02aa 0x74c41a42738bba 0xa3625181b7094a 0x57440545db831a)) (q (w 0x14ec24945dd8132 0x1934340839910b3 0x19dc23146818bbe 0x19e432f485b8da6) (w 0x1fd230bc61710bb 0x15cc2c4485f816a 0xfa4054839a90c3 0x21962ac856890c7))) (q (q (w 0x1c42433c77108d5 0xed2434c719052a 0x2124232486b86fe 0x21b63d284649093) (w 0x18da437c5830381 0x17942f746378cf2 0x21c614a83988bdf 0xe84439c64f0d81)) (q (w 0x1294278828f0b12 0x175400148758946 0x13cc39445d58bae 0x17962f286188baf) (w 0x6e230cc1a30381 0x21cc1cd460b8c16 0x124a43cc58910ef 0x18f4186487b8a6a)))) (q (q (q (w 0x9b413381c08c7b 0x163243fc6ed10fb 0x1af41cc88818a6e 0x1a6a2efc5df0c9a) (w 0x1af633a869b8d3a 0x220e14a84d705d9 0x89a442c7650c61 0x8f438641d583aa)) (q (w 0x202620b8808910f 0x85231ac69d0c69 0x14142514095812a 0x22260b386ec842b) (w 0xa29cc5390b4d 0x11922e7c5d10b9e 0x195c1dc45d187d2 0x179e1cd864b0bce))) (q (q (w 0x21b6210886d109d 0x213a445c57d0b69 0xacc252488d86fe 0xeec3d28468911f) (w 0x224e1f4886c9123 0x225633c86870931 0xdfc1f487c910c5 0x225e02582f28f93)) (q (w 0x155244cc4f30b11 0x162a128c251049e 0x118a12fc4fb04be 0x1e84335489b8f4a) (w 0x1fa21dc43b061a 0x1ac085407f83ea 0x1e8613086ec83eb 0x185e11d86170771))))) (q (q (q (q (w 0x9ea44ec6c51131 0xe6213bc277037a 0x9ee14a859110e6 0x19fa44fc3890751) (w 0x5bc0fa48a18d96 0x1dec439858c9147 0x1dee13080a907ea 0xee4452c53b0961)) (q (w 0x15340e78224914f 0x5620e7c1d30b36 0x14342d1407d80fa 0x22a61fa839a83a7) (w 0x22ae08781110fe1 0x1b3a364c8a10d91 0x122c26048ad8d5e 0x702457c55909ba))) (q (q (w 0x214417a48b18a3a 0x22d641786829167 0xf0245bc4990b16 0x10f41e048b98886) (w 0x1ef41ce48bb871e 0x1e6c1cd48bd852a 0x21a41ce48bf8ec2 0x162c3f286889183)) (q (w 0x1a2624384f30966 0x15cc1fa88770b19 0x21de3dd83b88fcb 0x8b2461c6bf0d15) (w 0x105423d48c58306 0x231e44282f0882b 0x232628b85190fe1 0xbc2465c53b0969)))) (q (q (q (w 0x138c2b648cd8eda 0x233e01c810889c7 0x1a262b9850d0d11 0x179e1bf82c10bcd) (w 0x14ba468c4350ebd 0x1a4425a48d38ece 0x197e32f853d0cf2 0x185a46ac5350961)) (q (w 0x1a0a30bc3b90cbe 0x2004249465f8d5e 0x2006456868c8d07 0x1932347c69d0d1d) (w 0x111c240464d9186 0x230e0318832915b 0x162a039c0731155 0x1e6c1cc48ab89e6))) (q (q (w 0xa5427988b691af 0x13cc44a8652916f 0x1a1634e86848ca7 0x1a76084801d0209) (w 0x1ab244ac0bd0459 0x1ab62b2858d105e 0x232c1dc482f8ae6 0x23663b586a89197)) (q (w 0xeda3c9c7930ac9 0xdfc46dc56511b2 0x46608c825291bb 0x1d72129c8310ec1) (w 0x26446247938f26 0x159440b839a91bf 0x195e4508656902f 0xb0414a83b9092e))))))) (q (q (q (q (q (q (w 0x94c46848a1890e 0x1302129c0e1086a 0x23642b248e18076 0x238e06283a891b3) (w 0xbd2472c5510449 0x154411448e786da 0x23ae1c488e291d3 0xf0a139c2730005)) (q (w 0x6fc13c48ed888a 0x23c60ca822891df 0x22a2479c4870965 0x23d61bf882b9056) (w 0x8a247bc2d90611 0x11143be41d583aa 0x23e635585648efb 0x3d6003800501e9))) (q (q (w 0x231247dc50d0a5d 0xb0438d48c584aa 0x20c641883b691fb 0xe7247fc8010b51) (w 0x1abc34646538ca6 0x240620283a68d1b 0x22fa481c0a91151 0x15cc45b48bf86fe)) (q (w 0x17ee31185fa920b 0x189e186884b0c4d 0x16da425c0e10e15 0x241e43781c1050e) (w 0x16e62dc85410b75 0x16ee39682950e8d 0x25203fc03f00fd 0x156c2b64095849e)))) (q (q (q (w 0x20a602e8828849f 0x73a271c55909c5 0x132434441cf84de 0x241626b89048d13) (w 0x22da19fc431067d 0x176400148b789ae 0xe2e980028bb3 0x6e22e9c6070371)) (q (w 0x186c12341b98c12 0x181e31c830c848f 0xc32304c63b0619 0x1904186461b8c7e) (w 0xc36321830c8c73 0xd12190c6450641 0x19241a2463b8c8e 0x18fe33183d0868b))) (q (q (w 0xf42320c66707a1 0x19ec24443d18cca 0x122633e84888c87 0x14fa322c6a10a7d) (w 0x1a9429f46478d46 0x18ee365863a8a7f 0x18fa123c6bf048d 0x1afc322463f8d7e)) (q (w 0x191e35786468c8b 0xc822fcc6790bf1 0x19e41a243218cf2 0x190633c8640868b) (w 0x174a2fac6230be9 0x1adc30345d38d6e 0xe35c80028c0f 0x18220dcc6b90371))))) (q (q (q (q (w 0x1a9c2f646098d72 0x180635386008bdb 0x190a311c6a70c55 0x1a5430d462b8d4e) (w 0x17c633685f08c37 0x1762314c66d0c51 0x19b431c45d98cda 0x17ce31085f28c73)) (q (w 0x187a302c6210c09 0x18842fe461f8c42 0x176e27585da8bfb 0x2282038c00500e1) (w 0x13c42534621899a 0xaac00546438b22 0x10141d383ad071a 0x198e0ed859c8c93))) (q (q (w 0x4b42c446658a0e 0x17ec3b7814b1156 0xa1446886d50d9a 0x4b62798573086a) (w 0x160c0ea8279044d 0x84c11445838a9a 0x7ec1454667831a 0x19b62be883b0b6e)) (q (w 0xeec1c382c30ba9 0xa543974679876e 0x62c114467b8e92 0x135426d87288cfb) (w 0x199633285988d2b 0x1e54350c38d0015 0xe9419686648d47 0x1a9620287790afa)))) (q (q (q (w 0x1d40a580730299 0x1a1424a4073829a 0x53614783aa80eb 0x1dbc24a85350b11) (w 0xe0441e46a78eca 0xda417a43838706 0xfa4051880a8d5f 0x8b40c184968d6f)) (q (w 0xe841cc80990a76 0x1afe0eb85068d73 0x1ae63df87650d71 0x207a365c57d0b6d) (w 0xd9418648a18836 0x15342cf490986be 0x24362a583c69217 0x1fae23587eb0a65))) (q (q (w 0x46220ec41d08c9 0x3bc04b41198422 0x2d408b82130722 0x18e43498500812f) (w 0x22843d3846481df 0xe62280c3d90836 0x106c232469387b2 0x1b2a487c3d91143)) (q (w 0xf6420e49118abe 0x244e1978506883b 0x16a2450c3dd1141 0xc0a48ac2850852) (w 0x32c1d3491785a6 0xcbe197859c9233 0x1f6a48dc2cf0ed1 0x1434258491d881a)))))) (q (q (q (q (q (w 0x13c4296491f890e 0x248e1b2846a9243 0x1f7a140c2810b4d 0x13cc24940f181e2) (w 0x24962b988aa8fbf 0x1a9a30ec61d04c9 0xf0a493c4f307ce 0x15dc2c6445388a6)) (q (w 0x16f2495c25b1253 0x7942d2492d8abe 0x7dc42241e583c6 0x13fc0e28590925f) (w 0x1bfc22a87209263 0xd061a084b09267 0xc5c14f49358676 0x24de2438492853f))) (q (q (w 0x19a404e809b07f1 0x26e31e861b0baa 0x12ea18fc31f0925 0x13c42cc493985aa) (w 0x24f643d858a9277 0x16da49fc0270015 0x15ec2d249418b9a 0xea419584129287)) (q (w 0x251e34786b0928b 0x20e6234883905e9 0x124a4a4c3810731 0x13f418b8589116a) (w 0x2536141860c9297 0xc224a7c50b0b45 0xcac15b495185aa 0x2e44a9c3a70752)))) (q (q (q (w 0x15cc4244955800e 0xcac18a48498852 0x18e24abc3a70752 0x1a4a4acc4250836) (w 0x16fc3ee46938702 0x2576279853292b7 0x177a4afc54d0451 0x1a024b0c6b904aa)) (q (w 0x124a4b1c3e709e6 0xb3c18a49658eca 0x2426484846a92cf 0x119a4b4c0b90015) (w 0x1e1a4b5c5330d7a 0x15d42c4496d8712 0x1ffc15c830692df 0xc24010830092e3))) (q (q (w 0x25d605c83a892e7 0x25de23287c10735 0x20ec4bcc1fb0a4d 0xcbc4ad49119222) (w 0x25ee1c8800a865f 0x25f623287a70b45 0x17824bfc34b0a51 0x18b4166498187ce)) (q (w 0xd0615f8340859b 0x260e14984fd0925 0xb2249ac93508d1 0x20341cc42c9806a) (w 0x124c29b89858d0e 0x252e18b84fd1296 0xce619c83350961 0x109c2344935926a))))) (q (q (q (q (w 0x261e22683c0884f 0x1592356c5370d59 0x12f240ac673102a 0x155c25cc4bb0972) (w 0x49604981249313 0x1e224c5c36908c5 0x1b324c6c50d0ae6 0x17142b5498f8c8a)) (q (w 0x1b343b788aa9323 0x208e2e188229327 0x205a096c0e10259 0x304085481786fe) (w 0x11b4408499580c6 0x134e269856488db 0x1992408c4050759 0x258447c49978936))) (q (q (w 0x14dc2c74961852a 0x1a1440686c3073e 0x23e21cfc4930d0e 0xa54178458f8eca) (w 0x238601c88e091f3 0xeda4ccc2330969 0x266e232866f0ed6 0x141a3e8c7d11229)) (q (w 0x13c4249499d865a 0x268640a8468933f 0x26824d1c4db0ac9 0x269626d89a186d2) (w 0x169a4d3c05f0215 0x1dac3c083b70462 0x163410e839a8463 0x15cc11886bb0c96)))) (q (q (q (w 0x2a118c37f07ce 0x13a42b649a980b6 0xf141a682e49357 0x26b62ad8391078e) (w 0x5cc4d7c0e90211 0xafc25849b180ae 0x20542e849b38a1e 0x26d607681088ba3)) (q (w 0x11aa3fac0b10fe9 0x22d42c84815902a 0x41401b810a936f 0x26ee29b899a9373) (w 0x4124dec2bb0975 0x189415049bf81d6 0x219c2c849c18b9e 0xa5446b875690cf))) (q (q (w 0x270e354856491af 0x12824b0c4d912c1 0xf1a4e2c4dd0916 0x122c25c49c78712) (w 0x18ea26ec55909ba 0x1dac28982bd067e 0x1eec258433f8f02 0x1f7a4e4c3bb0c77)) (q (w 0x180431e49cb890e 0x1fb429649cd830e 0xe923f6c50d03a6 0xa5440249cf8712) (w 0x274e15483a493a3 0x229e3b5881d114d 0xbca4eac3590a61 0x20042d249d78c5e)))))))) (q (q (q (q (q (q (q (w 0x276e341839c93b3 0x12524eec2950741 0x266a4efc4870992 0xf6c20c89e1870a) (w 0x1dc63b8859093c7 0x15524f2c0d90771 0x941d349e78916 0x18441949e9874a)) (q (w 0x89c109893e9067 0x7f40ad49eb845a 0xaac1d649ed8b72 0xb4425d40c98192) (w 0x8b24f7c55d0a36 0xe243bf49f1831a 0x110c1b8847c93e7 0x27de156830293eb))) (q (q (w 0x1f4a4fcc06b020d 0xaa41d447d38ac2 0xf141a683c693f7 0x27f62ad83c4869b) (w 0x27fe0b980670201 0x28061d3832b0751 0x1da24a2c945074d 0x11444fe4a0385b6)) (q (w 0xf0402283c4940b 0x28262ad8389140f 0x14b2505c043078d 0x159a3b3c4930ece) (w 0x4dc40885450936 0x16cc4bc85b6826f 0xd0a506c55712f3 0xe2448e4a0f8aae)))) (q (q (q (w 0x1ff605f87fc9423 0x152c5034a138712 0x111c0784a158a82 0xdcc153830281e3) (w 0xf2440c8314942f 0x3b416b8a171033 0xe344fd4a1780b6 0x286e24584a49433)) (q (w 0x42a410c43d1041 0x16041ea4a1d82fe 0xd2c2dc4a1f887e 0x5d422d4a218692) (w 0x288e0ed850888b7 0x15b2512c38f140d 0x155c2b64a2789ca 0x1f4e1c887d29453))) (q (q (w 0x1fe2515c7a90b51 0x259432c4a2d817e 0xb461688308945f 0x6ca518c2e50781) (w 0x13542b24a33834a 0x28de06287f8946b 0x273a51cc4d90ac9 0xe3c1e24a3b8552)) (q (w 0x199e0588666947b 0x42251fc0b31431 0x16fc2b54a4180b6 0x124c1eb893a9487) (w 0x291610d86449277 0x1de24a3c9470ac9 0x8a2523c4050b82 0x940834a49818a))))) (q (q (q (q (w 0xc4422c4a4b8042 0x2936035810888b3 0x462527c05d0365 0xb7c4bd4119850e) (w 0xf162b083c3078a 0x8924bdc1f10a51 0x12ea528c18d0422 0xa0c3f84a538aba)) (q (w 0x9c43764a5584fe 0x13cc2c7849294af 0x26ce26889b28b1f 0x296605080ab04e5) (w 0x208252dc3e70bbd 0xc52410c3fd071e 0x70252ec37106e6 0x16640ed8a5f8492))) (q (q (w 0x6c0d74a618b3a 0xe3c4c3401b8046 0x100c3ed40238abe 0x7f41aa85268fb7) (w 0x18861bf8620930f 0x12d243bc8770969 0x33433e4a638582 0x16f420b88da8cfb)) (q (w 0x1f5e3eb83b691b7 0x8a2532c405146d 0x13ac2b74a678aa6 0x29ae1c489fa94d3) (w 0x8b249cc48b1271 0x23fc2594a6d8182 0xad619682b491ff 0x2792537c41703a5)))) (q (q (q (w 0x10842d14a718cb2 0xfbc2354a738ae6 0x262e1f3898a94eb 0x29de25e834f05c5) (w 0x29e60d282d90981 0x22aa250c3270941 0x29ee2b9869f0d76 0x120a491c3e51245)) (q (w 0x39c3e94a7d8692 0x29fe40081d28fa7 0x290a4fec38913f9 0x132c4794a438aae) (w 0x12e62ac84b88997 0x279a502c3891409 0x132448f49e78ab2 0x160e2be8582923f))) (q (q (w 0xcba4d6c0091359 0x1704352432f8afa 0x24462af89108d4b 0x163a118c4210461) (w 0x59c35b458f89aa 0x252e1f8894a8d6f 0x250219fc431067d 0x150c26149418aba)) (q (w 0xe344aa44bf897e 0xcbe2df832e8987 0x25c219fc35d067d 0xc324aac307004a) (w 0xe72540c3d907ca 0x155c3904a45948a 0x182c464862a9507 0x168c0e681e9048a)))))) (q (q (q (q (q (w 0x18fc36985890eba 0x196442e876f0c8a 0x83c06e808d0ec2 0x914305408d86fe) (w 0x1d742d181cd03d2 0x21743b786d30b12 0xb0c07183b90cb2 0x83e2f585ed0b9e)) (q (w 0x1d740e682451299 0x21743b786d30b12 0x73430545ed8cb2 0xa0c34f86bb0b12) (w 0x1902315c237048a 0x86418680ad0256 0x169c36686d30c8a 0xaf416084890c56))) (q (q (w 0x176413985ed076a 0x83c07180d90baa 0xf440958112841f 0x168c12285130c72) (w 0x17b436985f10eba 0x83c3b0885d0cb6 0xa54129837f011a 0x1a7a046c291052e)) (q (w 0x37411b82730912 0xedc3ae82c30582 0x44e3b58781076a 0x192c2c6808d0735) (w 0xa5414b81130d76 0x13cc244408d86fe 0xa0c0e6853f0c1e 0x16341608237048a)))) (q (q (q (w 0xed41db875d0b12 0x20343b587810d8a 0xdfc04683990c96 0x2ac0538264811b) (w 0x4ae45983988227 0x1bb2107c5c11075 0x3541dc42198816 0xada132c2c1070e)) (q (w 0x219a013c027093a 0x12c21e8c36909e6 0x14fe243849d8582 0xed4176837d0299) (w 0x1acc31b86a90ed6 0x18243358438829b 0x176616083b88873 0xa4c2f6c4f50925))) (q (q (w 0x3344b445f18a76 0xe62315c3a70c13 0x9cc4e0830d07be 0x173c2f580ac8c83) (w 0x173e06089a6815b 0x17ae07380b10209 0x16f2335c51d097d 0xa1441648b38a3a)) (q (w 0x1e4a416c0e1086a 0x22aa464c435050a 0x1d943b784f3109a 0x125c36485a8909b) (w 0x25a64db89de929b 0x22c62ae88b10989 0x20ea4d3ca7d08fd 0x1e943b049b78b7e))))) (q (q (q (q (w 0x2b24e0c3e708c6 0x29f606c80dd01c6 0x7860f081e70a61 0x14b429881c701dd) (w 0x79e3d481d281df 0x297a03ec28900f9 0x5040a181f903b2 0xf0a0a0c1570fd2)) (q (w 0xf0a0a1c043008e 0x1fc20fcc0370076 0x125c24a831d09ee 0x158416a88ba8f53) (w 0x15e421585a28fd3 0x297e31682ca9177 0x2a1621584310fe1 0x2a1e33285050b31))) (q (q (w 0xc66234831908c9 0x24e230dc61b0cd1 0x1ac0db466989be 0x132447f493989de) (w 0x14c247fc4870a1a 0x121c4e84a8986d2 0x155c2ac874e93a3 0xd6c15e82ec9517)) (q (w 0x13f627e87f0951b 0x512547c54d0b31 0x124a0eec1dd03b6 0x7e408148c7918e) (w 0x7e43db4a9181da 0xf0a3dbc0ed0286 0x14b2549c3c505ca 0x1e0428985a3066e)))) (q (q (q (w 0x2a56358869b0d52 0x2a5e21882bd0769 0xb041618a590911 0x6ec0df82748913) (w 0x107c20c863c837f 0x2a6e148883c9533 0x2a7615580c30759 0xb8a54fc0cd0755)) (q (w 0x11c25d42e38076 0x188c16544bb897a 0x38446e44bd8c7a 0x15cc210808c9543) (w 0x424047810a811b 0xfd4279839e9547 0xdbc40a439f84c2 0x1dde2b98776954b))) (q (q (w 0x26aa1d0c28f0741 0xe2451849ab8ab6 0x15ba553c55b1412 0xaec48f4aa989d2) (w 0x2ab616082ec9557 0x40252fc27314bd 0x3741db4aaf8176 0x233e02188ce9563)) (q (w 0x24601280910015 0x2b41f083f30c79 0x73424a40ad8baa 0x155c3d74ab38392) (w 0xb1c07188ca8f5f 0x15d41ef85889197 0x14ac29f429f853e 0x3ac1e14ab59106))))))) (q (q (q (q (q (q (w 0x2ae62a38224956f 0x1fc2505c0471415 0x207424e4abb8a22 0x11a40f3866f0a6a) (w 0x1084286836909a2 0x2afe3428492957b 0x14342b989930b49 0xda421084629327)) (q (w 0x124c44282ec9583 0x13dc27a87f0910b 0x2b1643988709587 0x20dc0e94ac78b12) (w 0x14ec346849c906f 0x14340e988370d9e 0x1041724ac98582 0x2b2e14a839c8083))) (q (q (w 0x25224b0c3e712c1 0x9ca4a4c29507be 0x162a06ac0d501ae 0x74a06bc57704b2) (w 0x71c2964acd8ae6 0xf942354acf8a62 0xcdc19d82ec95a3 0x298e0cc8a62866f)) (q (w 0x12ca569c0bd0209 0x14340e98ad58a6a 0x2b6607185d495af 0x14ca465c19d1195) (w 0xa5435c4533839a 0x1ef614a87bc95b7 0x1b2a56ec0ab0ba9 0xc7c1cc4adf8b82)))) (q (q (q (w 0x2524165431f8536 0x168a165c62d061a 0x20f2316c59f0ae2 0x20f24a4c297057a) (w 0x2b8605383e107e6 0x14b2571c47f0e2d 0xc32572c335067a 0x15ec1404ae78522)) (q (w 0x12242bc869e8503 0xdfc14a82911292 0x141425344898142 0xfc41ef863c8a0b) (w 0x86610c871695d3 0xe622cbc597094d 0xc742c84ae795ce 0xa441618948863b))) (q (q (w 0x2bb60ba86e895d7 0x2bbe39085c10e2d 0x2b82578c0dd0771 0x14741074ae1813e) (w 0x1e8c38d88450aba 0x2bd6072800a95e7 0x231635388c50b21 0x2a30ec5d30c39)) (q (w 0x7742834af78162 0x5160a2859f0662 0x11ec2cc83730a0d 0x7762e0857d0f5a) (w 0x5bc138857d0289 0x1dbc4624145817a 0xcc627985650d56 0x1c323d6c099102d))))) (q (q (q (q (w 0x1e6c2ec48c5847e 0x1eb4198871e95f3 0x95432147ad918a 0x190e0c689f111d2) (w 0x1f1427085d90e35 0x90436d47c58e32 0x190e32188c495f7 0x14d41e783410871)) (q (w 0xe6414786428683 0x1aac3b7837f0f7e 0x1c7c38c80990aca 0x1b621e7c8170f5a) (w 0x190e0ae8173154a 0x236c0f8892f035d 0x8a442285470512 0x2c030818b045a))) (q (q (w 0x41406980e501d2 0x2314390857d0c86 0x1bfc40b837f0132 0x236e14481c08f5b) (w 0x2bec1e784230f59 0x151c108866c8f5b 0x67418f883c925f 0x196430b87bf0eca)) (q (w 0xaec2dc83b904fa 0xc5415c83030a42 0x7741fe840908ea 0x121c310871100d6) (w 0x1c64336855d0e36 0x6340c58269108a 0x24bc11482270306 0x1bfc219842d01c2)))) (q (q (q (w 0x105c1bf839502ea 0x624489427d8e2e 0x27c411687dd0b3a 0x188438c442d8afa) (w 0x60c0c680d30867 0x7f4114871b02b6 0x1b2c2dc85470aba 0x10cc38d41fd8512)) (q (w 0x8a42ae8183031a 0x1bfc497866d01c2 0x10b4134884503fa 0x27c13e81f50e22) (w 0x105c3fd86ed014e 0x231404c87170afa 0x2bbc57d8721102e 0x286a0fec7ad079e))) (q (q (w 0xb0c1dc427d89c2 0x10b62438496879f 0x24bc219c2890d95 0x27c411488450a8e) (w 0x261c0ad4475831a 0x7042ae82870b72 0xa244f645b9920e 0x157414488b28c2f)) (q (w 0x16e630b85b88f5b 0x1bca1e7c0e3079d 0x1b923fdc81315da 0x27c40a2483d8482) (w 0x51652b86ff0dda 0xf5c04c8afb0e3e 0x7f41f483e70846 0x7bc03f801a9167)))))) (q (q (q (q (q (w 0x1b4144807d02b2 0x1d6c014887d0276 0x3a400580610316 0x2f40b7810501ca) (w 0x51200dc70b0df2 0x6c03ec6ed017a 0x22cc1ce828f15f6 0x108c1eb841706fe)) (q (w 0x1aac3df83e907ce 0x1c7a00dc1fd0aca 0xf5c21c83f100fa 0x2bec00d81fd079a) (w 0xee4069810480ff 0x2f42b286a90ed6 0xcec37687fb06fe 0x1fe57d801b00fe))) (q (q (w 0x167437f86171089 0x34c38f857d0b82 0x1ecc1bf88d90772 0xfcc21c833b0e2e) (w 0xf5c20b807f07ea 0x2bec00d81fd079a 0x6e00d871680ff 0xfd409dc17b0dd9)) (q (w 0x7be2798498828b 0x8b438c833b8306 0x12142c7443993e2 0x186433588b10f8a) (w 0x10e4133826d10fe 0x99e1dc82bb017a 0xa3c434818d04f9 0x176438d82670b1f)))) (q (q (q (w 0x1aac35487650ed6 0x7d4388837f0aca 0x51407083f5017a 0x7f457d807f0036) (w 0x5160fe83f50dda 0x1c42133c1ed1441 0x1c640c1862103ba 0x170457984750452)) (q (w 0xc5413381ae83bb 0x11ec50f81a1064e 0x88c07f80890016 0x15140ee80b10182) (w 0x166413488450cda 0x15f42e087a3125e 0x7f41eb84170e3e 0x11fa0a3c0e1028e))) (q (q (w 0x5140a3871f0b82 0x105c57d807f0036 0x6e38681fd07ae 0x6a03fc16f0dfd) (w 0x5c437f401b847e 0x51e5268710828b 0x1b9a00dc01b0e41 0x57408241dd8482)) (q (w 0x1acc04c867708ca 0x1b620fec565102e 0x5e4234826786de 0x34c0fe447582ba) (w 0x1fc56941fd91ba 0x115c18a46f98dda 0x7f457d47b3889e 0x2a8403e47c58036))))) (q (q (q (q (w 0xfa41f3871f118a 0x2bec3e2801b07ae 0x68403d804880fb 0x1ee00d88dc8093) (w 0x23f23e2c0d311b9 0xe641da887f8b1e 0x1aac35487bf0ed6 0x1594459c2e906fe)) (q (w 0x1c5c37f8175028e 0x236646e80d301c2 0x3402c81170015 0x1bb453e81010282) (w 0x1c7c1ce83f50132 0xb0438d8af30b1e 0x1aa43df876b076a 0x34c1eb837f0d56))) (q (q (w 0x38437f81750896 0x5d40a3856505d2 0x1ec06980e10dfe 0x1f457d88d90e2e) (w 0x2a00dc70d0036 0xed203dc0b5018e 0x164024407d90ba 0x1c8411f801a8093)) (q (w 0x35419a830c8037 0x294234890f0632 0x12f206ac42101f2 0x8dc575869f095e) (w 0x168c019833d01ba 0x1dac3c0839d076a 0x1aa41f883df0f7e 0x159440b88dd0d56)))) (q (q (q (w 0x6c1bf85730f26 0x2b841398ae681f3 0x27c443484388283 0x16842e38ae2846f) (w 0x10d437f8175082e 0xc662c284210e2e 0xcd602c80e90201 0x95441783d70631)) (q (w 0x5d42b181f5046e 0x1aac3b287170dfe 0x6c21084350aca 0x2f447a86ec846f) (w 0x2a11bc2370132 0x89c0c583198426 0x27c0a0433d845a 0x184085409f814e))) (q (q (w 0x199c21cc00b0283 0x1dac1e7809f1182 0xdfc35586a90f7e 0x126204fc1f50e22) (w 0x27c2b2444b89e2 0x10ac19a833d14ae 0x10d437f81750862 0x1c7c00d84210e2e)) (q (w 0x3742ec4237846e 0xa5c2c782730e36 0x1efc3b5830d073a 0x205c35586a907e6) (w 0x10c4215837f0aca 0x3a40a382e90036 0x304376800b0056 0x8dc04c80bd0162))))))))) (q (q (q (q (q (q (q (q (w 0x2bec38b86ff02ea 0x1c3400d84350842 0x34c07086f8846f 0x1c5c0fe88dd07d2) (w 0x5d455086fe83fb 0x7f611b8afb03fa 0x19c17a836d0db1 0x18dc1cb81010096)) (q (w 0x237435988b301a6 0x7d438880f90aca 0x3e60fe8afb046e 0xcf402c87c50201) (w 0xcd454b809e8933 0x22cc37f876b07c2 0xdfc2b28aa10d52 0x1c7c24c8a570036))) (q (q (w 0x7f40fa871101f2 0x21fa00dcafb046e 0x51c1ce83b505d2 0x1aa406987bf0ed6) (w 0xdfc2b288dd0d56 0x2bec0fe801b0132 0x2a6a00dc70d046e 0x18140cf409f852e)) (q (w 0x274052827281f3 0x7f6030800a833f 0x8de0d284e10365 0x1d943df8487063d) (w 0x2a43fd8100863f 0x145429744998132 0x2ac2ea8ae8895f 0x12f61ce83990142)))) (q (q (q (w 0x130200dc23f0035 0x17622c7c4e514ee 0x15b22d1c487145e 0x1af4298460589d6) (w 0x1eee3dd891e8df3 0x19dc3b080d50769 0x226206ac37f10ba 0x18723e2c87110e6)) (q (w 0x9140f481cd839a 0x1d743ea858d0b12 0x1e5a0f4c57307ce 0xb8c0da475d8b86) (w 0x14d4242887485c7 0x1936326891e8fab 0x2a40bc4e510c9 0x1f12417c0e501d2))) (q (q (w 0x4bc0f4487387ea 0x21743b786d30b1a 0x22fc3b0899b0cb2 0x15cc1bf842107ce) (w 0x7a615d8a70825f 0x4660e0886f0231 0x1c721a0c34110d5 0x2be4438486f8036)) (q (w 0x3e4540487586fe 0x1c3c28985150476 0x275a07cc5a90a72 0x235229cc33f057a) (w 0x9c444a487f8a1a 0x85610a81c0912b 0x852459c4e71465 0x7ac4228a5111ca))))) (q (q (q (q (w 0x13b410ac1b3036e 0x10ca46ac18d00d6 0x8b411488450a8e 0x2366562858c8867) (w 0xc6246ec3f50bc1 0x2f441982291372 0x84c0fe431982f6 0x7f6114810b1372)) (q (w 0x1643c7c0e90f1d 0x2c4060800b11eb 0x117437487fb03fa 0xdfc2b9825310e6) (w 0x194429a8abe90e7 0x1f1627988710f8a 0x21cc37d88fd87ea 0x21ce411837f052a))) (q (q (w 0x1c0404c817503f9 0x15cc12983f510f2 0x21cc39786ef0bae 0x7f6411848f06fe) (w 0x1e04416878f0e15 0x2c32580590ed6 0x26405880c1073a 0x1e342b5478f86fe)) (q (w 0x1d543c782290a8e 0x123c18c81fd0b76 0x1c020fec82308ba 0x94c482800b01ca) (w 0x18843a643199506 0x1bc412a83190e5a 0x34c0d6856d0ab2 0x2f4082810b1372)))) (q (q (q (w 0xc660c5818302f6 0x21ce08289b915e9 0x200a374c7fb0dd2 0x237437481ef0132) (w 0x21ca374c45d052a 0xfd443c81750132 0x1ba437785d70e02 0x123c1bf857304a6)) (q (w 0x1cbc46e86fa8dd3 0x5d443946e98dd2 0x13943c688648ddf 0x212c3fdc6210e9a) (w 0x16ec3aa878f0dde 0x62c18c86e90e5a 0x117441181fd0306 0x13f20fec48f10de))) (q (q (w 0x77c2ba857709fe 0x95443e88d904f6 0x226218cc0bd045a 0x176439e44fd90f6) (w 0x15a435d84e50ed6 0x40406985c91156 0x1c1419a800b00c2 0xdfc46c83e71026)) (q (w 0x84c2a3822d04aa 0x168438880bd0452 0x23227fc2530ae6 0x95445b408d87ce) (w 0x1c1419a800b10be 0x15cc05e808d1026 0x1c440c5818304a6 0x13fe43781fd09fe)))))) (q (q (q (q (q (w 0x15de272851d1311 0x207434f87850681 0x124c1a0c67f0ed6 0x15dc39e84870582) (w 0x1d04279827b07e2 0x2a322ddc29506fe 0xf9c52d83190c62 0x23a41bf82950b76)) (q (w 0x824116887d04aa 0x21bc38880bd0452 0x16ee4c087168633 0x21f408c84230e01) (w 0x121453e85770ec2 0x277c24a829d0e56 0x1b04327865f0732 0x49c1bf889910f2))) (q (q (w 0x1ba6493865907ce 0x2c380816f0669 0x89c3b082130846 0x164414e825514fa) (w 0x2034361839b0732 0x14d424a86870d0a 0x175c49386590dd2 0x16ec397872707ce)) (q (w 0xc640c181890316 0xdfc09380bd09fe 0xc660fe848f10de 0x13fe14a88fd0de5) (w 0xa541f3837f0f89 0x9ca27fc37f09fe 0x16ee3ac830d1196 0x7f418c84ff0e21)))) (q (q (q (w 0x18402c800a83fb 0x176400a8a7c8633 0x1d943b5839d092e 0xbb4318862f0f7e) (w 0x13fe1bf84870582 0x8b4474857710f9 0x175e1f48ac08aef 0x128a0fec1fd0e3d)) (q (w 0x1c6427584a5106a 0x2f411688e904da 0x1ba60c6871884db 0x9b60fe886f04da) (w 0x128c377c1db1069 0x13ac4f888e9094a 0x1ed23acc719031a 0x164129870701d2))) (q (q (w 0x128a383c00b0e92 0x15b42a184a5056a 0x1174411870709d6 0x2343884707872a) (w 0x121425a47858e2e 0x1cf40cc85db0582 0x192c11b81b3103a 0x1bcc00588a900b2)) (q (w 0x12d6275837f0e4e 0x8dc0d98a630e9d 0x28a211bc00b00b2 0x8dc39746f389d6) (w 0x192c40e87d50de6 0x1e1425a83e70736 0x304383871909d6 0xdfc3ac80990162))))) (q (q (q (q (w 0x1ba443781fd04da 0x21f4116423783fa 0x150c2ed426d817a 0x199c18c84eb0ada) (w 0x21bc0fe82370e8e 0x8de15c830a83fb 0x7ac4aa80470351 0x13bc49c81b30452)) (q (w 0xd0c2ac854700d6 0xc3c1a38236896b 0x94c384423792e2 0xa3c40284871516) (w 0xdfc0ba84790616 0x1c642ab85c90ab2 0x27e408480990e3e 0x25c411b82e7008a))) (q (q (w 0x176c25a81830316 0x1ac2a185590ade 0xe540fe84ef0686 0x1d5a0fec86f075e) (w 0xdfc38d82c10f76 0x176e38b87110842 0x124c20b87cb0cfd 0x166418784f1141a)) (q (w 0x10ca374c5bf0cca 0x1dac382886b082e 0x21c443a864b01c2 0xb042df86e907ae) (w 0x1cf43a08295090e 0x8a42a6837f0e4e 0xfa437486fa8e0b 0x124a374c37f07ae)))) (q (q (q (w 0x1c1e29f82ed0a56 0x194440e86350d0a 0xb0437488710c96 0xdfc14a871b090e) (w 0x9a4219866c8dd3 0x9a61148547045a 0x176c38286e90e21 0x26442a6889509ca)) (q (w 0x163a219c2290a8e 0x163e0d181b300b2 0x176c38286e90e5d 0x10cc2b485bf0b1e) (w 0x21142a3854d1322 0xebc11688e90452 0x19341ce4433912a 0x116c23d458f8582))) (q (q (w 0xc3c18883270906 0x1c2222dc6650b32 0x247a2dfc00b11ea 0x23d4380464d8582) (w 0x20b42df864d0016 0x121c16087068b7f 0x2a2c397867b0cdb 0x1e0431a86850b7e)) (q (w 0x192c328876b103a 0x156422d83d70736 0x171441189910a82 0x176a2dfc37f075e) (w 0x15642ed467b944e 0x19b438d45db8cf6 0x194440e86350d0a 0xdfc14a839d0c96))))))) (q (q (q (q (q (q (w 0x19b4521872e8cdb 0x1d02336ca270132 0x155c2ac872f0dd2 0x16fc2ed866d0a82) (w 0x10cc04c80b10182 0x2b2219c719112a 0xbc44388337001e 0x1dac31b880d10d6)) (q (w 0x374071867f0d0e 0xb044e88621092e 0x3e14a837f090e 0x2b60c180f70e36) (w 0x3de197850712b5 0x1c42197c985092d 0x21bc0fe8433015a 0x176e4c887168a0f))) (q (q (w 0x2b02336c3e914ad 0xdfc33688710f82 0x147c17184c08cdb 0x12e40e0861903e2) (w 0x19b411385510422 0x161400d85db0f72 0xebc27285690312 0x7f421985070e22)) (q (w 0x156405642e390de 0x10cc171871110de 0x1cf2056c86f03fa 0xb8e3a786f70bae) (w 0x1ee425c8421129d 0xb8c27285690e2e 0x192c3df87810ce2 0x20141ce8535090a)))) (q (q (q (w 0x6c1bf829513a2 0x16fc07b87110b0a 0xdfc4e8871a81ef 0x88c07b87110ab2) (w 0x2b404c80bd0162 0x10cc0c581890306 0x213a056c86f03fa 0x1c6207bcac10f4a)) (q (w 0x63410a40ad815a 0x13ac3338319042b 0x2b60fe886f015a 0xa3c34b89d50615) (w 0x247c2868805103a 0xb8e39e8741090e 0xfa4347891f0ded 0xdfc427886d0cba))) (q (q (w 0x19c41ac87ea8867 0x19443df830b0d36 0xfa4402839b051e 0x10cc3a786fb090e) (w 0xb8e2e2837f05c6 0x1d2439d88930de9 0x2f4111815d05c6 0x27e408481ff0132)) (q (w 0xb9c0238045036a 0x62c4b882370576 0x15bc25a85c50306 0x138c2a08557042a) (w 0x2b4277834300d6 0xdfc1d7839503fa 0x8d43bb40ad90de 0x279437241fd91e6))))) (q (q (q (q (w 0x1a44322885d0ae6 0x88e243891f0d16 0x88c1608a7b0e59 0x954104871b090e) (w 0x163a111c22d0452 0x1c4411bc37f052a 0xdfc11142e38e36 0x88c04c82e28447)) (q (w 0x1b6a111c719015a 0xf3c186839d033e 0xf7c3b5833f0c9e 0x236435d86c107e2) (w 0xa541bf85731156 0x8b412a87110f1a 0x142c4de82f085cf 0x29540c385a50022))) (q (q (w 0xf7c30081c9090a 0x2ba4455849307e2 0x15cc27981ef1132 0x1b1419f878d052a) (w 0x20343c086350d0a 0xa541ce864b0ca2 0x21bc272886506fe 0x2b417380990e22)) (q (w 0x88c272886508ba 0xd02008c71910de 0x13cc13d849307e2 0x82438d84870582) (w 0xdfc116822904aa 0x1c6a104c29508ba 0xe7432886851396 0xa541bf82090132)))) (q (q (q (w 0x18d434787068413 0x88e32c865d0eca 0x36424382c10bb2 0xa5410486e50e9a) (w 0x1c82104c71106fe 0x82413dc4e50f56 0x1d243e187aa8413 0x21bc00d80110412)) (q (w 0x13cc4424011815a 0x121c160820986d2 0x1c6a173c6e10dba 0xb9c06c84f30b46) (w 0x13fa173c29506fe 0x1b943a683690d6e 0xb9e14a82e70e7e 0x15b427287c30e22))) (q (q (w 0x2b4437801b0022 0x1a14279893c8023 0xe7440686c50ca2 0x1d32178c37f052a) (w 0xbc61788755046e 0x155c17882e30e5d 0x26455c82550ab2 0x21bc00885470452)) (q (w 0x19643df88c085c7 0x1b7c3a180d90bb2 0xb8c04c837f0e52 0x442a385590452) (w 0x1b82008c0ad10de 0x79425742e3801e 0xf3c0cf830c85e3 0xfc41ef876b067e)))))) (q (q (q (q (q (w 0xdfc0f785e10cfe 0xdfc32986db052a 0xb2a1a0c295015a 0x27941ce819f057a) (w 0xfc43b5880d079e 0x7bc2f0867f0d0e 0xdfc17180d90c42 0x21bc1a0827b052a)) (q (w 0x3643fd427b815a 0x2b4437827b0dca 0x9ee22e80110306 0x1a7c25982350b49) (w 0x277c33f881d0f02 0xcba165c4870a1a 0x17541868ae90536 0xd0604e80a5033e))) (q (q (w 0x9ee38c827b0e21 0xb8c06c86210e35 0xb9a171c5590306 0x21bc171856d09ca) (w 0x1c44056827b0022 0x18d455a40118e32 0xe743258651103a 0x205c38d427b93b6)) (q (w 0x2642173c5c505c7 0x9ec04c82290a8e 0xa541bf800f0306 0x21bc17382c1090e) (w 0x13c45478228801f 0x1d941ce84930132 0x19640c183d70f7e 0x3644f2862110ea)))) (q (q (q (w 0xb9c24382c1001e 0xa54437837f0b8a 0x9ee2ac8a26801f 0xf9405282c30135) (w 0x1a4c1ce82ed151a 0x19743df863510e2 0x10841b487610cb2 0x1cf4370874f01b2)) (q (w 0x13fa04dc29506fe 0x2af407b83690262 0xdfc36e86e7046e 0x2792098c2c1052a) (w 0x121c16081310446 0x3c521827b0136 0x2b4437837f052a 0x14ba007c0110b0a))) (q (q (w 0x3c38840118386 0x9415a400f8e32 0x8a4012c4a50946 0x15b404dc5430a8e) (w 0xe5400784eb031a 0x13cc165400f90de 0x263c4a141318ae6 0x1e32111c57b041a)) (q (w 0x26411481830262 0x664527423786fe 0x2d406386890016 0x2ae411486ed04aa) (w 0x4c443c818307ea 0x8dc38f857309e6 0x151c22e84ef06fe 0x1c843cb85c50686))))) (q (q (q (q (w 0x138c38d87190eba 0x22ca05ac86f001e 0x2b436d413180ba 0xc3c15c8304846f) (w 0x12fc0f8897b12fe 0x1740d2882905b2 0x8440c481c0856b 0x21f4165c227045a)) (q (w 0x1c5c097871e85cf 0x4be11b80b501b2 0x252c3b5881d0b75 0xdfc2c888670d76) (w 0x2242182c48707ce 0xf7e20f835f058a 0x60c35381e90cd5 0xb9c2bb84f30346))) (q (q (w 0x13bc38d87210dda 0x2c08b815883d3 0x1b403781a10f66 0x81403c8087036a) (w 0x1bfc36c828900d2 0x1b60ae816302d6 0x8b401581830681 0xf7c1828255067a)) (q (w 0xdfc0f4848709e6 0x1b44f180a5013a 0x28c376809905ce 0x36427783e70e42) (w 0x2732036c71f0e32 0x124c24a829b053a 0x22642c885351566 0x1a14362871909e6)))) (q (q (q (w 0x107c20c8651101a 0xdfc1f388bf0736 0x2d438b806d01b2 0x21bc0078237025e) (w 0x13bc15a406d8e3e 0x22ec162830c80df 0x1c6c286891f063e 0x1964015806f033e)) (q (w 0x3643b08719067a 0x1b4c348822d0316 0x26405180d514ae 0x13bc3d7837f072a) (w 0xad4005406f8842 0x1bb438d875b10be 0x1ebc1ca83e914ae 0x443d4407989de))) (q (q (w 0x66c16284f10fe2 0x2b5c48f862d0af6 0x1c64243850d03a6 0xf941ec807914ae) (w 0x1b4c45f83d707d2 0x21743b2868f0d36 0x3643b086590cba 0x1c5c390842100de)) (q (w 0x2d411b806d0f5e 0x1b6437800f09de 0x1be25182a71445 0xd0c2a18ab9094a) (w 0x12ca03cc18d09de 0x1c7a04ec5110336 0x1e400740a587ce 0x2a05ac06d10de)))))))) (q (q (q (q (q (q (q (w 0x295c37680d590be 0x35436b412f87d2 0x3560b3816b14ae 0x266c0acc4210e41) (w 0x1c5c09780d901aa 0x19403487990db6 0x2d410a87af00ba 0xdfc00784ef00da)) (q (w 0x3e38680ad10de 0x2272036c6830731 0xe64036880d0a6a 0x14d43d440ad89e6) (w 0x27142858920816b 0x24ec1cc412f89ba 0x21c43cd83ce82c7 0x14842de41e986fe))) (q (q (w 0xf3c16188cc840b 0x146c2ae820e846f 0x1b614a806c853b 0x188432c87bf1489) (w 0x121c14a837f0bb2 0xe7410d8496856b 0x86e3df87650c8a 0xb0e0ad89870b79)) (q (w 0x13b40c782ad0951 0xc162a184a485cf 0x220a18fc18f055a 0xa54056433d8c62) (w 0xf3e4ec88f28683 0x1d821efc37f11ad 0x2a0454c8a8d0eda 0x2840558a590baa)))) (q (q (q (w 0x7ac0d443f187ca 0x4020f5c1b70366 0x197404c8635112e 0xb041bf85d90bce) (w 0x45c1c989e68867 0x5bc0ab80950236 0x2562d785ab0b62 0x1dec00580af0dd9)) (q (w 0x26413087e4822f 0x184419810b0dda 0x5d407480e50016 0x170c39082530dfe) (w 0x122c146439386fe 0x3c1c98716851b 0x45c082439390de 0x1ed40ba806100b2))) (q (q (w 0x1c842b982530dfe 0x214425e41178b86 0x8de1bf823711ce 0x21bc1c981170e2d) (w 0x8f43714117801e 0x121611e86da8727 0x1d4208bc117001e 0x45e00d81170f1a)) (q (w 0x1c7c3908231001d 0x7d43884231822e 0x270404c815d06d2 0xf9c1bf88bf1336) (w 0x63c14681ea892f 0x1c6443480ac851b 0x1fc41944a9851a 0x12a2257c0a90dda))))) (q (q (q (q (w 0xba42f3871b09ca 0x2b2254c71f06fe 0xa341838719051e 0xaec254871109de) (w 0xe6c325876b0772 0x3940058061095e 0x125c21186ff01d2 0x1c7c1f3837f01a6)) (q (w 0x25426e40ad8db6 0x10cc11b871b10d2 0x4041b787110096 0x1bb403f86d91146) (w 0xe5404c80a913fe 0xf9c0078217075e 0x24ac3f842378dfe 0x8ec27c84fb03c6))) (q (q (w 0x66429685310dda 0x1374457850b012a 0x179c38d83410e32 0x85c1d7839506d2) (w 0x1a6c32a85e50416 0xaec40686c50ca2 0xe6c325876b0772 0x1c420ccc37f07ce)) (q (w 0x8dc0cc81e38686 0x108c20f84190dfe 0x6662ab800f092e 0x8de1b4889b0ead) (w 0xecc04f88530979 0xa361bf841f0832 0x1efc04a89030dd9 0x118c38d867109ba)))) (q (q (q (w 0xd0438c828d046e 0xdfc1d7839506d2 0x38c06e83e7042e 0x1f2204ac0e10dfe) (w 0x1f8c0ae817304ce 0x1c440b9c06b0212 0x38437f809504cf 0x3c36d80ad0332)) (q (w 0x21bc118871f022e 0x21e204ac00f047a 0xdfc2b98a730a56 0x1e04338846307ce) (w 0xdfc1cd864b0f7e 0x14d431d40ad87ce 0x45e56482c10eae 0x5b20ccc50d0842))) (q (q (w 0x19c43578469009e 0xe7432887bf0c6a 0x25242fe8a5904e6 0xfa41f283d91502) (w 0x5b615e836906fe 0x2b32056c4210159 0x161c24942318d92 0x121c14a82b510ea)) (q (w 0xdfc2ec86590eca 0x231c025849884e7 0x121c06980e113b6 0x21a427982c104e6) (w 0x139427587c30e36 0x1b6c3cb87110ade 0x254007801b06fe 0x8f438f845d10de)))))) (q (q (q (q (q (w 0x13ac2b4428d801e 0x2a640c285d4856b 0xf7c4c1832f01ba 0x7a414a848704e6) (w 0xf9c43886510d0a 0x1c5c00782e306fe 0x21bc3cb8711051a 0x23439041e9812a)) (q (w 0x7a43e185690aae 0x25400d87970e22 0x1c7c146871710de 0x7a60c1821e812b) (w 0x87e53487970e51 0xbb2139c8010e1d 0xbe1f882f5005e 0xa36205826b0f45))) (q (q (w 0xb8e04a878b10dd 0x2542c284210f3d 0xba17ac2e310de 0x1c441b48ac1072e) (w 0x197431a809903ea 0x1efc43186ed08ea 0x1dac337837f0cb2 0xbd43b086db05c6)) (q (w 0x9f438d402f801e 0x1c444608199031e 0xcbe1bf80bb03ea 0xc42f98115029d) (w 0x8ec07c8a810002 0x245414282810a26 0x4bc38d400187b2 0x1c4446083690332)))) (q (q (q (w 0x437f882f149a 0x22fc1ce828f065e 0x1b6c3768475005e 0x1a6c33786d310c6) (w 0x21742f285fb0f7e 0x198432c865d0ed6 0xb8c437837f0ec2 0x6007820b05ea)) (q (w 0x3dc09584890cdd 0x12c29c8a811582 0x228c1b781010e22 0x27fc37686d900fe) (w 0xdfc04c80a914b2 0x34c007820b05c6 0x38437f86db01c6 0x5b4560402f8002))) (q (q (w 0x1efc3b5867110d6 0x1a5c29640318c96 0x27c28584f1067e 0xa3c1ec84dd138a) (w 0xc41ce839b1182 0xba41b481990e36 0x1bfc017826706fe 0x38407180dd0db6)) (q (w 0x21bc007800101a6 0x16143cf82f505c6 0x3c11e886f012a 0xbe28681168003) (w 0x1d9410d857102c5 0x14ac3c840318f7e 0xc4318868b1106 0x1fe14a848713b6))))) (q (q (q (q (w 0x1cf204ac9910e81 0x1bea04fc823102e 0x116c03f840b0152 0x1cbc27582c10e92) (w 0x2543cb85410ade 0xdfc1d787410dce 0x105c28589b6812b 0x1964345886b0a7e)) (q (w 0xdfc24382950062 0x1cea018c2c10aae 0x3de2ab8823056a 0x3e629686bd08d1) (w 0xad2080c37f0331 0xc439041159506 0x40408a87190063 0x205c38d800f0002))) (q (q (w 0x1e5c38841018002 0x3844188914822b 0x40408a41178842 0x1fc3e141018002) (w 0xdfc37680a90ade 0x408a82c10ac6 0x13ac22d407f801e 0x8644c885410ade)) (q (w 0xebc03f81270e2e 0x168436d80010202 0x1fe00088170e36 0x45401880f70129) (w 0xc404f874e8063 0x3c40b810100fe 0xc6007823d0002 0x15f42da83530d95)))) (q (q (q (w 0x41402d8af680ff 0x2564ca882f0212 0x9ec38d84d103c5 0x1344388409f8062) (w 0x1bfc417817281ef 0x1e2c386850d022e 0x3dc55488d5063e 0xdfc36d84c90e32)) (q (w 0x155c3908031098e 0x40604f85590e36 0x156438d84c90061 0x35407d4115813e) (w 0x12c034805d0132 0x1c340c682150452 0x1d8433085ef047a 0x1e6418f87170842))) (q (q (w 0x36408a871901ee 0x1564390871b0202 0x131c04f85470aae 0x144c05a40318062) (w 0xa042d485a70a2a 0xab40ca84a48097 0xab40c7827c80d3 0x2d63388462813f)) (q (w 0x35640e878115ad 0x1c7207bc4cf0e85 0x40601880fb918a 0x1b6a08ac2a710a9) (w 0x1c44120811791aa 0x40426a84db0e32 0xc6018871d0036 0x222a080c28711b5))))))) (q (q (q (q (q (q (w 0x234c4ef41278a4e 0x4be19386648257 0x9d203fc07f024d 0x4bc2cc41278492) (w 0x53e2878aba825f 0x26420b1c2dd0981 0x1584334416d8ab6 0x66626b85f082e7)) (q (w 0x4620f1c4cf11f5 0x1e6403c411990fa 0x856054839e80f3 0xba10cc4d11591) (w 0x9fc111402f89a2 0x4ae264812a8437 0x1902039c15f00e5 0x9c442f415f8706))) (q (q (w 0x127c0eb899c8447 0x15342cf85530756 0x32c1168411044e 0x265c2b741d784e2) (w 0x16642a283a5065a 0x17142b58541080a 0x9f6266853e84cf 0x3a140c4d50661)) (q (w 0x143452f400f8992 0x46c0ab42878a26 0x115c14482048237 0x1fc124828a840b) (w 0x211416542b5837e 0xb8e16c800a8597 0x1caa07bc4d501ed 0x1be423442f5899e)))) (q (q (q (w 0x15f43318778863f 0x7b60f681c0865f 0x63e245818f111d 0x13d414983630641) (w 0xe140cc863c8643 0xc52198c3b70cf2 0x1894151433f855e 0xd8e12582748683)) (q (w 0x1fc21c1c3871561 0x20b437f439787da 0x1e043b581750e42 0xc8c1a58314873b) (w 0x3ee13d80fa8647 0xe7e1ff838b0749 0xece0dd81bd0515 0x1de4332832d0759))) (q (q (w 0x19f415b43d98afa 0x1e5406288110aa6 0x3141ec43df880a 0x1ff41b143e5880a) (w 0x1e8c1c58a1f0f2a 0x1e540934363880a 0x5ec1a58a2100ee 0xfc622489a708f6)) (q (w 0x147c0d382dd0989 0xb7626d82f4834f 0x694103c207035d 0x5fc0df8197056a) (w 0x2cc07f85450016 0x1a9424180bf0186 0xcbc3d1882507b2 0xf94202857d025e))))) (q (q (q (q (w 0x65e1b8847a81ff 0x33a17ac5450755 0x4dc480440b811e 0x134438d4137880a) (w 0x6fc03f44118e22 0x1e8c197813d024e 0x112414e407f880a 0xd841f6846a824f)) (q (w 0x40c1c689a8827b 0x2a744178a9d074e 0xa7606283ac837f 0x1c42219ca570e19) (w 0x14dc017445786d2 0x69c18a402f8432 0x86630d83f8834f 0xfe61b283ed08c5))) (q (q (w 0x116e28782c50f21 0x27fa23ac3870771 0x1c3436c882f018a 0xaf419844898dfe) (w 0x13b4185433181a6 0x118a24bc2a900d6 0x6641c282bd0432 0x1c641db83bb06d2)) (q (w 0xc42c2816101c2 0x1dac35587651342 0x159435986770d52 0x27fc00683308433) (w 0x1bfc36c8489029a 0x5a438680c50e32 0x1aa43b586ab0eca 0x1acc33b846307ae)))) (q (q (q (w 0x1c340eb86ec829b 0xaf41b4814c857b 0x268411f85650432 0x10cc4f8870c829b) (w 0x2a7a10cc1610dd6 0x154c00582b30b2e 0x1bfc11488e9066a 0x634062866713e2)) (q (w 0xc411f82190e1a 0x5360a689a102ba 0xdf410cc7950e19 0xaf611f80e1076e) (w 0x2a74062882f020d 0x1c4437f870d00d6 0x11941eb82bd0663 0x1aa4359876b0cee))) (q (q (w 0xaf62b2823f029a 0x2c0b080e90df9 0x2a8c06280c30dd6 0x1c4403581f50212) (w 0x53415e815d047e 0x37456c414d8062 0xa3c17a85bc81bb 0x11ac176850b07ae)) (q (w 0x1c6c1b482c104fa 0xb2c2be87ad0512 0x1c6439086ff018a 0x18dc33b823f0e1a) (w 0x159435486b3103a 0x5342118421082e 0xbb400982a284fb 0x20bc02442a385e6)))))) (q (q (q (q (q (w 0x814159800b05c2 0xb2c2a388470f5a 0x199c2be822904d2 0x1c8437f818d018a) (w 0x9f4024c23f0e1a 0x108c2108417075e 0x11d213ec2e9029a 0xa4c54c85d501ba)) (q (w 0xb0446582ed0532 0x18dc354881d0ed6 0x1eb438d42bd8d66 0x159406282bd0596) (w 0x118420b87190e1a 0x9f411f86ff0afa 0x2bc213ec14d0846 0x1542f48003070e))) (q (q (w 0x232c17682f30026 0x12413e40038582 0x108c2108417075e 0x1084390814d05d2) (w 0x153c08a4013829a 0x2541eb86428093 0x1c4438686ff0662 0x4c0a68423047e)) (q (w 0xec4258401395f6 0xb8c18340558a76 0x63c0358a3f0552 0x135426d87190e22) (w 0x133c38d86db098e 0x536267871a822b 0x4e00982410229 0x1b8208ac4db0e21)))) (q (q (q (w 0x12448e427d899e 0xe7c1838347062a 0x126154806b092e 0x131c07b82dd04fa) (w 0xaf626a871884fb 0x140c1f883630629 0x101452387a3065e 0x151403f84828597)) (q (w 0x1a941ec83e5025e 0x1fe202857d0b82 0x1c5a165c2cb0db5 0x251c32642e18026) (w 0x1c6403f87110e42 0x14b2171c2e101ee 0x60c4a642f586ce 0x154c1478a49050a))) (q (q (w 0xcc43ca829d086a 0x1c84286823f0e1a 0xba438c807f090e 0x3dc170840505c6) (w 0x12203fc2410db6 0x8e425b40f789da 0x143414ec81d114e 0x1fc07b87110582)) (q (w 0x14d424e871085c7 0x20743c0850d0b4a 0x1c82197c5650d52 0x4e0098aef0596) (w 0xb8400982e31385 0x3dc197807f04fa 0x1fc13e82e10026 0x4e38d82410db6))))) (q (q (w 0x29e203fc5c101fd 0x3de2a7854509ce 0x3fe2cf86bf0455 0x3fc32481a71089) (w 0x154c2a7838b054a 0x240440885450a96 0xe744e140ff880a 0xac4005807f1372)) (w 0x3141ef84c31022 0x90436d88c505c2 0xff 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,141294224203861),(1,59489890207579535826670932936966209552),(7,463926292795531316),(8,13577299093589848334373),(9,1139537163857109079),(13,66527433515093),(17,140202431144134),(18,70126147164364328548991125),(19,1049450876786745509),(23,572013783833829449),(24,16979255381),(32,1035941177416278159),(36,9335097462318960287897),(37,63477857651016838702289973269250736159),(42,108202919607636519708975187),(52,8560320698774204096645),(54,267426484283635825972804730953),(55,623991905946996016830192525476),(56,4422080338314117699579800034803847),(57,5801001902343641559859117187842065),(58,15680218908594258329636),(59,1153061708313116883),(60,1121522216397775029),(61,99516339626118),(62,1932095923027591238),(63,76472970765299586769420375),(68,837758051981418645),(70,4686035998007800537161),(72,108312298430598),(74,905323041642504345),(75,968373436358566035),(77,74659729681894429093699748),(78,1612345848116297775),(79,127008962584709),(82,138544975421525),(86,4686035998007800537108),(90,1873550777609060432),(100,990909029500035205),(106,15237582619218283315238),(107,1711436585125765173),(110,218258896773124),(119,7464233776522854902899843476865100),(120,1013428127148531847),(122,117658348609669),(123,127007754625159),(124,33249445004549917436936224),(125,1892532),(127,626467483757213888572988760212),(128,140200551743647),(137,95508275970799701485330437),(138,13422764137),(139,1139536613296480280),(140,9408654724793481027741),(141,67103463518288104782012566),(146,981886983952621719),(147,1148557008704381135),(149,4058770141607484588068),(150,38388006913694296952791069),(151,9445872513899271258321),(152,127007083233415),(155,77380587629359780612186260),(157,123705863905308),(158,12986944719391476154397),(160,87971199090821),(161,122060220457095),(162,123705863938078),(163,87971199107144),(166,15436030057),(167,4095641104608263618604),(172,139644487065687),(175,56494725369673081465992047972109565956),(177,74357498236005668105797767),(182,139104932864215),(185,1071983720276877513),(199,1044962122512638085),(200,99517413433477),(203,9445746397716005118153),(204,1603336998251765833),(207,1842018978516606982),(220,216057927548972),(223,66498779297091501581082772),(230,4021664959535279095836),(231,1153060604975915181),(233,1720444884832018526),(234,99517749108884),(235,139102516584605),(238,139648178307193),(240,1657381842846081063),(241,13577375661930608123952),(242,1720444884831576111),(243,38387896242242555669512224),(244,11363937476332505939988),(245,1044961568394117254),(246,105015844151468),(247,13134644787616005259300),(250,110511657263252),(252,122060220211335),(254,7748766872051073388460721977466931),(258,9408965512752537133215),(259,6420241648057303826568),(260,309516445619338758067348619332),(263,9408979023553500029150),(266,309516445619338751469943169053),(268,990909030103982132),(269,572017632392921147),(271,140754199281736),(273,139100368904339),(280,1607854894349082718),(283,31133418946815949248544841),(291,126035017979635242799349786),(294,76774980683611986398986382),(295,16712007895),(296,1108009767241474203),(297,572025877991956511),(303,1711436586065240109),(306,12618036865012607426579),(307,139104932864213),(308,77380661434346622715986068),(309,139100905914525),(310,815247201072816281),(313,1616862092127354942),(315,138551150149788),(317,2040039),(320,6678387956155306254428),(323,38387490274247046858850308),(326,1148557008301310109),(334,124825649627337670324174911),(335,7708117872316008457067274237943812),(337,6653432566578965862614287772098630),(346,5192928284428498097112085507063964),(350,15301812329),(353,5172633493308243056721180897829014),(356,12027664488512367419431),(358,15053002578593220976646),(360,8560329696078257004680),(366,126457259958377),(368,1139533865322225751),(371,129757741654149),(376,115465993148859566548385839),(378,13577299093589848596497),(386,1112516666678870180),(390,224306412503116),(396,10268852361),(398,14020088496555383365692),(399,33249297399070480161701920),(400,15827761329387862564876),(401,131406270963909),(411,12101532538946816909380),(412,13208337187768711651407),(413,13134824943146173767748),(414,15348145979623324852294),(415,1031444175731146949),(416,14315123807345938309124),(417,16712122569),(418,129661352860747545828704270),(422,1108003719927685270),(449,188022797295635),(457,136349643374645),(459,240188478467435059386320781341),(464,1531332181376016404),(473,12819210398),(481,122060220711062),(482,1040453574142902404),(484,1013428127551529110),(487,314473646274736963223181312038),(488,37782658542159797328248864),(508,1585320401457225757),(517,6641530511650326749316),(520,15436677225),(522,5192920848324896149781944565596316),(526,12986944727088862855199),(531,12986944721041146249247),(534,13134550211474074664996),(537,139100904914972),(540,720660062952112262),(541,38084668604606074516504606),(549,13135149190774270754852),(553,968387732626989206),(555,13422567505),(556,9371954918370355814558),(557,13208337187768913027151),(566,9335178524913900683425),(578,1245237),(587,1031441426616492185),(592,8560320698774741164228),(605,9076870068535266394247),(607,1071984270166769830),(609,1026937826452086931),(613,13208413752811003355174),(617,206716307038281),(638,940942028867007175288410570820),(640,4685909893919564873760),(642,9335083949869669654692),(665,13577272056596035665965),(705,1148555905836744852),(732,77380661294707545067479190),(743,815239503753126021),(744,36573843403010710727557149),(745,213858904293420),(746,218254266122244),(748,12618036865013211799574),(750,48664761806122536823029828),(751,15385147558010427047996),(753,1720444882952806462),(754,3547447),(755,31133234447846165530722324),(757,968373436425642131),(758,13134550210374361784388),(762,3547421),(764,3514655),(765,3547423),(770,16712122597),(771,213861052039244),(772,117110136283270),(773,217707194990636),(774,222105241501740),(775,224854020571180),(779,77380661294709194334920854),(782,2250764014361342476316),(783,3350845),(785,3252551),(787,178676679950412),(788,3318085),(789,990909030104211590),(790,945862663279975253389777682526),(793,3449161),(795,3514697),(796,222657145061452),(798,217709342736460),(799,126035018123768025208995866),(802,1878068121400131634),(803,1896082519909613618),(804,9335065928324669931654),(806,13208440770560342548553),(807,3449173),(811,2924887),(813,3449175),(815,3449189),(819,125906229338259),(827,3514721),(830,117110136520837),(832,126034501659974905484714052),(834,3481957),(836,4686036001307274739750),(838,3449191),(839,3481959),(841,1531277205727518788),(842,125357748330601),(845,3481969),(846,87971199107205),(847,1860053722890649650),(848,117112149426308),(849,8117526758668903694468),(850,9408979013657022865618),(854,4612231011163079073852),(859,3579051200253008257049),(860,1032498818955718821412696924228),(868,3137893),(885,689132662241525788),(887,138554371514557),(888,135802303979668),(889,17114800357),(903,1720444883556876350),(943,1720444885033271327),(944,1540282755446382614),(945,114860497212369227316109380),(946,3416421),(947,33249445004552116728627268),(948,1148536116574019782),(949,3383639),(951,3416445),(952,1589839395187032124),(953,37783433354953239219109968),(954,37783433354953239219109920),(955,1720444885033345086),(957,4612235505416387600413),(958,1148541614467727510),(959,1148536116573626521),(960,3383679),(961,3137917),(963,959382182841196677),(964,37783433363966486458892368),(966,141303955292256),(968,13208364209916567396422),(969,4686036011203080994878),(970,990909030104211609),(971,17181909193),(972,139104932864201),(974,141304358969468),(975,141303955308668),(976,85770296074293),(979,3137889),(980,7220795340957158942497085518626852),(983,140204713124072),(984,13577348634285194215472),(986,689133215487361054),(987,8191322753158112985223),(988,141295700902008),(990,107598235323379625314820132),(991,3416405),(995,1062975421309067460),(998,74357498236005668642955430),(999,15827743316089871400992),(1000,314470019017617731374211661855),(1001,1040449724912705683),(1003,115465033918161135642271766),(1004,968384434159108228),(1005,1013427028241260745),(1006,1153061709319864508),(1007,13134644787616005505092),(1008,9408852905719019782279),(1010,38388006841633956014825492),(1011,990909029768831124),(1012,1040455223679312073),(1014,38387896264764402701156432),(1015,3023207),(1016,3320765255823988736044),(1017,17181909207),(1018,103366240968851),(1019,117110606307475),(1020,120960709206164),(1022,1139527817807241369),(1023,1044947826982305928),(1027,1026904286045216792),(1028,945888956936517634263725096980),(1029,29319845709414273399390228),(1030,3514709),(1031,88521223381088),(1032,1139534415078654100),(1034,4464580493531446640672),(1036,8302003219252859027591),(1037,1013428126947205270),(1038,3383655),(1039,1720444882952871998),(1040,1139534415481462938),(1041,17114800353),(1043,38387859348752758043295792),(1044,127007083331719),(1045,37783396443444095414935572),(1047,87421443301508),(1051,38387896242240905932324934),(1052,257520848090832965900827885576),(1053,9445881522749001547998),(1054,138548666663033),(1055,9298203974172413624516),(1056,130307698565256),(1057,1135037413796184200),(1058,139100905971886),(1060,38388006895682649101434911),(1062,15385147564608570490916),(1064,2793801),(1067,9335097462319832735908),(1068,13134568226422340083780),(1069,1724931989905834064),(1072,1711437685778645084),(1076,125357748035653),(1080,12544240884268099321929),(1083,257522661627167870579594543126),(1084,37783433354950489835978772),(1085,13134635782615975370820),(1087,13208440781555660283974),(1088,1711436584052219964),(1090,267426484283635819374929559620),(1091,1474585),(1092,85768416796697),(1094,12618144956902162473030),(1098,1139510222534189209),(1100,1711436586065633372),(1103,118211795779732),(1104,12987079838376621506589),(1106,13208364209916567248966),(1109,1711436586065633340),(1110,9445746393866908729503),(1112,77077544414117043620905126),(1114,3121509),(1116,9076811512392852299974),(1118,881516070503235676836121051156),(1120,12544812900794403274772),(1121,905311496569036933),(1122,1474681),(1124,4686036011203080937503),(1127,91819959591047),(1128,1720444885033213983),(1135,103366240018453),(1136,9076843046387410083975),(1137,959382182505652377),(1138,124807187701924),(1140,124806717800596),(1141,968391031027835033),(1142,1148541614467629206),(1143,1135011021691650204),(1144,1031423832416747653),(1147,8560329696077853819015),(1148,99135754586077220420763656),(1151,4685936921015491215398),(1152,1139534415078768788),(1156,15054128484548317233184),(1157,1139540462862303411),(1158,1130538760830238870),(1160,77380661434351023514378446),(1161,130307430523052),(1162,1720444884026662943),(1163,7674777890300112208007),(1164,990909030104211613),(1165,1148536116574019785),(1167,1612358492500041798),(1169,1585320400853245984),(1170,1711437685778587708),(1172,1711436584052031547),(1173,1711436584052023325),(1174,9408965508355497582782),(1176,14020088501504192159789),(1177,122609975935006),(1178,886471457437845056170932953120),(1179,13134568226422474448964),(1182,940942028867007175288410374204),(1183,108312969494662),(1184,631425591586668718407550746814),(1185,1720444884026376251),(1186,76170591758968490734878868),(1192,8560329699926614810760),(1193,8412674679794329354372),(1194,70126110207819738898407560),(1195,981901830849675412),(1196,1824027674583752780),(1198,13577366645385034596400),(1199,138000857333908),(1200,54708505568571484302647369),(1201,126035128849273411945013316),(1202,15385071003414905503812),(1203,981902929958609095),(1204,37782916823603376103587876),(1205,267426484136043858984283013152),(1206,968391031363379333),(1207,1711436585126035547),(1209,1044949476249747589),(1210,959382182505652371),(1211,29319919527918515347783700),(1212,77380661420849021262217422),(1213,139654017433777),(1214,38387896273767753061204000),(1219,16040902799),(1221,12987070831177568526409),(1222,38388006945228844958449744),(1224,139104933036257),(1225,4686036001307274756156),(1226,905323041642455173),(1228,13208337187768711561239),(1230,130307430326444),(1231,13135149190774271000644),(1233,25233924169),(1234,544988887534608416),(1236,905307647540011140),(1237,136904567349449),(1238,9187514494832574906515),(1239,720663361822457991),(1240,87421443252359),(1241,1612345298024783945),(1242,968361891083649159),(1244,87971199090823),(1245,37178048044889095121666070),(1247,968361891486441620),(1251,1108003720128938134),(1252,272378244514564324466885181462),(1255,120960709206212),(1257,1031445275242807497),(1262,12544240884268099248148),(1263,1603340847884836900),(1264,29319919527921814218211350),(1268,120960574963845),(1269,887312492832915590),(1271,9408884439714182586569),(1273,1148536116774953113),(1274,8302025743298712903840),(1275,8449545644995674964101),(1276,110511187476628),(1277,1031441426750709908),(1278,1121518367436087446),(1280,117112082899092),(1281,1148544913002610895),(1282,9408960992110882447510),(1283,1108007568553951367),(1284,1121518367436087431),(1285,1108003719927357575),(1286,77380661420850670529659086),(1287,17114800329),(1288,1139528917520589001),(1289,1139528917520195737),(1290,138003609215111),(1291,8449622213886123122823),(1292,1031441426146295955),(1294,1013394038731186312),(1297,138554371571901),(1298,1108007568822427783),(1301,38387453493361538668937248),(1302,990910129816969369),(1304,609136020754357694537387278470),(1306,25233924197),(1307,990910129817165977),(1308,206716307021897),(1309,1031445275377049801),(1310,1108007568822427798),(1311,1031441426146336915),(1312,905311496300576903),(1313,17114833145),(1316,959366238378950809),(1317,108312164221061),(1321,9408911461862038323398),(1322,4685878361574743728172),(1326,123709689569481),(1328,9445872513898734149806),(1330,9335065929424987136153),(1331,116010624778388),(1333,1031442526463664276),(1334,846776246755074181),(1335,1720497661725851751),(1337,14093884498193632993367),(1338,12987070831176628568093),(1343,1616862093402497118),(1346,38386900045993434027507756),(1347,9445872513898734256301),(1348,13577299091390355546160),(1352,8191322730618124664967),(1353,67103316016415098771914884),(1354,13909417055807135875151),(1356,1783478785128718412),(1358,990909029500002437),(1361,87971199082632),(1363,75264118773201901591314632),(1364,140754200338633),(1365,1612398076529270885),(1366,99135754595085519656919108),(1367,5903665252851260653701),(1371,999917328065093785),(1372,135802303979684),(1377,4021845121114304888878),(1379,309521886043794948981476966473),(1381,12544240880419607224340),(1382,1720444885033345118),(1383,1657385142991847469),(1384,12986944723789992796192),(1386,13208422760010325221414),(1389,1032498818955718821412696924233),(1390,14647097629632178044934),(1391,9408979023552627589310),(1392,3431477246561202905094),(1394,1657384043480211527),(1402,716156463525970052),(1405,1245305)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720984,get4 s2720984 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720984 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a941b8897b1051 0x17407b84bf0612 0x33400582d9034a 0x3de27380ff0172) (w 0x2314170801300fe 0xb8446280f70d2a 0x3ec009407f8026 0xcfc0d2816281ef)) (q (w 0x15141c6838b0016 0x63c24589011022 0x3dc57d80c509c2 0x4e009807f05c2) (w 0x108438d802f0e21 0x12e40f804a80ff 0x3de2bd827f0b4d 0x3ee26b829512c5))) (q (q (w 0xf0207fc4450781 0xa5410a41638712 0xa0c0cd83ce831f 0x8562e08910834f) (w 0x24c12581390241 0x8ae2ce809382a2 0xbec09780690015 0xc4c1bc406981e2)) (q (w 0x274c097427d8622 0xac61fe857f04fa 0x1674543806904e9 0x47c51e83c30a86) (w 0xc44410822b023a 0x11ec23f81710afe 0xe2c158406987fa 0xde2165c7350563)))) (q (q (q (w 0xb2c018873900d2 0x5dc23d83110626 0x4ba034c3fd08fe 0x15fc1fe827d1552) (w 0x11fc0bb847b00d2 0x4c389406987fa 0x654005427d8062 0xbdc17d8a3d060a)) (q (w 0x4bc38a80f10786 0x47423d806904fa 0x5c408f827502a2 0x16742cc81db08fe) (w 0xc4c1bc857f07fa 0x11ec23f81770622 0x208438a411d87fa 0x1a6034827d023a))) (q (q (w 0x16741258089020d 0x208411583c305fa 0x11fc23d80690afe 0x1c5208ec71507fa) (w 0x60423f411f8062 0x16720a8c47b06ea 0x20840a881398272 0x11fc2bf811d023e)) (q (w 0x4761fe803100d2 0x4841e1800905c9 0x24e2ce824b0126 0x15fc23f81391041) (w 0x8ac51e413987fa 0x2084049c0930ac2 0x4741bc817d023e 0x11ec2bf83110626))))) (q (q (q (q (w 0x47603483fd08fe 0x11fc2bf83130125 0x4e4410806907fa 0x4e615887128127) (w 0x1c4c0a8c0130e29 0x5de08e809302e3 0x24041ea824b0111 0x2261fe857f0716)) (q (w 0x11ec2b384eb025d 0x1b4c2f183bc825f 0x52c2fb85f90cb6 0xa1421a80e10582) (w 0xf5439b8733021a 0x4bc2a285570ab2 0x1c0c39887230e6a 0x24c0bb859d0112))) (q (q (w 0xff423f815d0afe 0x4e2034c11d00d2 0xff423d806906ea 0xb3c1e04069823a) (w 0x24e3b289368113 0x14ba070c295126d 0x110c044410d8402 0x4762af820e8113)) (q (w 0x1a2097c3470629 0x157c07f4139887a 0x52e2a0890c81ff 0x2ab20bbc00501e5) (w 0xb6c529417d89a2 0x269438b41958a36 0x111456f41db8e22 0x32c3fc422b8abe)))) (q (q (q (w 0x151c2a983c084eb 0xac600d871484fb 0x108401742cb82e2 0xb86311860a85b3) (w 0x472153c2a70a11 0xf5c2c8411d888a 0xb8e1478491075a 0x29d217bc0a115b9)) (q (w 0x20744d942fb86d2 0xf9c07d80b485fb 0x6e43098202816b 0x2d61b480b48373) (w 0x3ba188c27f1285 0xb2425840ef8d36 0xf6c4b742c98966 0x1d629a8074865f))) (q (q (w 0x20aa198c4070759 0x9d219ac3f50d5a 0x3ac40d4275880e 0xd8e22a83ca867f) (w 0x16221bac41d1211 0xbac249437989f2 0x14e029820285d7 0x1942101c4e9107d)) (q (w 0x1d61cd887900ea 0xcf61b480fb0679 0x96c13182f10fe1 0x118a178c3f707c6) (w 0x281a1c2c3690832 0x10f450343878886 0xe7e29b83b8873b 0xdfc1cc885102f9)))))) (q (q (q (q (q (w 0x1a62e080688763 0xc0618084a1107d 0x1b629b853500d9 0x22aa1dbc0c30751) (w 0x15cc4308a9505e2 0x1e04355876f09e6 0xbc6358869b0d52 0x89a1ddc06d0b11)) (q (w 0x9c1d443bd818a 0x1ef41cc40279402 0x1fc21e7c7bf0eca 0x96c13183e307ee) (w 0xd3c1a983c287b3 0x103c200831486a7 0x158416d88b887bf 0xf961c6897485b7))) (q (q (w 0xfc613184fb0b21 0xc22200c43d1479 0xaac1db440f808e 0xcc605f8330876f) (w 0xb9c18583731085 0x2e41d342e7855a 0x111c549438d871a 0xe9c01086a0888f)) (q (w 0x101c19889b90216 0xc4c209402182f6 0x26ec4be4331861e 0xd261a4837a8827) (w 0xf5c1f786eb074d 0xaa41014461872a 0x80e2a285430fb6 0x38223ac1830255)))) (q (q (q (w 0x2b1a23fc6c10cbe 0x1e0c44c406d80da 0x82241c5730ebe 0x39c0054021817e) (w 0x14d44b2448981da 0x13cc29687890d32 0x12660a984808923 0x277a24ec4ef049d)) (q (w 0x127e27b81e30386 0x207432f82eb0f21 0xbae24386bb0d82 0x13cc250c4c9126d) (w 0xeee23f83ba8953 0x11fe0118a2505c9 0x136028804d0ba9 0xd2c1a380770ed1))) (q (q (w 0x12be2ad816280a3 0x14ec1e082bb0961 0x7dc26044b386fa 0x158416a848b09be) (w 0x8520fbc5230a52 0x18c4d44215888a 0x11661878458896b 0x28aa241c4350905)) (q (w 0x18424444b9850a 0x24e04986988913 0x28244fe808f0015 0x13061788564897b) (w 0x2461d2809107a9 0x20ea262c58112f1 0x15f42db8a6103f6 0x27a425e87f8899f))))) (q (q (q (q (w 0x13431e44bd8712 0x1d943b7893c809b 0x1324049852e89bb 0x2b2a271c50d0127) (w 0x1efc14a84f310b2 0x7440f644e58eca 0xe4407941ed8492 0x157c22283c111da)) (q (w 0x64e0c9850489d3 0x13ee05980c30015 0xf1a0e6c2450399 0x10fc034424585ca) (w 0x4de2e2813680d3 0x1421c7c38f0739 0x136447c405188a2 0xf3e14a83ce873b))) (q (q (w 0xb9a175c4cd05d5 0x135417842e780ca 0x9de15a827685e3 0x2a15ac06b0611) (w 0x4540a68131013e 0x231415e8667031a 0x23ba04fcafb0036 0x10a425c41158376)) (q (w 0x12e61b08ad08263 0x27e389809f0e29 0x15cc44c44d98e3a 0x122c26f87cc89ff) (w 0x111450345038ac2 0xec22345058abe 0xcfc0ba869d0212 0xdcc172444781d6)))) (q (q (q (w 0xc3c23d8a150782 0x1b82172c54b0a82 0xc6c1bc43738482 0xde602884808637) (w 0x14bc0c181ff0361 0x2aba0d8cac30f52 0x1d9445e450780c6 0xfec4e945138f7e)) (q (w 0xa14385451b8716 0xb1c07188768a3f 0x1e5c2ab85c881c7 0x154c3c345238686) (w 0xfec3ca45278cfa 0x3b452045298716 0x39c1c8877c8a73 0xb4e16983088a7f))) (q (q (w 0x8a412a818312d1 0xb322acc4f3044e 0x59423542cd833e 0x114005436f86de) (w 0x159e08488c31546 0x18343f88629053d 0x7342c6429f862e 0x11a20e6c57310c2)) (q (w 0xc4c262431786b6 0x14c40e381b8898b 0xd4402041b98a5a 0xe3c1c383148083) (w 0xd4616f88b0838f 0x15ec106827f048d 0x74e43f81d2841b 0x26ba123c5830e19))))))) (q (q (q (q (q (q (w 0x13121c3caf500b6 0xf9c1cd438f889a 0x141c4d481028737 0x15a620187e68a0f) (w 0x14e40054577818a 0x15ee4ca85eb0a73 0xc0a2c0c9eb113d 0xb9a01cc0470072)) (q (w 0x110c1ab42e789da 0x740054583859e 0xdde1a58376803b 0x1b208dc44f0235) (w 0xf02036c4f309ae 0x1b415d841706fa 0x1b61f3833d016a 0xa1a05ac32906ed))) (q (q (w 0x223453987610066 0xf7c4f440338842 0x1d943b784fc850f 0x14d42c6432989e6) (w 0xa1e1438952867b 0xc1c25f83230611 0xe6400b80328647 0x1dac3c0864f0706)) (q (w 0xdfc1f386bb0d82 0x5e0468421015a 0x13fa019c4d715b5 0x3b40054377916a) (w 0x13cc14a84dc8707 0xe0e1c183c4889f 0xf1225fc5810e19 0x114a1c1c38301ce)))) (q (q (q (w 0x5c27f43c581d6 0xb8c426401787ce 0xb8e3b784f309ba 0x1c32229c8e111ed) (w 0x29744b94227844e 0xfd4051887889bb 0xdc02183228147 0xd7457282ec8647)) (q (w 0x1c4a27ec6990c62 0x95446f411f823e 0x1d9422784e503de 0x2a12227c4d7052a) (w 0xf6427f44e587ee 0x1dca1ecc5731156 0x15d620c83db0aea 0x106620c83dd13c1))) (q (q (w 0x10361ff840d0629 0xd4a1a0c6070681 0x85408e80510932 0xd2c20a4499888a) (w 0x13144bc85b3061e 0x2b343c18924882b 0x1c4c10183428b03 0x24942c6871907ea)) (q (w 0x2b3413086cd0ede 0x9ec386871b0dda 0xf622c3c71f0ae6 0x1fb43b7868d0672) (w 0x13cc36686cf034e 0x143456684c9090e 0x15cc38d86ed0e32 0x9ec2c380790673))))) (q (q (q (q (w 0x1c8438f8711082e 0x159c15a43d99046 0x61414f458780d6 0x1fb425080d715ca) (w 0x13cc48f89df034e 0x1b3c34687650a1a 0x15cc12f86d10d36 0x35e56686cd0ede)) (q (w 0x203c2b3846f0611 0x117436d821f00d6 0x6161ec823d09de 0x105c0c284c901ad) (w 0x1c8413d871b0e3e 0x60c55c40d79046 0x13cc2c089df04aa 0x1c3403c856d0e32))) (q (q (w 0x2b34366876501ae 0x208c13d871b0e42 0x1c44277871f082e 0x1c8c018872481af) (w 0x1e5c06b826702da 0x1d9a06bc0d70b8a 0xad41838359051e 0x52437f418580d6)) (q (w 0x4d60ae8175026a 0xb9c38c8aab12a9 0x4d40fa8aa301a2 0x20743c08acd0eee) (w 0x163436386bb0bea 0x1bb41fa80a904c2 0x1e64035827b0e36 0x15bc3c687130ae6)))) (q (q (q (w 0x34610b845d09de 0x1a6c29884ad0475 0x1b440ff86450bca 0x6d41bf86d50d9a) (w 0x1c5410588d1050a 0x34c4d586ff119e 0x25541ac83870016 0x7d446181471546)) (q (w 0x3440bd85670b0e 0x1ac13d871b0a1a 0x15bc3c687130ae6 0x34622e871109de) (w 0x127438c800f0e29 0x1c4c068870d00f2 0x3e388827b0e36 0xc4418d81c31509))) (q (q (w 0x12844ef852f159a 0x1d943b786970da2 0x247c345881d0d1e 0x13240d381850576) (w 0x1c5438c848709e6 0x3c2b6824f0406 0x14343cc878d0ae6 0x9ec38d86db0ade)) (q (w 0x1c8438884ef08ba 0xfec4b3400f9046 0x208c39040d1897a 0x12bc3ed80d0826b) (w 0x297416940d18712 0x13cc0494147862a 0x7fc38d87190a1a 0x1d9a049c047036a)))))) (q (q (q (q (q (w 0x143427984c9090e 0xc241ac871b0e32 0xa3c005805d0126 0x24e29383a5071a) (w 0xc440d880390015 0x197c34d83a30172 0x1b0436185590f02 0x10ac24381a70d76)) (q (w 0x1c6428684c91132 0x15cc38d87150672 0xc5419983d70a4e 0x24c20383fb08e6) (w 0x151c10188870fb6 0x9ec068856d0a8a 0x1e5c3cc871f09de 0x424e87148073))) (q (q (w 0x9ec38d87970992 0x1c6403c88868003 0x4d401c87130002 0x606b8711001e) (w 0x1d94185828f0941 0x2b343f686cd06b2 0xe627985730992 0xe9a03cc55f0989)) (q (w 0x24e2bf83ff0122 0x3462ad83890111 0x9ec2ab843f0989 0x52642d8acc81af) (w 0x61627984f90545 0x25f2098c50d0261 0x59c20941b18a6e 0x20ea0e1c42101b2)))) (q (q (q (w 0x157c2288769069e 0x80e16783c483eb 0x4627b80110929 0x1c3210fc2750e19) (w 0x156438640cb8196 0x136132804c84bf 0x11fa05ec0bd0e19 0x1c32132c313089a)) (q (w 0x79429842138426 0x62438641e58a2a 0x896112870c8313 0x1c32114c2290e19) (w 0x31438641918322 0x8b6116870c818b 0x1c32067c217019d 0x2c438640c7818e))) (q (q (w 0x2e605c870c8163 0x1c32060c0c10e19 0x62c38640cd819a 0x886110870c8317) (w 0x1c32108c2110e19 0x9c4386418d831a 0x9be137870c84e3 0x1c3213ac8e30e19)) (q (w 0x73c386429f91d6 0x7560ea870c839f 0x1c32151c8450e19 0x239438642b591e2) (w 0xb4e474870c859f 0x1c3204bc0970e19 0x1a8c38642e78d72 0xc4e261870c8617))))) (q (q (q (q (w 0x1c3219cc9eb0e19 0x2924386438794ca 0xf664b6870c878b 0x1c321ffca370e19) (w 0x18ac38644138de2 0x11be2f5870c887f 0x1c32239c5cf0e19 0x2ae4386447f8c12)) (q (w 0x12b64b0870c892b 0x1c32140c2810e19 0x9b438641198232 0x26e04d870c84db) (w 0x1c32134c2690e19 0x25438644af912a 0x75e0eb870c812b 0x1c3208bc1170e19))) (q (q (w 0x85c13b42238446 0xef61de870c84ef 0x1c3210bc2170815 0xf94386438d871a) (w 0x102e3fb870c87cb 0x1c3203dc07b0e19 0x14a438641938326 0x13164af870c8987)) (q (w 0x1c3227cca670e19 0x15ec386451594da 0x14a63fa870c8a4f 0x1c32297c5770e19) (w 0x113c38640338066 0x14c648c870c889f 0x1566243850d0591 0x1b0432f833b0451)))) (q (q (q (w 0x84c1eb828f1132 0x201c11f838d07ca 0x1b9c2b98a190dbe 0xcee00486490dca) (w 0xba419d80010dc5 0x1f7413b82a28003 0x51c18182b90936 0x1114274800503f2)) (q (w 0xdc418784990272 0x157c1468215069e 0x8ac08e81fb0b82 0x9de2a982268273) (w 0x120452e87e900f1 0x108406a4079888a 0xa3622a8ab681ab 0xf042a784e713dd))) (q (q (w 0x246a15cc2d50ac2 0x8fc21f430f8712 0x12f43a58389038e 0xdca19dc7e9087a) (w 0x24416b83c301da 0x1d2c19d8541074e 0xe243f4843d097a 0xe9c07e83728677)) (q (w 0xf244fa82db0e96 0xc521b8c38901a2 0xe243ed83710676 0xdc61c487da8677) (w 0x85c1e480910629 0xdc41c4854113d2 0x85e11f83928123 0x1c721c9c2410dbd)))))))) (q (q (q (q (q (q (q (w 0xf9620b84bd15f6 0x3cc2008967078d 0x7fc41340f3838e 0xe43858285036a) (w 0x1d420eec39303ba 0x7743a287530072 0x7ba01cc35905fe 0x7763a287510462)) (q (w 0x1b343b2842d0725 0x2b3428f85a88463 0x1c8428681dd0462 0xc2426382250306) (w 0x92c4ce859f0072 0xe61478121037a 0x6ec0f880710301 0x29744fa85830a4a))) (q (q (w 0x10c01c83d5062a 0x20641df8037007a 0xe94067800b05ae 0x151c2ad855f13d2) (w 0x28ec1c480f30a82 0xf941b8833b0956 0x10f40488a3c8073 0xe3404783c9062a)) (q (w 0x2a004c3710012 0x33a038c0f107b2 0x2401c807113d2 0x3b440c40098712) (w 0xdc454e80b30016 0x87c2ad82168073 0x2a038c0390012 0x32405b8071038e)))) (q (q (q (w 0xdc41c480390012 0x1d2a004c389074e 0x9043a5403986e6 0x1d441bb84a880e3) (w 0x1c412087450ea6 0x29ac1d4828f0002 0xf2416d808f01ce 0xe2418a80d1061e)) (q (w 0x100c1fd840507ae 0x4417040018012 0x197c34d85590622 0x1b04361881d0f02) (w 0x132427f81a70d76 0x462b9850d090e 0x1d1415484ed0601 0xebc3a987510022))) (q (q (w 0x46187833305d2 0x7618181f90039 0x1c61c482a913f6 0x97a00ec3a30039) (w 0x441c9883d047e 0x3b401c807104fa 0x741d482ab0016 0x110c16d80890a86)) (q (w 0x29744b380d10792 0x10141eb8389062a 0x4004840307f6 0xff420489668003) (w 0x46018871e8013 0x7638c88690fbd 0x5ca01cc2410e39 0x9f4114407183ee))))) (q (q (q (q (w 0x2462a38228811f 0x22b205bc44506f1 0x3ac09240c9868e 0x40a067c2510796) (w 0x2442b540d181da 0x1344243818e81e3 0x3c42a2802681e7 0x3c6062856b0ade)) (q (w 0xf9c26884f30775 0x118c3d389148207 0x9c405e82268243 0x60605e810a824b) (w 0xe5a0c7c0bf13f5 0xc9c09741bb87ba 0xaa427687c7060e 0x28fc25a838b0a9e))) (q (q (w 0x245c18a41c7892e 0xaa428d840314ba 0x28fc005805b13a6 0x6d20eec1c7076e) (w 0x11c1bd8109010a 0xc1c1988325008a 0x16c2768049092e 0xedc51f800b03ba)) (q (w 0xaa40e3818f13a6 0x1dac3c087d68093 0x207445283b480b7 0x107c28782c50ed6) (w 0x1084286805a831f 0x71e12a82e280b7 0x14b20eeca5d08f5 0x15c06841f186ba)))) (q (q (q (w 0x7940f08ad481a3 0x1aa43c0881d0a1a 0x4ba0f0c6b10d36 0x152c1e0847b05ca) (w 0x10bc21b830c825f 0x14dc53784b283f3 0x267c2cf42178a1a 0x77210fc5710a6a)) (q (w 0x1a622285c100d2 0x1c72003c00702ed 0x776389817784ce 0xc4389817102ed) (w 0xd41ce41778e2a 0x112c2cf402d805a 0x8c627c83aa806b 0x1452125ca7f123d))) (q (q (w 0x244c2ce42518316 0x23400842ab8b36 0x38626680e0811b 0xb863df876f0ec5) (w 0xa2a07fc2d501fd 0x6c44bb42e58a3a 0x10dc21787f08363 0xc062a8822685ff)) (q (w 0xc9605882130451 0x39c047893f0605 0x156c302430381da 0xcee3ec83c6864f) (w 0x3421a3c5530449 0x13e412240d1817a 0x14083801f00c6 0x9dc1e340058182)))))) (q (q (q (q (q (w 0x7e07681070076 0x26b2031c54d044d 0x119a122c27b01ce 0x3a421c42778ee2) (w 0x1f4c00540e581ca 0x2844049896681d3 0xc52049c2d70712 0xd8a16bc44d08a2)) (q (w 0x1c6a1aec55f01d6 0x170c06b436384f6 0x94e129801081af 0x116a1b8c27b154d) (w 0x157c1c743738992 0x9962af826486ef 0x4215cc4510571 0x9ec50643798ef6))) (q (q (w 0x5e00b801086f7 0x69a1c5c27b1281 0x67407141a78a32 0x67626b820881c7) (w 0x1562097c541025d 0x63425242098992 0xc1e0358306871f 0x1c4a1c9c23f053d)) (q (w 0xe5e38c87110092 0x64426282050231 0x1a440e940c7818e 0x1e040e941198da6) (w 0x2045448697103a 0x46431b834505de 0x20628782bf06d6 0x15242a58041019d)))) (q (q (q (w 0x46c161815b02ae 0x5bc075855f08aa 0x46e28781f0819f 0x55e24584e10945) (w 0x2a0adc3fb0629 0x7dc1a5845312e6 0x15840b984df0916 0x7fc0d7417385aa)) (q (w 0x3f42a9833a8323 0x14a411682250182 0x1e0410b869e83a7 0xacc14f41f1903a) (w 0x81606082b483ef 0x247a10bc18d0451 0x27f415d841704e6 0x15ba139c55b138e))) (q (q (w 0xe443ec42b58b92 0xdc01d89c6857f 0xc4c1098216806f 0x63404d856c8077) (w 0xc94005421389d6 0x6b602c8061035a 0xa2c1d982490555 0x12d44fb800a842f)) (q (w 0xc52124c3910f6e 0x133c155c40907fa 0x15f412482168627 0xd540fa805103f6) (w 0x54c222811d0556 0x8ac034800911da 0x14a4005400980f2 0x1414518406984a2))))) (q (q (q (q (w 0x56a03cc55f088a 0x54e23f83a71402 0x7fc04580b5010d 0x21e28589870f62) (w 0xfa42cf826b0dd9 0xac4389408b87ae 0x56e0e28532816b 0x33c27882890115)) (q (w 0xfa421d86ed0236 0x76c25c8815079a 0x15f416e83af0b42 0x1bfc38883690e36) (w 0x33e26285b28117 0x13c40c680e10e31 0x10cc376859f095e 0x1a20edc3d707d2))) (q (q (w 0x1b6421986ed01a2 0x20541b7815d02c2 0x1d941b4857d03b6 0x159435986770d56) (w 0x21c05e80ce81a3 0x1b640c686ed00ce 0x1c6420b815d02c2 0x12b44c5881506de)) (q (w 0x3442e6871f07ce 0x157c1b4871b0ac6 0x1ac434d86b30cee 0x21e16e87110aca) (w 0x1c6404c83a10325 0x624019822d059e 0x574161810104de 0x1c6c2be808b03b6)))) (q (q (q (w 0x1aac3b287bf0abe 0x1ac434d86b30cee 0x24cc16e87110aca 0x21c37f80eb0b42) (w 0x10403b835c8117 0x6f40918155130e 0x16e430b826d064a 0x205438c815d031a)) (q (w 0x1c7c1bb83e7095a 0x24cc075808b0b9a 0x2d41b480870dfe 0x16842b187130e22) (w 0x2bec38b823f05ba 0x2dc0ba82168083 0x854115811d0a42 0x23a03bc5c10afa))) (q (q (w 0xd3c1a9818d01fa 0x85408e8077016e 0x1de222871f0b82 0x2f40bd8a910871) (w 0x13c416984a6810f 0x177c2c88099051e 0x1bb40c683f5066a 0x1dc22780870e32)) (q (w 0x111416e86db0a7e 0x1c6c26986ab0ede 0x6341a3408b8482 0x113c00587190a0a) (w 0x1b6c29f807704a2 0x95438d84d30d56 0x158c26c82410116 0x1c4c388823f0082))))))) (q (q (q (q (q (q (w 0xbcc18d804c8083 0xb041b4818f02fa 0x2a8c29c404d8ed6 0xd7c21340779186) (w 0x262e080088117 0x88c128801f0015 0xc52047c0bd04e2 0x62c00540b7889a)) (q (w 0x34607680e703d6 0xa343bf8005057d 0x162af820301d6 0xa8c0f681f3035d) (w 0x24b44ef818303a6 0x188c164850b0a56 0x174431e8815082e 0x248c49a841d07d2))) (q (q (w 0x57437f84870dda 0x149c0028719011e 0xba436d811700d6 0x1aac3b2855f0036) (w 0x1acc33b86a9103a 0x1c7c2be871b0aca 0x40614d85ec811f 0x23e38b8241011d)) (q (w 0xe642c681130541 0x12cc29a84870736 0xfc4495814f0592 0x189431181790dda) (w 0x18f420b86d90c3e 0x22c1b783750c0e 0x1bfc4918465083a 0x1b6c293800502ba)))) (q (q (q (w 0xf9c38d855f05d2 0x1efc00d808f0482 0x1aa440e86ab0ede 0x1c5c2b286b30cee) (w 0x1605a823f0082 0x2602080090271 0x30407e87e10015 0x764103401b8a7e)) (q (w 0xbe408a80290352 0x2c181818b04a2 0x105407680d108f2 0x5fc00d8247020e) (w 0x1ac29f8527010e 0x104222855f0db6 0x14120823f0012 0x260bd8180800b))) (q (q (w 0x160a680050169 0x1efc3b788810735 0x14389401b87ce 0x6cc02381ea800b) (w 0x1c4426d80b48053 0x11e18c81088083 0x139c18382ad01d1 0x21e28181a505aa)) (q (w 0x8c15c87ff0629 0x8e16a84e700d6 0x13741c883230015 0x1fa416a80ff11da) (w 0xd44005408b89ce 0xc0410881890356 0x49411184af04a2 0x8b2047c271017a))))) (q (q (q (q (w 0x63425180250b26 0x147425d40d18916 0x8440c4800b0382 0x88c25782510602) (w 0x157413880bd024a 0xcb4511822c81d3 0x63425184a5004a 0x1c6207ec48b09c2)) (q (w 0x9a2036c71100da 0x6540128857016e 0x122c270818d01a2 0x3461088224816f) (w 0xcdc0cc81610875 0xfa4231887108d6 0x21a437683690d26 0xebc2d087110e32))) (q (q (w 0x1acc33b86370f7e 0x1a542b286ab0eca 0x23c05bc023016e 0x1c5c002823f0e3e) (w 0x8fc07480b6811f 0x1c7c0478717000a 0x194005408f95f6 0xa3c170406580ba)) (q (w 0x634251838f09e2 0x3ec38c848b09c2 0x2de1f389a30d56 0x2dc388802315f5) (w 0x1c5c047823f000a 0x23e00887148047 0x1ac42040b78046 0xcb412085090db6)))) (q (q (q (w 0x122c0c684a3094a 0x10427380b5057a 0x8fc00280b70b0a 0x49c18940238046) (w 0x106222855d0b82 0x2de00280230e3e 0x12074c44f0d55 0x3a42b240fb81fa)) (q (w 0x22c34a87190e22 0x22c02080b701f6 0x27c011823f000a 0xb942d940058e26) (w 0x8e2a682110716 0x24a2012c2cf0049 0x7c25f404184b2 0x22e1ff80c50b2a))) (q (q (w 0x157c2b185cd047e 0x24fc067409f800a 0xc540b18a07069e 0x314195803b05ae) (w 0x27c11f829f07fe 0x141c4855f04ca 0xb5c0498162813f 0xe4a049c55f1422)) (q (w 0x17341bb8315054a 0x158c04f830f0126 0x1c62049cafb000a 0xca429f800b03ee) (w 0xa3c2b286db0d56 0x11fc1d3889f07ae 0xd3c107823f0e3e 0x24c03c850502c6)))))) (q (q (q (q (q (w 0xb7400283890abe 0x404940798482 0x27a203cc079000a 0xe241c18a03081a) (w 0x8c0c583c48127 0x17342af89f30706 0x1e42b186db0126 0x8e1208005047e)) (q (w 0xe2428282db02a5 0x1403c823f0046 0xe240628a008047 0xc5411f8afb00f3) (w 0x140118451089a 0x1bb40b086fe8047 0x27e05d800a8127 0x2de0b780eb0211))) (q (q (w 0x10941ad85171455 0x144097837a819f 0x170c06b844508f6 0x1ac03b405184f6) (w 0x27e076809e80ef 0x2c23883191369 0x1fe44f4856b0166 0x35e2ad8389097a)) (q (w 0x29638980a50e2d 0x42c074c4890209 0x20452a40fb890a 0x1d9c13986d909ee) (w 0xda428680eb1362 0x10443dc84590016 0xa3c15b80b30e22 0xd0c3f98a43082e)))) (q (q (q (w 0x12f44e787f913d2 0xfbc389871f0712 0xf5c1f483ed07ba 0x121c38b855b04f6) (w 0x1c741b183270e32 0x27c0844081890a 0x1bfc098815d01f6 0x1c4418c8369016e)) (q (w 0x15b439084ef048a 0x1bb451680a51486 0xd8c2ad83d70102 0x206242871d0e2e) (w 0x7410581f10cfd 0x15cc376813b00ee 0x132438f848707ea 0x35c0b687190e26))) (q (q (w 0x1c841b1855b064e 0x1c7404083d700a2 0x8cc039401d890a 0x1ce15d833e80a3) (w 0xc62040c4290241 0x27e0848105015e 0x2be06f80db0ba9 0x19d4212841b01dd)) (q (w 0x2ce0d882950522 0x202a05bc3110371 0x2ce1b4846b0166 0x35e26884d70e85) (w 0x1b638f806d0e25 0x13cc27f82eb1319 0x1c8438d80db8a1a 0x46206bc0d70e32))))) (q (q (q (q (w 0x42415d815d0f9e 0x1b4448a40df938e 0x3ac48f86ff0d1e 0x156c0b189fd0576) (w 0x24c3e840ef8a1a 0x105c06f80eb0dfe 0x14342ad871901de 0x1ff41b1872106d2)) (q (w 0xc64193801d0712 0x12142b684c7048a 0x41a06fc71d0ab6 0x1bfc07581090bba) (w 0x143438988690102 0x91418c832706c6 0x121400e872106d2 0x1fca040c0df0e3a))) (q (q (w 0x1c5c38e80810b92 0x105c3d082768103 0x41c4fe815d017e 0xc843f840df8212) (w 0x10419789310106 0x1a6436182ef12ba 0x1a1c34285110c62 0x124419486d90576)) (q (w 0x5e419987690952 0x25140858287051e 0x3b400580c30752 0x1c6c38f84f301be) (w 0x91418c83270e32 0xe24521827b04ca 0xda42ad856d098e 0xc9c2ad806c8083)))) (q (q (q (w 0x20438b80411486 0x106242871d003a 0x35a036c4fb0215 0x264438f832704f6) (w 0x7402088230ab6 0xd3200ec7110e3a 0x72020c00b01da 0x281200ec71d093a)) (q (w 0xe244a98957000e 0x20da003c27b04ca 0x1f2040c2c50862 0x10c412581190a6e) (w 0x26ec3ba407d858a 0x15c02f800a8107 0x17e4d8806c80af 0x1c54036c07f0e41))) (q (q (w 0x1c5c38e827b003a 0x30c521871c8187 0x3be00e871481bf 0xfbc1e886f30e31) (w 0x3ee38e871f04c2 0x266202fc06700bd 0x6c2f385350d16 0x98416080a906f2)) (q (w 0x17c389401b87de 0x24c38f86d90036 0x5a41b184d10db6 0x30c07d815d02ce) (w 0x1bb438e80df01de 0x1c7200dc7170e22 0x8e438740c386c6 0x3563c0805b01aa))))))))) (q (q (q (q (q (q (q (q (w 0xc2404c81e90051 0x11a41eb8359074e 0x35430a866f08ca 0x47c03583970992) (w 0x15bc2a2879f0db6 0xba413d801d0ada 0x1c74277820b0022 0x66c47f40df8186)) (q (w 0x119445081bb14aa 0x1f406a866f07f2 0x1c8436d83970992 0x30c06f825704ba) (w 0xad203ec01105d2 0x56403e80c389de 0x6c077823d0e3a 0x24c02f86d880fb))) (q (q (w 0x1c7c0ae86db023e 0x7403e816702d2 0x356507871c80fb 0x30a03ec01b00fa) (w 0x1f400d80d50b0a 0x283c390401b8e3a 0x1c5c00d86ec80fb 0xc413387128037)) (q (w 0x1c7400e871f0e2a 0x1e0414e87768063 0xfdc31340c38a1a 0x18bc2c6858b030a) (w 0x1b641b680c30d76 0x10c437f817500be 0xb0401784350856 0x208c3908573072a)))) (q (q (q (w 0xd8c00e871504c2 0x9ec208871d0db6 0x6c38e823d0e22 0x30e379872080bf) (w 0x2a407987e50e32 0x1c4402f871306fe 0x7438a871d06c6 0xc600d803104c2)) (q (w 0x1ed2007c23d001d 0x3c38e405f905e 0x1bb400d803105d2 0x9ec0368716801f) (w 0x15aa018c7150037 0x1c7401885570f3a 0x15143fe4031803a 0x1c7c11e86db0686))) (q (q (w 0x1c4c38e800f0062 0xc600e87150022 0x1b60b780e5013d 0x7401881770e3d) (w 0x61418d86268063 0x14342b9817d0a5a 0x10c421584d10582 0x1a5c31786bb005e)) (q (w 0xdcc3f7811a8153 0x1b437f40d589a2 0x1c5c21186db017e 0x3c11e801d0e2a) (w 0xf5c1be823681bf 0x67414783ad0752 0x2fc3798719090e 0xb0416c86db0e42))))) (q (q (q (q (w 0x3c38e871106c6 0x8f438b80310e2a 0x161429180df003a 0x1b6a05fc71d0062) (w 0x3c05f823d0042 0x1dbc10e833c817f 0xee417b865901c6 0xdfc16080dd0bce)) (q (w 0x8dc14882971532 0xf9c268837f0762 0x1c44389836306d2 0x1c7400e87170e2a) (w 0x57a06fc0bf0062 0xb1c3df876f09fe 0x52441b86cd06ca 0x20453980a10156))) (q (q (w 0x15cc28680ad0842 0x20a040c3e706fe 0x1bfc0ae80d30846 0x20e036810b020e) (w 0x255403a81830051 0x13cc26480830132 0x1b6c03586f30e32 0xdfc007827b09de)) (q (w 0xd8c040872107ce 0x7438a80bf0e26 0x1c5c38e803105d2 0x1c4a00ec0df047a) (w 0x2ec4174031817e 0x1bfc36d809f00da 0x94c09a406d828a 0x7401880ef00da)))) (q (q (q (w 0x3e11e871d001e 0x1c5200ec3db0709 0x18e2018c7210046 0x4f44508959062e) (w 0xfac18e82ec80db 0x2b0c17a407586c2 0x29744a840818fe2 0x27e00287368107)) (q (w 0x1c40b983910111 0x139c04140718ac2 0x3a041c7e900d6 0x234388400f847e) (w 0x5a403640898e26 0xec0488040811b 0xe2402480c5031a 0x103401dc00f03ee))) (q (q (w 0x106007871f07fe 0x3c3f9855b0115 0x1040a8871e8117 0x1c5c16c879e8143) (w 0x1c4409b80f106c6 0x10405087150e3a 0x3c062871f0092 0x183404681b88083)) (q (w 0x14340f08311159e 0x1acc33b86a90f02 0x2361b486b10d36 0x10612080410db5) (w 0x63415483050685 0x1c72050c00f09d6 0x1fc38b40418082 0x1c543d7801a80ff)))))) (q (q (q (q (q (w 0x99c19384eb0142 0x289200dc0410e3e 0xc9418a800b07a6 0xec1ff81f70122) (w 0x1e4007818d018a 0x10c083403b801e 0x7440058059035e 0x9d410882790566)) (q (w 0x13e41148021064a 0x6c2c280c5045a 0x128a020c00f031a 0x1bbc2524079859e) (w 0x6c2c284e102ae 0x1b8a048c00f031a 0x13c1a040a195f6 0x5f4001807505e6))) (q (q (w 0x20743b582c1031e 0x18dc33b801d06d2 0x1aac35486b30ede 0xb741cb871b0aca) (w 0x1c5c12a80910e3a 0x10438a822d05a6 0x314024818d0076 0x3c00d8395091e)) (q (w 0xe7c02640038142 0x19cc3b7876b0c66 0x106417d86710cde 0xe4001401d8582) (w 0x128c1578a228007 0x181424a8543060a 0x6c2c2818d09d6 0x14c2001c00f0006)))) (q (q (q (w 0x7aa00dc00f080e 0xd2201dc00b00c2 0x3440e04041810a 0x6cc0e781a10546) (w 0x1260078059036e 0x9440d981a30545 0x124005803b00c2 0x102024c00f064a)) (q (w 0xa40a183090ffe 0x149c01d81b70366 0xc9404384ed00d6 0x141a014c00f031a) (w 0x3ac05e816f012e 0x7343bb4041801e 0x15cc38d81e5011a 0x117438f80a501fa))) (q (q (w 0x1e04355876f06d2 0x1594358869b0d52 0x3c388800309b6 0x1bb4046871a809b) (w 0x13402484af09c2 0xa438884db0aca 0x172c007845d031a 0xc002803108ba)) (q (w 0xa638e86db0e2a 0x6dc0e8884100f1 0x128c153800f031a 0x122c0c6806b071e) (w 0x1c842638089029a 0x141d7811f016a 0xa436d800f0006 0xa638e82410e3a))))) (q (q (q (q (w 0x5e44dc84730015 0x8b2026c00f017a 0xc3894025804a 0x3c0018024809f) (w 0x441938714804b 0x1722027c029009e 0x161422e8aa90de6 0x84a027c04f0052)) (q (w 0x13c00780290006 0x1b6402b81088053 0x1bb4049816901d6 0x59437f404f82ba) (w 0x2f402689bf0db2 0x3c0ae8245009e 0x13e0078224809b 0x8b202bc00f044d))) (q (q (w 0x3c0654061801e 0x1e600780b080eb 0x302042c00f0171 0x3c0664087801e) (w 0x23600781868113 0x842048c00f0441 0x3c1384097801e 0x2ae00782188143)) (q (w 0xa7a056c00f04e9 0x3c0ea40b1801e 0x2e600782a2816b 0x91a05dc00f05cd) (w 0x3c19c40bf801e 0x32e00783fe8183 0x11ba066c00f0825 0x3c24a40d1801e)))) (q (q (q (w 0x37e00784ac81a7 0x1872071c00f0501 0x3c04d40ef801e 0x3c600784ae8137) (w 0x45a04ac00f0129 0x3c11140f3801e 0x3fe00781d681f7 0xe32084c00f0779)) (q (w 0x3c2304113801e 0x45e007840a822b 0x13e208cc00f04bd 0x3c293411b801e) (w 0x47e007852e823b 0x130a090c00f070d 0x3c0194123801e 0x496007830a8067))) (q (q (w 0x31205ec00f0179 0x3c03d40c5801e 0x49e007818c80f7 0x18a097c00f0a51) (w 0x3c00f4063801e 0x4d6007818a803f 0x6b209bc00f0649 0x3c1284139801e)) (q (w 0x2600780088277 0x8c2034c00f00d1 0x3c063413d801e 0x50e0078204818f) (w 0xea007c00f01f9 0x49c09b84ed142e 0x34c03783048077 0x1242c9802481fb))))))) (q (q (q (q (q (q (w 0x96093815709c2 0x12638d827b09b1 0x2a014c0290e2d 0xf0c13e80ed0286) (w 0x105c29a84b10576 0x50e286870f0b4a 0xa1425b80730dfd 0x20743c08143045e)) (q (w 0x159438d86a90a1a 0x4dc079802505ba 0xa438f81270db6 0x20743c08142804b) (w 0x3ce0b6871c80e7 0x96014871f004a 0xee014803b0db5 0xcfc0ba80c9088d))) (q (q (w 0x1aa403982850dfe 0x171c09b871b0aca 0x161409380290b42 0x9436d82dd0ac6) (w 0xc9c38e403b8076 0x1c4007403b8076 0xc01285850076 0x1c7412080290b42)) (q (w 0x43c106400f864e 0xa5c4048382804b 0x18fa006c00d014e 0x10bc1f083810222) (w 0x1714037403b8af2 0x15bc2a1830501a6 0x1c8c39a84ed0c0a 0x3f2037c1270006)))) (q (q (q (w 0x13b409386050a86 0x1ce00184d880e3 0x23c2c280710e21 0xa4039856300de) (w 0x3c0394029801e 0x13ac04d856c801f 0xa41748127001e 0x27c39a400f8006)) (q (w 0x5ec07480088053 0xc438e406f817a 0xebc26c4031801e 0x30a001c0030062) (w 0x254a001c003001e 0x2c40758a4b13f2 0x3e0018389018a 0xc604280890015))) (q (q (w 0x4141a6813f0199 0x2c09f814080e3 0x1c407680e70182 0x32c062838907be) (w 0x14ac43d40718162 0x245414285a708ce 0x1c6437f80930852 0x1c7c509800f0006)) (q (w 0x1d9419487810cee 0x1c6435586a90d66 0x2c414780cb07ae 0x1c5c51a80030db6) (w 0xc38e8719057a 0x3e38987150072 0x18c0c183d70069 0x2f405080f10176))))) (q (q (q (q (w 0x1e9c07b40358eca 0x294424407388d2 0x4ec07882550e3e 0x3b4073800b026a) (w 0x1dc08386ff02ba 0x2f438b806b0082 0xd438f40418db6 0x21a42b280df0d56)) (q (w 0xe5402086950e22 0xc36d87190e2e 0x24a01ac00f0e3a 0xaf2020c15d012a) (w 0x21c3ec40778006 0x3ac08383c300f2 0x174420b84290dfe 0x1c5c035804100ee))) (q (q (w 0x4a410640418dda 0x17fc30185d300da 0x95405c808d03be 0x19dc4ee80150396) (w 0x1efc1e786810176 0x37c35586b30e3e 0x1a5438888690aca 0xfa436d87190082)) (q (w 0xd400187170dda 0x1c5401c800f0e3a 0x5609a8060801f 0x22400a40358016) (w 0x1ec01a40158016 0x5608b8014806b 0x13f428682cd1595 0x1d943b38885101a)))) (q (q (q (w 0x167c10f84f10d0e 0xa5429b85350ae2 0x17243f987148083 0x52036c00f0b42) (w 0x1fcc50484bd0b2a 0x1e6001871880ef 0x19bc14182fd1585 0x28ac07c80730af2)) (q (w 0x14341b481e708d2 0x1b6c38884871112 0x1dc20b80790e36 0x93c0458343098e) (w 0x1c542ad827b01fe 0x7a039c00f00da 0x1b3200fc55b017a 0x26403bc1830a26))) (q (q (w 0x169403b804e80f7 0x2cc1eb80411216 0x33c280830d033e 0x10628683690b0a) (w 0x256418f80531071 0xa0c2e9860d0c22 0x13d4278804104fe 0xda4286876709ee)) (q (w 0x1ec0274041890e 0x167c485862d00c6 0x2da027c3d708be 0x1a2c34c86cd013a) (w 0x1040b5804f0066 0xda4286876709e2 0x1c442088869090e 0x7c38d87130db6)))))) (q (q (q (q (q (w 0x3ec05080350056 0x1cc03c849d04f6 0xc007806d0e2a 0x1bfc0758106803f) (w 0x4e405981310132 0x1adc36d824f009a 0x1bb4286836907d2 0x1c4c388841110d2)) (q (w 0x9ec039801f0e36 0x1b438a849d0b0a 0x3e38b8003001e 0x7e25e833106e1) (w 0x151406685950155 0xae1a184ef0ade 0x4e38e80130e3d 0x3a019c55312a5))) (q (q (w 0x3c00887130026 0x56c0df8456806b 0x1bb452a892502de 0xf6c1f5876f0d36) (w 0xbc454a86ff07ae 0x232407186ab0d62 0x108451a84d50f26 0x1c7427980c50ae6)) (q (w 0x3c01c86db00f2 0x5c03c4035806a 0x5e00780350e26 0x1b6c03f80c50055) (w 0x5c13d800f0e3e 0xd6403283088057 0xf5c15d84690226 0x1bb40e189c90cde)))) (q (q (q (w 0x143402d84ef1112 0x1fc07f84870992 0x36438f87190e36 0x9ec00784210056) (w 0x1fa015c003002e 0x5c13d800f0f2e 0xac00bc5850b92 0x23c389402b8b42)) (q (w 0x5c015800f075e 0x412007c7170b42 0x344023401781ca 0x1c4a015c17501d6) (w 0x1b6a000c7110002 0x31400b403580de 0x234437f401782ea 0xb2c26c871f002e))) (q (q (w 0x11b201cc3af001e 0x3b41e180418296 0x4bc09d800b0fb2 0x13636484a88017) (w 0xb7c1c18041008d 0x1a4097813b01da 0x17fc0464041801e 0x143426540478ba6)) (q (w 0xa3c0268acc809f 0x13625e89cf082e 0x20743c081fd03e1 0x13438980e10cfe) (w 0x143424380db07ae 0x127438d84110e22 0x15cc38e827b0ab6 0x822026c07909e6))))) (q (q (q (q (w 0x80431181e30fde 0xc4421b87f10c7a 0x14e142850d0e1e 0x127c00cc019008d) (w 0x9434d89df0942 0x16e36686d10eca 0x14c1b3829b0ecd 0x135402d870f085e)) (q (w 0x14e14284870a1a 0x1434387831105fd 0x7e4028405b850a 0x94346860f009e) (w 0x1b5436686cf0bf6 0x14c27b84f500b6 0x1b6412a80b903be 0x1bfc0bf800b050a))) (q (q (w 0xd4015811d0dda 0x1c7c03c824115f6 0x600782e90002 0x1bfc389810100b5) (w 0x2bec0158121013a 0x2074243871f09aa 0x1a6c24f86a90f02 0x28e435587650d62)) (q (w 0x3c03c80010e22 0x2bc016823a8003 0x2a54460863d15c2 0x14f429a853b07e6) (w 0xa5414284930d02 0x1d943df86b50bca 0x1acc31b86ab0076 0x2e00184d50aca)))) (q (q (q (w 0x2b0c02384370095 0x1e04006800b09ee 0x1efc3b2803b004a 0x15940ef86ab0d52) (w 0x1c4412a80b9050a 0x10437686ff0e26 0xd401581210106 0x1e426a824115f6)) (q (w 0x438d871f001e 0x4079871e8003 0x13043764001801e 0x40078241006a) (w 0x13400182bd0e32 0x1b6a000c7150002 0x135400085630072 0x120a005c6a90f02))) (q (q (w 0x36000812d0266 0x1354120800b0ac9 0x22d4492400b80f2 0x60c263825503de) (w 0x46c147856d00ae 0x6c1d685450aa6 0x6e007840700ea 0x3c00881dd0e3d)) (q (w 0x4aa008c00b0002 0x6628684e30032 0x8d440e80550c8d 0x160434486bb0d82) (w 0x1c72012c9251326 0x342c0400b8016 0x932006c001086a 0xfc0d081470882)))))))) (q (q (q (q (q (w 0x15140da87db0086 0x1684277834300ba 0x2a2015c00f0016 0x207420b847d06b2) (w 0x35c326802f07ae 0xe5413d80010b42 0x4438c800f0016 0x7fc23a402d8006)) (q (w 0x143400a802b01a6 0xd0c008871909e6 0x2015c0030016 0x13242868573004a) (w 0xac3884025890e 0x11e4207402b805a 0x13bc02e856f036a 0x35c272802e805b))) (q (q (w 0x7fc015802d0e22 0x96c13180150032 0x3437f802504aa 0x6c26486ed034e) (w 0x42d0871909e6 0x3c13d80110ae6 0x9ec38d80030016 0x17c37f40158016)) (q (w 0x16400486ed001a 0x117436d80690276 0x1c640128255001e 0x26001801106c6) (w 0x3bc0e281c90255 0x14340d3821b0146 0x1324243802506fe 0x1c64389804909e6)))) (q (q (q (w 0xc2b98001075e 0x2c00a80110012 0x42409d80328003 0x297416840098006) (w 0x139c0358569062a 0x2872005c123018a 0x31c4ab400d80ce 0x1c0138953128a)) (q (w 0x99412783890aae 0x1c82003c00304f6 0x154c084400f8002 0x38c171811504aa) (w 0x28d435582bd018a 0x4c57d80030e32 0x3c01180290e2a 0x2bea008c71d0002))) (q (q (w 0x60c03040158042 0x1d9417189df04aa 0x1484145401989e6 0x151c04b85b30b6e) (w 0x11240cb83d70232 0x90c08680808037 0xd5c1f182790a16 0xf40848119016a)) (q (w 0x2ac0928553008a 0x1a6404e801b08ee 0x112424380190d16 0x1c6c07a86d90666) (w 0x3405f8a5d062a 0x5c00581070216 0x1ac08f80c50246 0x5437682bd0046))))) (q (q (q (q (w 0x2bec001871909e6 0x1c5400981710e22 0x8c00880290e2e 0x22005c001001e) (w 0x1aac57d80c5038e 0x1c5438c80131472 0xba400780230052 0xc000800b09b6)) (q (w 0x1438e40098e3a 0x160078009072a 0x15aa004c00100fa 0x1439085570f3e) (w 0x1c4003400b8002 0x277a003c075000a 0xdf40c185d90cae 0x1c6c38c83ab027a))) (q (q (w 0x36001800504f6 0xf5c08c85530751 0xa6431e80dd001a 0x15d40ce828f0526) (w 0x1c38a82c101aa 0x9ec38d848700ea 0x13cc2c2871106d2 0x1c5c004800b0e32)) (q (w 0xc00080050e42 0xdc5058190800f 0x1554018896b0122 0x11542d689450126) (w 0x1fcc00f8265082e 0x13242ab848d0712 0xda438c827b0e36 0x1c5c00287210e22)))) (q (q (q (w 0x462006c0030002 0x1c6406280ad0aa6 0xc002827b0e36 0x1b6c444801c801f) (w 0xa6431e80dd001e 0x15d40ce828f0526 0x3438a82c101aa 0x13cc00386ed07de)) (q (w 0x1324243800b0b0a 0xda413d871b0e32 0x1c5c00280090e22 0x1fcc04740078006) (w 0x1c38981030f3e 0x1c6c38c80090e22 0x438b800504f6 0x1439088230006))) (w 0x2 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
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
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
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
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h28 h32 h44 h56 h58 h59 h64 h91 h96 h108 h120 h122
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u84 := (R (R (R Z4019 u20 20) u32 32) u96 96)
  have u27 := (R (R (R Z4050 u32 32) u91 91) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u53 := (R (R Z4073 u32 32) u96 96)
  have u117 := (R (R Z4074 u32 32) u96 96)
  have good : Claims4 f s2720984 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u56 Z1198 56),Z2362,Z3491⟩,⟨Z359,Z1569,(R Z2486 u108 108),Z3776⟩,⟨(R Z612 u92 92),(R Z1865 u108 108),(R Z2778 u53 53),Z3969⟩,⟨(R Z824 u96 96),(R u57 Z2070 57),(R u121 Z3143 121),(R Z824 u96 96)⟩⟩,⟨⟨(R u65 Z65 65),Z1322,Z2388,Z3613⟩,⟨Z469,(R Z1735 u33 33),(R Z2588 u122 122),Z3835⟩,⟨(R Z665 u69 69),Z1931,Z2852,(R (R Z4078 u32 32) u96 96)⟩,⟨(R u84 Z968 84),(R (R Z2143 u44 44) u58 58),Z3211,(R u84 Z968 84)⟩⟩,⟨⟨(R u65 Z127 65),(R u28 (R u27 Z1404 27) 28),Z2412,Z3668⟩,⟨Z499,Z1773,Z2644,Z3876⟩,⟨Z719,(R u37 Z1972 37),(R u121 Z2935 121),Z4140⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R Z2217 u108 108),Z3293,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R u84 Z181 84),Z1519,Z2444,Z3724⟩,⟨(R u27 Z531 27),(R Z1812 u97 97),(R u84 Z2677 84),Z3933⟩,⟨Z781,Z2022,(R u121 Z3039 121),Z781⟩,⟨(R u21 Z1130 21),Z2336,Z3333,(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1235,Z2369,Z3519⟩,⟨Z402,Z1599,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3784⟩,⟨(R (R Z616 u92 92) u108 108),(R Z1869 u108 108),(R (R Z2803 u117 117) u120 120),Z3974⟩,⟨(R u84 Z920 84),(R u121 Z2093 121),(R (R Z3179 u58 58) u64 64),(R u84 Z920 84)⟩⟩,⟨⟨Z87,(R (R Z1338 u92 92) u122 122),Z2392,Z3639⟩,⟨Z478,Z1752,(R Z2593 u122 122),Z3858⟩,⟨Z672,(R u101 Z1935 101),(R (R Z2856 u117 117) u120 120),Z4106⟩,⟨(R (R Z988 u81 81) u91 91),(R (R Z2167 u108 108) u122 122),(R (R Z3236 u59 59) u64 64),(R (R Z988 u81 81) u91 91)⟩⟩,⟨⟨Z139,(R u85 Z1475 85),Z2416,Z3686⟩,⟨Z503,(R Z1787 u33 33),(R u56 Z2648 56),Z3880⟩,⟨Z740,(R u101 Z1986 101),(R u121 Z2939 121),Z4147⟩,⟨(R u21 Z1081 21),(R Z2221 u108 108),(R (R Z3314 u96 96) u120 120),(R u21 Z1081 21)⟩⟩,⟨⟨(R u84 Z186 84),Z1533,(R (R Z2460 u44 44) u64 64),Z3746⟩,⟨Z543,Z1818,Z2687,Z3940⟩,⟨Z792,(R u56 Z2028 56),(R (R Z3100 u92 92) u122 122),Z792⟩,⟨(R u21 Z1144 21),Z2342,Z3352,(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u121 Z1268 121),Z2374,Z3545⟩,⟨(R u65 Z437 65),Z1723,Z2560,Z3791⟩,⟨Z622,(R u101 Z1891 101),(R u56 Z2813 56),(R (R Z4067 u32 32) u96 96)⟩,⟨Z926,(R u121 Z2106 121),(R (R Z3184 u58 58) u64 64),Z926⟩⟩,⟨⟨(R u1 Z100 1),(R u28 (R u27 Z1347 27) 28),Z2399,Z3653⟩,⟨Z488,Z1756,(R Z2615 u59 59),Z3862⟩,⟨Z684,(R u101 Z1941 101),(R (R u56 Z2884 56) u64 64),Z4114⟩,⟨(R (R u84 Z1037 84) u92 92),Z2181,Z3246,(R (R u84 Z1037 84) u92 92)⟩⟩,⟨⟨Z156,(R u85 Z1493 85),Z2425,Z3712⟩,⟨Z510,Z1797,(R u56 Z2653 56),Z3884⟩,⟨Z751,(R u101 Z1997 101),(R u121 Z2943 121),Z4165⟩,⟨(R u85 Z1104 85),Z2299,Z3318,(R u85 Z1104 85)⟩⟩,⟨⟨(R Z298 u69 69),Z1545,Z2471,Z3759⟩,⟨Z556,(R Z1842 u44 44),Z2753,Z3950⟩,⟨Z807,Z2042,Z3105,Z807⟩,⟨(R u85 Z1159 85),Z2346,Z3447,(R u85 Z1159 85)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1294,Z2383,Z3579⟩,⟨Z459,Z1728,(R Z2567 u58 58),Z3827⟩,⟨Z647,(R u37 Z1907 37),Z2824,(R (R Z4071 u32 32) u96 96)⟩,⟨Z936,(R (R Z2138 u44 44) u58 58),(R Z3205 u122 122),Z936⟩⟩,⟨⟨(R u65 Z117 65),(R u27 Z1358 27),Z2406,Z3661⟩,⟨Z495,(R Z1763 u97 97),Z2630,Z3868⟩,⟨Z700,(R u37 Z1961 37),(R u57 Z2925 57),Z4130⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R Z2194 u44 44) u59 59),Z3261,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R u84 Z175 84),Z1507,Z2432,Z3718⟩,⟨(R u27 Z522 27),Z1801,Z2661,(R (R Z3903 u32 32) u96 96)⟩,⟨Z774,Z2011,(R u121 Z3027 121),Z774⟩,⟨(R u85 Z1110 85),Z2330,Z3325,(R u85 Z1110 85)⟩⟩,⟨⟨Z334,(R Z1550 u96 96),Z2481,Z3763⟩,⟨Z566,Z1847,(R u56 Z2767 56),Z3959⟩,⟨Z814,(R Z2060 u120 120),(R u57 Z3117 57),Z814⟩,⟨(R u85 Z1169 85),Z2354,Z3465,(R u85 Z1169 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R Z1203 u20 20) u32 32),Z2366,Z3495⟩,⟨Z365,(R u27 Z1571 27),(R Z2487 u108 108),Z3778⟩,⟨(R Z613 u108 108),(R Z1866 u108 108),Z2796,Z3970⟩,⟨Z883,(R u57 Z2074 57),(R u121 Z3144 121),Z883⟩⟩,⟨⟨(R u65 Z67 65),Z1331,Z2389,Z3620⟩,⟨Z472,(R Z1737 u33 33),(R Z2589 u122 122),Z3837⟩,⟨(R Z669 u69 69),(R u101 Z1932 101),(R (R Z2853 u117 117) u120 120),Z4103⟩,⟨(R u84 Z969 84),Z2161,(R (R Z3232 u59 59) u64 64),(R u84 Z969 84)⟩⟩,⟨⟨(R u65 Z128 65),Z1447,Z2413,Z3670⟩,⟨Z500,Z1774,Z2645,Z3877⟩,⟨Z720,(R u37 Z1974 37),(R u121 Z2936 121),Z4141⟩,⟨(R u21 Z1077 21),(R Z2218 u108 108),Z3296,(R u21 Z1077 21)⟩⟩,⟨⟨Z182,Z1520,(R (R Z2456 u44 44) u64 64),Z3735⟩,⟨(R u27 Z532 27),(R Z1813 u97 97),Z2681,Z3937⟩,⟨Z784,(R u56 Z2023 56),Z3052,Z784⟩,⟨(R u21 Z1131 21),Z2339,Z3335,(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u57 (R u27 Z1239 27) 57),Z2371,Z3521⟩,⟨Z404,(R (R Z1600 u91 91) u96 96),(R u121 Z2516 121),Z3786⟩,⟨(R (R Z617 u92 92) u108 108),(R Z1870 u108 108),Z2806,Z3979⟩,⟨(R u84 Z923 84),(R u121 Z2096 121),(R (R Z3180 u58 58) u64 64),(R u84 Z923 84)⟩⟩,⟨⟨Z88,(R Z1339 u122 122),Z2394,Z3645⟩,⟨Z479,Z1753,Z2594,Z3859⟩,⟨Z677,(R u101 Z1936 101),(R u56 Z2862 56),Z4107⟩,⟨(R u84 Z1019 84),(R Z2168 u122 122),Z3239,(R u84 Z1019 84)⟩⟩,⟨⟨Z141,(R u85 Z1481 85),Z2418,Z3707⟩,⟨Z504,(R Z1788 u33 33),Z2649,Z3881⟩,⟨Z747,(R u101 Z1987 101),(R u121 Z2940 121),Z4151⟩,⟨(R u21 Z1083 21),Z2222,(R (R Z3315 u96 96) u120 120),(R u21 Z1083 21)⟩⟩,⟨⟨(R u84 Z187 84),Z1536,(R (R Z2461 u44 44) u64 64),Z3752⟩,⟨Z545,Z1819,(R u84 Z2688 84),Z3944⟩,⟨Z795,Z2029,(R (R (R Z3101 u92 92) u108 108) u122 122),Z795⟩,⟨(R u85 Z1156 85),Z2343,Z3412,(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u121 Z1271 121),Z2379,Z3546⟩,⟨(R u65 Z443 65),Z1724,(R Z2562 u58 58),Z3816⟩,⟨(R Z639 u5 5),(R u101 Z1895 101),(R u56 Z2814 56),(R (R Z4068 u32 32) u96 96)⟩,⟨Z927,(R Z2112 u97 97),Z3199,Z927⟩⟩,⟨⟨(R u1 Z103 1),(R u28 (R u27 Z1349 27) 28),Z2400,Z3654⟩,⟨Z489,Z1758,(R Z2616 u59 59),Z3863⟩,⟨Z687,Z1958,(R (R u56 Z2885 56) u64 64),Z4117⟩,⟨(R (R u84 Z1039 84) u92 92),Z2188,Z3258,(R (R u84 Z1039 84) u92 92)⟩⟩,⟨⟨Z159,Z1496,Z2426,Z3713⟩,⟨Z512,Z1798,Z2655,Z3885⟩,⟨Z756,(R u101 Z1998 101),(R u121 Z2944 121),Z4166⟩,⟨(R u85 Z1106 85),(R u101 Z2304 101),Z3319,(R u85 Z1106 85)⟩⟩,⟨⟨Z308,Z1546,Z2475,Z3760⟩,⟨(R Z559 u91 91),(R Z1843 u44 44),(R u56 Z2764 56),Z3952⟩,⟨Z808,Z2048,(R u57 Z3106 57),Z808⟩,⟨(R u85 Z1166 85),Z2347,Z3449,(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1296,Z2385,Z3591⟩,⟨Z460,Z1729,Z2579,Z3829⟩,⟨Z648,(R u37 Z1910 37),Z2849,(R (R Z4072 u32 32) u96 96)⟩,⟨(R u27 Z954 27),(R (R Z2140 u44 44) u58 58),(R Z3206 u122 122),(R u27 Z954 27)⟩⟩,⟨⟨(R u65 Z118 65),(R (R u27 Z1367 27) u59 59),Z2408,Z3663⟩,⟨Z496,Z1765,Z2641,Z3873⟩,⟨Z705,(R u37 Z1969 37),(R u57 Z2926 57),Z4133⟩,⟨(R u85 Z1060 85),(R (R Z2195 u44 44) u59 59),Z3262,(R u85 Z1060 85)⟩⟩,⟨⟨Z176,Z1510,Z2434,Z3719⟩,⟨(R u27 Z524 27),Z1808,(R u56 Z2664 56),(R (R Z3925 u32 32) u96 96)⟩,⟨Z775,Z2016,(R u121 Z3028 121),Z775⟩,⟨(R u85 Z1111 85),Z2332,Z3327,(R u85 Z1111 85)⟩⟩,⟨⟨Z343,(R Z1552 u96 96),(R Z2482 u108 108),Z3769⟩,⟨(R Z587 u44 44),Z1850,(R u56 Z2768 56),Z3960⟩,⟨Z816,(R Z2061 u120 120),(R u57 Z3118 57),Z816⟩,⟨(R u85 Z1170 85),Z2356,Z3467,(R u85 Z1170 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u84 Z1214 84),Z2367,Z3506⟩,⟨Z399,(R u27 Z1572 27),Z2488,Z3780⟩,⟨(R (R Z614 u92 92) u108 108),Z1867,Z2797,Z3972⟩,⟨Z903,(R u57 Z2076 57),Z3158,Z903⟩⟩,⟨⟨(R u65 Z70 65),(R (R Z1336 u92 92) u122 122),Z2390,Z3632⟩,⟨Z474,Z1749,(R Z2591 u122 122),Z3840⟩,⟨(R Z670 u69 69),(R u101 Z1933 101),(R (R Z2854 u117 117) u120 120),Z4104⟩,⟨(R u84 Z972 84),(R (R Z2164 u108 108) u122 122),(R (R Z3233 u59 59) u64 64),(R u84 Z972 84)⟩⟩,⟨⟨(R u65 Z129 65),(R u21 Z1449 21),Z2414,Z3677⟩,⟨Z501,Z1782,Z2646,Z3878⟩,⟨Z723,Z1983,(R u121 Z2937 121),Z4145⟩,⟨(R u21 Z1078 21),(R Z2219 u108 108),Z3302,(R u21 Z1078 21)⟩⟩,⟨⟨(R u84 Z183 84),(R Z1521 u32 32),(R (R Z2458 u44 44) u64 64),Z3737⟩,⟨Z539,(R Z1814 u97 97),(R u84 Z2682 84),Z3938⟩,⟨Z786,(R u56 Z2025 56),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z786⟩,⟨(R u21 Z1133 21),Z2340,Z3339,(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨Z35,(R u57 (R u27 Z1248 27) 57),Z2372,Z3524⟩,⟨(R u1 Z411 1),(R (R Z1601 u91 91) u96 96),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3787⟩,⟨Z618,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u56 Z2811 56),(R (R Z4035 u32 32) u96 96)⟩,⟨(R u84 Z924 84),(R u121 Z2100 121),(R (R Z3181 u58 58) u64 64),(R u84 Z924 84)⟩⟩,⟨⟨(R u1 Z91 1),(R (R Z1340 u92 92) u122 122),Z2395,Z3651⟩,⟨Z480,Z1754,Z2598,Z3860⟩,⟨Z681,(R u101 Z1937 101),(R (R u56 Z2880 56) u64 64),Z4112⟩,⟨(R u84 Z1031 84),(R (R Z2169 u108 108) u122 122),Z3240,(R u84 Z1031 84)⟩⟩,⟨⟨Z150,(R u85 Z1487 85),Z2420,Z3708⟩,⟨Z505,(R Z1791 u33 33),Z2650,Z3882⟩,⟨Z749,(R u101 Z1995 101),(R u121 Z2941 121),Z4152⟩,⟨(R u21 Z1085 21),(R u37 Z2278 37),(R (R Z3316 u96 96) u120 120),(R u21 Z1085 21)⟩⟩,⟨⟨Z284,Z1543,Z2465,Z3756⟩,⟨Z547,(R Z1839 u44 44),(R u84 Z2689 84),(R (R Z3946 u32 32) u96 96)⟩,⟨(R Z798 u32 32),(R u56 Z2030 56),(R (R (R Z3102 u92 92) u108 108) u122 122),(R Z798 u32 32)⟩,⟨(R u85 Z1157 85),Z2344,Z3415,(R u85 Z1157 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z1282 u81 81) u91 91),Z2380,Z3563⟩,⟨(R u65 Z449 65),Z1726,(R Z2563 u58 58),Z3823⟩,⟨(R Z643 u5 5),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u56 Z2815 56),(R (R Z4069 u32 32) u96 96)⟩,⟨Z929,Z2117,Z3200,Z929⟩⟩,⟨⟨(R u1 Z104 1),(R u27 Z1352 27),Z2401,Z3656⟩,⟨Z491,(R Z1760 u97 97),(R Z2618 u59 59),Z3864⟩,⟨Z694,(R u37 Z1959 37),(R u57 Z2923 57),Z4121⟩,⟨(R (R u84 Z1040 84) u92 92),(R (R Z2191 u44 44) u59 59),Z3259,(R (R u84 Z1040 84) u92 92)⟩⟩,⟨⟨(R Z162 u20 20),Z1500,Z2427,Z3715⟩,⟨Z516,Z1799,(R u56 Z2658 56),Z3886⟩,⟨Z772,(R u101 Z2000 101),(R (R u121 Z2945 121) u122 122),Z4167⟩,⟨(R u85 Z1107 85),Z2325,Z3321,(R u85 Z1107 85)⟩⟩,⟨⟨Z309,(R Z1547 u96 96),Z2476,Z3761⟩,⟨(R Z564 u91 91),(R Z1844 u44 44),(R u56 Z2765 56),Z3953⟩,⟨Z810,Z2055,(R u57 Z3111 57),Z810⟩,⟨(R u85 Z1167 85),Z2348,Z3458,(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u28 Z1300 28),Z2386,Z3598⟩,⟨Z463,Z1732,Z2583,Z3830⟩,⟨Z657,(R u37 Z1911 37),Z2850,(R (R Z4076 u32 32) u96 96)⟩,⟨(R u27 Z956 27),(R (R Z2141 u44 44) u58 58),(R Z3207 u122 122),(R u27 Z956 27)⟩⟩,⟨⟨(R u65 Z125 65),(R u28 (R u27 Z1397 27) 28),Z2409,Z3665⟩,⟨Z497,Z1770,Z2642,Z3874⟩,⟨Z709,(R u37 Z1970 37),(R u57 Z2927 57),Z4134⟩,⟨(R u85 Z1062 85),(R Z2196 u59 59),Z3263,(R u85 Z1062 85)⟩⟩,⟨⟨(R u84 Z177 84),Z1517,Z2435,Z3721⟩,⟨(R u27 Z528 27),Z1810,Z2675,Z3931⟩,⟨Z777,(R u56 Z2017 56),(R u121 Z3036 121),Z777⟩,⟨(R u85 Z1112 85),Z2333,Z3328,(R u85 Z1112 85)⟩⟩,⟨⟨Z346,Z1553,(R Z2483 u108 108),Z3774⟩,⟨Z592,Z1851,Z2770,Z3964⟩,⟨Z818,Z2064,(R u121 Z3132 121),Z818⟩,⟨(R u85 Z1171 85),Z2358,Z3475,(R u85 Z1171 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z1232 u96 96) u120 120),Z2368,Z3517⟩,⟨Z400,Z1595,(R u57 Z2490 57),Z3782⟩,⟨(R (R Z615 u92 92) u108 108),(R Z1868 u108 108),(R (R Z2802 u117 117) u120 120),Z3973⟩,⟨(R (R Z904 u17 17) u20 20),(R u57 Z2080 57),Z3166,(R (R Z904 u17 17) u20 20)⟩⟩,⟨⟨(R u65 Z71 65),(R (R Z1337 u92 92) u122 122),Z2391,Z3635⟩,⟨Z477,Z1750,(R Z2592 u122 122),Z3854⟩,⟨Z671,(R u101 Z1934 101),(R (R Z2855 u117 117) u120 120),Z4105⟩,⟨Z981,(R (R Z2166 u108 108) u122 122),(R (R Z3234 u59 59) u64 64),Z981⟩⟩,⟨⟨(R u65 Z130 65),Z1470,Z2415,Z3680⟩,⟨Z502,Z1785,Z2647,Z3879⟩,⟨Z724,(R u101 Z1985 101),(R u121 Z2938 121),Z4146⟩,⟨(R u21 Z1080 21),(R Z2220 u108 108),(R (R Z3312 u96 96) u120 120),(R u21 Z1080 21)⟩⟩,⟨⟨(R u84 Z184 84),Z1532,(R Z2459 u64 64),Z3739⟩,⟨Z542,(R Z1817 u97 97),(R u84 Z2683 84),Z3939⟩,⟨Z790,(R u56 Z2027 56),(R (R Z3099 u108 108) u122 122),Z790⟩,⟨(R u21 Z1142 21),Z2341,Z3341,(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u57 (R u27 Z1251 27) 57),Z2373,Z3525⟩,⟨(R u65 Z434 65),Z1712,Z2541,Z3789⟩,⟨Z621,(R u101 Z1889 101),(R u56 Z2812 56),Z4039⟩,⟨(R u84 Z925 84),(R u121 Z2102 121),(R Z3183 u58 58),(R u84 Z925 84)⟩⟩,⟨⟨(R u1 Z92 1),(R u28 (R u27 Z1346 27) 28),Z2398,Z3652⟩,⟨Z486,Z1755,Z2606,Z3861⟩,⟨Z683,(R u101 Z1939 101),(R (R u56 Z2881 56) u64 64),Z4113⟩,⟨(R (R u84 Z1036 84) u92 92),Z2170,Z3245,(R (R u84 Z1036 84) u92 92)⟩⟩,⟨⟨Z154,(R u85 Z1490 85),Z2424,Z3710⟩,⟨Z506,Z1796,(R u56 Z2652 56),Z3883⟩,⟨Z750,(R u101 Z1996 101),(R u121 Z2942 121),Z4153⟩,⟨(R u85 Z1103 85),(R u37 Z2290 37),Z3317,(R u85 Z1103 85)⟩⟩,⟨⟨Z288,Z1544,Z2469,Z3758⟩,⟨Z551,Z1841,(R u84 Z2693 84),Z3949⟩,⟨Z804,(R u56 Z2031 56),(R (R (R Z3104 u92 92) u108 108) u122 122),Z804⟩,⟨(R u85 Z1158 85),Z2345,Z3439,(R u85 Z1158 85)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1288,Z2382,Z3578⟩,⟨Z455,Z1727,(R Z2565 u58 58),Z3826⟩,⟨Z645,(R u37 Z1906 37),Z2823,(R (R Z4070 u32 32) u96 96)⟩,⟨(R Z934 u81 81),Z2135,Z3204,(R Z934 u81 81)⟩⟩,⟨⟨(R u65 Z116 65),(R u27 Z1353 27),Z2402,Z3658⟩,⟨Z492,(R Z1761 u97 97),(R Z2619 u59 59),Z3866⟩,⟨Z698,(R u37 Z1960 37),(R u57 Z2924 57),Z4123⟩,⟨(R (R u84 Z1041 84) u92 92),(R (R Z2193 u44 44) u59 59),Z3260,(R (R u84 Z1041 84) u92 92)⟩⟩,⟨⟨Z172,Z1506,Z2428,Z3716⟩,⟨Z521,Z1800,(R u56 Z2659 56),Z3896⟩,⟨Z773,Z2009,(R u121 Z3026 121),Z773⟩,⟨(R u85 Z1109 85),Z2329,Z3322,(R u85 Z1109 85)⟩⟩,⟨⟨Z333,(R Z1549 u96 96),Z2477,Z3762⟩,⟨Z565,Z1845,(R u56 Z2766 56),Z3954⟩,⟨Z812,(R Z2058 u120 120),(R u57 Z3112 57),Z812⟩,⟨(R u85 Z1168 85),Z2349,Z3463,(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z1313 u58 58),Z2387,Z3604⟩,⟨Z466,(R Z1734 u33 33),Z2586,Z3833⟩,⟨Z660,(R u37 Z1913 37),Z2851,(R (R Z4077 u32 32) u96 96)⟩,⟨(R (R Z959 u17 17) u20 20),(R Z2142 u58 58),(R Z3209 u122 122),(R (R Z959 u17 17) u20 20)⟩⟩,⟨⟨(R u65 Z126 65),(R u28 (R u27 Z1398 27) 28),Z2411,Z3666⟩,⟨Z498,Z1771,Z2643,Z3875⟩,⟨Z713,(R u37 Z1971 37),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4139⟩,⟨(R u85 Z1066 85),Z2215,Z3291,(R u85 Z1066 85)⟩⟩,⟨⟨Z178,Z1518,Z2439,Z3722⟩,⟨(R u27 Z529 27),Z1811,Z2676,Z3932⟩,⟨Z779,(R u56 Z2019 56),(R u121 Z3037 121),Z779⟩,⟨Z1129,Z2335,Z3331,Z1129⟩⟩,⟨⟨(R Z349 u69 69),(R u27 Z1566 27),(R Z2484 u108 108),Z3775⟩,⟨Z602,Z1856,Z2771,(R (R Z3966 u32 32) u96 96)⟩,⟨Z821,(R u57 Z2067 57),(R u121 Z3137 121),Z821⟩,⟨Z1182,Z2361,Z3488,Z1182⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
