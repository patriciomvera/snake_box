import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1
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
private def s2755209 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 15771762704) (lf 155653) (lf 155653)) (lf 11342766245) (lf 14832771277) (lf 1958123)) (node (node (lf 11342520453) (lf 139649252048936) (lf 11342520453) (lf 11342520453)) (lf 11879686313) (lf 50583239802900) (lf 16712114357)) (node (node (lf 810733704834072708) (lf 126458870415456) (lf 810733704834072708) (lf 810733704834072708)) (lf 68723570810909) (lf 53332555702301) (lf 2072769)) (node (lf 6510092321) (lf 15369543813) (lf 15504023779) (lf 3309885))) (node (node (node (lf 873787397950718084) (lf 10469859356) (lf 873787397950718084) (lf 873787397950718084)) (lf 483363) (lf 7449862223) (lf 1957999)) (node (node (lf 113261375774854) (lf 116561118134336) (lf 113261375774854) (lf 113261375774854)) (lf 1482805) (lf 51682885648454) (lf 2039929)) (node (node (lf 2147663892) (lf 139653412798566) (lf 2147663892) (lf 2147663892)) (lf 9298023808194401697948) (lf 139103322218701) (lf 3178761)) (node (lf 1351717) (lf 15503777927) (lf 9003074085041039229124) (lf 3195211))) (node (node (node (lf 11074183301) (lf 14228414548) (lf 11074183301) (lf 11074183301)) (lf 4094009381) (lf 15101206735) (lf 1941737)) (node (node (lf 5570207763) (lf 15301640259) (lf 5570207763) (lf 5570207763)) (lf 1581237) (lf 136904298930391) (lf 9372081034554964132026)) (node (lf 6936696433977169445004) (lf 1144019871287689390) (lf 6510338127) (lf 3293467)) (node (lf 125906229502117) (lf 972891882010476680) (lf 127008828350631) (lf 3342685))) (node (node (node (lf 11208302727) (lf 16912769148) (lf 11208302727) (lf 11208302727)) (lf 7449600047) (lf 5704933395) (lf 2007267)) (node (node (lf 3557007381) (lf 125358553464916) (lf 3557007381) (lf 3557007381)) (lf 16845856923) (lf 16846135515) (lf 69827176415294)) (node (lf 270365) (lf 811075) (lf 1008928926708973774) (lf 3260715)) (node (lf 127004935774343) (lf 1695939) (lf 15638257833) (lf 3309947)))) (node (node (node (node (lf 548871) (lf 10469269532) (lf 548871) (lf 548871)) (lf 11342766217) (lf 13758931085) (lf 68726792429645)) (node (node (lf 9887797121271134789636) (lf 116560312827956) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 11879653521) (lf 119311307530389) (lf 16443547861)) (node (node (lf 5838659603) (lf 138553498501216) (lf 5838659603) (lf 5838659603)) (lf 95509714816837451367415836) (lf 105180088500219139439820828) (lf 1843393)) (node (lf 123708011454621) (lf 8412670172895966150788) (lf 59930162520101) (lf 3350935))) (node (node (node (lf 4630585349) (lf 139648446742556) (lf 4630585349) (lf 4630585349)) (lf 1532077) (lf 14966989007) (lf 13503516619794991923246)) (node (node (lf 2951623176328392572936) (lf 126456722931776) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 32988906012692) (lf 122610110881991) (lf 8523849851)) (node (node (lf 1269787) (lf 16913358972) (lf 1269787) (lf 1269787)) (lf 69823350956091) (lf 121510330736797) (lf 3260685)) (node (lf 55528894308389) (lf 8486466157489704943750) (lf 9003074083391570215076) (lf 3342667))) (node (node (node (lf 1105927) (lf 15033720928) (lf 1105927) (lf 1105927)) (lf 12684992677) (lf 15101206733) (lf 1908913)) (node (node (lf 10403094675) (lf 876611) (lf 10403094675) (lf 10403094675)) (lf 2040001) (lf 16711885013) (lf 68726792364093)) (node (lf 2214813719) (lf 35738221944865) (lf 8523604059) (lf 3227941)) (node (lf 8412526040113757855906) (lf 1044953874766004360) (lf 9076870068535266164902) (lf 3195245))) (node (node (node (lf 13355901063) (lf 105564391079976) (lf 13355901063) (lf 13355901063)) (lf 1450033) (lf 14430150867) (lf 2023651)) (node (node (lf 5704687637) (lf 136353669906516) (lf 5704687637) (lf 5704687637)) (lf 35738222026781) (lf 14698569883) (lf 2089213)) (node (lf 532513) (lf 1859779) (lf 1843297) (lf 3211569)) (node (lf 1384489) (lf 1925339) (lf 1908965) (lf 10939924496)))) (node (node (node (node (lf 1204357) (lf 105563585773596) (lf 1204357) (lf 1204357)) (lf 8560081976655523119240) (lf 1695823) (lf 16980484325)) (node (node (lf 112710479126669) (lf 126455917625396) (lf 112710479126669) (lf 112710479126669)) (lf 3959857203) (lf 8117540287063797563540) (lf 16712130791)) (node (node (lf 5838659591) (lf 15772450916) (lf 5838659591) (lf 5838659591)) (lf 139100906021021) (lf 139103322218715) (lf 3195139)) (node (lf 303139) (lf 56630687883271) (lf 59930162274341) (lf 3293509))) (node (node (node (lf 4630814725) (lf 12080930868) (lf 4630814725) (lf 4630814725)) (lf 1925295) (lf 13893165199) (lf 16040911023)) (node (node (lf 7674566190327676371080) (lf 138551351017536) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12148056213) (lf 9076798002144061571222) (lf 8523833403)) (node (node (lf 120409073885339) (lf 139654620758136) (lf 120409073885339) (lf 120409073885339)) (lf 8523341883) (lf 1826911) (lf 3260687)) (node (lf 88253503491431971867082756) (lf 13356277897) (lf 56631493189671) (lf 3293521))) (node (node (node (lf 4764803079) (lf 15436374118) (lf 4764803079) (lf 4764803079)) (lf 15906218125) (lf 14027432081) (lf 1007699)) (node (node (lf 14161240211) (lf 16643981379) (lf 14161240211) (lf 14161240211)) (lf 1531963) (lf 6376104027) (lf 563017030879117372)) (node (lf 6375858209) (lf 35738289045536) (lf 8523604047) (lf 3162407)) (node (lf 1368103) (lf 876621) (lf 66527500754985) (lf 3211631))) (node (node (node (lf 2751537159) (lf 117659019165736) (lf 2751537159) (lf 2751537159)) (lf 35737416605737) (lf 14430134419) (lf 2056403)) (node (node (lf 83418980840616371454885892) (lf 125358687682646) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 35738221977645) (lf 68725987057755) (lf 17114800353)) (node (lf 6510092321) (lf 55531042021381) (lf 53332622934048) (lf 3162419)) (node (lf 26940786647049) (lf 6241787981) (lf 2040041) (lf 9664225296)))) (node (node (node (node (lf 1335431) (lf 117658213859356) (lf 1335431) (lf 1335431)) (lf 876589) (lf 5436465167) (lf 16980484269)) (node (node (lf 1171471) (lf 138550545711156) (lf 1171471) (lf 1171471)) (lf 1482931) (lf 9003002018649834291348) (lf 2089207)) (node (node (lf 2214780949) (lf 15435915366) (lf 2214780949) (lf 2214780949)) (lf 139100905971885) (lf 139103053766813) (lf 3285391)) (node (lf 1351843) (lf 15503843527) (lf 486445941139210276) (lf 3227975))) (node (node (node (lf 13221568645) (lf 1597475) (lf 13221568645) (lf 13221568645)) (lf 1417261) (lf 1712209) (lf 9372022478413690945710)) (node (node (lf 1204243) (lf 14362001475) (lf 1204243) (lf 1204243)) (lf 1564839) (lf 123709622509781) (lf 16980598971)) (node (lf 51131384602653) (lf 12953575599) (lf 53332690001999) (lf 3277077)) (node (lf 95119098552453) (lf 14564335813) (lf 468430992672604198) (lf 3178845))) (node (node (node (lf 4764917767) (lf 1925283) (lf 4764917767) (lf 4764917767)) (lf 3288719375) (lf 15101206673) (lf 679987)) (node (node (lf 3556941843) (lf 17046683715) (lf 3556941843) (lf 3556941843)) (lf 4228341811) (lf 8255168603) (lf 2089087)) (node (lf 423372451980984342) (lf 1597507) (lf 140202833862871) (lf 3326247)) (node (lf 10847144907794593103878) (lf 1695949) (lf 15638257893) (lf 3342703))) (node (node (node (lf 9740061023700435124228) (lf 11275165736) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 11215908654132681342992) (lf 51132995625029) (lf 9224480056518695862450)) (node (node (lf 99516339626117) (lf 136353804124246) (lf 99516339626117) (lf 99516339626117)) (lf 68723839311917) (lf 53332555767885) (lf 2072825)) (node (lf 53328528777233) (lf 15369609413) (lf 8302034753247350751392) (lf 3309875)) (node (lf 468396903785332744) (lf 7315497029) (lf 909419) (lf 123154966773776))))) (node (node (node (node (node (lf 286725) (lf 136349106503696) (lf 286725) (lf 286725)) (lf 11879653543) (lf 15906513101) (lf 1925347)) (node (node (lf 11342585993) (lf 105565196386356) (lf 11342585993) (lf 11342585993)) (lf 12953460909) (lf 46734747664404) (lf 16980549861)) (node (node (lf 954862087049461892) (lf 15033262176) (lf 954862087049461892) (lf 954862087049461892)) (lf 68723570745373) (lf 68725987057693) (lf 16980385985)) (node (lf 53330676293649) (lf 125908377247941) (lf 8634112179769926238370) (lf 3326269))) (node (node (node (lf 1089541) (lf 15771861020) (lf 1089541) (lf 1089541)) (lf 876603) (lf 7449731087) (lf 69826438291535)) (node (node (lf 1187857) (lf 117660629778496) (lf 1187857) (lf 1187857)) (lf 33538661834789) (lf 51682885648406) (lf 16712114393)) (node (node (lf 1476558856) (lf 16643981419) (lf 1476558856) (lf 1476558856)) (lf 9298023808193998979228) (lf 123709890863261) (lf 3227913)) (node (lf 29140078370853) (lf 127008023109831) (lf 9003074085041039229092) (lf 3244363))) (node (node (node (lf 13221666949) (lf 14362001443) (lf 13221666949) (lf 13221666949)) (lf 7315234853) (lf 1712335) (lf 1941713)) (node (node (lf 3422740499) (lf 15302418532) (lf 3422740499) (lf 3422740499)) (lf 1482921) (lf 16711885015) (lf 2072701)) (node (lf 8117288054694580748428) (lf 1581121) (lf 8523620447) (lf 3326235)) (node (lf 125905692565637) (lf 1044949476048404616) (lf 9076870068535266394310) (lf 3318163))) (node (node (node (lf 13355786375) (lf 17046683683) (lf 13355786375) (lf 13355786375)) (lf 16040452263) (lf 6107619411) (lf 2007251)) (node (node (lf 5704491029) (lf 126458065109076) (lf 5704491029) (lf 5704491029)) (lf 9224227824150620029082) (lf 14832853147) (lf 69826371108926)) (node (lf 4362346525) (lf 1614019) (lf 1144037465621479638) (lf 3309867)) (node (lf 15503581351) (lf 1794255) (lf 16712016103) (lf 3342715)))) (node (node (node (node (lf 548883) (lf 10940022812) (lf 548883) (lf 548883)) (lf 11879653541) (lf 15906611405) (lf 68726792429613)) (node (node (lf 86321394720901) (lf 117659824472116) (lf 86321394720901) (lf 86321394720901)) (lf 12953460881) (lf 121510599237781) (lf 16443547829)) (node (node (lf 188423) (lf 139653010145376) (lf 188423) (lf 188423)) (lf 106115557187741) (lf 105181121531399715726917660) (lf 1144052860462039232)) (node (lf 105563922071696) (lf 1630279) (lf 55531981545509) (lf 3178821))) (node (node (node (lf 1409392645) (lf 11274616867) (lf 1409392645) (lf 1409392645)) (lf 1925293) (lf 14027448463) (lf 13503584176538449985582)) (node (node (lf 2951695242168969052168) (lf 12885778496) (lf 2951695242168969052168) (lf 2951695242168969052168)) (lf 29140413874196) (lf 122609976533143) (lf 8389615707)) (node (node (lf 10404369013426366930962) (lf 17046683755) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 4362592303) (lf 139103053717661) (lf 3162383)) (node (lf 55528088969221) (lf 14027382981) (lf 9003074085041038983332) (lf 3178833))) (node (node (node (lf 1006706695) (lf 15301640227) (lf 1006706695) (lf 1006706695)) (lf 11611185293) (lf 1712333) (lf 1712305)) (node (node (lf 12013707411) (lf 1925187) (lf 12013707411) (lf 12013707411)) (lf 2039977) (lf 16711950553) (lf 68727664902236)) (node (lf 4228128795) (lf 35738289143856) (lf 69825364418639) (lf 3260709)) (node (lf 8412490009117514285188) (lf 647245) (lf 1908841) (lf 3309933))) (node (node (node (lf 13356032135) (lf 11274838056) (lf 13356032135) (lf 13356032135)) (lf 35737416622121) (lf 14698586323) (lf 2023635)) (node (node (lf 46731190509573) (lf 138552693194836) (lf 46731190509573) (lf 46731190509573)) (lf 68723839311931) (lf 9224371956933029675162) (lf 17114833121)) (node (lf 794657) (lf 1613893) (lf 53332690051153) (lf 3244337)) (node (lf 26940786663461) (lf 1053962173398220994) (lf 15638241449) (lf 92368640737296)))) (node (node (node (node (lf 1335429) (lf 10469531676) (lf 1335429) (lf 1335429)) (lf 385069) (lf 5436465223) (lf 15906676941)) (node (node (lf 918820095555379332) (lf 12080472116) (lf 918820095555379332) (lf 918820095555379332)) (lf 3557187603) (lf 9003002018649834406036) (lf 16712130775)) (node (node (lf 14429642899) (lf 136354743648356) (lf 14429642899) (lf 14429642899)) (lf 139101174472885) (lf 123709890977949) (lf 3227907)) (node (lf 319523) (lf 12027664488512300269574) (lf 486445941139456068) (lf 3342661))) (node (node (node (lf 2508919334607006007301) (lf 12885426211) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 1532067) (lf 16040845519) (lf 17114718415)) (node (node (lf 7674638247921714299016) (lf 139650862661696) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 103915996881045) (lf 9076770979996205891734) (lf 114248139091603012690067514)) (node (node (lf 102265051635858) (lf 139654889193596) (lf 102265051635858) (lf 102265051635858)) (lf 8523341871) (lf 53332690034775) (lf 3293455)) (node (lf 88255274378863047984037892) (lf 14027382921) (lf 61029808136231) (lf 3342673))) (node (node (node (lf 1543626759) (lf 876579) (lf 1543626759) (lf 1543626759)) (lf 8707709976289488437388) (lf 1843409) (lf 1007667)) (node (node (lf 7748434236364146507923) (lf 16644595832) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4228358203) (lf 6241869907) (lf 68726725247036)) (node (lf 6375858199) (lf 35738154827808) (lf 123710025195735) (lf 3211559)) (node (lf 56628003282983) (lf 745551) (lf 66527500738601) (lf 3244399))) (node (node (node (lf 1140924421) (lf 123156577386536) (lf 1140924421) (lf 1140924421)) (lf 35737416605713) (lf 14698569875) (lf 1859795)) (node (node (lf 99516339626131) (lf 126458199326806) (lf 99516339626131) (lf 99516339626131)) (lf 35738221977629) (lf 53332555816989) (lf 2089185)) (node (lf 2214830097) (lf 11953868503918561476612) (lf 53332622835744) (lf 3195187)) (node (lf 57727649128485) (lf 7315529805) (lf 1908905) (lf 13087408144)))) (node (node (node (node (lf 1597575) (lf 123155772080156) (lf 1597575) (lf 1597575)) (lf 385059) (lf 6375989319) (lf 139104127590605)) (node (node (lf 1140973575) (lf 139650057355316) (lf 1140973575) (lf 1140973575)) (lf 12148170899) (lf 1761367) (lf 16577781975)) (node (node (lf 1543675913) (lf 15772467302) (lf 1543675913) (lf 1543675913)) (lf 139100905971869) (lf 123709890928845) (lf 3293443)) (node (lf 1368227) (lf 13893165191) (lf 130307497681061) (lf 3293511))) (node (node (node (lf 10000375941) (lf 1335363) (lf 10000375941) (lf 10000375941)) (lf 3288703013) (lf 53331750412305) (lf 1958125)) (node (node (lf 1543675923) (lf 14362894422) (lf 1543675923) (lf 1543675923)) (lf 1368215) (lf 14564384981) (lf 17114816731)) (node (lf 51131384569877) (lf 17114341567) (lf 69825498701911) (lf 3293461)) (node (lf 125905692598437) (lf 15638143173) (lf 495453140528185382) (lf 3244381))) (node (node (node (lf 4765048839) (lf 16643981347) (lf 4765048839) (lf 4765048839)) (lf 7449485359) (lf 1728595) (lf 67076786634802)) (node (node (lf 5704425491) (lf 17047249022) (lf 5704425491) (lf 5704425491)) (lf 4501284810151336230938) (lf 6376087579) (lf 69826438225983)) (node (lf 423372451980984334) (lf 565315) (lf 140202833862863) (lf 3162411)) (node (lf 11745435815) (lf 1679555) (lf 128108608659625) (lf 3252619))) (node (node (node (lf 9731907719) (lf 15771959336) (lf 9731907719) (lf 9731907719)) (lf 11879702697) (lf 51132995624981) (lf 16980582645)) (node (node (lf 117108525670533) (lf 138552827412566) (lf 117108525670533) (lf 117108525670533)) (lf 68723839311901) (lf 68725987057749) (lf 16980582625)) (node (lf 53330676293661) (lf 13758931077) (lf 1859683) (lf 3178813)) (node (lf 468400752277372936) (lf 7315628109) (lf 876643) (lf 125353990062096))))) (node (node (node (node (node (lf 155655) (lf 138548129792016) (lf 155655) (lf 155655)) (lf 97318121824393) (lf 14832738501) (lf 2056427)) (node (node (lf 756683911430455428) (lf 12080144436) (lf 756683911430455428) (lf 756683911430455428)) (lf 11879686289) (lf 50583239688212) (lf 16980549845)) (node (node (lf 1237015) (lf 15772418144) (lf 1237015) (lf 1237015)) (lf 95507501207548606221221916) (lf 68725718556749) (lf 2040033)) (node (lf 106113677893777) (lf 125907840311429) (lf 1876069) (lf 3244351))) (node (node (node (lf 1409359877) (lf 136349911810076) (lf 1409359877) (lf 1409359877)) (lf 10994736881380318609442) (lf 4058707078566841466894) (lf 69826438291503)) (node (node (lf 26939175854089) (lf 123158187999296) (lf 26939175854089) (lf 26939175854089)) (lf 33538661720085) (lf 47834259308566) (lf 2040025)) (node (node (lf 2147663880) (lf 16644923512) (lf 2147663880) (lf 2147663880)) (lf 1564735) (lf 139103322218653) (lf 3326217)) (node (lf 55528357437477) (lf 118211393151111) (lf 8707908163813707907236) (lf 3260747))) (node (node (node (lf 13221798021) (lf 14362632278) (lf 13221798021) (lf 13221798021)) (lf 7315365933) (lf 123709085573265) (lf 1941681)) (node (node (lf 5570224147) (lf 15435874371) (lf 5570224147) (lf 5570224147)) (lf 2039989) (lf 15101272277) (lf 68727732019293)) (node (lf 8117414155484147122316) (lf 35738356260913) (lf 69825364451415) (lf 3178789)) (node (lf 125906229436549) (lf 1044953874094915720) (lf 9076870068535266394278) (lf 3228003))) (node (node (node (lf 10134610055) (lf 17046986878) (lf 10134610055) (lf 10134610055)) (lf 16040583343) (lf 5839151123) (lf 2007219)) (node (node (lf 3556941829) (lf 14227955796) (lf 3556941829) (lf 3556941829)) (lf 1548349) (lf 16846151899) (lf 140203773386943)) (node (lf 6509830173) (lf 1630403) (lf 1144037465621479630) (lf 3326251)) (node (lf 15503515783) (lf 1925327) (lf 15638257833) (lf 85771570872336)))) (node (node (node (node (lf 9518817198302440767492) (lf 92369446043676) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 97318121808009) (lf 15906480269) (lf 13429720636300764741676)) (node (node (lf 112709673787525) (lf 123157382692916) (lf 112709673787525) (lf 112709673787525)) (lf 7084346957107568115856) (lf 134704470204565) (lf 16443416757)) (node (node (lf 712727) (lf 126459138850916) (lf 712727) (lf 712727)) (lf 103916399665309) (lf 105181121517887267174711324) (lf 3162371)) (node (lf 123158188531856) (lf 56630687948871) (lf 59930430971973) (lf 3195205))) (node (node (node (lf 2483200005) (lf 11275624488) (lf 2483200005) (lf 2483200005)) (lf 1433763) (lf 14966972615) (lf 17114718439)) (node (node (lf 2951695242168969035784) (lf 15772155968) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 32988905898004) (lf 9076798002144061571270) (lf 8389615675)) (node (node (lf 102814874558611) (lf 17047576702) (lf 102814874558611) (lf 102814874558611)) (lf 69823350956079) (lf 139103053652125) (lf 3211535)) (node (lf 55528894341157) (lf 14564253893) (lf 1892455) (lf 3211601))) (node (node (node (lf 1543577607) (lf 15302156388) (lf 1543577607) (lf 1543577607)) (lf 15906218149) (lf 15101206733) (lf 1071986469257216176)) (node (node (lf 14161191059) (lf 1597547) (lf 14161191059) (lf 14161191059)) (lf 12953493673) (lf 1117015867454570708) (lf 68727664902204)) (node (lf 4228128791) (lf 35738289143840) (lf 6376054863) (lf 3309861)) (node (lf 8412526037914533249156) (lf 630851) (lf 66527500755045) (lf 3342701))) (node (node (node (lf 1122313) (lf 13087604776) (lf 1122313) (lf 1122313)) (lf 26941189333009) (lf 14295916691) (lf 2023603)) (node (node (lf 46732801187861) (lf 139652204838996) (lf 46732801187861) (lf 46732801187861)) (lf 68723570860085) (lf 1810525) (lf 17114833089)) (node (lf 4362346513) (lf 55531042086981) (lf 53332690051105) (lf 3260721)) (node (lf 22542605918217) (lf 1679437) (lf 16712016101) (lf 98965710602256)))) (node (node (node (node (lf 1597573) (lf 13087506460) (lf 1597573) (lf 1597573)) (lf 368675) (lf 6376005711) (lf 15906676909)) (node (node (lf 918828891648401540) (lf 15772057652) (lf 918828891648401540) (lf 918828891648401540)) (lf 3959840787) (lf 9002984002601856041108) (lf 17114783975)) (node (node (lf 14429642887) (lf 138553766936676) (lf 14429642887) (lf 14429642887)) (lf 106115557073053) (lf 139103053766869) (lf 3252619)) (node (lf 417827) (lf 12027736546106338197510) (lf 486445941139456036) (lf 3162439))) (node (node (node (lf 10000343173) (lf 12886237248) (lf 10000343173) (lf 10000343173)) (lf 1925307) (lf 16040714383) (lf 17114718383)) (node (node (lf 7674638256168252850316) (lf 14227767363) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 9002857884217955877012) (lf 9076798002144061472918) (lf 17114833147)) (node (lf 119859250946194) (lf 11732696719620923932718) (lf 69825498701915) (lf 3178773)) (node (lf 88255274414894044026257412) (lf 15638143175) (lf 495453140528414790) (lf 3162451))) (node (node (node (lf 2617368583) (lf 1925155) (lf 2617368583) (lf 2617368583)) (lf 3288719399) (lf 15101206673) (lf 811091)) (node (node (lf 1220629) (lf 16912449603) (lf 1220629) (lf 1220629)) (lf 4094124083) (lf 8255152219) (lf 16980484285)) (node (lf 279240770828025870) (lf 1581247) (lf 140202833862875) (lf 3227943)) (node (lf 56627600613383) (lf 876623) (lf 15638257893) (lf 3285391))) (node (node (node (lf 2751537157) (lf 125355600674856) (lf 2751537157) (lf 2751537157)) (lf 35737416572945) (lf 8043744303020015894674) (lf 1859763)) (node (node (lf 117108525670547) (lf 14362173526) (lf 117108525670547) (lf 117108525670547)) (lf 68723839311925) (lf 68725718605909) (lf 2089153)) (node (lf 4362346525) (lf 11953940561512599404548) (lf 53332488618016) (lf 3227955)) (node (lf 57727649128457) (lf 5436448781) (lf 1925227) (lf 116557896908816)))) (node (node (node (node (lf 1335443) (lf 125354795368476) (lf 1335443) (lf 1335443)) (lf 483375) (lf 7449731143) (lf 139104127590573)) (node (node (lf 5301739535) (lf 12885450816) (lf 5301739535) (lf 5301739535)) (lf 1532083) (lf 52232641470535) (lf 2023655)) (node (node (lf 2214764553) (lf 136354877866086) (lf 2214764553) (lf 2214764553)) (lf 139100905906333) (lf 139103322218709) (lf 3326211)) (node (lf 1466531) (lf 15503909063) (lf 128108474179749) (lf 3342663))) (node (node (node (lf 11074117765) (lf 1597603) (lf 11074117765) (lf 11074117765)) (lf 4094042157) (lf 53331750395921) (lf 16040960209)) (node (node (lf 1812111379) (lf 15033172035) (lf 1812111379) (lf 1812111379)) (lf 12819161239) (lf 136903762043093) (lf 17114816699)) (node (lf 3394471143134332141588) (lf 17114325179) (lf 6510338135) (lf 3244315)) (node (lf 125906229469349) (lf 14564237449) (lf 495452590436827174) (lf 3277149))) (node (node (node (lf 9597689991) (lf 16644333688) (lf 9597689991) (lf 9597689991)) (lf 4228243495) (lf 5839167571) (lf 2023669)) (node (node (lf 46732801122323) (lf 117661971955796) (lf 46732801122323) (lf 46732801122323)) (lf 12685107355) (lf 4501428942933745877018) (lf 69827176546398)) (node (lf 423372451980951566) (lf 581699) (lf 140202699612375) (lf 3195179)) (node (lf 127005338443943) (lf 1794253) (lf 16712016103) (lf 3187075))) (node (node (node (lf 11342520455) (lf 136350717116456) (lf 11342520455) (lf 11342520455)) (lf 11879702673) (lf 51132995510293) (lf 16712114405)) (node (node (lf 117110136348821) (lf 139652339056726) (lf 117110136348821) (lf 117110136348821)) (lf 33538661785629) (lf 53332555767837) (lf 16980582593)) (node (lf 4362346513) (lf 15369674949) (lf 6913040483) (lf 3195197)) (node (lf 468400752277356552) (lf 6241755149) (lf 1007723) (lf 126453501706256))))) (node (node (node (node (node (lf 286727) (lf 139647641436176) (lf 286727) (lf 286727)) (lf 128104984289447) (lf 15906480325) (lf 1941613)) (node (node (lf 9887797121270329483268) (lf 13087703092) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12953460905) (lf 121510599237843) (lf 16980549813)) (node (node (lf 188435) (lf 136354475212896) (lf 188435) (lf 188435)) (lf 95509714830349899919622172) (lf 68725718556701) (lf 2040001)) (node (lf 123705863938193) (lf 125908377182341) (lf 59930162520133) (lf 3277119))) (node (node (node (lf 2483101701) (lf 138548935098396) (lf 2483101701) (lf 2483101701)) (lf 1433773) (lf 14027448519) (lf 69826438094895)) (node (node (lf 44533509398541) (lf 125357211287616) (lf 44533509398541) (lf 44533509398541)) (lf 32988906012708) (lf 51682885550102) (lf 2056315)) (node (node (lf 2147647496) (lf 16912449643) (lf 2147647496) (lf 2147647496)) (lf 4362592315) (lf 139103053717709) (lf 3195149)) (node (lf 29139809902597) (lf 127008023044231) (lf 9003056068993060733092) (lf 3293515))) (node (node (node (lf 7231862348606289805445) (lf 15033172003) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11879686309) (lf 14027448465) (lf 15906513073)) (node (node (lf 10134659219) (lf 15436636262) (lf 10134659219) (lf 10134659219)) (lf 1581225) (lf 136904298930389) (lf 68727731888189)) (node (lf 8117414157133615890572) (lf 35738356162593) (lf 6376087639) (lf 3195173)) (node (lf 6641602578041397330052) (lf 1044953874766020744) (lf 9076843046387410583718) (lf 3178861))) (node (node (node (lf 13355835527) (lf 98967321215016) (lf 13355835527) (lf 13355835527)) (lf 8781505959783715618958) (lf 102157552558725185994768402) (lf 2056439)) (node (node (lf 5704425477) (lf 15772319828) (lf 5704425477) (lf 5704425477)) (lf 35738222026805) (lf 14967070875) (lf 9408965512754617893054)) (node (lf 270353) (lf 1728707) (lf 1144037465621446862) (lf 3178801)) (node (lf 8486285992611741450374) (lf 1794243) (lf 16712016101) (lf 9663963152)))) (node (node (node (node (lf 1106053) (lf 98966515908636) (lf 1106053) (lf 1106053)) (lf 11342749833) (lf 8707854109071898083468) (lf 13429788191944845393964)) (node (node (lf 95118293082253) (lf 125356405981236) (lf 95118293082253) (lf 95118293082253)) (lf 1466419) (lf 9003002018649834406084) (lf 17114800375)) (node (node (lf 5838659591) (lf 15301697636) (lf 5838659591) (lf 5838659591)) (lf 139100906021045) (lf 123709890978005) (lf 3187075)) (node (lf 1335331) (lf 56630151012359) (lf 57731139018789) (lf 3227973))) (node (node (node (lf 4630683653) (lf 12080021539) (lf 4630683653) (lf 4630683653)) (lf 1532079) (lf 16040714439) (lf 16040911055)) (node (node (lf 6493974569610265067656) (lf 136352327729216) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12685058213) (lf 8191327264458147414166) (lf 8523833435)) (node (node (lf 120407060603027) (lf 138555109113976) (lf 120407060603027) (lf 120407060603027)) (lf 8523358271) (lf 9298167940976811278492) (lf 3244303)) (node (lf 55528894275589) (lf 15637995717) (lf 61029942616135) (lf 3244369))) (node (node (node (lf 2617319431) (lf 15435874339) (lf 2617319431) (lf 2617319431)) (lf 15906349229) (lf 123709085556881) (lf 1007715)) (node (node (lf 10403111059) (lf 1925315) (lf 10403111059) (lf 10403111059)) (lf 136352328220840) (lf 1794139) (lf 68727664771132)) (node (lf 6375612439) (lf 292768064666468384) (lf 8523604055) (lf 3326245)) (node (lf 8412526040113556504708) (lf 745549) (lf 57731273498665) (lf 3162479))) (node (node (node (lf 1140924423) (lf 116559507521576) (lf 1140924423) (lf 1140924423)) (lf 35737416622097) (lf 14698602707) (lf 2056419)) (node (node (lf 46732801122309) (lf 123159664394326) (lf 46732801122309) (lf 46732801122309)) (lf 68723570860061) (lf 53332555817045) (lf 2089209)) (node (lf 6509830161) (lf 46734412128261) (lf 53332622934096) (lf 3309873)) (node (lf 26940786663433) (lf 5436448837) (lf 15638241449) (lf 105562780467216)))) (node (node (node (node (lf 1204359) (lf 116558702215196) (lf 1204359) (lf 1204359)) (lf 483373) (lf 7449747535) (lf 16980484301)) (node (node (lf 918828892453707908) (lf 136351522422836) (lf 918828892453707908) (lf 918828892453707908)) (lf 11289668610479358230546) (lf 9003002017000365523092) (lf 17114783959)) (node (node (lf 117657878806662) (lf 139653278580836) (lf 117657878806662) (lf 117657878806662)) (lf 103915996946589) (lf 121510733455517) (lf 3260675)) (node (lf 811043) (lf 14430101703) (lf 468429893160960036) (lf 3211591))) (node (node (node (lf 11074084997) (lf 548899) (lf 11074084997) (lf 11074084997)) (lf 1053944579064430754) (lf 8781650092566125265038) (lf 140203773452463)) (node (node (lf 7674638256168252833928) (lf 14228676692) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1466535) (lf 9076798001593970114710) (lf 16980599003)) (node (lf 1286173) (lf 12953575611) (lf 6510338139) (lf 3195157)) (node (lf 99517413531813) (lf 15637995657) (lf 495453140528414758) (lf 3277139))) (node (node (node (lf 2617434119) (lf 1335403) (lf 2617434119) (lf 2617434119)) (lf 4228259887) (lf 1712273) (lf 811059)) (node (node (lf 1946329107) (lf 16913031292) (lf 1946329107) (lf 1946329107)) (lf 4094124059) (lf 6376087635) (lf 9335178535360133824700)) (node (lf 423355958903881742) (lf 1581233) (lf 123710025162959) (lf 3309863)) (node (lf 10846892702916925472774) (lf 12175328519692063703106) (lf 136904835916005) (lf 3309935))) (node (node (node (lf 2751602697) (lf 126455112319016) (lf 2751602697) (lf 2751602697)) (lf 11215841098488869093392) (lf 1744981) (lf 1728691)) (node (node (lf 117110136283283) (lf 15772336214) (lf 117110136283283) (lf 117110136283283)) (lf 35738221912093) (lf 68725718605853) (lf 17114603713)) (node (lf 6509830173) (lf 14295867589) (lf 15101304993) (lf 3277107)) (node (lf 468400752277372964) (lf 6241755205) (lf 893035) (lf 117657408552976)))) (node (node (node (node (lf 1597587) (lf 126454307012636) (lf 1597587) (lf 1597587)) (lf 876591) (lf 5302181903) (lf 9298226494919463764140)) (node (node (lf 9961593105863934074886) (lf 13087801408) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 1466515) (lf 52232641372183) (lf 2023639)) (node (node (lf 17593662603272) (lf 138553901154406) (lf 17593662603272) (lf 17593662603272)) (lf 9298023808194401697964) (lf 123709890928797) (lf 3350935)) (node (lf 1859747) (lf 14430036103) (lf 130307497435301) (lf 3162443))) (node (node (node (lf 13221601413) (lf 14227767331) (lf 13221601413) (lf 13221601413)) (lf 7315267629) (lf 1513254010252525584) (lf 1958097)) (node (node (lf 3422724115) (lf 15033983072) (lf 3422724115) (lf 3422724115)) (lf 1107989973884518550) (lf 15101272279) (lf 16846119099)) (node (lf 3394471143134332092428) (lf 17114325167) (lf 69825498701903) (lf 3277083)) (node (lf 125905424130181) (lf 1044953874766020804) (lf 128108608413863) (lf 3293533))) (node (node (node (lf 10134560903) (lf 16912449571) (lf 10134560903) (lf 10134560903)) (lf 7449468967) (lf 6107603027) (lf 2056437)) (node (node (lf 1946329093) (lf 123159530176596) (lf 1946329093) (lf 1946329093)) (lf 12550824091) (lf 14967087323) (lf 69827176546366)) (node (lf 1318945) (lf 680003) (lf 140202699579599) (lf 3244331)) (node (lf 15503532199) (lf 1925325) (lf 1908967) (lf 3219847))) (node (node (node (lf 9731907717) (lf 138549740404776) (lf 9731907717) (lf 9731907717)) (lf 97318390276241) (lf 50583239802948) (lf 16712114389)) (node (node (lf 117110136283269) (lf 125359358771296) (lf 117110136283269) (lf 117110136283269)) (lf 68723570810925) (lf 68725987057741) (lf 2072801)) (node (lf 6509830161) (lf 14295801989) (lf 106993846205060452603936802) (lf 3277117)) (node (lf 97318121824421) (lf 14027432133) (lf 1941739) (lf 9664552976))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1282359c5fd0d65 0x48249ac38d0a72 0x1aa4370493781d2 0x24ee22e84a29273) (w 0x24f6124824b0281 0x24fe365865108fd 0x2524a0c6510dc1 0x1a341c449438812)) (q (w 0x14f425349458d16 0x252607482a8928f 0x252e34b855f0959 0x324a6c4ff0ae1) (w 0xafa4a7c07100ea 0x19842d5426384c6 0x19d42e245a58b4a 0xb7409a45ab8cda))) (q (q (w 0x128a0a1c143028e 0x3d401042dd8cb2 0x254624784930086 0x124624c86630921) (w 0x120224cc6710925 0x1a5c258495388ba 0x255e35486ce92ab 0x12be257866b0969)) (q (w 0x125225ac557072e 0x256e07f895986fe 0x251a4aec0e10551 0x18444704947821a) (w 0x1bec452495f91d6 0x15f42da49618dfa 0x22bc26488a092c7 0x259e3ef87a092cb)))) (q (q (q (w 0x1b724b4c39d0965 0x25b6250896b8ca2 0x8da4b7c377091d 0x6640db81bd1222) (w 0x1c6638c8730836f 0x1242398c5cd11fd 0x1a14444497186ee 0x1f0c3d349738d0e)) (q (w 0x25d611283d70ec6 0x25de3008635046d 0x107e20f842312d9 0x1d92211c39f0041) (w 0x124a3b2c2250e3e 0x195c2cb496d88d2 0x14ac342849292f3 0x145c29483ea92f7))) (q (q (w 0x2174469802092fb 0x14a407a849091a7 0x14ec2b9497f86ee 0x260e34e85c89303) (w 0xcf411b498583be 0x108e1b28422930f 0x1b824c4c45d0905 0x1964241498b8d5e)) (q (w 0x1d8e3b18224931b 0x13aa4c7c42f0c71 0x128a4c8c473025e 0xc0436749939282) (w 0x25f44a849958a06 0x25f60d482ac92a3 0x228a4cbc1df10e2 0xc0417988fb0dfa))))) (q (q (q (q (w 0x11ac20583ea8dfb 0x71c02084950922 0x16842d38201049a 0x1bf44cb88f106fa) (w 0x23dc0cd888b01c2 0x138433c440b8cfe 0xddc07d84908dfb 0x11b41f580210a52)) (q (w 0x25c24a8c95108d6 0x1b41e449978a52 0x1c1c45149998872 0x267627686ce9337) (w 0x19e24cfc37d0b4d 0x112c1e449a18d7e 0x1b3a4d2c3771347 0x196415449a78ca6))) (q (q (w 0x26ae29d84a09353 0x15c24d6c53d0941 0x26c629d89af82e2 0x1f424d9c2f50d9d) (w 0x18a44b3c3d712ce 0x26de0d081f6936b 0x5c44dcc32f06a1 0x1c4a4dec2691377)) (q (w 0x343af89bf8fb6 0xc3c18c82369383 0xc661978938861f 0x344dfc9bf0f45) (w 0x181c36649c387ae 0x271e3ed87a2938b 0x16524dfc9bf07ad 0x186c2d049c98c9e)))) (q (q (q (w 0x272e04880b08c37 0xc46188831d046d 0x15ca4e6c1a90b2d 0x1c7c38e49cf8a86) (w 0x1c7e14d80d28e3b 0x274623f86550b25 0x1afc4e9c29d0cf1 0x1fc1e449d588de)) (q (w 0x27660d481f693af 0x19e24edc5310631 0x3b424049dd8d6e 0x1aa44d949df89fa) (w 0x278e35e823693c3 0x6044f2c2f506a5 0x27a6086812493cf 0x4924f5c2c91141))) (q (q (w 0x38c40749ed820a 0x27c621c857493df 0x12024f9c6070d95 0x1c4c00649f58ca2) (w 0x19f42d047138e2a 0x27de16488b28e2b 0x27e615586590901 0x15c24fdc2c51135)) (q (w 0x1dc09249fd8a86 0x280623789a093ff 0x1b2a501c7650fb1 0x3542424a0587f2) (w 0x28260ee8236940f 0xaa24e0c9c10449 0x26cc17a80e90ca6 0x282e43488671367)))))) (q (q (q (q (q (w 0x892506c6ef1135 0x1944365475f8ebe 0x193c2c94a0f8902 0x1e8e3d183d69423) (w 0xc3618b830d046d 0x20a2509c6ef1259 0x19443674a158dde 0x24ca50cc47f142f)) (q (w 0x168a50dc6ef0df2 0x26341554a1d8c22 0x288607482aa943f 0x20424f7c0e913dd) (w 0x1b82511c18102ee 0x1c340064a258ca6 0x3a4093470d8e1e 0xe2c4d58a1a8e1f))) (q (q (w 0x28a60868120944f 0xe7447d845d144d 0x28ae38388b0944f 0x15c2516c38b128d) (w 0x5dc2b84a2f89fa 0x28ce0b58a289463 0x266a51ac105094d 0x18144f14a379366)) (q (w 0x6440ca8a2093c7 0x28b427d8a369473 0x14c42b84a37873a 0x28dc162888a9477) (w 0x289e1ce8a27145a 0x482516c29d05c5 0x1be45134a3781aa 0x18a41948a02944f)))) (q (q (q (w 0x280e36e86e104c2 0x49a51ec3870b4d 0x105c2b94a3f81ca 0x1b744f282711406) (w 0x604472883f0b5a 0x23b435487071142 0x1bbc476853b0dde 0xb1444481df10de)) (q (w 0x290637c8a2711d6 0x23724e2c2f51389 0x289e5138a41073a 0x66c1b284c912a1) (w 0xaa24a8c67f00d6 0xa3c1544a41934e 0x11ac35d86791487 0x291e32c89aa948b))) (q (q (w 0x25424cac6a91329 0x289c4ca88110732 0x1bbc38388b3115a 0x1242515c6f91456) (w 0x25f448a4a49870e 0x201422b83c906fa 0x604093806d00ee 0x209c07082f30992)) (q (w 0x289c2df839912a2 0x77c43f89291456 0x26742474a4b8df2 0x2676353867106ee) (w 0x3541be897d1039 0xfac2708493091e 0x254440684c9133a 0x181417a867f06ca))))) (q (q (q (q (w 0x54c1a6499d8ce2 0x292c1cc899c949b 0x267651381df1456 0x293e19785431271) (w 0x2946438853b1101 0x294e236829f0cf1 0x283252ac1df10d1 0x203c28185710a76)) (q (w 0x225444189510302 0xe741cc82c51116 0x253a506ca270592 0x24ac43188d9137e) (w 0xddc1f58a4514a2 0xfd421c85390792 0x15c4036810909b6 0x48409e813f0aea))) (q (q (w 0x140c2058995024e 0xb142e0836501c2 0xbd40c082cb073a 0x1a4426483991456) (w 0x2834513867f0b7e 0x116c4d58a14827b 0x4f44ce88190cf2 0xe742e0838b12a2)) (q (w 0x19fc3488399056e 0x284a09eca0d144e 0x23dc33c845b1356 0x17041c5813d0c0a) (w 0x19fc34882b7073a 0x292c44c413d944e 0x4f637c82c5027a 0xaa21fac52b0925)))) (q (q (q (w 0x11a4258440b81da 0xb8416f867889b7 0xb8629e89ae85bf 0xcf635e833d0dcd) (w 0x12822dfc27506a5 0x8a419145c18ca2 0x3a415643218642 0x253e0d082ac8647)) (q (w 0x242a4a8c36b0921 0x12524cac13d0e0a 0x5d41a9499d88d2 0x1bbc4ca49bf85f6) (w 0x153c19786e0932b 0xaac32b8594941b 0x285628384809427 0x289e25f84530781))) (q (q (w 0x1a442eb85810b8d 0x4400781169457 0x292e2ab84ac948b 0x295e23785530959) (w 0x44c52cc4710965 0x44c4694a5b8d3e 0xc2c18a823694bb 0x1e363ef878c862b)) (q (w 0x18944ba4a5f8f5a 0x114c1e44a618c46 0x29962c085c494c7 0x136a533c38b0b71) (w 0x18842e14a698972 0x29b603185c694d7 0x25a537c54f1275 0x1c740064097881a))))))) (q (q (q (q (q (q (w 0x29c634a85c48e3b 0x16042ea869b0b8d 0xcfe19f898694e7 0x25524c3c57d0b6d) (w 0x1bfc4584a758ab2 0x29e637988b294ef 0x16e253dc459016d 0x1aa45064a7d8afa)) (q (w 0x2a0613a880294ff 0x1682541c51d0925 0x29aa542c61306f2 0x16042e14a6b8716) (w 0x2a2635486de950f 0x271e1eb89c70f1d 0x153c49c4a8b86ea 0xf412581ca951b))) (q (q (w 0x250e01f8942951f 0x1b02547c199151d 0x180431c46c18c0a 0xea61b283a88c73) (w 0x11d22c1c3690b05 0xd8c1c4447586ce 0x25161b189448713 0x79a25ac4bf0969)) (q (w 0x17fc30f41e78336 0x72e0cc81ca8c3f 0x7320e3c199038d 0x6640e741cd8332) (w 0x7260cc81c8839f 0x183a4c7c601131d 0x17dc306460f8bee 0x75e0c981d68c1b)))) (q (q (q (w 0xa5a0ecc19303b1 0xd7c2334297832a 0xdd61ad837488cf 0xe521c9c35d0725) (w 0x6440d8439586ba 0x18ae2fc862a8363 0x18a21b9c35b06e5 0x17ec2bf46298bf2)) (q (w 0x6ce0c881b28aff 0x267a0dac1910369 0x1a2451e499f8d12 0x107e2a5841e947b) (w 0x2982548c5031461 0x1c6c0064a618bf2 0x1c46388800c8e37 0x892006c7170019))) (q (q (w 0x1d7411247178eb6 0x8963b082248eb7 0xa5a3aec775052d 0x1dcc14b47618eee) (w 0x1dd63bc82968ee7 0xf5a14bc771052d 0x1e841eb47718f3e 0x1de63d283d68eef)) (q (w 0xf5a3cfc7a707ad 0x1edc23343d78f52 0x119e3da84668f43 0x1aca2bfc7c50afd) (w 0x1f8435947a58fc6 0x1cae3ee872a8d67 0x1e523a8c7dd0ea1 0x1f743e747958fba))))) (q (q (q (q (w 0x1c5e3ee87168f4f 0x1dc214bc7dd052d 0x1f7423347718fba 0x1c9e3ef872688cf) (w 0x1d1a39bc7df0e6d 0x1f7c3be47478fbe 0x1ea63ef87c88efb 0x1d6a388c7df0e21)) (q (w 0x1f7c3b9475b8fbe 0x1dde3ef87768ee7 0x1d22391c7db0e45 0x1f6c3aa47498fb6) (w 0x1e3e3ed878e8eab 0x1d723ccc7db0f31 0x1f6c2bf475d8fb6 0x1d2e3ea874a8aff))) (q (q (w 0x1db2394c7d50e51 0x1f54006476d8faa 0x8963ea8224801b 0x1cca3bcc7d50ef1) (w 0x1f0c39d47338f86 0x1d063e187408e77 0x1e6a3c8c7c30f21 0x1f0c3d8479b8f86)) (q (w 0x1ed63e187be8f63 0x1e7a38dc7c30e35 0x1e243a7479f8f86 0x1d0e3c487428e9f) (w 0x1c923acc7890eb1 0x1e243c147258f12 0x1e2646780208f07 0x821f0c3e10041)))) (q (q (q (w 0xd8c010436786ce 0x1ede41c802086c7 0x823dfc8cd0041 0xd94010435986b2) (w 0xda61b4802086cb 0x821edc3db0041 0x21b401043e787ce 0x1f1646180208f87)) (q (w 0x823e4c8b70041 0x235c01047cf913e 0x1f6e46d80208fab 0x823eec8bb0041) (w 0x22fc01047df918e 0x1f8e44380208fc3 0x823f9c7f30041 0x7c1f54021902a))) (q (q (w 0x205641e83ea803f 0xfaa00ac01507d5 0x216440a401b8036 0x1e2642c878887d7) (w 0x1eda2c1c19f0b05 0x215c3df47b7831e 0xd6641d83588f7f 0x15fa1b4c19f06d1)) (q (w 0x20b43e1457f832e 0x1f1642687c48f87 0x1f3a3e4c8410f91 0x21843ea47cf906a) (w 0x1f6e43287da8fab 0x1f7a3eec8450fb9 0x21243f047df90a2 0x1f8e41887e28fc3)))))) (q (q (q (q (q (w 0x823f4c7e90fe5 0x6a450940219016 0x1b4c30385a88fe7 0x20560d485989017) (w 0x20e60d48979054d 0x20f617982f5104d 0x215e14982911381 0x21b615682a9034e)) (q (w 0x114c2f4837d0791 0x6c00f88d2910f 0xf2244fc925002a 0x22de2f484530702) (w 0x77c45dc69d0b8d 0x230e197834c917f 0x231e22985f3078d 0x25d2466c2f31185))) (q (q (w 0x165c2fb823f07f2 0x151c3cf48cf8b2a 0xbec40748d78a9a 0xdac2c948db85ea) (w 0x284e0ef85c492f3 0xdca549c36b092d 0x193c3654a958f16 0x117c4e14a978b2a)) (q (w 0x2a6e0388a9988c2 0x27024c6c98d0551 0x262a54ec1d303aa 0x3cc3e4498b8a6a) (w 0x2a8606f8126953f 0x7da551c5370ae1 0x2a6a552c1930322 0x38c093848100ea)))) (q (q (q (w 0x13bc23f4a9b89fa 0x2aa629a8570954f 0x13bc5514aab89de 0x2abe0838120955b) (w 0x157444f4ab181b6 0x2ad60d082b49567 0x2ae614c8ab781aa 0xd8446084830b2e)) (q (w 0x1dfa55dc35f06b6 0x1ce255ec309044a 0x13cc5544abf801a 0xe7c07b83629553) (w 0x16540d583729583 0x12ec2494ac38b26 0x1f3a563c0fd158b 0x101444f4ac981fe))) (q (q (w 0x2b3607e84929597 0x252a567c6870a56 0x149c4b7494b872e 0x2b4e06b871a95a3) (w 0x5400d801f0f9d 0x5400d87da95ab 0x1fc05b4ad7925a 0xcc43704ad98116)) (q (w 0x39c1b8803295b7 0x492019c1ab00ea 0x196a56ec0710216 0x16544254adf88f2) (w 0x207a570c191032e 0x4543ed4ae3873a 0x2b9e27d857495cb 0x17dc2fe86cd124d))))) (q (q (q (q (w 0x2bae3bd830495d3 0x2042576c5fd0d95 0x2bbe234868d158e 0x1664578c07506e5) (w 0x1ab43674af383fa 0x256a177c2ef15eb 0x14a444f495b8d1a 0x12ec249894b0a2e)) (q (w 0x2bde34680fd08d2 0x1b7a52ec11514b9 0x11fa57cc25704b6 0x1b8a57dc35f06b6) (w 0x1c3257ec25704b6 0x4940fc819300ae 0x1dc07380db0b22 0x117c21f848108fe))) (q (q (w 0x1f1c3e587710f62 0x15c41f984150c1e 0x5ac2fb8afb0aea 0x42c4e14aff847e) (w 0x49a581caad1603 0x7c415a8b0581aa 0x17ec46782990342 0x1eb43bb8223043e)) (q (w 0x2ad614c8ab4960f 0xf5c38e805703f2 0x49445580d501b6 0x10fc03b8275024e) (w 0xa6415a4b07960e 0x49402b81f89613 0x2ab45834b0b80e2 0x2b8457d831b0582)))) (q (q (q (w 0x2bfc4e8837106da 0x15d42b884150d0e 0x38c09f4b0d82d6 0x1ddc10c8821010e) (w 0x21e21f87ad0e4e 0x9d409380e31021 0xb94043413f80ee 0x2ab409f8afb160e)) (q (w 0x15c420a8b0d0e02 0x2b84343816b0aea 0x2bfc4e8837106da 0x1eb45568776810f) (w 0x22c413a8727887e 0x15d42b884150582 0xdb4043892702d6 0x21e57d8aff13a2))) (q (q (w 0x9e430787a90ed1 0x183a57fc23f07e6 0x7e2583c7710f8e 0x17dc5834b0d80ea) (w 0x1b72587c23f160f 0x193c2be8b118c52 0x85c11d88cf1627 0x1ddc3b487d104f2)) (q (w 0x9e438b8766962b 0x2c660178598962f 0x2c6e21f87710f55 0x1e343bb83611585) (w 0x12b258ec43f0f5a 0x183a58fc69b073a 0x1c743c94b21847e 0x2c8e1ad802f06e6)))))))) (q (q (q (q (q (q (q (w 0x2c8458e85fb1585 0x10fc3d6878d0f52 0x11a425d84b0964b 0x105429b8b24964f) (w 0xb9452688a0964b 0x35408282b5164e 0x49c092869f0532 0xfcc2cc81a103e2)) (q (w 0x1a1c2988b2507de 0x2c960178126949b 0x414594c697164d 0x9d409288a11166) (w 0xb042a18a4d00ee 0x15c42988575010e 0x17ec2ca4a4d82d6 0x2cb637488b29657))) (q (q (w 0xb64597c75d0ebd 0x2cce31486de9663 0x1f5259ac6570b71 0x256c59bc1150226) (w 0x1a5c23484bb164e 0x23ac2a185311266 0x21c0b58571149a 0x29362fb8aec810f)) (q (w 0x2bb60c9819103f1 0x182c59cc23d0da5 0x18241b689d09677 0x10545268726967b) (w 0x2cfe59e8afb0aea 0x2bd25a0c7b1087d 0x36c5814b4385d6 0x49c0928aed0066)))) (q (q (q (w 0x2cf459f8077014e 0x15d420a8a4d15f6 0x227437a88d88067 0x293429b8b1a814f) (w 0x29e2ba80a7082a 0x18241f78a110d95 0x5ac2ba80a71607 0x29345a08762814f)) (q (w 0x2d0c2ba8b03082a 0x297e52f843e967f 0x6440cb859706e6 0x29c1358b3f0006) (w 0x15d458184151676 0x162432d40a782d6 0x2afe55f80f09677 0x9d44508b291165))) (q (q (w 0x1dc09281050582 0x5ac2a18033014e 0x15c2043c0870a62 0x21e04380a782d6) (w 0x261a594c0590b71 0x49a5a0c25b04aa 0x16525a2c07501ce 0xdb454c4b478afa)) (q (w 0x2d2657d8481090a 0x106c5a5c4210b69 0x2c9603a8b24969b 0x49c09280bb0e39) (w 0x22c25a7c1f10356 0x15c5944b2d965a 0x6ac01785969653 0x2d4e1f7837296a3))))) (q (q (q (q (w 0x2d5610d8aff15c1 0x56a5abc57d0b25 0x6ac58c4b598256 0x1c345a78b0c9633) (w 0x1c42586c7c70f9a 0x2b740928b4f820e 0x2d7616088aa96b7 0x27a5afc76904f1)) (q (w 0xcd40ae8b618832 0x1cbc3b58279042e 0x85c19a415d8f0a 0x1c643b3878704f2) (w 0x55c20c809f0e56 0x57438980bd02b2 0x2b74092812100ea 0xf4c1e7843e82bb))) (q (q (w 0x85c1fd8b06866b 0x166238cc8cf0b2a 0x1432395c3f707f6 0x1ef43c2c0db01ae) (w 0x1e1e3d187790e26 0x233e46a87011139 0x11ec26980c108cd 0x196c2be862888f7)) (q (w 0x1b8436e8b31082e 0x1ac405d87a708f6 0x2c5c09281270ece 0x8ec0f88b5d04f2) (w 0x2d4a5aecafd0542 0x2c543e884ef0f1a 0x2c9436e84170c52 0x16542cc864f0bf6)))) (q (q (q (w 0x2bfc5aa8b5d168e 0x2bfe2b983f115fa 0x228458ac4691589 0x1a1c584831b027e) (w 0x49c06a82c11162 0x193c38c413f80ee 0xafc192898b0dc2 0x4fc0d081f903a2)) (q (w 0x10ec0928aed020a 0x5ac2b98aff00ee 0x1a7c14c854315fa 0x4fe467808709da) (w 0x2b0e561847d0b25 0x2cca57fc3fb161d 0x25d43bb83290fa2 0x16545a3864f0bf6))) (q (q (w 0x1d943e64b338e56 0x2d762fb8b2116ab 0x2d8e2fe85f90db9 0x2d9627784f301e1) (w 0x2b0c5b3c64f0db9 0x1e4c5b28975082e 0x2d7411287650e72 0x2c24172834d0652)) (q (w 0x49409380d50176 0x6840c881f10356 0xfc4138826b0542 0x2da65b181810ae6) (w 0x2d7457f83291315 0x2d1c3278a0296d7 0x280e5b18b6b0b2a 0xca43278b5d0b29)))))) (q (q (q (q (q (w 0x280c20b86e30dba 0xc244614a0387e2 0x1e0c3c8837309fa 0x165c59087cd0f96) (w 0xc0cb822115c2 0x15cc1f88b691406 0x21c15086870a86 0x4fc138826b0302)) (q (w 0x18a42be8ac296d7 0x1e3c19486b10dbe 0x1ddc3d189750fa2 0x23ac3468b1496db) (w 0x49c06a8b6d09f2 0x14fc57f8b3303e2 0x9ac0c084ed09a2 0x2dbe42f892704e2))) (q (q (w 0x2dc619486b10dc1 0x25d42c9841716cd 0x2aac23e8b7116ba 0x2da4093868d11d6) (w 0x15cc1f88a0303e2 0x2dac493885f16de 0x9c41358181010e 0x150c5b84b67827e)) (q (w 0xd841e6859316ba 0x9c45b3883706b6 0x22ca09fc13f04d6 0x2dae3748b678e02) (w 0x14045b7c10b157d 0x2c025b9c0bb09f2 0x2ec2688aff1632 0x2dde23e8b2296eb)))) (q (q (q (w 0xf5c3c38aaf0e39 0x1bd44994b7989a2 0x2df65b588b116f7 0x164a577caef1141) (w 0x1a344754b7f87f6 0x2bbe1608aee9703 0x35c3c787bb0a19 0x1eee23e8b7706e6)) (q (w 0x2dda5c1c13f16f9 0x2bfc2fd859315ba 0x49409380bb16ea 0x115c3264aff89a2) (w 0x2dde1ce85c296eb 0x2ca25c2c62d0bbe 0x150457f4b878afa 0x2e0c0c081f1010e))) (q (q (w 0x1ddc2fd8ac295ff 0x1e343d48b651642 0x1cde21f87ad0e6e 0x1cda561c469092d) (w 0x2ec0d582750542 0x6040f88125024e 0xd3416b815a96cb 0x2b74389875f064e)) (q (w 0x2d941ea84191713 0x9ac0438aff0ae6 0x49c05d81ab04e2 0x2e0c0c081f1024a) (w 0x6ac092812716e6 0x60404382a103e2 0x17ec38c4aff9706 0x1c6639584d116f2))))) (q (q (q (q (w 0x1ea41b98b210b31 0x10fc06d87ad0f1a 0x2c2c38c85730e6e 0x49403a81210e56) (w 0x2c343da87848e6f 0x1eec2cc8b210f96 0x1d40f7873707a6 0x1cac58581250242)) (q (w 0x17ec27787768e6f 0x2c842cc859516a6 0x10fc3d6878d0f52 0x1c6638c85730e56) (w 0x2e223c2c4570785 0x15cc20c87bb820e 0x9c438c83d50a82 0x9d413587371616))) (q (q (w 0x76238cc2a10302 0x2c842be87c70ea2 0x2c940fc85990b2e 0x2c2c395871900ea) (w 0x9ac0c0808715fe 0x1ba443147199706 0x236257fc85f0e6f 0x2bfc38c88d50dd2)) (q (w 0x314091413f827e 0x162432d846708f6 0x2c5c16c82d30d9a 0x9e449c8b630ece) (w 0x13c427d817f0ada 0x11ee11d86a915f2 0x2a42b5843b1621 0x1ca43b6808904f2)))) (q (q (q (w 0x2e1c39a87390f4e 0x2ec55f80f100a6 0x6ac23d8125024e 0x13fc27d823b03e2) (w 0x14e3548af90a06 0x1d6c29f83311271 0x15f40ec87530eee 0x2c642cb85f7047e)) (q (w 0x49c05d8abf164a 0x1aa457c81f9024a 0x182c2cc40899616 0x1d9c3c5827906e6) (w 0x15cc20b86dc88f7 0x17dc59547198a7e 0x182c11e86cc8e53 0x9e403b80888e73))) (q (q (w 0x5ac38c87710ece 0x13ec15080530e52 0x2be428184f109fe 0x196a029c6a90e72) (w 0x1dc411185fb052e 0x2ec078873508ce 0x7c40d58125024e 0x119e194834c8113)) (q (w 0x1ca459989750d92 0x14c0c087190112 0x13c427f84fb0542 0x1aa439c8af90a06) (w 0x1a342348ac680a7 0x1db645a88130113 0x1a3423480fd1525 0x20fc40485971527))))))) (q (q (q (q (q (q (w 0x2cea563c191032e 0x284436646c58d8a 0x2bbe2818aee95ff 0xc32586c4ed09f6) (w 0x2ec5b74b1183c6 0x2c340c08125024e 0x2b1c15081f10356 0x13b427d85030eda)) (q (w 0x2cae05d8abe961b 0x2e2459dc4190ae5 0x60438e83d70a82 0x2dbe022836296cb) (w 0x13fc5b2c10716c9 0x140c563876d09e2 0x2c2c39484ed09f6 0xc9c3ad4b738302))) (q (q (w 0x1b240ec834d0ea6 0x7e42cb85990afa 0x2dcc3948075164a 0x13b427d8503158e) (w 0xd325b9c1811616 0x55a5bcc2eb064e 0x25d42a085730832 0x2afc05e8b8396f2)) (q (w 0x2dcc092812100ea 0x1db427884ff0542 0x13b427d8503158e 0x9c40c08b0b0e52) (w 0x21c09f8b0d04d6 0x95c12c8b5896e7 0xf5c23d8541043a 0x3438e870d0e7e)))) (q (q (q (w 0x8763948ac7020e 0x76413c87550ed5 0x166412a857d047e 0x1d459281f90b2e) (w 0x274054421d843a 0x7643a987770876 0xac59285970afa 0x7e409380bb157e)) (q (w 0xa8410e807704da 0x15ca04ec729158e 0x11ec3b8854102ba 0x49403b80750e52) (w 0x95c12c81548153 0x1d455f80bd0152 0x2c2c04e81250242 0x27656382a102d6))) (q (q (w 0x2a630589c90e71 0x14c5868b730139 0x13c4281876d158e 0x13b409f84fb09fe) (w 0x22440e4053810e 0x14c27d850311c2 0x78c15f408789da 0xe7c07b87c4813b)) (q (w 0x12ec259895b0926 0x1a7c09fc10508d2 0x48406a8ac482bb 0x13b40ae821d88d2) (w 0xb04453415d8d0e 0x2c2c55b812684b3 0x243c5b2426d80e2 0x11ee5a288c11096))))) (q (q (q (q (w 0x2cc04c85411711 0x36c15a8457151e 0x48403680d50f0e 0x2d14136847b024a) (w 0x9d413582710ff6 0x212c487826903d2 0x13bc27c86871182 0x245427e881d0636)) (q (w 0x57447082590532 0x14c043816b122a 0x1f1425d895a810f 0x2c9c23481150226) (w 0x7e204cc8e10d3e 0x314240415d805a 0x6d4585447b81b6 0x1d8c3af871b0e92))) (q (q (w 0x150c37489168e73 0x11ec39c8b43122a 0x2304425890f0542 0xe2239fc181168a) (w 0x177c1ce83c3008a 0xad432a85b9121a 0xfbc343831b08fe 0x10fc1c9891507da)) (q (w 0x20743d7879d1686 0x38c389871d0e72 0x1c40f780d501b6 0x1cfc092812100da) (w 0x212c48782a10532 0x9c413582751182 0x2d1423b84150872 0x15d429880990302)))) (q (q (q (w 0x2ce204cc1810ae2 0x26412c473f847e 0x1eea029c053010e 0x15cc20c8af30356) (w 0x25d438b878b02a6 0xd4c1a882d3154a 0x2e0a043c3510656 0x1c455f80bd0656)) (q (w 0x21c092812100ea 0xbe41a88aa50542 0x2a4c2c9408786a6 0x21c2fd88e51042) (w 0x13fc27885030d92 0x1e4a043c35309da 0x26657981d90eb2 0x9660d5807503f9))) (q (q (w 0x13b4281876d010d 0xc2406b8aae810f 0x1c5c3b1877b0e36 0x1cac5a380988833) (w 0x10640d2824503ee 0xd441698aa515ba 0x123a04cc25906a6 0x1a1c234836b0976)) (q (w 0x17ec49388e50b26 0x12ec4b444198bee 0xcac1a8476b88d2 0xbdc5aa860e8f77) (w 0xd841e6876d0b26 0x10643dd809906b6 0x2a9427682a1010e 0x21e1a9835105a6)))))) (q (q (q (q (q (w 0x2c2c0ec8b4f0ea5 0x16645a3847d0242 0x2af40d2824503ee 0x13ec12c82d3154a) (w 0x30c32d43cd89fa 0x11e4136870d0242 0x1a1c14c877b08fa 0x17ec49383090b26)) (q (w 0xf342fb85fd0432 0xb4c1728aa50542 0x9b627e84fb04b2 0xf3646a86871575) (w 0xb941e6832b04d9 0x21c27d835306a2 0x13b4577408780a6 0x10663438b80879b))) (q (q (w 0x124c2478ac10965 0x11a425d869f12b6 0x2b0a23cc8351142 0xb043e788a106fe) (w 0x1db620c81150226 0x1f52549cac91141 0x2a4c3b64aaf81fe 0x106423c81150226)) (q (w 0x21c16083cd09da 0x1a5c31685c8879b 0x16d419981d888f3 0x105c209864f0dc6) (w 0x1c443d187530e32 0x273c2b58ab10e26 0x13e458481a103ee 0x22ac419889d09de)))) (q (q (q (w 0x13f4408831b0d0e 0x1c403a84fb1162 0x22a40f282be8edb 0x193c37185b5064a) (w 0x15cc38c84170826 0x41c38985430f46 0x3cc09087cf020a 0x1c43b680d501f2)) (q (w 0x227427784f900ea 0xa6434f88ab1066 0x13ec27e881116fa 0x49c55c81fc8edb) (w 0x1a1c18d876d1527 0x13ec02988b11022 0xf3404382c109fa 0x11a407e8496810f))) (q (q (w 0x21e0b58086879b 0x4823b6c19916dd 0x14c42574ab782a6 0x22b456a4ab9820a) (w 0x36c38987ae9577 0x1c403b8b49087e 0x1aac5804ac195f6 0x49417280bb0d9e)) (q (w 0x29345608a93024e 0x105457d8b45167a 0xfbc1f989d09587 0xd4c3be830893a3) (w 0x88c10c88ab0f5a 0x1df603b8ac1087e 0xd4c408831b1161 0xa843be8a9305ca))))) (q (q (q (q (w 0x1ebc21f477d968a 0x118403880770e26 0x1df40718481024e 0x15c420a8ac313a2) (w 0x2a945a28afb0aea 0x13642c886ca8efb 0x1c4c54c87a308fe 0x7f40fd847b00ae)) (q (w 0x2d145268ac1024a 0x2af202bc41515f6 0x7ec169825d034a 0x2a6c1a9835103fa) (w 0x15c49388b11582 0x15d42b889d1082a 0x15e5528b4515f6 0x2cfa23dc2fb06a5))) (q (q (w 0x1dc4305889d0f76 0x10fc3d58537163a 0x10540298aa500ee 0x15d45818a4d0ae2) (w 0xd4444e4a9b810e 0x2ec29b81531602 0x9645528125024e 0x2c0c5268571082a)) (q (w 0x14c54d8ac18aea 0xfbc52f4a9b810e 0x1d540ec4a5f96a6 0x9743af857d1587) (w 0x2a940fb87290b2e 0x6842cc824506a2 0x1dc06a8a5f1612 0xb940a98a930242)))) (q (q (q (w 0x9641a98351064e 0x2cb456e8419082a 0x15c42ba80530a86 0x164a0a9ca9b010e) (w 0x1b7a394c5f70bf6 0xb040a94a5f8d62 0x1254202852e82a7 0x1df434380569527)) (q (w 0x21c02980578542 0x21e0b582c102a6 0x4fe346813f0439 0x2d14558832b0e71) (w 0x212c48782a105f2 0xd4c1a882d31182 0x4fc47081538302 0x60437489150d2e))) (q (q (w 0x1ce600f8364843b 0x256c4a584ad0036 0x11a425d85170a52 0x11ec0a9881d11c2) (w 0x14c434b8911109a 0x60410e84ed0ae2 0x876374891482a7 0x21c453805302a6)) (q (w 0x54c197891682a7 0x14c453818106a2 0xfcc49f4053810e 0x2ac44e1408787de) (w 0x54e5a28aad15ba 0x1df63cf87cb0c19 0x27f254dc7d90c51 0xb040294ac589da))))))))) (q (q (q (q (q (q (q (q (w 0x2b1e21c83c680a7 0x2b2637382bd096d 0x2d1456e8ab11381 0x2706138826b16f2) (w 0x212c48786e9122a 0x1b0c3854ad59182 0x1cb45b04aef8ad2 0x2b745ad815b0ae6)) (q (w 0x5140948543065e 0x1a1c18d8b09151e 0x38c40e8aef122a 0x245c5a2812701aa) (w 0x7d413a826b15aa 0x2384460884b03d2 0x243434d88a7027e 0x15c2396c5d30ba2))) (q (q (w 0x14c410e8aef89f6 0x170c33786731592 0x2bce34d84790c5a 0x2bcc580c9b9122d) (w 0x172c09f88e10e5a 0x1744486839d0d36 0x4fe02985d3114e 0x11a425d8a3b0959)) (q (w 0x2b544fe89168e5b 0xe7434d872d11c2 0x1cb62e985d1121a 0x19bc3398a3b1591) (w 0x1a6c23c862d0b86 0x4fc276872d1602 0x24341ce85cb114e 0xb0402985d30ba2)))) (q (q (q (w 0x1aac367405382d6 0x15ec4bc8496827f 0xbac38b472d8ce6 0xdcc327878b0d9a) (w 0x1d40f885990b2a 0x2c224bcc27104d6 0x25e40fc81a11622 0x181c39685c503a2)) (q (w 0x23dc2ef862d0c9a 0x11dc47a8843108a 0x9a440c80fd0d1a 0x228c13a87f708ae) (w 0x2c8c0d5859692f3 0x49c59480bb1656 0x271a51dc57d024a 0x29f44c38373083a))) (q (q (w 0x1d40f881ef0b2e 0x25e4479857d1476 0x23d445c88430542 0x17124bcc4770ba6) (w 0x7444e3c5df0c5a 0x6845a381f711e6 0xb943648b090e5a 0x206407e897906a6)) (q (w 0x228c28184ff09e2 0x23ea396c68d0ba6 0x1cb639689798dd2 0x9d41358271167d) (w 0x2c2251dc5d30ae2 0x2cfc07e825d136e 0xb9417c80771032 0xd4c1a88ac108f6))))) (q (q (q (q (w 0x1ba447d8a3b9476 0x210c34c872d0ae2 0x1cb634685d31146 0x1d8a233c2eb08cd) (w 0x25d2560c26b04e2 0xd4c1a882f9065a 0x1c643cf84671582 0x2b2635484ff09e2)) (q (w 0x174c2b98b691405 0x49a501c27104d6 0x2c3c59981f116da 0x7c6138826b0ba6) (w 0x2b5607e831b1611 0x140439588190342 0x14fc0f84af38d1a 0x7c65648a0309a2))) (q (q (w 0x7c41a8832d0131 0xa8456488fb15e6 0x228c47a88b91086 0x26634684770ba6) (w 0x1712501c32d06a1 0x27f2564c63103c6 0x23c439688fd0132 0x13ec4bc409980a6)) (q (w 0xce01989788e5b 0x174c39680570ae2 0x14c04c88dd11e2 0xd44196826c8e5b) (w 0x23ec34381f106a6 0x22e442184fb09f2 0x2c6a0f8c5d311ea 0x15d44e88275082a)))) (q (q (q (w 0x2aac0f880570ae2 0x26446e872d11fa 0x174c45188f51172 0x28ea04cc05311e2) (w 0x174c45185711086 0x26427689790d1a 0x15a0f8c05311e2 0x15c40f888dd0066)) (q (w 0x23c42e9809909da 0x2b1447e403380a6 0xce02980990066 0x7c00a801b0fb9) (w 0xb04019405391ee 0x224412403382d6 0x23e4276850300af 0x26601984fb11d2))) (q (q (w 0x216c57b89c111d1 0x25d20f8c8d11246 0x23e2136c5371686 0x7c6019893103e2) (w 0x9b417d86090da5 0x15d420a81f1104a 0x248c42d826b04e2 0x7c6019891311a2)) (q (w 0x18b425b86730b85 0x54a136c5df073a 0x1054468892310b6 0x24c457b88e90aea) (w 0x2bdc4748b3d11f2 0x20920a9c93111f2 0x244c0f8815308f6 0x2644fe85710066)))))) (q (q (q (q (q (w 0x23a204cc033115e 0x13b427d850300ae 0x54e33786e680af 0x11e413685c3057a) (w 0x7c61ce869b0c5a 0x14c40f885431261 0x173c48e85cb0ae2 0x23e404c891300ae)) (q (w 0x297425840578066 0x45425940998d3e 0x2b2a136c69f073e 0x124c24a84e7072e) (w 0x44c07b80d314b6 0xa6404c826d11a6 0xaf6234895b0d1a 0x227c22583770781))) (q (q (w 0x12b4259855d00be 0xe7c23486971296 0x11ee374892e88f3 0x25d2396c2e90699) (w 0x117c23f497996e2 0xaf625d82bc9383 0x105c51dc32f0dc5 0x9c44bc4ac58ae6)) (q (w 0x13bc27c89b904d6 0x15c4468892310b6 0x150c15e88e9158a 0x23e402b847b1262) (w 0xce1608033115e 0x2c7a02bc5df03e1 0x1b720f8c4bb08d2 0xe741e342bd8c42)))) (q (q (q (w 0x227a565c5df158b 0xca579c4430896 0x10542b8403382d6 0x2c06162803295ef) (w 0x1722585c5431265 0x2d143894b0d8c62 0x15c256ecadd1562 0x6c3b64b1189da)) (q (w 0x14fc29a87a2963b 0x2a9e22f8aa6963f 0x2b5e496801f15ad 0x124a592c1eb0b2d) (w 0x15d2596c469097a 0x140c2b8443d887a 0x12dc33985c69667 0x3f407f80209673))) (q (q (w 0xe5c1cf8738967f 0x2d3e07b83648e73 0x2cfa5aac46912b5 0x1fc1e34b3f81ee) (w 0x115c1e34b5988ae 0x180c2c14b5b80f6 0xf1c01c83be8b07 0x2d9607b849496c3)) (q (w 0x11a41cf83af06ca 0x17c1e04b6996aa 0xe7c08a84ae96db 0x2dce238836696df) (w 0x1b725c0c3890781 0xb0c43a4b838d52 0x2e2e13787ba9713 0x28525c6c2f906a5))))) (q (q (q (q (w 0x163423f4a1581c6 0x2e465a08350971f 0x15ca5c9cafb1169 0x16c1c94b4d969a) (w 0xdd43c887ca972b 0x9140178b978c1a 0xdb449f4b998902 0x2bdc2ba493f8c12)) (q (w 0x105c20985b495ef 0x19325a6cb4d1737 0xd4a5cec5e10c5a 0x15742564b9f84e6) (w 0x2e8e12181b09743 0x12125c2c6971709 0x17125d2c37101ce 0x1a3c36c85c3132a))) (q (q (w 0x265617a86cc8d1f 0x28ba5d3c37d0395 0x1940504ba982f6 0x2eb621683a89757) (w 0x296a5d7c67f0929 0x14c43704bb1873a 0x2ed629884a09767 0x29b25dbc51d0921)) (q (w 0x150c5484a6d80c2 0x2eee38088689773 0xdd25d3c37f174d 0x125a5dec70d0f16) (w 0x14f42b74bbf88d6 0x18540e085a29783 0x170c09e85c49787 0x2f1e29e8572978b)))) (q (q (q (w 0x16042d14bc982e2 0x175c2c087149797 0x2f3e23484b2979b 0x12425e8c0f30f85) (w 0x7945154ba7974e 0x2f4e07484809457 0x2f562cb8243160d 0xefa20fc41f0849)) (q (w 0x123a212c4c3073a 0xdf42474bd788d2 0x13145d34bd9898a 0x25b625c896c974f) (w 0x2f425edc115179d 0x14cc2b84bd181f2 0x1cfc1a94bdd89e2 0x135c2404bdf85f2))) (q (q (w 0x46c25244d789a2 0xd6c1af835d1312 0xd7c074848297c3 0xb044424be386b6) (w 0x160433c4be597c6 0x124a5f4c67d17cf 0x19fc5f5c48f0086 0x2fbe27d8afa97db)) (q (w 0x12125f8c0e10241 0x12425f9c0e309fa 0x2fde07d8bf586fe 0x165a5fcc3990b85) (w 0x1a6c5bb4bfb8ba6 0xd7c1ae84a497fb 0xd6c0d48bfa97ff 0x1aa432d4bfb86c2))))))) (q (q (q (q (q (q (w 0x300e12681c69803 0x12524b4c69b12d1 0x114c5b04c0586fa 0x14ac36b4c07873a) (w 0xdf42d24c098d0a 0x2a0e3428a829817 0x30361b0835b1399 0x303e258842d0965)) (q (w 0x304634984bd0961 0x304e24984050929 0xd42549ca930925 0x18842da4c1584ea) (w 0x30660b48124982f 0x306e25680690961 0xd421d2c3a5095d 0x12f460d4c1d82e2))) (q (q (w 0x1a3a60fc69308d2 0xdf42d0468f8c5a 0x30163448c049843 0x2b42611c76704ed) (w 0x2b4623484bb0d0a 0xf225f2cbe51169 0x138c2494c258886 0x10e42b74c2789d2)) (q (w 0x22d45f188849853 0x3012615c6850d0e 0x5d41a64c2d81aa 0x30c60b4834c985f) (w 0x124a619c37d0921 0x11b46024c3588da 0x30e62c085a6986f 0x30ee1b0835f1801)))) (q (q (q (w 0x1a6c61ec39d0b91 0x310617a82a6987f 0x15d2621c091016d 0xefa4ccc1271332) (w 0xe5c22185e906fa 0x311e0d085a4988b 0x30a2624c17b0699 0x30a60f88acb0a62)) (q (w 0x164a625c53d0ae1 0x31361b0835b0b9a 0x2f5a627c1710699 0xc9415f4bd786fa) (w 0x314e23784b098a3 0x168262ac6730b41 0x198c33985a71806 0xd7c1ae89ac9807))) (q (q (w 0x316630a85a498af 0x18aa62dc69f057d 0x1a142474c5d84be 0xf742b24c5f8a3a) (w 0x136e34f84da98c3 0x1b5a631c1631199 0x92c0e34c6589da 0x11cc09780d298cf)) (q (w 0x31a630a85a2825f 0x2cc41a682d5165d 0x2cbe00588c9106e 0x22e4635c10d0949) (w 0x12ec636c35f06ba 0x7f403b87f098df 0x2cbc326827104fa 0x168432d82370772))))) (q (q (q (q (w 0x1b5c33786a70d72 0x232c41d85e90c22 0x6045c984ed06c2 0xc6c15a81c10342) (w 0x12fc45e8bef11aa 0x204c63682c310d6 0xd6c24180d501c6 0x2214345829906be)) (q (w 0x188463788b517c6 0x17442dc85b503a6 0xd841ae82c310d6 0x31bc45a8be3110a) (w 0x30ac18d82b484fb 0x12fc45e43b98532 0x6841dc88d517de 0x23042e68b2f8b2e))) (q (q (w 0x2214636836104fa 0x38c40980d517c6 0x22d41af835b0906 0xd84597427d98de) (w 0x3545f1888518da 0xd6c24180e31026 0x2cbe63788b506be 0x2cbc2e982c310d5)) (q (w 0x31bc45a8be3110a 0x1ae409682e2965f 0x7040e2823706b2 0x235418683b90572) (w 0x171c5f781e303ca 0x12fc2ec839d117a 0x231459788c10b02 0x354071881304fa)))) (q (q (q (w 0x2f8c44282990906 0x31b434f8c6f116a 0xd6c1af88cb1076 0x22746378be484fb) (w 0xbd41a6427d84fa 0xee603f83c0861b 0x12bc25883a716e5 0x1174252483b8d36)) (q (w 0x10bc03183a8965f 0x170a5b9c3bf0792 0x13441eb4b938d2a 0x1a6c3b54be587f6) (w 0x274e34e89d28ed7 0x172631686950b91 0x2042615c045038d 0x97c0eb4c6d8636))) (q (q (w 0x22fa637c5b50b72 0x3bc38e4c718b02 0x13ec50c4c7381ba 0x1104224801a98eb) (w 0x31e60b08bf098ef 0x2f5a42bc8570551 0x11bc5d04bd78d12 0x5bc2b94ba18d2e)) (q (w 0x31f608684a298f7 0x176c6384c7f88ba 0x25be28d896e98e3 0xbfc15382430da5) (w 0x320e20983949903 0x32160c881951881 0xcbc4c94c87905e 0xb0c41549938a9e)))))) (q (q (q (q (q (w 0xdac5134c898ba2 0x7e41c5884700da 0x20ac42785b91602 0x212c2cb85f30bbe) (w 0x196c22e88430bd2 0x65c0c881950326 0xe4a513c6a90b96 0x16e4311877108c6)) (q (w 0x177c3ca884f0b6e 0x165c30483730f16 0x17a432d884b15c2 0x1c00181950326) (w 0x214c41b81970322 0x289c645c6a90b96 0x323617d8c2e944f 0xe343c587a70c55))) (q (q (w 0x182453e898706e6 0x212c570884f0b2e 0xc0c985e90bbe 0x172c10d81970322) (w 0x12ec5b48a5a8f4f 0x9b43db4b698d1a 0x210c23484bb16d2 0x20fc513818f0f4e)) (q (w 0x2d5625d8b5496d3 0x2d544218a270f4d 0xca3d3cb69107e 0x1bcc42384cd0936) (w 0x16e41b5838b0782 0x115c425884f0b2e 0x1b43f385e90bbe 0x20cc55281f904ea)))) (q (q (q (w 0x64c16182c11056 0xb142e581970322 0x1e9c23b8a2710c6 0x1e9c374885e8f4f) (w 0x1ec45a6843e944f 0x183c2ef87cb109e 0x8540cb81810ae6 0x6440c981f900ee)) (q (w 0xb044194b698b96 0x165429d83f916d2 0x17a442580330b2e 0xb0c4158a2710c6) (w 0x172c16281970322 0x1bfc42f40338f4e 0xce01988470f4e 0x264a3d3c2fb0699))) (q (q (w 0x14c42514993821a 0x29960f18a64944f 0x1f9a5b4c1691185 0x181c2ca4b7596ea) (w 0x2994326884b191f 0x9d43f3863108ae 0x65c0c88aa504d2 0x18c45324c918d3a)) (q (w 0x1a7464885d31096 0xe745394c91909e 0x32562e9884b1927 0x1a7c0f180331879) (w 0x1f4a61ec6311086 0x107431583930f32 0x64c36c85b90b6e 0x174410d8197000e))))) (q (q (q (q (w 0xb0c41582c510b6 0x326661e8c97909e 0x115c1e384bf0e15 0x9d4036838b0fce) (w 0x64c55281f90b72 0x326e41981970322 0x2a94134827516e9 0x20ac0198b010c22)) (q (w 0x2dd616088330586 0x326c5ba86ff108d 0x213c42d8c891932 0x20ac1608843187a) (w 0x188416280330586 0x32240cb81930b6e 0xb1442d8c3d109e 0x196c354886296eb))) (q (q (w 0x20fc266845d0de6 0x212c308837d10be 0xf0c1e38607168e 0x18843f384570c9a) (w 0x9a413a806d0716 0x2a940fc85b90b6e 0x65c0c881950326 0xcc6448c3d8936)) (q (w 0x20cc5ba82c31056 0x3244162885b0582 0xb1442d82c11066 0x2dd6161882b0066) (w 0xde423889dd003d 0x18442d185a10eda 0x12fc2a1884693bb 0x1b7422d8531095a)))) (q (q (q (w 0x277442f86a90cb6 0x170c43186210c5e 0x32541ce8b8503ca 0x1a740cb8855032a) (w 0x213c2e9884b0b02 0x13b44f94c898ba2 0xdf45ec8c918b42 0x117429d883f108e)) (q (w 0x1aa432d86dd08b6 0x654310862d10c6 0x7a64ac581032e 0x184c3db82370d7e) (w 0x267c2d081c50382 0x196c22e883f06fa 0x21540c781950d4e 0x7943458b75032e))) (q (q (w 0x16042e183990b8a 0x1a7401985d31096 0xb1442d85d1109e 0x211a64cc2c31056) (w 0x1aa443186f30a7a 0x19e422d865b0942 0x32542e1838b1932 0x160434e8197032a)) (q (w 0x322442185d1109e 0x20ac2e9884b0d16 0xb1442d80330586 0x319423f4c998532) (w 0x8dc41f86b908ba 0x16840e0836b06fa 0x217c18786110b46 0x63c64488431932)))))))) (q (q (q (q (q (q (q (w 0x1a2c5ba829910aa 0x174c42585810066 0xb0c41585d1109e 0x128a187c2c510b6) (w 0x264c431496b92d6 0x213c22b864d0c5a 0xcc1608833187a 0x1dc3f38aa504d2)) (q (w 0xc3c0c8819303f2 0x322616282c31056 0xdac1be85971095 0x117441f84c50792) (w 0x217a64cc1970322 0x181c3548ae10c22 0x19e44f1870a9937 0x32660c7845b1932))) (q (q (w 0x1aa4298833d10c5 0xe2c64c865b0942 0x8dc42f8c950b86 0x1a2c30a86110b02) (w 0x213c22b869d15c2 0x181c1608833187a 0x21540c781951912 0x2dd40198299032e)) (q (w 0x7e403b87e700da 0xc3c0c88193058a 0x2e1219ec2c31056 0x218c64b8b758b02) (w 0x2b8419e88431936 0x1ce261ec30f0c0e 0x22dc1e385790aa6 0x13ec42384bf030e)))) (q (q (q (w 0xbec4048089107e 0x217c36586cd09da 0x115c57086110c26 0x181c61e82c11066) (w 0x1b40198855031e 0x64c0fc80770fce 0xb0c415830f0322 0x1c2a0c7c33d1086)) (q (w 0x29cc25f81e513ba 0x16045658b850c5e 0x213a4eec69f073a 0x193431089dd0b6e) (w 0x65c42a819308ae 0xa6434582c104d2 0x21561878033058a 0xdac22a84bf0791))) (q (q (w 0x212c5808597108e 0xcf4421818f10aa 0x7e403680770fce 0x65c0c88193154a) (w 0xc3c161882b0066 0x63e03b81268067 0xc3e23484bb1809 0x2dda19ec673133d)) (q (w 0x1de43d048558b02 0x1aa429d86dc8f43 0x29ce27d895293bb 0x49a0eec1dd1619) (w 0x18241b94b0d82e6 0x64400185970b2a 0xcc6434003832e 0x213c24e85b896ef))))) (q (q (q (q (w 0x16841f985810ade 0x211c36586070c1a 0x301424b84c509da 0xc425868906fa) (w 0x8540c9878d0f52 0x65c32d845b107e 0x6440ca82ab01aa 0x15c23c6c033105e)) (q (w 0xdf424b47a982fe 0x16046484c3d8d12 0x212c344837d187a 0x172c2e885d3109e) (w 0x8543c68b5e990f 0x7e403b8aa50436 0x216c15580d5190e 0x20bc32d845b0592))) (q (q (w 0x20fc0ca81970066 0xb1c41581910326 0x218a10dcb771066 0x86c645878d8dea) (w 0x312a10dcb771066 0x1aa43c6486382d6 0x20ca3c6cb771066 0x1e3410d4aa58592)) (q (w 0xcc51c882e8437 0xaaa10dc21b0f1b 0xcc4178191032a 0x321e338849696bf) (w 0x15c24a8c0d512a1 0x1abc32d4c898a76 0x322e0cb819508c6 0x217a64ac3f10a19)))) (q (q (q (w 0x29a64bc21b0e06 0x325c4238c998a76 0x15ca64dc9931066 0x1ed464a8c9d82d6) (w 0x88410a83070f02 0x38429d878d0436 0x26aa10ac033105e 0x88638c84130ca2)) (q (w 0x32541f887b90ee2 0xa9c10a81810ae6 0x14ec5af80e11916 0x214c41b8191032a) (w 0xcc417878d0436 0x1a7453242159936 0x325c4c988328f03 0x217c39b8215108e))) (q (q (w 0x177434742158436 0x19ec5bb885e8437 0x3541fa88088cf7 0xa9c155885f05e6) (w 0x20bc0c88195190a 0x12f4234867b0066 0x854421878d107e 0x28e441f43f5954a)) (q (w 0x1a3e163870a8cf7 0x85442184bb0cf5 0x1e2a33dc033105e 0xc20e83930f2a) (w 0x64c2e6898714fa 0xfd442d8215000e 0x2ddc4bd885e8007 0x38441f880908d2)))))) (q (q (q (q (q (w 0x85442180d50f1a 0x20bc16388330cf6 0x317c42f40078066 0x44c3db837f16ee) (w 0x20fc234867b04da 0x1cde10a88430f1a 0x20ca003c00716bd 0x213c4b487090e6e)) (q (w 0x216c10a88430ba2 0x1c415867b07ea 0x61c22a8ad88e6f 0x1f9c40487b71067) (w 0x1dc07081150226 0xaac57682151086 0x64c0fb8269032a 0x1c4158033105e))) (q (q (w 0xe7442747b78322 0x64c259838b0b72 0x19ec10a8843032e 0x210c34f87370f6e) (w 0x1e3441f4193842a 0x854421819308d2 0x1b24614884e8327 0x212c570885f0006)) (q (w 0x20242348c0512f6 0x3543c680e1107e 0x2bb415382ab00da 0x8544218191032a) (w 0x20bc003882b0cf6 0xe0c988470066 0x20fc5af84691859 0xc2e9884b0f1a)))) (q (q (q (w 0x216c33d80071056 0xe10a884307ea 0x2cb2003c3610afd 0x11a460840338cfe) (w 0x64e25d8bd68323 0xf320cac4c5110d 0x173453e41978d1a 0xf362e68986842b)) (q (w 0x2f121fac5cd170d 0x1a245ec457f8d22 0x1cde3488be88cf7 0x31123c6c69f17b5) (w 0x17dc5f247b78976 0x7762f081dc8fcf 0x24fa404c5cd168d 0x5b45c5482b8a0a))) (q (q (w 0x11e625d8478905f 0x2a241bc17d1829 0xf8c2b340a98476 0x141459e45638ac6) (w 0x20fe1f889d08acf 0x21a421c3f11605 0x174c48640878a0a 0x17343fe48478ba2)) (q (w 0x31c52c484b8ff6 0x13bc27c83d6909f 0x216e2be89cc90a7 0x217e00180df15a5) (w 0x216a443c01f1639 0x1c40fc493f8b9a 0xc5de49cd83aa 0x119408484a493a3))))) (q (q (q (q (w 0x296634c86789473 0x2c8a532c04f03ad 0xc09381250176 0x2b4e08484a2954b) (w 0x270a570c5d31101 0x24ec2508109071a 0x3fc5a749c38006 0x2c0e1d6849295db)) (q (w 0x11fa58ecaed092e 0x6d2596c505140a 0x14f447e4b3d8476 0x140c4024b4f8a86) (w 0x5bc3f24b5f8fca 0x90c307416582ca 0x2dde32a85970b26 0x1fca5c5c5250dad))) (q (q (w 0x5f45cf4bbd81d2 0x1a6c1ce8a56973f 0xee61bf83b894af 0x2e06007807b1701) (w 0x2f1635785450db9 0x2f5e086854f12d5 0x2f6608685470945 0x25d25edc79d0729)) (q (w 0x2f9600185450a96 0x125a5f4c2911291 0x3062608c6610ce6 0xfc42b84c29821a) (w 0xc5304c2d8ae6 0x21b6001886c94c3 0x1c3254ec0031539 0xc006470d8006)))) (q (q (q (w 0x1c460018710801b 0x1c7254cc0031531 0xc389471d8006 0x1c6e001871a8e27) (w 0x1d923b1c0030ec5 0xc3af47658006 0x1c5e00187168ebf 0x8923adc0030eb5)) (q (w 0xc5a442258006 0x25e600189789693 0x2cc24bac00312e9 0xc5604b318006) (w 0x2c5e0018b169583 0x2b7255ec0031579 0xc3c34add8006 0x2afe0018abe8f0f))) (q (q (w 0x2c8a595c0031655 0xc5ae4b238006 0x215e001885696bb 0x1f0a001c00318e5) (w 0x1de43de4c4581ea 0x1592639cc9518bf 0x176442a4c8589be 0x322e2f4899e90ab)) (q (w 0x1d8a64bc32f189d 0x2f40ac4c9b8e36 0x9cc4ba41598176 0x44425142739636) (w 0xe7415d89828223 0x2ca64fc5e30ed6 0x1864125864d086a 0x934123864c886b))))))) (q (q (q (q (q (q (w 0x1e438687209943 0x1d7c3aa81d69947 0x5400d87e083af 0xf5a652c905003e) (w 0x5ec5994ca78e3a 0x1a7c08984b09667 0x6a41554ca988e2 0x28260cd8a089957)) (q (w 0x32b63b887b90a11 0x1c4a657c1691451 0x14cc3d14cb18216 0x96c3144cb38a72) (w 0x141c0768a40996b 0x32e619f86e6996f 0x26ba205c2f30815 0xd41e049af89f6))) (q (q (w 0x125a65dc37f0922 0x31f265ec68d01fe 0x17646104cbf8a9e 0x308630185ff0d12) (w 0x1e2a660cb4f1271 0x1a745094cc38e2e 0x331e2ea85c4998b 0x33263d187990729)) (q (w 0x1682665c167024d 0x180c2ff837d0d12 0x24e42a48a60999b 0x5fc2ba4ccf8dbe) (w 0x334e0b3812499a3 0x48a66ac5e90b41 0x150c2b74cd781d2 0x336e160889499b3)))) (q (q (q (w 0x170a66ec38b1305 0x225266fc6030d3a 0x1c745ed4ce19602 0x338e35486ca97b7) (w 0x28d254dc7651535 0x208a51ac2bf0716 0x284a672c9291812 0x1682509c6010c06)) (q (w 0x8ac673c5a31856 0x196a674c6030bfe 0x13b42ba4ceb88ca 0x33be382890499db) (w 0x33c630186010afe 0x117433c868d11cd 0x33ce301860508b6 0x22b437989931259))) (q (q (w 0xe7447b4cf586ae 0x337a67accf519ef 0x33d667a8cdf8c02 0x33ca67cc3251839) (w 0x24b2679c8950532 0x33d448282691376 0x33ca67dc357115a 0x24442e981f70352)) (q (w 0x128422e88e71842 0xe2c67889250a7a 0x180c34a85c503a2 0x337c67d8cf70c02) (w 0x21ec1348cf5120a 0x337e0b489b89843 0x2002610c5df1841 0x33ce0c18cf18512))))) (q (q (q (q (w 0x8c448881b70b45 0x6de30185ff046a 0x331630186011989 0x1474342846917d5) (w 0x30842f08cc499eb 0x9a40be83509843 0xcbc6788357115a 0x3392662c357115a)) (q (w 0x181417282f305ea 0x1a644964ce58bfe 0xa244a14cc5998a 0x13b406a8823028e) (w 0xc7c50c898d196e 0x1a0c1b588e71252 0x82c2d185a50d12 0x8d4115835302be))) (q (q (w 0x22b413486030bfe 0x168a18fc2a106ae 0xbd449486830416 0x22b430185ff063e) (w 0x3a4473431f86ae 0x250e1ab88ad19ca 0x4845a683f51531 0xdb44a184810302)) (q (w 0x173446585f506e2 0x239c610891b0afa 0x241436b84ed19ca 0x17fc17a89291716) (w 0xbcc411860505ca 0x12124a1c357115a 0x13b44a18597054a 0x17342ff86050dae)))) (q (q (q (w 0x308448d89110afa 0x239c17a892905ca 0x250e1ab88ad19ca 0xd4450cc10518a1) (w 0x241407481810242 0x239c4a186650dfe 0x9a417a8ce51252 0xc7c1ab88ad198a)) (q (w 0x18142ac86e6863f 0xcbc49649438c02 0xc940b889051286 0x9a418f834b06a6) (w 0xc7e1ab88ad198a 0x250e1ab832f1159 0x250c5c5c6f31259 0xbd437f8928996f))) (q (q (w 0x22b41348cb70696 0x33cc1a84cb786ae 0x24141ab88ad04d2 0x15843734cf1996e) (w 0x33c41928943125a 0x1804302831f196e 0xc7e66283e907ca 0xc7c1f4c2c31129)) (q (w 0x244434581b6863f 0x15860b48350836f 0x250e12082450b29 0x32de2e68ccd1221) (w 0x331601f80430285 0xc7e18f82cb1249 0x33c617382f10ec9 0x33ce14882931539)))))) (q (q (q (q (w 0x1be448289e71251 0xd5c45682690e0a 0x13ec4d949e7912a 0x33ee1978a8899ef) (w 0x23da67ec2f50559 0x1c743ce4cff941a 0x296c5ad83629a03 0xafa5acc3bf16b2)) (q (w 0x8c4089829f0682 0x2c211ac69f046a 0x8c405089b902be 0xd5c456826907ca) (w 0xa3422c83b1007e 0x1e241ab82310456 0x8d43c489d7073e 0x216425f8b59073e))) (q (q (w 0x8ac14684590db2 0xd5c18f89050462 0x1bfc49486a919fe 0xfe1ab88ad120a) (w 0x22b2058c6250ebd 0xfe01f8357137a 0xd5c456826919f1 0xf961208352846b)) (q (w 0x33345cd857d1221 0x30b447384f11636 0x60457785730ae2 0x308448d88cb0bea) (w 0x14c422cc357115a 0x24a434c82350dce 0x180430285d10dd2 0x28c43d8c211236)))) (q (w 0xfc49686f3120a 0x8ac1ab831f051a 0x6042b942358462 0x8d43778924863f) (w 0xfe324803f125a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,15089819494550180372486),(3,218259904036963),(6,1805979735667294212),(10,1053962173398220933),(13,1053962173398220935),(15,1053962173398220947),(16,702641815212294172),(25,1121517267924459668),(31,15772033190),(41,981902380337037398),(43,140203236507863),(67,68725181653069),(68,990910129817165981),(75,1067447680156934276),(76,74961592143371466978656376),(78,9076838520244573429910),(83,6510329948),(84,563007134804353069),(88,119688342114800850189107244),(136,51682885648391),(151,8080475631340185878675),(158,1121523314164293729),(159,68725651497020),(161,66498963579883003948712076),(169,9408947493957323702462),(172,423372451980943379),(174,3837107435808439205893),(178,85771571437601),(199,22542136016913),(200,1121518367436087446),(201,125908847091925),(202,125909182619784),(203,8117535783463230546077),(216,10773132750418941878276),(217,10773348923201055662084),(218,10773348927599370608644),(219,1058473467928977508),(227,810742502202318980),(228,1026919682631073957),(229,1026915284316102788),(230,1026919682362613892),(231,1026919682631049348),(235,32038674249289998237229062),(236,1324114368627269638),(238,1108012515215138985),(243,1035923583082487942),(248,127008492937429),(266,544992186539229222),(269,140204444541154),(270,140203034378340),(272,4685909891720273322016),(274,1806001728584532012),(300,468429889805295621),(305,9076874549041592393878),(310,118761685926023),(313,17614096561584327188230061121174118446),(318,14563614787),(331,1751932144374407186),(350,131400163344478),(366,51682885394454),(367,9076897086833086128283),(368,53332488675393),(375,68725651234845),(390,562985691710398496),(391,125908511531156),(392,9335106447525364908189),(394,8633945525139679756445),(396,69827377741889),(399,53332622835777),(400,1135012671898681500),(401,46733271146532),(410,184724061036560),(414,1044961021927252132),(415,1148546560659128482),(428,80273342496835),(433,887298196832829572),(434,896305396087570564),(435,950348591616016516),(436,124804368744580),(441,1459212463857246212),(442,1459221259950268420),(452,1026937276964839556),(457,1468220762757849094),(458,1468229558850871302),(466,8191327264457945694343),(468,1035945575865442438),(476,7969952820925654245509),(486,544996034964398118),(491,15053020595190753755202),(493,923326993851793540),(496,932334193106534532),(498,292760367078350880),(499,986377388634980484),(500,15771967540),(501,119860593524899),(506,544992186538844167),(517,382841706011574301),(524,134702322122836),(527,38387453479846891496267846),(529,968383332164452484),(530,9187523510828929777860),(538,5132024096773881398442093855252616),(542,436899746557460497),(556,581901942692376786922438901776),(563,572025876515348512),(570,981902380739747986),(572,9408956488511254487160),(573,140204376555640),(584,990910679573102740),(588,9261364524272049627284),(599,999917878962077846),(602,123709488226454),(619,52232909922324),(621,999917878962200726),(688,4362584112),(689,139653010940118),(691,563007134804648013),(703,9187550532977523703905),(705,15436906723),(722,1062977070777794724),(725,1071984270166614182),(735,292766963879641105),(736,67626274054214),(740,1148545463832068262),(774,1639370194458083372),(775,1639378441399271468),(781,76473561146694288360972484),(783,1135037413527748780),(788,1648378493358686254),(789,1648386740299874350),(796,1144045712428351662),(829,1031448024491663570),(839,1144052860462039209),(857,14905536733288342437946),(864,1144052860663316666),(866,37782953708079925550268453),(894,74357940935342691024781490),(902,1751936540138848260),(903,46732801212424),(904,1769950938648330244),(905,1787965337157812228),(906,9187541525778134745284),(907,1751958533056086060),(908,572024229395554336),(909,1823994134176776196),(910,1842008532686258180),(911,7748447747163028619411),(913,3252489),(914,3350793),(915,2150175604047360819385106782486544),(916,58830852235332),(917,468429892825489444),(918,292768064599228445),(920,8412724170455587283040),(921,3318031),(923,9224493560170953719986),(924,70730204196258027511496836),(925,3318037),(927,68725651152941),(928,3318043),(929,3350811),(931,3219749),(932,3252517),(933,3285285),(935,3350821),(936,3186983),(938,3252519),(940,3350823),(941,1769972931565568044),(942,1787960941393371154),(943,1783483730447679532),(944,1801471740275482642),(945,1819512527466643500),(946,1842030525603495980),(949,127008023158934),(950,108312969494662),(952,14352044320389790793794),(953,1769946542883889170),(954,1819486138784964626),(955,14499618272979467206722),(956,14794766178158820032578),(958,269902968788186869195566759980),(960,1071984270167023791),(961,3350845),(962,1044943978355630216),(963,20605184100368234123130393486312914948),(964,129202415255684),(966,972895731307823239),(967,3252549),(968,3318085),(970,3187015),(972,3252551),(973,3318087),(975,14942340130748496445506),(976,2150158273189152981948456065581074),(977,14610298737421724516418),(978,15053110685878018850874),(979,562985691710226461),(980,53332622934033),(984,3318097),(986,3318109),(987,125908511531215),(989,35737349513248),(991,80273342496875),(993,756685010740740136),(994,1026900988382969956),(996,954843394345042004),(999,864771401797632064),(1002,1134987379439861884),(1005,1143994578694602878),(1006,963850593599782998),(1007,1035908187637710950),(1008,1008886589873487968),(1009,810728206269186100),(1011,15053034108739421585474),(1012,657604719426961424),(1017,3984965149811403989012),(1028,544994935452770340),(1029,604183958513249628683049336892),(1034,3984965149812410720297),(1045,68726255427661),(1047,4362461201),(1049,1013406683718885509),(1051,35738288988177),(1052,3837377668281373466665),(1053,69823657410009289765077124),(1054,1134992872366907445),(1055,468429892288651341),(1057,563007134804615245),(1059,1035953266741813289),(1061,8486529173794392449040),(1063,9076770979995400183955),(1065,123314344747336099095494722),(1066,1108016365720871127),(1067,2150098844208105591415719610859524),(1069,3837386693623106936873),(1071,1823994134915096582),(1073,6510313559),(1078,2150098844208105591415721020260358),(1091,8634058124478226407589),(1103,1117012568181407864),(1115,1031448024222597253),(1117,1044962122311188646),(1119,1044962122311188649),(1121,69823350931488),(1123,1013428676703101064),(1126,571992890360987677),(1127,8322048064),(1129,1116972980930379896),(1131,14942340133497879494722),(1133,810733703222796349),(1178,463924093772251215),(1179,46732801212438),(1180,69827377741886),(1181,51682885672982),(1182,6383316631413488566420),(1183,4464575992129231691817),(1184,69825297276990),(1185,468429893160902701),(1186,1103494072113733764),(1187,6510272582),(1188,46733271146546),(1189,1148536666665402575),(1190,563003286044123168),(1191,90713736257556),(1192,990910679572062229),(1193,50583374045204),(1194,9408839395470833500310),(1195,69827377725500),(1196,9002984002601855647877),(1197,972894631594729605),(1198,32988906012701),(1199,1067469668241670228),(1200,139104931807296),(1201,495453140528439366),(1202,977386680309416000),(1203,13540387581146570522690),(1204,1040450275608510614),(1205,572017632124526614),(1206,9003024538847128756372),(1207,9003024536647971258573),(1208,990910679573176468),(1209,139104663273524),(1210,262470492037476332793191841836),(1211,1148549309102653602),(1212,21103644601263457654040081686669410348),(1213,9335025395928627650708),(1214,454896551270359060),(1215,972894631258988691),(1216,572010484829126688),(1217,1071984270166769830),(1218,1071984270166769833),(1219,495453140528439334),(1220,47834460618772),(1221,69825498669118),(1222,382843355748802580),(1223,1144045712428294318),(1224,9224371956933029240979),(1225,8523538497),(1226,563017030878896181),(1227,972894631258988692),(1228,70125667413847194112098324),(1229,136903559659584),(1230,9002984003701568995476),(1231,1044961022799683748),(1232,74357940935341590908985522),(1233,1044953874564677768),(1234,1044953875101622408),(1235,68725651243059),(1236,45633759518740),(1237,572010484829143110),(1238,53332153090118),(1239,563003286044188737),(1240,572010485164728385),(1241,563000536660975669),(1242,274854729019115366590001463342),(1243,743151116342337574),(1244,69823350833184),(1245,69825498456112),(1246,97315302678593),(1247,68723839205405),(1248,50583642480708),(1249,144296839291692997547935750815164783443972),(1250,1067421839351357493),(1251,1148553160413692070),(1252,554002134774620196),(1253,62871706505693199774892168),(1254,468430988847120391),(1255,69825498578976),(1256,30225949706249592599789572),(1257,9224471042172615540923),(1258,9076897086833690337467),(1260,3837377660034230853670),(1261,122604070346817),(1262,572025879535558743),(1263,436895898602479645),(1264,572025878327337013),(1265,1148555905367113890),(1266,562985691106377760),(1267,136904969715889),(1268,5838733320),(1269,136903425425472),(1270,10133700616),(1271,98966516178965),(1272,114905475416096),(1273,130300517498972),(1274,67626139820052),(1275,139654687866944),(1276,414377898519330836),(1277,139654687866932),(1278,69825498677280),(1279,22542136033297),(1280,74357940935341591244529842),(1281,571992890025566240),(1282,563017029805252677),(1283,81919790981188),(1284,8634116660276118233255),(1285,58035080926042198874169384),(1286,69827176357953),(1287,563009333223923732),(1288,554002134774620228),(1289,1108014716520554665),(1290,68725181661213),(1291,68725651431484),(1292,1107983376008601623),(1293,16711139452),(1294,9335151507164830122148),(1295,382843355278901268),(1296,46732801359908),(1297,105563586043937),(1298,69825297104947),(1299,122601385639958),(1300,5838733332),(1301,1121523316177813639),(1302,1126004373065261210),(1303,436900846605959197),(1304,53332622934045),(1305,6510272532),(1306,74356280566222827522080855),(1307,9999482902),(1308,5839044627),(1309,69826371108929),(1310,8560320698775009263749),(1311,29139205685253),(1312,563000534983155732),(1313,98410317651988),(1314,14362534021),(1315,572010484829044787),(1316,8449599696438547349637),(1317,74357239914028594649227462),(1318,8389484636),(1319,69827377766465),(1320,9371909852130196578344),(1321,9224480056518695886995),(1322,1040437078246555688),(1323,1040455223679320279),(1324,9408965511654300860594),(1325,118761685827731),(1326,1117010915222388856),(1327,69826370846779),(1328,314470321470415540720478142508),(1329,1044958823105200264),(1330,1324083581899038729),(1331,896273507364388902),(1332,9076811516241478590614),(1333,9076843046387409870919),(1334,9076843046387410083975),(1335,69824827531286),(1336,9408911461862038323366),(1337,563003285574426644),(1338,9408852906269715611798),(1339,123707944042560),(1340,123707944058944),(1341,8301827554674377588872),(1342,468430992873930790),(1343,69827377684545),(1344,9150233644881339097129),(1345,9335065929974743187604),(1346,1099005867797004493),(1347,9076870068535266418886),(1348,69827377872958),(1349,262473514794756239832709087236),(1350,69827377684542),(1351,125355601207437),(1352,68725987065885),(1353,5111771402567281864138860839272596),(1354,1747442840008957956),(1355,4612172464368527310884),(1356,262468981064678267941168398340),(1357,33551602663459632861003820),(1358,2150190453584585897409895756611588),(1359,64079746868077093224218708),(1360,17594132267013),(1361,53332488708128),(1362,3099395315890183536646),(1363,53332421550148),(1364,572010485097168925),(1365,572010485097603104),(1366,53332421550112),(1367,76170185763930494244798588),(1368,5704515603),(1369,77078171589914098054824056),(1370,1098981675319328805),(1371,52231030439956),(1372,972895730300346391),(1373,981897982156210240),(1374,307041168527758110209454997532),(1375,207993875794555023565875363844),(1376,14905446628855839596585),(1377,1787985130246430726),(1378,8560329700476840444040),(1379,1044953874094424145),(1380,1108013067185963183),(1381,1040450275608494216),(1382,73752592536779443454517405),(1383,9335025395928627847325),(1384,139102651064525),(1385,51682885648403),(1386,9335151496716247924893),(1387,1144034165945630846),(1388,7674638256169058181253),(1389,69827176415291),(1390,1787975785739788320),(1391,4501446957881608413234),(1392,9371702663459204046949),(1393,968383331761438748),(1394,9371914346387263750270),(1395,563003285440167968),(1396,16912310332),(1397,117268165960611931365933084),(1398,7859209291242790887558),(1399,563003286044188704),(1400,11953868503918561271817),(1401,136354073288824),(1402,68725651243067),(1403,53332488609824),(1404,69827176046639),(1405,6174711875),(1406,69825296998447),(1407,4612172464368527114300),(1408,1026920227353051177),(1409,73752592523266994566897812),(1410,9999482888),(1411,37480722203628425615786028),(1412,1098981675319459988),(1413,1144052852139499615),(1414,15944260919304),(1415,37480722203628425615786033),(1416,121502545199136),(1417,110621398422651286210592814),(1418,1098999269787607188),(1419,32038895664264827462058000),(1420,3984965149810598518789),(1421,32039854998555396720312336),(1422,604181237950603219490953248902),(1423,119688342092277903713206338),(1424,1639378441399271473),(1425,3099395315889445421062),(1426,31435797993673398038110247),(1427,1108007568553975958),(1428,468430992672219143),(1429,207993875794555024665588318212),(1430,563017029335531597),(1431,47834460635158),(1432,32038858743756181790359570),(1433,563003286044024861),(1434,468430990793400358),(1435,1135025313731870844),(1436,609136625549340423124380074134),(1437,436900846203305999),(1438,10773348927599706152964),(1439,959366236432547868),(1440,468430992873758767),(1441,68725651284027),(1442,46731995906053),(1443,486445941273698340),(1444,262473817100029646078455365636),(1445,3837386691975651647558),(1446,3837386691975785865248),(1447,139652338819167),(1448,3837377684772772552709),(1449,1459212464192790532),(1450,118211795656837),(1451,486445941273698372),(1454,37480722140567033904218156),(1455,9297861653862831333392),(1456,1044953874766020741),(1457,8523702366),(1458,73752444949314404689027219),(1459,139654956302400),(1460,8523358268),(1461,16979574848),(1462,7969930297429825085575),(1463,122060287959175),(1464,69825297129531),(1465,72241878047170970334658756),(1466,140203236565207),(1467,110016824845891427021455428),(1468,68723839295520),(1469,138551418142844),(1470,8456732736),(1471,3837377684776262672452),(1472,564565947730748943468252504199),(1473,69827377872990),(1474,140203236540631),(1475,468430992873545735),(1476,125356473090088),(1477,15772426366),(1478,562985690770808864),(1479,4021863141561068068946),(1480,31435871794158843363450912),(1481,9408911461862038323398),(1482,1468220762757849127),(1483,4021840609817492029444),(1484,269901155104287026273338302525),(1485,468430992672694351),(1486,9408902454111483855017),(1487,35738154803217),(1488,1148538315999994054),(1489,10773389459995748507652),(1490,55531511914501),(1491,68010194880076613185478804),(1492,436900846606229533),(1493,113261375840399),(1494,1035950524204638342),(1495,9187451443338951557268),(1496,127008090284179),(1497,122604070322238),(1498,122601385640006),(1499,9335065929974743072916),(1500,69827377766429),(1501,139099495727144),(1502,3984965149813551570985),(1503,9003002020299101733012),(1504,53332488675408),(1505,9003056068993060610221),(1506,69826371084375),(1507,53332153073696),(1508,53332153073729),(1509,9003074085041173471396),(1510,1121526065091354820),(1511,9076770979996407218326),(1512,6678478045741919027240),(1513,50583239802933),(1514,20605244974835051226356791550004461634),(1515,8523726935),(1516,6107619410),(1517,30830486412040401280090116),(1518,563003285842878496),(1519,563000535318634528),(1520,47834460610569),(1521,5704802357),(1522,2576128491667288936085707345477676),(1523,75566940623003906559590578),(1524,46733271195701),(1525,9003002018649834406021),(1526,9187469459386929922181),(1527,68725986992195),(1528,29139205857302),(1529,53332018757661),(1530,990910679572709509),(1531,990910679572783237),(1532,9076870068535266394319),(1533,544991084745760809),(1534,1071984270166999255),(1535,5839020054),(1536,572025878730129458),(1537,70126147096801536703266948),(1538,1031443076219551892),(1539,8560329705424709935237),(1540,9335178530960543547549),(1541,1062977070777933988),(1542,468429891080462377),(1543,9076770979996205965462),(1544,1022438075987951764),(1545,9002984002601856114836),(1546,292768063391268881),(1547,1076417492459208774),(1548,4362256392),(1549,9076798002144061571207),(1550,53330676531248),(1551,1121518367436087431),(1552,15772475569),(1553,14314894102872073764880),(1554,1044953874698895496),(1555,9002997515050206584980),(1556,5839003656),(1557,887308094182588581),(1558,53332622811168),(1559,35738289143837),(1560,4362584124),(1561,1031445275444158612),(1562,9003002018649833898131),(1563,1031443076219043987),(1564,9003056070092773687460),(1565,69827377520690),(1566,1031445275242807444),(1567,1071984270166909094),(1568,562985691106394148),(1569,62871706577752443885592712),(1570,64381498707634834069553192),(1571,1062977070777794597),(1572,436884902144081949),(1573,53332488675360),(1574,544994935452770371),(1575,53330676531260),(1576,1107983376009314367),(1577,9076798003793396162710),(1578,9003074085041039106244),(1579,6510272579),(1580,1044961020786090148),(1581,968378385436033174),(1582,1648386740299874343),(1583,12876304794493026664514),(1584,1144037465621381325),(1585,69823350874141),(1586,9335178535360133562461),(1587,810740302977540228),(1588,9003056068993060544676),(1589,5839142982),(1590,9334917296341484306460),(1591,88859885128367218314510342),(1592,127008962560169),(1593,20605184100368234344513846969725632540),(1594,563003285440069692),(1595,1053966022494265479),(1596,3557007382),(1597,53332622835729),(1598,6308946002),(1599,6308946005),(1600,563000534513369133),(1601,1468229559052197894),(1602,1144037465621504206),(1603,9261364524271848161428),(1604,572010485164728352),(1605,125909249728676),(1606,68723839320093),(1607,1067410293070250020),(1608,604184865318429943426855182458),(1609,127008962699430),(1610,105181121517887267174752284),(1611,69825498456124),(1612,69825498677335),(1613,262463237744553761983627837444),(1614,6510329936),(1615,1121527164602867925),(1616,1071984268623061157),(1617,19948751844240868136501252),(1618,1008926177124515936),(1619,262470492037476332790507159556),(1620,122060287959187),(1621,454892702778335252),(1622,2150173130585465956269840052797468),(1623,5839003668),(1624,1787965337493454852),(1625,119687567288493311217205314),(1626,1648378493358686257),(1627,8671014666863148605543),(1628,631424986976139924156146090146),(1629,8117540287063663362181),(1630,8117526774614708363397),(1631,8523538514),(1632,9371909829592087273534),(1633,1463728156904374316),(1634,66498963746517840032841861),(1635,9076870067985376362662),(1636,262474119257666047147430658054),(1637,1342316552),(1638,129208187396309),(1639,2576175541549621358745259415650348),(1640,53332488618001),(1641,1476534280),(1642,1099008066820260036),(1643,46732801130504),(1644,69825498677328),(1645,15772164148),(1646,1071984270166507591),(1647,8523358256),(1648,8670996588690615468073),(1649,69827377856604),(1650,1058463014783000629),(1651,604186074354943536044875022504),(1652,9003069581441411481768),(1653,549493036447842323),(1654,121502545084448),(1655,16712032352),(1656,15089914069593136472110),(1657,2150190453584401461496005454520324),(1658,9335065929974877429893),(1659,563003285440045109),(1661,69827377872961),(1662,562985691106279444),(1664,1472713363241877508)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755209,get4 s2755209 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755209 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8d635584f50d95 0x816030820503cd 0x21660f3806b0f19 0x17fc10381ff0b45) (w 0x1a244ebc03f0c06 0x216625d885896b3 0x23da5adc6c91579 0x8c442c8cf99326)) (q (w 0x30841ab88ad007e 0x192422c892899ff 0x1bcc482853d0dd2 0x21ec2e88cff125a) (w 0xd5c14680a31236 0xfc42c88f70456 0x1f6222cc2311842 0x33941f448598eca))) (q (q (w 0x22b4134818106a6 0x231a1f4c45906ae 0xe2c1f48905098a 0x11645ac8911042a) (w 0x8c401f820503a2 0x79a1f4cc211236 0xe2c463828d1702 0xf7c1158585042a)) (q (w 0x8140e8891b06ae 0xfa41188c21007e 0x80c0f3422b88a6 0x24442f483c700d6) (w 0xfc10284530456 0x1692102cc210462 0xfa0ffc20703fe 0x12fc67c42038406)))) (q (q (q (w 0x2e2c1ab88ad040a 0xe3c5454205920a 0x193c35589d10b72 0x1b4c01780dd07f2) (w 0xbd45208c750d9e 0xfc0e888cb0bea 0x22b42c28c211236 0xfa447384fb06ae)) (q (w 0x26dc2d14207840a 0x17fc0db868b10f6 0xfc0e882690c06 0x275c674422b8b0a) (w 0x225410389290d06 0x31d2103c5e90456 0x1a0c1b5892905ea 0x6dc4eb81ff112a))) (q (q (w 0x17a410385d110f6 0x246c01f85ff0b0a 0x8141f488e71842 0xd4a0ffc357115a) (w 0x60445642078302 0x1b6c2b8422b86ae 0x1d943ec88530c56 0xd4c1a8826105a6)) (q (w 0x21ec0fb81a50456 0x9a446585f50406 0x261c20e83e911ce 0x22b410285cd042a) (w 0x246c0ff891106ae 0xfe01f81d11842 0x279a0ffc2a506a5 0xfe01f8925058a))))) (q (q (q (q (w 0x325a101c6a90d99 0x13c4530420585ea 0xb1410288948457 0x1be449688ad1252) (w 0x8c667787070dde 0x2632146c45d08fd 0x6a4153438f81d2 0x1e8c278856e87bf)) (q (w 0xfa646585f5163e 0x200422cc17f139d 0xfc326843908ae 0x1bd449685ff0c02) (w 0x1b6e4568709120a 0x1b72463c291054d 0xdca4dbc53f0c46 0x275e51082ab01ca))) (q (q (w 0x5fc4f3caf9162d 0x1c4c03a8a3f04b2 0x1e3c4eb82910526 0x1bd449688cb0bea) (w 0x1ea24ebc1a9115a 0x2c7c3d1843f09e2 0x182c4eb87af07d2 0x24fc40489cd0c12)) (q (w 0x26dc46585f50352 0x24b411889250d52 0x246c66d88ad0dea 0x17cc2ef891110f6) (w 0x24a436d85cb0bd2 0x22b43848701120a 0x1b6e0178b2a87d3 0x1ea644a8c291601)))) (q (q (q (w 0x6c2456c2f516d1 0x1c5c3e341b18e9a 0x69413881fc93af 0x2254192830c9657) (w 0x181434b80890dce 0x127c63746058c02 0x2e8a5acc57d07ea 0x1c742cb859301b2)) (q (w 0x484012806f06e6 0x181447b8b59024a 0x1e8c3a687570f1e 0x15f45a6879f07ae) (w 0x208c65b8ccd1222 0x13fc281853111ce 0x15cc27684f109f6 0x60446585f50aea))) (q (q (w 0x284a5acc231124a 0x20045ac891b0d2a 0x114c22b89050e16 0x7a42f9864d0872) (w 0xd0c01f85ff0c02 0x23da509c2310d86 0x239c41186051792 0x13b427d85030a62)) (q (w 0x18160c085750ae6 0xfd467b8aa5127d 0x24943d48181024a 0x33823d4c9110462) (w 0x15c4367853305ea 0x1dc58d86ab09e2 0x15f44218b4d0f52 0x10e432685e91222)))))) (q (q (q (q (q (w 0x17d430085d10c0a 0x60401f88cb0bfe 0x2f1a302c231124a 0x2e1432688f70872) (w 0x1c2c302891b0bbe 0x17fc30085690302 0x1b0c1a1803f0c06 0x1816509887b0462)) (q (w 0x1c6c54e8ac103f5 0x2ec5a888cb0bea 0x4940938b2b07ea 0x1ea62be8231124a) (w 0x2dbc0c38ad90f11 0x323429888231952 0xfc25f832f1272 0x119c3d480771002))) (q (q (w 0x1e2667c891b10f6 0x1ea60d583710b2d 0x208e0ea83910429 0x244448281690f11) (w 0x24b42e585e90bbe 0x241422986f30c9a 0x17fc3008a130c0a 0x1c4a302c3e9007e)) (q (w 0x28843d181210186 0x17d45a28aab01d2 0x339446140c39196 0x27341fc80c311ce) (w 0x22540d4893f1012 0x15f45a689931602 0x17a42ef89111236 0xfc2ff86010c9a)))) (q (q (q (w 0x604374892d10f6 0x24a437f890507d2 0x30e11889250c0a 0x15401583fd0f0d) (w 0x2ac05681fb024e 0x134429f827500ee 0x115c2ba85731002 0x232c2fa80c30872)) (q (w 0x604374892d10f6 0x24a437f890507d2 0x260447b402b8c0a 0x193448d843917fa) (w 0x180401585cb0ba2 0x21ec01f86030bfe 0xfa40c086e9125a 0x181449486ff120a))) (q (q (w 0x6da015c231124a 0x39c44a878707ea 0x249446585f501d2 0x1a1458a40558462) (w 0x239c27c80548157 0x49409380d50156 0x2ff448d84ed1252 0x239a02ac6010c06)) (q (w 0x1a7c1ba8b270906 0x3140828c6f0afa 0x1e6438981210726 0x2c7c3c387550f1e) (w 0x14c426888cb0bea 0x2b629d88f70a7e 0x239c6668b571221 0x2b427c83f707f6))))) (q (q (q (q (w 0x246c02a807300de 0x14fc29d88f717fa 0x15d42b9880109a2 0x17cc326843908ae) (w 0xfc30185ff0c02 0x604374892d03d2 0x2b649486ff120a 0x2a640018a8b0905)) (q (w 0x239c44a84f910a6 0x246c2e68cb7036e 0x2ff4400807300de 0x180c2fa845700aa) (w 0x193411889251196 0x17fc300803f0b96 0x134429f853b11ee 0x193421c85750ae6))) (q (q (w 0x24140c080ad0b96 0x180437486ff125a 0xac494803f0bfe 0x297a015c3e90c0a) (w 0x11542bc403f8652 0x2b6232871280ab 0x30e35584d10d95 0x1c720dbc2dd0555)) (q (w 0x1b32118c109021e 0xc321f4c6ad05da 0xca43b1430d8302 0x117459643fd865a) (w 0x17fe04a81468beb 0x16da300c0fb1491 0x105c4ba46038c9e 0x10f627f843c8c0b)))) (q (q (q (w 0x1e2612e82610b6d 0x3052400c4390781 0x19644ef487b8306 0x1a0c2d1440b8816) (w 0x1c40878122912b 0x14402d81fa9197 0xff247bc39511cf 0x1292482c35305ee)) (q (w 0x320a488c93b0836 0x9043b1491b9a02 0x7f438d825d05a6 0x43c1a8835303f6) (w 0x6d2492c1190236 0x7ec0fb811d07ca 0x1c741c884a487cb 0x13459749298462))) (q (q (w 0x24b60ea839103f6 0x1dd416c82d50695 0x11fc3f385929303 0x106c26c87a306da) (w 0x1174492893b094a 0x196c2fe80db01ce 0x24a438d87131302 0x24b406d80e708ba)) (q (w 0xb4c5ad492d8afa 0x2cac0e9835106a6 0x2f8462682150232 0xd744648afb17fe) (w 0x11fa496c0e3125a 0x196a4efc36d16fe 0x17f411187618ec2 0x85420e862a8447))))))) (q (q (q (q (q (q (w 0x20240f589871427 0x2d043e687d91642 0xf5c2a28b709493 0x261c2fc86230ec6) (w 0x2924590880903d6 0x9c4494871b0f9a 0x2352524c82304d6 0x39c52488bd0dfe)) (q (w 0x11742be89df01b6 0x7ac2108986962b 0x13d42cb87a31386 0x11743b18b4308fa) (w 0x1c6c2be826b04e2 0x88c06d80e70e26 0x36c073845d001a 0x2c9410a49878afa))) (q (q (w 0x2c544c3835d06b6 0x11742be882313be 0x4644884b158542 0x13d416c87a3069a) (w 0x1ab45a182eb0cb6 0x117438d87130ec6 0x196a488c0db01ce 0xe345a544d589aa)) (q (w 0x10745c149c39386 0x2c962a584a11643 0x1c4c11189c30f45 0x142a4e1c45d001a) (w 0x142a3bcc7790f7a 0x128411884d70f82 0x120c1fb835b094a 0x13323dec45d0902)))) (q (q (q (w 0x2d2e1e283c308a6 0x32ba5a8cc830941 0x32bc58a82a1125a 0x1c7447384a4962b) (w 0x106c1ca48e78462 0x106c47b4b59894a 0x117449d8b5b894a 0x76410f892496ff)) (q (w 0x43c0fd87110ea6 0x239c3ce8b7f0236 0x2dfe06d80e708ba 0x2ffa5c0c27d0af1) (w 0x88a5bfcb7f021a 0x4345ac42238bf6 0x117438e879d18fe 0x30a25acc0db01ce))) (q (q (w 0x2d665ac8b8b80e2 0x193c2c482eb0d99 0x764488875f03f2 0x1c4400687530446) (w 0x117408d810f0e26 0x9ac13880db01ce 0x4fe27a813e8b13 0x114c0c385311701)) (q (w 0x204c3f884a109da 0x2d641ae8afb117a 0x38c22e8b7f04ea 0x1a1c18d8ab48fe3) (w 0x3411189249223 0x39c22e810f0b12 0x1fc22c4c56701b6 0x29223f8ccaf162a))))) (q (q (q (q (w 0x208c49689df130e 0x39c22e8c570afa 0x13bc3d1492d81b6 0x128461685710826) (w 0x15d2524c45d0ae6 0x32cc55ac853107e 0x341118a490a72 0x117408782310e26)) (q (w 0x1c45ed4a498302 0x24ec25281250a72 0x29260c0845d1492 0x204c2cb891111a9) (w 0x29241ad836117de 0x35415087f1125a 0x32bc06d80e701c6 0xe345ec83d686c3))) (q (q (w 0x24a44ef810d094a 0x21e4435845d0afa 0x1bac4c988808fe3 0x24b630586cc9223) (w 0x2f6c524c0511851 0x43449d84a50836 0x36c073845d0fe2 0xd861b08caf10d6)) (q (w 0x36c073841b17b5 0xc4e1898c6c8fe3 0x76258ac2d90ee9 0x2d660fc81fd04aa) (w 0xb044528a6f14f1 0x270c08481210ada 0xd84150848109ae 0x277c3d4882318fe)))) (q (q (q (w 0x270a5bfc45d0afa 0x277c5bf80db17b2 0x11742be88230f52 0x106c3b849c38542) (w 0x135c28587bd0f72 0x1174240848307ee 0x48411888528f7b 0x1174240856d0a72)) (q (w 0x1c74038812296ff 0x141ca4b818462 0x8c45c08797094a 0x22ac2a683d70eee) (w 0x120424183f709ae 0x120c1b882c108ba 0x16c0fc400588ba 0x2e8e0878071094a))) (q (q (w 0x12943a9811b16b1 0x11745d187f10e22 0x2c223f8c0db01ce 0x2baa189c6870626) (w 0x1b4432d82d5052e 0x136423f85910b16 0x338c53c429789a2 0x1b46452847d0b22)) (q (w 0x2c5416986c50d99 0x2be43b1862914be 0x29e458ac1a50d52 0x239c3e886d108fe) (w 0x39c1eb87770f3e 0x69414b85671156 0x1407180db0fe2 0x1534452845d0542)))))) (q (q (q (q (q (w 0x35418988b10a7a 0x143f881a101c6 0x1663f89c306c2 0x1ee43e88b150a15) (w 0x1dc43bb879f11ce 0x1ca42a2854b07ae 0x39c071845d08fa 0x338a14bc7f101b6)) (q (w 0x117414b847f0b22 0x1214bc5670fe2 0xb0444e40058582 0x21a2002c361000a) (w 0x1600283610582 0x1b72189c53d10e5 0x27421b0c6d70d4e 0x1b46084850b86b6))) (q (q (w 0x1ca622a85e90785 0x2a2c48789030ffe 0x1b403a80770ada 0x48c090838b0836) (w 0xd6c1fb810d094a 0x120424184d706d6 0x1fc663f800508ba 0x214c23f83ef0ae9)) (q (w 0x1c7459e8ba28fff 0x2e8a3a7c74f11ce 0x88c3a5800d036a 0x1bac459400d8432) (w 0x552111c8a51162 0x27c193834d05ae 0x196a473c26b1582 0x260416985b10d66)))) (q (q (q (w 0x239c1a9835107ca 0x1cbc38d8bdb0e9a 0x30a456e807100ee 0xf5c282822302d2) (w 0x2ffc3a784a5001a 0x117415080e701b6 0x106c268853d0a9e 0x1fc40868c7f094a)) (q (w 0x7f2006c45d000a 0x1ab41828241047a 0x23da182cb2d0da6 0x1d2c1c88ba3167a) (w 0x1e743bd877f0e1a 0xfe418246ad8e9e 0x1fba182c45d08fe 0xc1403680770e52))) (q (q (w 0x22941eb86ad0446 0x12941c588a71156 0xdac1508bff0e9e 0x88e22e8bd908fe) (w 0x1e92182c5e91695 0x16c454e865b17be 0xd441f2898105a6 0x1dc5ec88e706a6)) (q (w 0xf440b48add0e5e 0x1d3c3c9847f06ea 0x1c45ed871b0e9a 0x36c073845d094a) (w 0x88c61482a117fe 0x14006853d0a9e 0x1fc406d80e701c6 0x117408684a50836))))) (q (q (q (q (w 0x2cf40fd400d98fe 0xb04006422383f2 0x1ab601489d0801b 0x48c20d80291515) (w 0xa409346b3894a 0x120c2408b7f0ada 0x135c359456d88ba 0x120424183f71276)) (q (w 0x1d2e086872988ba 0x34002887910d6 0x30a403683048f4b 0x126c23b86a106d6) (w 0x12941c5800510ea 0x34434845d021a 0xf5c524871c800b 0x129420d887910d6))) (q (q (w 0x21fa182c4d110d2 0x11fc18285051222 0x36c0738873000a 0x1174086893b0f4a) (w 0xf5a002c00d10d2 0x14438e83058ffe 0x140c08533024a 0x39c43c886b10d2)) (q (w 0x129420d87a501b6 0x34086893b08ba 0x1b2415640058582 0x1e965de81a9001b) (w 0x17dc2fe89951155 0x2b0448283508fe3 0xc1c112877e8fff 0x1ef409c8a288eff)))) (q (q (q (w 0x2ef40d482ad0bee 0x1174240848306b6 0x23de65788828273 0x1b4435941398272) (w 0x1ace1ad88cb1126 0xd6c465810913a1 0x1174240848307ee 0x17ec149865a8da3)) (q (w 0x48c39486ad0bfa 0x4e4356c6b30da2 0xfdc1ad84d71196 0x4e622e84810906) (w 0x117424087a511ed 0x4e60028c7f0272 0xd6c26b88cb0d59 0x1174240848307ee))) (q (q (w 0x223438188988d5b 0x2e043e6860e8d67 0x288415682931286 0x1acc5de81a90b0e) (w 0x120424183f706b6 0x2232359c6ad08ba 0x1acc3d286d18e12 0x117424086ad0272)) (q (w 0x1c7209ccc7f000a 0x2262356c3d71716 0x1ace074888d0dfe 0x43c2c489871249) (w 0x16262b380db01d2 0x2e8c3d2c71b0ee9 0x2d0c2c385910cb6 0x134426c80c308fe)))))))) (q (q (q (q (q (q (q (w 0x129420d86ad08ba 0x117435985670b12 0x3a4449888501b6 0x136622e8bd88187) (w 0xa5c2c3c6f71135 0x106c26c83d71252 0x22642b3810d094a 0x117406188830e06)) (q (w 0x2234449888501b6 0x1bac44d40c381d2 0x3a444c888d0a9e 0x1aa42fa83d6852f) (w 0xf9226cc5450a96 0x239c5ef874d153a 0x1414397871b072a 0xf5c56e807100ee))) (q (q (w 0x5a46148b79094a 0x1e74086854d17b2 0x117406d80e90e9e 0x30c4498883052e) (w 0x14074888518fe 0x13642c342978272 0x30c3a787031132 0x2214449845d01b6)) (q (w 0x3a4446829718fe 0x48a061c0050272 0x39c03a8b45029e 0x15d2061cc7f0186) (w 0x14f463f41398302 0xab2061c0c3052f 0x21a21f2c2f1035a 0x219c07484d9995e)))) (q (q (q (w 0x1ef22c4c0050186 0x5cc149857d1802 0x14403c871d072a 0x1e6425281230242) (w 0xf5c3d187250462 0x135c24083f70a96 0x1174074848306e2 0x5cc37b888082e7)) (q (w 0x14433887910d6 0x162463f80c310e6 0x3a443c886b0e96 0x5ce00280c310ce) (w 0x3a40b9856d18fd 0x30c433886b10f2 0xbe44964005800a 0x5ce22983be8187))) (q (q (w 0x177c1df44d78bbe 0x1626561875e8adb 0x214a356c41d1991 0x7942e346b38e3a) (w 0x576012815c8e4b 0x1cbe012802d03f9 0xab23a5c5df0b91 0x2b6a3a7c1a305e2)) (q (w 0xb4c37048e78d62 0x16045c946b18d62 0xafa482c5d50c5a 0x13d43d149118d32) (w 0x17a42d249258a0a 0xbb4463492d8c22 0xc9c195875e918f 0x9c417b8352930f))))) (q (q (q (q (w 0x120c1fb89d09387 0x194c3654a498902 0x2c56374889895b7 0xa445604b2d9136) (w 0x2d2e5a7890a967b 0x2dfe37f87011149 0x229201ec03d18cd 0x16ea5c0c6ed0dd6)) (q (w 0x74c2dd4b8b94c2 0x1b4c1fc860c9727 0x16043168cc6977b 0xb044464be18d2a) (w 0x1ba44954bfd914a 0x305637f890a9803 0x1bfc4464c218dd2 0x319e3c8874c989b))) (q (q (w 0x1682636c66f0b41 0x18740e34c8d8baa 0x32362c08c8c8c3b 0xc4211bc02b046d) (w 0xac18a43118056 0xcfe015833e862b 0x6a00ac02b0029 0xac00f401b8056)) (q (w 0x1ce60158738803f 0x221a63bc02b18ed 0xac65c48878056 0xae0158a08996f) (w 0x12504ca4d124d 0x2f844284cb983d2 0x331e0cd884d10ca 0x2a22666c0150fc5)))) (q (q (q (w 0x2baa66dc25f04ba 0x194c3664aeb8e2e 0x339600f87d499c3 0x5400f801b0fbd) (w 0x33be161800499d3 0x226a67ccbd31105 0xb1c67c4cff97a6 0x33e622e800519de)) (q (w 0x333600f801b1999 0x6ee2f581bb18b1 0x202a62ccc8112e9 0xb0c434480b85ca) (w 0x5400f87c29903 0x22e04580469a03 0x1292681c2f50da5 0xa9a682c71d00a2))) (q (q (w 0x34146144d078ca6 0x341622e80db021a 0x339261cc5db1871 0x1d8a672c0150036) (w 0xf5a684c2e705e2 0x342e2a68d059a0a 0x2232686c2fb1019 0xdb46854d0f81d2)) (q (w 0x254c23f802f15f6 0x2742685c45d19f2 0x341420d84a5021e 0x11fc0178afb01b6) (w 0x342c67c895308ba 0x1c84417807893a3 0x1c4c3868c290ebe 0xe2c63888910722)))))) (q (q (q (q (q (w 0x223c17c8c6b01b6 0x27441fc8d030da6 0x2d0c57d8cb91a16 0x254c22e847f005e) (w 0x151c0028cef19f2 0x151e68386ce800b 0xb0c43f47218b22 0x22624a9ccb9000a)) (q (w 0x1174002895317a6 0x258c62e8214800b 0x27462be859692a7 0x33bc67f86e90009) (w 0x584090400588ba 0x31761b8848297a7 0x32ba635c2eb0699 0x1bc0924cf981aa))) (q (q (w 0x14f4379888c99ff 0x14403c4d0599de 0x1294091816706e2 0x1c8c08681210e52) (w 0x342e22e8483124a 0x34141508d0f0a9a 0x1427d8cb9117a 0x9ec14082369a23)) (q (w 0x344e2f982110503 0x31e268ac6e91211 0x14f468a4d17821a 0x31743de4d119a22) (w 0x4345ff87291a16 0x1465c845d01d2 0x153468885691a0a 0x3b40868bd2800b)))) (q (q (q (w 0x31ba002cd05000a 0xb1c45940ed8afa 0x15360028cb91102 0x226c394c0e9195d) (w 0x16002854d19de 0x15ca2a6c2c71105 0x1b440047bd9906 0x10fa400c1270ae6)) (q (w 0x6c01047b38f66 0x223262ec015003e 0x1aac26e4d058586 0x342e0188a4889bb) (w 0x31c64808c7111fd 0x3402002c00518fd 0xcdc11b4d018036 0x162a780049a23))) (q (q (w 0x30b4118841307ad 0x46407385731556 0x323a68cc35d0a76 0x1463f4c8f8342) (w 0xce619c8d10800b 0x31fe06d80e70e39 0xd3a688c2610c51 0x15f44ef434f9286)) (q (w 0x346e12182a693bf 0x32d636f8cb50695 0xd2a53bc70914ed 0x1abc5064d1d95f2) (w 0xaa412081b29a3f 0x348e2a786dc9a43 0x33be0028cef1125 0x21e416387291155))))) (q (q (q (q (w 0x166778cb9000a 0x128265cc0e31051 0x33be22e893b1a32 0x98468cc24515d5) (w 0x1de61fb87789a4b 0x227a693c6310b89 0x17ac2d14d298a26 0x1c4c6594d2b8c22)) (q (w 0x1b7c31085c49a5b 0xe342a584a09a5f 0x34a62918d289a63 0x34ce30983790b49) (w 0x347269ac06d1851 0xe2c2504d1d865a 0xea269cc3c51a6f 0x109e1e283c9084e))) (q (q (w 0x34ee2a5838d094d 0x263269eca7f1261 0x19a42d34d3f8062 0x13d44ba4d418cba) (w 0x162c2414d438a0a 0x275e4eb860c8b17 0x15ba6a2c713130d 0xe346534b5196a2)) (q (w 0x1c044574d478722 0x292401884829a93 0xbc40d94d4b8556 0x12026a6c2a90556) (w 0xd423bcc4830ef2 0x349c11b4d4f84de 0x263468582ac9a4f 0x354601382ac9a17)))) (q (q (q (w 0xb4c6a9c2410efd 0x34ae0cc8d2a9aab 0x220a15ec2bd0afd 0x5fc4ff4d57858a) (w 0x35660748a3293ff 0xab26adc17f031d 0x4345374d5d85ca 0x355c6ac896094df)) (q (w 0x18bc4c149618592 0x168430e85a69aaf 0x7142d3461d8d06 0xc3ce4d5f8702) (w 0xe22e848116a2 0x213450ec6831439 0x6640cf882d0ba6 0x2b8448b4b518b96))) (q (q (w 0x358631b85c495c3 0x358e44785d310cd 0x2ec07580591235 0x12044d5893b0ade) (w 0x2ee27e853b08ba 0x2922075c0410399 0x1b7248dcbe30526 0x26ac1b784ef0d5a)) (q (w 0x352c52484810ca6 0xdbe22e8be31312 0x31c2524c2c710cd 0x194c36e85af06de) (w 0x43c084838b1a96 0x117449d84a116c6 0x28921b7cbe3000a 0x288449d828f1432))))))) (q (q (q (q (q (q (w 0x1429d89890b1e 0xe646ab4c7181d2 0x8dc0158d609a97 0xde430d402b8d2a) (w 0x295434e8c708c37 0x142e688a90ba6 0x22bc3618b7d16fe 0x2956380888312c2)) (q (w 0x13e402c86ad06c1 0x2a9c4d5893b09da 0x339c1b5831d08fe 0x2ec2c088110b42) (w 0x11740f485d11152 0x142e588ab113a 0x18443418961115e 0x14ec3808a55114e))) (q (q (w 0x2ee3618b7d16fe 0x258445780e906dd 0x14ec52a86ff1106 0x21a43618b7d16fe) (w 0x262205dc7010176 0x16841b5853b19de 0x22a45bf86110b02 0x174c2e888a716fa)) (q (w 0x142e588ab0d86 0x1a1c4b08701115e 0x320405d436f8176 0x2b5a05dc70106de) (w 0x2ea1b7c62d0c5e 0x2b044dd46ad995e 0x29561728c9692c3 0x2ea5fcc62f17f1)))) (q (q (q (w 0x173c5a34c718e52 0x1be46388896968f 0x320614982aa98e3 0x355e67382470b45) (w 0x1b5a6b0c343059d 0x21f26b2c6b70a32 0x2b2411b4d678df2 0x2f2a35cc66f0d72)) (q (w 0x1a9c15e4bcb8baa 0x42468542bd8cde 0x35a621d85729a17 0x35ae03b817d024d) (w 0x1e026b6c0710249 0x2b0c4c346378c6e 0x68c1534ac38656 0x34427484749adf))) (q (q (w 0x34614e89d305c6 0x215223ac4bf14ad 0x12e467a44e98d36 0x295e2f48d3290ab) (w 0x216a67ac5df1a95 0x67c695485b8b9e 0x34ce3458d5e9a57 0x2fe2564c69d1591)) (q (w 0xd7c54c4bf98bbe 0x2d7611f8b5c9533 0x32da5ecc46317b1 0x1a6c59c4cb78d32) (w 0x2f6e1ae8bda9673 0x2a2a58ec68d1639 0xd746644a8b86b6 0x351e1ae8d469993))))) (q (q (q (q (w 0x34aa21ac2850869 0x111c21a4d2b8d06 0x31c61628c70886b 0x1b5a6a5c39b0785) (w 0x35c62768d5f8cde 0x13b41b58c6d0dad 0x35ce0ba812098db 0x1b8a6bac1a70555)) (q (w 0x33bc3564d7794d6 0x241c498853b1246 0x1b41e146ad98e2 0x1ab26bcc12518e3) (w 0x38c40646ad8dd2 0x1ab637f86ac9af7 0x32e26bec0e91125 0xdac44384831aca))) (q (q (w 0x16845fc861b055e 0x1a7430885811796 0x17442e98921122e 0x142e5845d1102) (w 0x2ec1a182cf0d0e 0x2af230dc6ad0d42 0x264c05d468784e2 0x21d42e688769973)) (q (w 0x31b42404847908e 0x142e5845d1312 0x17444804c6d8d5a 0x2d8c6774d7f90e6) (w 0x32e430d4cef8a76 0x1744490461b8dd2 0x13bc6644cb99102 0x128c02c800309f2)))) (q (q (q (w 0xfbc285400388ba 0x16bc00188909b03 0x360e1ae8005083a 0xcbc2a78d770941) (w 0x128420980029aef 0x236444d8b4f1792 0x242c22e849b1256 0xe2d680bb0dd2)) (q (w 0x17344904d858dfe 0x17344484d87922e 0x14f463e4d89911e 0x1cc639889009b17) (w 0x1ab400286e91b0d 0xc943714d859b0a 0x260c33a8621057e 0x128c1c581050b8e))) (q (q (w 0x363629d869d1356 0x361605d89931b09 0x172c22e869d1aed 0x160405d8003000a) (w 0xe37f86ad1b0a 0x484172804d1a15 0x3a40c08c6d024e 0x2f8c341858508ba)) (q (w 0x31b66c286110176 0x2cb463686e91215 0x360c3714c6d8d86 0x14ec4d58b63065e) (w 0x342e35680bb08ba 0x1b8c2d7c5af0941 0x342c480832f0a9e 0x1ab405d800508ba)))))) (q (q (q (q (q (w 0xe37f8c6d0006 0xe00182c30c35 0x2ee42685cd10a1 0x67c432862d14e1) (w 0x541b446ad8336 0xaa426c01b003e 0x325a428c675053a 0x104c58d4a7185e6)) (q (w 0x342e03b880298db 0x4826c1c1090241 0x6bc42b4d85821e 0x12826c7c3e5055a) (w 0x1e6c3cf8c8309a6 0x320c26981109907 0x13c0ec4c838f3e 0x18740208bb683b3))) (q (q (w 0x17641be899f098a 0x11b44bd4bb78b02 0xb244524d9181ea 0x365602084909b27) (w 0x2b026cbc387147a 0x174c3f94d9985ce 0x367637f88de9b37 0x14c40db4d9f8006)) (q (w 0x115445385790352 0x1fbc28e84c5176e 0x106c5ed41b7914a 0x196414982dd094a) (w 0x367c65781b688ab 0x1dc514815f1466 0x136447b810d0246 0x17644af85a2836f)))) (q (q (q (w 0x6a447086830b02 0x1d422a82ab0342 0x21bc465810d0246 0xc2d686c31112) (w 0x16042ec899e89b3 0x6840d488ff11ef 0x48c03a84550556 0x223408688cb0b5a)) (q (w 0x1c0c51984d910e6 0x60451441b7836e 0x1454293889e88ab 0x14542938c5c89b3) (w 0x28641a6495f8a56 0x165250cc1751ae6 0x290c50c4bb796ba 0x16ac51a4a1985e6))) (q (q (w 0x1b7419286211306 0x14ec6c686511282 0x77c5b585ab8d3a 0x28d60db8caf114a) (w 0x290e28e8525102d 0x153c3108cdd094d 0x43437588b317ae 0x28d40db81df195e)) (q (w 0xba417b8762946b 0xab40d6885696d7 0x6dc2f08a3499bb 0x165a0dbc1b7058e) (w 0x17842d54a358052 0xa441544d8d83be 0x368607a87e29b3f 0xd4a6d1c0f511a5))))) (q (q (q (q (w 0x369617882ad0476 0x199c33786a71a5d 0x30ce2628c329a5f 0xd8a6d3c9931149) (w 0xe0c1f5801b003e 0x77c2d54383870e 0xd741af84a0870f 0x36ae4c98b7e9b53)) (q (w 0xb3a6d6c05117b5 0x36363808dab1b1a 0x2c6a6b6c10f1ad9 0x128c4b5841d08c6) (w 0x25ae29d84a713fe 0x7f26d7c9931105 0x1be46c641ff83fe 0xd741af89aa9b1b))) (q (q (w 0x11ac1f583649b63 0xe841bf837708da 0xf1c1e484930732 0xd9a1ccc5e30992) (w 0x11b42e38a6d0336 0x124401c83b10ce6 0x178c26483990926 0xca456043998d22)) (q (w 0x3082536c353069a 0x14e46d64db39b1a 0x125a6d6c4a3094a 0x104c3c34db586ee) (w 0x4942b98c2d00a2 0x5ac4a38bd910c6 0x24ac46c8b4f021a 0x363436186e90936)))) (q (q (q (w 0x6de6d981b701ca 0x226a6d9c5271999 0x36340db8db78dd2 0x363628a8db2836f) (w 0x15146d9c4630945 0x20e44a882ac9b73 0x1a0c5e549518352 0x17a462a8c049797)) (q (w 0x3156342861106fa 0x36ee15682931645 0x1a1428a846b091d 0x2d4469580ba9b7b) (w 0x34ae2e6890e96a3 0x20526dfc6550941 0x149c652481586d6 0x3545144dc18a2a))) (q (q (w 0x370e2318ca69453 0x206a6e2c0c70201 0xfac1b34dc78a56 0x372e29884a69b93) (w 0xd426e6c3f906e5 0x1e7c3ff4dcf84d6 0x37c11847ff9552 0x15cc11087fe81bf)) (q (w 0x2c6c039871c8fff 0x360c6c28dd187ae 0x30b455480e1024e 0x356a6c2c53b0ae6) (w 0x1e245b540df81be 0x2c6c13a887b06a6 0x2e7a5b5c17b0f3e 0x88458d897505ee))))))))) (q (q (q (q (q (q (q (q (w 0x2cae03a8b2a9ba7 0x374a68fcd1f18e5 0x2dc42b98c2d1552 0xdfc65e4dd38a76) (w 0x373e1968dce9bab 0x30726ebc3771949 0x29446e9832d15fa 0x21ac24d86e91102)) (q (w 0x2eec6e9c17b10f2 0x15cc1108d1e9bb3 0xc3618c2d0ae2 0x2944440887910d6) (w 0x2eec0b8849b0dd2 0x317c2864bbb9bb2 0x2c6a68fc72b18bf 0x8841eb896b01be))) (q (q (w 0x5dc5548c2d0ae6 0x2f6462f40df8a76 0x30b42b885730442 0x22ac06f853b0006) (w 0x2eec36188cf16fa 0x20e206fc16b0e02 0x233e0d483df1b76 0x1e1a4b5c0750461)) (q (w 0x8c4090812500e2 0x2a8603a8aa09b77 0x15ca6ecc075147d 0x2dc43ff42218442) (w 0x1b0c62f82e08fff 0x24aa6edc0df0006 0x5c46164ddd96c6 0x36ee6dd83d69bbf)))) (q (q (q (w 0x1e4c3e68b5316ed 0x104c25084a70462 0x37742798aa11b76 0x36a461685710ae6) (w 0x10fa5a9c17b0ba6 0x1eac118857513fe 0x1eae3b883d71b76 0x1b0c3748b4f16a5)) (q (w 0x37c5dd80030936 0x37746d48ddb16a7 0x251a6ddcbd90dd2 0x36ec6edc5730826) (w 0x37c6ef80df0302 0x49c5878b189b77 0x174c3d5807504b2 0x6a456a889a8f57))) (q (q (w 0x166256ac6850342 0x347c2ba83f307de 0x20a40c087ab15aa 0x14e429988d91256) (w 0x1b0c3748dbb0a76 0x2eec2e980df0006 0x14ec3ff47ab96a6 0x88256ac17b0fff)) (q (w 0x264c06f42218a76 0x1eae3d586e9122e 0x2c3e29d817b1859 0x1b7258cc6210c99) (w 0x1646644b539a22 0x2f6a664c4a10946 0x49406b80711252 0x2a8411884a50242))))) (q (q (q (q (w 0x18aa68fc3d71a23 0x2cf41534dbb83a6 0x14cc2798570967b 0x24845a68b6a89e7) (w 0x168456a857b0b02 0x18442f48dd31bba 0x30b46d4837d0dd2 0x13cc3d586850ae6)) (q (w 0x2b46594ad581be 0x2b655085391a3e 0x16d42dc87d91b75 0x1276232849d0e3a) (w 0x127e1c5849f1af1 0x127c2da8dbb0b71 0x10e424e8d110fb2 0x273405685010aea))) (q (q (w 0x2a842bd85811242 0x236449585a10342 0x18442f4892d1ba6 0x14e429d84f30dd2) (w 0x1eac3428ad506fa 0x1d45ac40ad81be 0x43c11881a1169a 0x129c1be892d0caa)) (q (w 0x1f0420987510942 0x1b0c64a8c5f0f72 0x36a461685730006 0x1ba42b88bd91bba) (w 0x127605687ab1776 0x3f417282ad1659 0x19bc6088c0901aa 0x17a449685a10342)))) (q (q (q (w 0x1844414852b06fa 0x14ec34286c30dd2 0x5c43d580ad093a 0x374c40640ad81be) (w 0x2c3c3ff449d81be 0x32e4462881f1232 0x172c1be85a10b02 0x1a1424e81810ba2)) (q (w 0x184437480ad01be 0xc740e340df8f56 0x304460480fb01fa 0xdf449685a10cde) (w 0x1a1430880df0a56 0x2b605685cb0f56 0x1c7206fc3330dc5 0xf0a18ec0e501b2))) (q (q (w 0x2b224ec5ef06fa 0xe3463947518586 0x30b468b8bd9128e 0x36a46ee85730ae2) (w 0x1ba43d5c6c30006 0x220c16380ac8f73 0xb1c45447b98f72 0x2b63dc81b7015a)) (q (w 0x6be51f81af1469 0x1ba43d589931135 0xcb431447ab815a 0x1f5c639898b178a) (w 0x24841108c831b0a 0x1eac48c88910dd2 0x36a42b98571185a 0x6dc00186c3015a)))))) (q (q (q (q (q (w 0x267a056c7510a7a 0x5ac05647518bde 0x100c1ff85a0815b 0x22a42e688a687ff) (w 0x118c2d78bc48807 0x1ee600a83668f57 0xafa3ffc0e11431 0x286633a86690402)) (q (w 0x304436b80d51ab9 0x1c5a51ac66f0d0a 0x6cc3a2870d1192 0x95c1488293021e) (w 0xaa40908da5055a 0xbcc0708353069a 0x2b566a88126947f 0x28fe17980e1147e))) (q (q (w 0x2b60568dab1841 0x2c3e1e48063077d 0x360a596c2c71149 0x112c00a4b5981b2) (w 0xe442534b6b8886 0x11945694bbb821e 0x1560c3805495a7 0xf2251fc175147d)) (q (w 0xcdc5164c21841e 0x31ce0af8578866f 0x24c2641c2a1036d 0x12fc2564c95865e) (w 0x2244724d118ab2 0x13b427d88931042 0x2ba4504899505f6 0x17f42fb8c01124e)))) (q (q (q (w 0x24aa574c8ab11ea 0x2ba44814c018de6 0x2ba649586f51802 0x1b9659c86e51305) (w 0x16fa59cc5d10b69 0xcbc36f4c018306 0x12e44bd4d1f9156 0x384472882108d2)) (q (w 0x2a1a6a8c0d501d2 0x198c2564a878c5e 0x16f41ce89189abb 0xe2c33b82bf03a2) (w 0x35f22dec4af0962 0x54445581210582 0x2e0c2de8105065e 0x17ec2fc8a89064a))) (q (q (w 0x2fd22dec9270d3e 0x48441080d50a3e 0x5445b145fb98f2 0x22ac16088930bf6) (w 0x17e454445fb865e 0x306c08287bf0bf6 0x16f4472846914d2 0x16f665489270d3e)) (q (w 0x3a42fdc151156d 0x2ba425f85bc956f 0xb0468f45bd91ea 0x37725fac5f90bfa) (w 0x224c6a886df0bf6 0x1b642fc85fd17ea 0x16f62de88f515d2 0x2ba42de853116c5))))) (q (q (q (q (w 0x1b642a18ddc8b7b 0x16f657485bd1206 0x32822fdc9a90901 0x89c1ec844b0c72) (w 0x26a638289088bfb 0x2ba65cd84151b7d 0x228a5fac65d0961 0x2c3268fc8a1015a)) (q (w 0x67c33c4d5180ee 0x59c3f74d79833a 0x1ac15f4d7d82d2 0xce404e82369b0b) (w 0x2224001888a813b 0x36ae1cb84ac9b53 0x12e442a81011505 0x12fc6d5485588d2))) (q (q (w 0x2d841b34dab8aae 0xe5c6d58b6f1952 0x155c34f84bf0882 0x334e03b8cd29b77) (w 0x33a41b1873909ad 0x12fc00d801f002a 0x357632e8d5c99d3 0x1ce2688c6971a21)) (q (w 0x36fe4278b2709be 0x374e08a811306c5 0x9609280250241 0x1d7a5c6c2711719) (w 0x2da6efcbdf1686 0x2d22142c457050a 0x2e940908127009a 0xe0c28d848e9bc3)))) (q (q (q (w 0x35be17f8d6e9bc7 0x251c5e48c2d18d9 0xf5a636c53d17b2 0xa454c4de589e2) (w 0x49c2428481009a 0x1442dc4de78242 0x37a61fa8125009e 0x25b26f5c26f1635)) (q (w 0x34a4b6c68d01fa 0x37b6238829f0226 0x37be1b283670959 0x140c3e481970041) (w 0x228a0cbc4ed09f6 0x175c2d34df1800a 0x37d610288ea9be7 0x45a6fbc20511d9))) (q (q (w 0x5f42df4117818e 0x194c4e285a48b7f 0xbd415682a90342 0xc05688de938b) (w 0x66c0cf85c69bf3 0x211434d839d1bf7 0x157c2ae8ccc908b 0x222c0568da89bfb)) (q (w 0x380628983ea9bff 0x6945a3823f03ed 0x2f2e3088bca834b 0x35e623486851af1) (w 0x32b2700c5231c01 0x1ad46bc4e0387f6 0x35e62ef88448d6b 0xfaa35ac6970d69))))))) (q (q (q (q (q (q (w 0x25d2702c55d0abe 0x11842404e078836 0x322a705c0dd1c13 0x1202645c19f0332) (w 0x2cfc15a4e0d942e 0x2e542da4e0f9062 0x1e4c1b94b958b6e 0xbd417d8e0e9c23)) (q (w 0x66400c819d05ca 0x25b628f896c9c1f 0x1c6c23185450221 0x3a407080d90a12) (w 0xfaa088c7b501ca 0x48a284c51b0a1e 0x39c38d4e13809e 0x1a342474e1581b6))) (q (q (w 0x140c59f84969c2f 0x296270cc68d09da 0x13242474a598532 0x38762a98c1a9c37) (w 0x1b6e09286db024d 0x1c425dfc68d177d 0x1e245c8471181b2 0x269c1ef4b918afa)) (q (w 0x15f42e78b4c9c3f 0x388e16589309c43 0x24c2543c3a3150d 0x16740e649fb93f6) (w 0xdf40e6459d808a 0x384179894e9c4b 0xbd42a3494f9052 0x27dc4a7852b1266)))) (q (q (q (w 0x253e49884ed0342 0x27de2478beb1c49 0x16742f680eb0921 0x16760228d9481d7) (w 0x3ac2f6c37d1805 0x16740e6867f13ee 0x24c4150894f01d7 0x2dc21580ae929f)) (q (w 0x13244a7442b830a 0x17b4602494f9262 0x27de5b583c88bdb 0x23b44fd8e23129d) (w 0x27ee34f8daa929f 0x11a44b7850f15ae 0x2ae40904d958976 0x24ca400c1771002))) (q (q (w 0x36fc41485270602 0x9b43ed80c701ea 0x11a443282ad0d3e 0x2002293c0d50976) (w 0x3dc41487db073e 0x242c293889b01fa 0x12ec34481a11b2a 0x10406a819306fa)) (q (w 0x29a2293c8ed061e 0x44c57248018d3e 0x14a428b801494d3 0x1a6c1d18a4a9573) (w 0x146c28780149497 0x19746d54ae58b3a 0x1140208ae5092a 0x365623484b914d2))))) (q (q (q (q (w 0x2b5c4ff842b100d 0x20a445985290a2e 0x4142a3830105ea 0x5dc5f84dbf89da) (w 0x24cc29588291c47 0x226c0e482471b7e 0x41454788810342 0x2a3e01b8d951216)) (q (w 0x16726dfc49b1601 0x22046df8a8f0976 0x732547cd951216 0x242c5478e259602) (w 0x2a3e440849b1b2a 0x149c440849b1c49 0x20a418085469b2b 0x137c2168ad70a52))) (q (q (w 0x1a1425984b11266 0x167424a84ed0cba 0x10402284690342 0x36546df889b0976) (w 0x23b42938a8f1102 0x12542ab8bf48b3b 0x12e4234804115ca 0x1f6c2ab83a495cb)) (q (w 0x146c28780f715ae 0x7343468e17092a 0xe9625c846915ca 0x221a572c69f0961) (w 0x2b942ab855312de 0x73434684b908d2 0x167448583a5008a 0xe964768527151e)))) (q (q (q (w 0xe7c33680d30fb5 0x137c27184af0962 0x24846c389d08b3b 0x245c23481a112d2) (w 0x1594258466d86d6 0x19b2443c3d907ba 0x12ec02288651ba6 0x19b6476894f0a4e)) (q (w 0x41406a859d0921 0x242c0bf8125024e 0x110c229844b15ae 0x32822cec469077e) (w 0x2d924c7c227131e 0x263c0e78a8f8d1a 0x1f6c2ce839d0766 0xdc041807d100e))) (q (q (w 0x73e2f9846900da 0x2b5c6de86a10d1d 0xf2453183970896 0x19b42f981cf078a) (w 0x23b44a78527074a 0xd4a0e7c8ed0976 0x242a1d2c245047e 0x160445d43b390c6)) (q (w 0x31c06781408a4f 0x38418082ac8283 0x2bc2158baa8b3b 0x2be11382470496) (w 0x2bc215c2c7038d 0x1b45228167100e 0x414090812302be 0x24cc44d859d1052)))))) (q (q (q (q (q (w 0x2be0d088fd015a 0x1c4c2b984130f45 0x1bc5a7843d128e 0x614092890b100e) (w 0x2364495815f0312 0x4d20c4c8fd17b2 0x24f40a0814709c6 0x10ac114824b0312)) (q (w 0x24cc2ce8829020a 0x3540d088fd015a 0x226c05780e501b2 0x1f9c36640af948a) (w 0x2e8c38e81358a8e 0x129420d82c71102 0x194c32c829305ba 0x24cc0d088d9054e))) (q (q (w 0x226c08288fd015a 0x253c16080af05ca 0x5060e7802311da 0x2b2414989291241) (w 0xc54252841b026a 0x194c32c82dd1822 0x167415384ed1052 0x1040a085cb0a8e)) (q (w 0x23644328023008a 0x23f405689330342 0x2bc172889b020a 0x23b44a781cf0582) (w 0x24a420d81348283 0xa4c16e80e5094a 0xa9c15686530cb2 0x9240a0842a826b)))) (q (q (q (w 0x23b40e782c1015e 0x46c09a40af929e 0x172c0e8892103f2 0x19ac2d082bf013a) (w 0x304436684970c0e 0xa3c32980d50d12 0xce40e48c2b09da 0xc2c2a382a7055a)) (q (w 0x236443282e50492 0x24cc44d859d1052 0x27644081a1015a 0x614403810d19a5) (w 0x13b428f83b2826b 0x71c0208141828e 0x4d40a04189807a 0x2b4499859d1052))) (q (q (w 0x1dc66541418342 0x29ec48541c99102 0xb740918b4f00da 0xaac0e48807021a) (w 0x624123814101aa 0x220401e809d026a 0x226c2ce8829058e 0x23f405689330342)) (q (w 0x253c47680af0582 0x2d2c569409d839e 0x4d62368a8e815f 0x9da0a0c2c31135) (w 0x1c6c3b4810f19fe 0xd3412b87630eb6 0x3940b4818986a6 0xbd41498291055a))))) (q (q (q (q (w 0x236449588810282 0x23f405689330342 0xbd446741c99166 0xb6466142478ba6) (w 0xd2c12c837304ba 0xa54386430b83ee 0xa561b9878b0e2e 0x1d40178169024d)) (q (w 0x2e8c46c892b052a 0x22cc0d081cf11fa 0xc2c1358659013a 0x174c32b85971256) (w 0x6844a7809d1166 0x1b6c3c88af08617 0x2d6a1d9c3491582 0x74c0848ad30f2a))) (q (q (w 0xdcc14a87a50f16 0xbec1d981f704b2 0x2e8c123830b05d6 0x18240e485d30b2e) (w 0x68446c892b0c16 0x23f447680ad1266 0x253c04e88b3039e 0x32ba0e4c6590cae)) (q (w 0x9743b1871b017e 0x7dc03a856105b2 0x23644958ba303fa 0x3232123c6590342) (w 0x7a43448cb906fa 0xbac16c8c30852b 0x24ac30687c70e2e 0x23f447680ad1266)))) (q (q (q (w 0x253c04e88b3039e 0x127c252430b8392 0x115c2f4810915a6 0xbd41a4875d06fa) (w 0xfec5a186cf0ebe 0x9d413588070616 0x2b4499892b048e 0x27445981cf11fa)) (q (w 0x245c14a86590ca6 0x23b44a786070392 0x1b40ca890a8617 0x9c41d281fd0302) (w 0x23b40d082950616 0x181c4a7809d1166 0xb72185c1c9122e 0x1d8c38d810f11ae))) (q (q (w 0xe941a9834d04ae 0x151c07283fb02d2 0xbd41498291055a 0xc2c44081bd1136) (w 0x236449581c9122e 0x23b405689330342 0x27445981cf11fa 0x2fc09041c9929e)) (q (w 0xd243af875d0212 0x2efc56b430b84d6 0xdf41d9cbf90c26 0x2b8434e8581052a) (w 0x220418582471972 0x226c41480fd0586 0x13b417c82eb05f6 0x72456d86cd132a)))))))) (q (q (q (q (q (q (w 0x2b4499892b0ca6 0x22cc0e788fd11da 0xeca0e4c94f013a 0xa5434e85810b3e) (w 0x251a123c8811972 0x116c32d8ac30b62 0x15845d38c3d1216 0x91c0fe81f700e2)) (q (w 0x220417c892b0382 0xbec41480fd0586 0x24cc0d08c411136 0x97438b4247815a) (w 0x16641b985610f16 0x2b8412c872b03ee 0x1b2c2768247122e 0x220417582f91256))) (q (q (w 0x724620889b0586 0x22cc05689330342 0x253c0e788fd013a 0x2b842ca424791da) (w 0x147c6194295922e 0x1b1c14a82e11216 0x3f416182470c9e 0x310444d82fb1052)) (q (w 0x2b449981a10392 0x73c47e809d1166 0xd4a123c8ed129e 0x274459824702d2) (w 0x1c6c0c380ae848f 0x9744038763050a 0x7dc036807100ee 0x245c570825903fa)))) (q (q (q (w 0x236449581c10496 0x2be0d0888111fa 0xb82142c51f174d 0xa141a9890b0d92) (w 0x2b449982c302d2 0xd4c17580ae850b 0x15840b48285074a 0x24cc4df88290586)) (q (w 0x20a407e88fd015a 0x310444d8247137e 0x2b449981a10392 0x23f404e88b311da) (w 0x10fa057c94f039e 0x91e2ba8571082a 0x147c0c384c50af1 0x2b4c22b890b0a62))) (q (q (w 0x1c403a8abf18da 0x201c6148169195e 0x2364495888104ea 0x24cc0d081c91882) (w 0x27445988ed015a 0x2bc4a781cf11fa 0x310444d82c3026e 0x2b449981a10392)) (q (w 0x23f404e88b311da 0x2b02142c94f039e 0xb0c440807110be 0x24ac6148b79195e) (w 0x20a4499817511b2 0x310444d80af050a 0x68404e88b30392 0x73c47e80ad1266))))) (q (q (q (q (w 0x16fa04ec94f11da 0x154c62940af85f6 0x27142c789168393 0x26242e5836b055a) (w 0xbd40748931000a 0x19f42c08df2839f 0xa561ce84d6850b 0x370a185c5170925)) (q (w 0x165c32d81ab08ca 0x11b407b84928767 0x8ec156442b8d1a 0x32c1b2443f847a) (w 0x261c1a8458f8082 0x13ec04385748b3f 0x197442781008b63 0x146c4b78cbb0922))) (q (q (w 0x16fe1bb84bb08d2 0x19b61ec83e30a5d 0x1a3e39c83970029 0x137c21484011999) (w 0x1b1e2878ccc8853 0x111622784451999 0x203a36dc6f91131 0x3c080472b9462)) (q (w 0x1e2e5b087e28e73 0x1e320a7c14f1271 0xb2444b478d874e 0x2e0c53584a08f2b) (w 0x2b743d147a58a9e 0x235e1bb8ccc8fcf 0x11a4525829508ea 0x1edc4b786c6927b)))) (q (q (q (w 0x24f46c486890326 0x333225cc4b908d2 0x19e2363c6891bc6 0x31c06584b109ca) (w 0x24f634d8a868197 0xefa4a7c6131919 0x10a60f8839d0852 0x203c0bc8ced0325)) (q (w 0x112c3f68ccd0a2e 0x64c3db843908ae 0x263e0bf812682f3 0xf2403680830fda) (w 0xdf418780d502f2 0x10a444885d110ce 0x5e62e5837d0326 0x20c3f6817f0249))) (q (q (w 0x25a40828acb00da 0x31ec3f6442988d2 0x14c4214843908ae 0x5e46c48d6303e2) (w 0x12e444641798976 0x6fc3a8417982f2 0x223427689f08853 0x12e6229888d02d6)) (q (w 0x1d4622084751999 0x15d209cc1391105 0x185464649f182d6 0x1ba44e7889a9463) (w 0x28bc29f8de0948b 0x224c37f888d09fa 0x5e444489ef111e 0x774188880f02ea)))))) (q (q (q (q (q (w 0x36241ce8d630d36 0x1b0c36d88971bfe 0x776374889b1062 0x10e422b84590fd9) (w 0x27be31d86d688b3 0x260a525c18113f9 0x19840ef866f13de 0x172c52584ed117e)) (q (w 0x37fc0ee839d1ac6 0x225c6c486e91136 0x153462686c30db6 0x1b0c36d88971ac6) (w 0x1fb40c18a4483bb 0x1c04441843908ae 0x28ea45fc6ff111a 0x1bfc4468a3b8a86))) (q (q (w 0x1ba444d87011106 0x184445f864d0c42 0x224245fc5cb03ba 0x219c6ab85d10b02) (w 0x26e46db4a458b96 0x1fb4626818314d7 0x22fc1348a450512 0x1a0c30887011106)) (q (w 0x1b0c36d889703ba 0x64c3db8d8c83bb 0x1b0c36d88971bfe 0x1bfc0b8888c917f) (w 0x29ee20b8a3a948b 0x30b42b98afd04e6 0x29ac449888516e2 0x2914374889b1556)))) (q (q (q (w 0x22fc44486ff111a 0x29160178a8a917f 0x1ba444d8543117d 0x220a45fc6ff111a) (w 0x22fe45f8a6b8e02 0x3182543c5431939 0x2b744334a8f87b2 0x55a561c16b110a)) (q (w 0xd3a04dc09b0256 0x15cc4c58a6104e6 0x150c19788e7185a 0x16e412f86e91136) (w 0x224c4428963169a 0x22442be838b03ba 0x5bc45f888f073a 0x1b6c44b8dff189a))) (q (q (w 0x55e53587ed0d86 0x26ea0b7cac30f45 0x16e4303859503d6 0x3134374889b0afa) (w 0x7741c588bf111e 0x219c6ff839d1122 0x1b6c44b87011106 0x7bc092425f8d86)) (q (w 0x314c082817119be 0x1b6c44b8dff0d3e 0x2aac58d434f8d86 0x2dc276815f0aea) (w 0x2b440468889081e 0x1f8c1a7868f07da 0xed41db83af1952 0x219c4de825f0c9a))))) (q (q (q (q (w 0xe7c4188893110a 0x16e40ab84570146 0x1ba444d86230afa 0x223c62689630c42) (w 0x22440ee838b117e 0x1b6c44b8dff073a 0x23638088830d86 0x20c3268c8f0421)) (q (w 0x74404685f30512 0x7744b185b90c42 0xe74448857d0716 0x1b0c36d88971bfe) (w 0x55c22b88bf111e 0x8440d08596811b 0x97e04182890be6 0x97c144c1d114f9))) (q (q (w 0x20c1e4836b0afa 0x22fc44781dd0be6 0x115c1ce88910716 0x37fc04684a902ae) (w 0x55e36186db112e 0x26ec6168273139d 0x221434784cf02e2 0x14c45b888311126)) (q (w 0x2ce43118625011a 0x55c43387011106 0x22fc447857d0716 0x225c6ff839d1122) (w 0x1ba444d86c30db6 0x15a404686e9151e 0x150c626408d989a 0x97e2a18ba882af)))) (q (q (q (w 0x31346ff8ad11112 0xd3e36186db112e 0xf0c1b58b770905 0xed6024807d18fe) (w 0xc241098b131285 0xd4c13782728613 0x2c6c3bd87d10612 0x15cc5b887710eee)) (q (w 0x15cc184ca7b04df 0x224c44281811556 0x22241a7815707da 0x223c0ee8dff15a2) (w 0x1b0c36d8897117e 0x1fb21a7cdb7189a 0x20c2b9826f0876 0x55c1e18ba90302))) (q (w 0x223c44988850be6 0x313423b8389011a 0x9be36188bf03ba 0x230c4dd825b0d0d) (w 0x2dc45d48a3b02e2 0x150c3618c4d1126 0x133c626826f10ce 0x4df))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,16979255381),(2,66527433515093),(3,218259904036963),(6,4612176961917619044372),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,702641815212294172),(18,2147663877),(21,631419546256495266526410383522),(25,1121517267924459668),(30,98967322140813),(31,69826370871355),(41,981902380337037398),(42,8302034753247350333585),(43,140203236507863),(67,68725181653069),(68,990910129817165981),(69,59243416400319521383055493),(70,139101577052212),(75,1067447680156934276),(76,74961592143371466978656376),(77,46857193620767765453349645124192313351),(78,139649050722388),(83,6510329948),(84,563007134804353069),(85,1139531666433941652),(86,139102516093015),(87,562985690300915729),(88,119688342114800850189107244),(93,1035953269560516713),(97,563017030409134125),(101,4990076945549871644891738849583251),(104,5071206585475893846513996392792251),(111,69826371108911),(117,75263749811297727909527717),(118,88859885128368867581952006),(136,8214690355266556165292224770646037),(139,117657878831238),(151,8080475631340185878675),(154,972894630655205523),(156,7084360425569883127860),(158,1121523314164293729),(159,68725584339004),(160,139649319157812),(161,66498963579883003948712076),(167,572025876313808919),(169,9408947493957323702462),(171,1139509670294839348),(172,423372451980943379),(174,468396903785209861),(178,85771571437601),(183,29911037612446628721389937152724844596),(185,1044958823105216708),(188,7933059317379904643124),(196,144294180267732053650733324581469654499332),(199,22542136016913),(200,1121518367436087446),(201,125908847091925),(202,125909182619784),(203,4361203391989789400602839052197981),(210,3837386693621563334694),(215,3837377684773577949189),(216,14905203422929881440260),(217,10773348923201055662084),(218,10773348927599370608644),(219,139103724535895),(221,125907236135081),(227,810742502202318980),(228,9076811514592278274198),(229,1026915284316102788),(230,1026919682362613892),(231,628948498006931791020275802165),(235,32038674249289998237229062),(236,1324114368627269641),(238,139100301369396),(243,1035923583082487942),(248,127008492937429),(255,257511175171498902040569094152),(257,69827377856572),(258,572025878662881333),(259,53330676514864),(266,544992186539229222),(269,140204444541154),(270,140203034378340),(272,572010484829118496),(273,722988418703555085364703068164),(274,1806001728584532012),(277,21104030009139818081447655068085469228),(280,1842020080779714564),(282,68726725238869),(283,102266259734690),(291,12396648917279309037584),(300,468429889805295621),(303,572010484694786077),(305,9076874549041592393878),(310,118761685926023),(311,344402147159620668599064122870070919045172),(313,17614096561584327188230061121174118446),(318,14563614787),(320,102266461036706),(322,1121523316177797284),(324,752158319288557638),(326,50583374045252),(330,1040455223477985476),(331,6510272597),(350,75869282704328803736100958),(366,51682885394454),(367,9076897086833086128283),(368,53332488675393),(375,68725651234845),(386,8275485590897981956027835883208736),(388,778600532259430527968261663115176208792962042254806220828),(389,73752555643291296035217556),(390,563003284097843253),(391,125908511531156),(392,1139514621251829917),(393,1008898681883779112),(394,869298643609600157),(396,69827377741889),(398,1842008535035191302),(399,53332622835777),(400,1135012671898681500),(401,46733271146532),(410,184724061036560),(411,1126006022332702874),(412,106115691282594),(414,1044961021927252132),(415,140200551743650),(423,1139523417746710580),(428,80273342496835),(432,626471413061253009550160543838),(433,887298196832829572),(434,896305396087570564),(435,950348591616016516),(436,124804368744580),(439,1076487319165960318),(441,1459212463857246212),(442,1459221259950268420),(449,1031444175731146949),(451,8560329674632410701911),(452,1026937276964839556),(455,46733808074805),(457,1468220762757849094),(458,1468229558850871302),(460,75264635322571110884180116),(466,59927746158624),(468,1035945575865442438),(473,11145132065717905004778349907746407223985650868230),(474,37363694655713938866850321005873616800375615619138),(476,7969952820925654245509),(486,544996034964398118),(491,15053020595190753755202),(493,923326993851793540),(495,454896551270432809),(496,932334193106534532),(498,454899300049461268),(499,986377388634980484),(500,68726724976693),(501,119860593524899),(506,544992186538844167),(510,14905541226988472623148),(511,9003056068993060839629),(513,8486529200182671515712),(517,436895897461628957),(524,134702322122836),(527,38387453479846891496267846),(529,968383332164452484),(530,9187523510828929777860),(531,70126184012817578937352326),(532,1031448573777354885),(533,990910679572979859),(538,76473118312215738227761288),(542,563003284902903825),(543,29140346839060),(546,8302016732799110881332),(554,53332152950804),(556,941351286690553908),(563,572025876515348512),(570,127008694296791),(572,9408956488511254487160),(573,140204376555640),(584,990910679573102740),(588,9261364524272049627284),(590,8449568166842102784136),(591,70125372265940914912419872),(599,999917878962077846),(602,123709488226454),(604,121510062096436),(618,441403896880578610),(619,1040455223477846212),(620,9335169515514951745656),(621,999917878962200726),(622,4612109407376003186714),(628,130857387729111),(633,436899197472735261),(644,1013431426489106595),(645,3689691126247949647876),(659,1044962122512515238),(675,563000534983155748),(678,98967388422196),(688,4362584112),(689,139653010940118),(691,563007134804648013),(694,1040450275138650308),(703,9187550532977523703905),(705,15436906723),(707,1013416031111069748),(708,32040297616812779986280454),(709,3726688205987186515988),(711,7342610376390283010182),(718,68723033800733),(719,14610298723675815641120),(722,1062977070777794724),(725,8560329672983143260247),(727,4095650118955552137298),(728,563003285440143392),(734,876630),(735,557138005300475246858739286172),(736,67626274054214),(740,1148545463832068262),(758,574473397201542190603923783812),(762,563017029469773901),(765,414377898989232148),(766,9371990951015598104741),(767,4462635249165255850931743397904516),(768,8449599696438547423365),(769,554003234286264358),(770,2251609936497483573855380341899308),(774,1639370194458083372),(775,1639378441399271468),(781,139099495915605),(782,626467786025566774630070681732),(783,1135037413527748780),(788,1648378493358686254),(789,1648386740299874350),(795,1148545463832322223),(796,1144045712428351662),(822,1135030266232430748),(829,1031448024491663570),(839,981902929958592674),(854,127558852305022),(856,69825297096763),(857,2150175606465360032561454028734468),(858,1148557007630540963),(860,76473819464163364680597666),(864,1144052860663316666),(866,37782953708079925550268453),(867,4645228938148338070026940874915892),(872,106114952462388),(877,136901278269492),(882,631419546256445733528854118550),(894,74357940935342691024781490),(902,1751936540138848260),(903,46732801212424),(904,14499438108649581494276),(905,1787965337157812228),(906,9187541525778134745284),(907,1751958533056086060),(908,572024229395554336),(909,1823994134176776196),(910,1842008532686258180),(911,7748447747163028619411),(912,37782953708079374922121269),(913,3252489),(914,9076843046387410583687),(915,2150175604047360819385106782486544),(916,47834460594229),(917,6641530481409931313204),(918,292768064599228445),(919,468400752277233669),(920,8486529217774857560160),(921,3318031),(923,9224493560170953719986),(924,810733704834072711),(925,3318037),(927,68725651152941),(928,3318043),(929,3350811),(931,3219749),(932,3252517),(933,140203236311206),(935,292763115857453076),(936,69823768085966836678950964),(938,3252519),(940,3350823),(941,1769972931565568044),(942,1787960941393371154),(943,1783483730447679532),(944,120897083408414749952999442),(945,1819512527466643500),(946,1842030525603495980),(949,127008023158934),(950,108312969494662),(952,14352044320389790793794),(953,1769946542883889170),(954,1819486138784964626),(955,14499618272979467206722),(956,20605184107795874617124120365495451668),(958,269902968788186869195566759980),(959,307041168638452088749129302044),(960,1071984270167023791),(961,3350845),(962,1044943978355630216),(963,20605184100368234123130393486312914948),(964,468430992672546863),(965,574469467897412983883866095668),(966,1040450275608535175),(967,3252549),(968,3318085),(970,106114952658996),(972,3252551),(973,3318087),(975,14942340130748496445506),(976,2150158273189152981948456065581074),(977,14610298737421724516418),(978,609136625549358389139478339666),(979,562985691710226461),(980,3837377684775725506565),(981,4685945929314257821783),(984,3318097),(985,1837513183423201296),(986,3318109),(987,125908511531215),(988,65894242622850079749456006),(989,35737349513248),(990,98531217871284160153518086),(991,80273342496875),(993,756685010740740136),(994,1026900988382969956),(996,954843394345042004),(999,864771401797632064),(1002,1134987379439861884),(1005,1143994578694602878),(1006,963850593599782998),(1007,1035908187637710950),(1008,1008886589873487968),(1009,810728206269186100),(1011,262470492295739762522475274272),(1012,657604719426961424),(1016,105561505751093),(1017,3984965149811403989012),(1023,1107976772160757789),(1024,1013431976379195542),(1028,544994935452770340),(1029,604183958513249642429562200156),(1034,7268503610982702424105),(1041,4464575992130506661895),(1045,68726255427661),(1047,4362461201),(1049,1013406683718885509),(1051,35738288988177),(1052,3837377668281373466665),(1053,69823657410009289765077124),(1054,1134992872366907445),(1055,468429892288651341),(1057,563007134804615245),(1058,127558852304982),(1059,1035953269896061033),(1061,8486529173794392449040),(1062,124809201172684),(1063,9076770979995400183955),(1064,77077581330112742876848290),(1065,123314344747336099095494722),(1066,76472860093849494552281234),(1067,2150098844208105591415719610859524),(1068,1652879341253935148),(1069,463926291520200745),(1071,1823994134915096582),(1073,6510313559),(1078,2150098844208105591415721020260358),(1085,436884902143926289),(1091,628947897159993720095985213590),(1098,9335115478367811158180),(1103,1117012568181407864),(1110,69827377504309),(1115,1031448024222597253),(1117,1044962122311188646),(1119,139103590318132),(1121,69823350931488),(1123,68723436593188),(1125,47831507435527),(1126,571992890360987677),(1127,257522056647699677509469937670),(1129,1116972980930379896),(1131,8043739796120914001972),(1133,810733703222796349),(1139,8523595835),(1147,127008962683044),(1154,140203236565190),(1160,1148522370530853014),(1165,247613700556247612757293187076),(1170,119688268305299409180672066),(1172,123616465476733269268643844),(1174,139103590449316),(1178,463924093772251215),(1179,46732801212438),(1180,69827377741886),(1181,51682885672982),(1182,1044962122512654543),(1183,4464575992129231691817),(1184,69825297276990),(1185,468429893160902701),(1186,1103494072113733764),(1187,6510272582),(1188,46733271146546),(1189,1148536666665402575),(1190,563003286044123168),(1191,1099005318041018564),(1192,544758907138607916221928480809),(1193,906210194384796718875747663942),(1194,9408839395470833500310),(1195,69827377725500),(1196,9002984002601855647877),(1197,972894631594729605),(1198,32988906012701),(1199,1139532216055480348),(1200,122106193731507160049205289),(1201,495453140528439366),(1202,977386680309416000),(1203,13540387581146570522690),(1204,1040450275608510614),(1205,15089828501748629823497),(1206,1013428127954018461),(1207,9003024536647971258573),(1208,990910679573176468),(1209,139104663273524),(1210,262470492037476332793191841836),(1211,1148549309102653602),(1212,21103644601263457654040081686669410348),(1213,9335025395928627650708),(1214,454896551270359060),(1215,972894631258988691),(1216,14905261974123822055442),(1217,1071984270166769830),(1218,1071984270166769833),(1219,1783483730917580844),(1220,47834460618772),(1221,69825498669118),(1222,382843355748802580),(1223,53327656263688),(1224,9224371956933029240979),(1225,8523538497),(1226,563017030878896181),(1227,972894631258988692),(1228,70125667413847194112098324),(1229,136903559659584),(1230,9002984003701568995476),(1231,1044961022799683748),(1232,74357940935341590908985522),(1233,1044953874564677768),(1234,1044953875101622408),(1235,68725651243059),(1236,138555176222816),(1237,572010484829143110),(1238,53332153090118),(1239,563003286044188737),(1240,572010485164728385),(1241,563000536660975669),(1242,274854729019115366590001463342),(1243,572024229798355023),(1244,69823350833184),(1245,69825498456112),(1247,68723839205405),(1248,50583642480708),(1249,292758717542432797),(1250,70126147029208501911461908),(1251,1148553160413692070),(1252,554002134774620196),(1253,62871706505693199774892168),(1254,468430988847120391),(1255,69825498578976),(1256,468430992873914404),(1257,9224471042172615540923),(1258,9076897086833690337467),(1259,32947139744644019507281964),(1260,3837377660034230853670),(1261,122604070346817),(1262,572025879535558743),(1263,3837386693624248025165),(1264,572025878327337013),(1265,1148555905367113890),(1266,562985691106377760),(1267,314473646126982841905908645904),(1268,5838733320),(1269,136903425425472),(1270,10133700616),(1271,9335178535360335151292),(1272,6510313552),(1273,130300517498972),(1274,67626139820052),(1275,8560271153680408969349),(1276,414377898519330836),(1277,123709488251087),(1278,69825498677280),(1279,53329065590801),(1280,74357940935341591244529842),(1281,571992890025566240),(1282,563017029805252677),(1283,81919790981188),(1284,16912310364),(1285,58035080926042198874169384),(1286,69827176357953),(1287,563009333223923732),(1288,554002134774620228),(1289,906210194384828244073138995238),(1290,68725181661213),(1291,68725651431484),(1292,1022421580360491158),(1293,16711139452),(1294,1139538264443338916),(1295,382843355278901268),(1296,46732801359908),(1297,105563586043937),(1298,69825297104947),(1299,122601385639958),(1300,9999933472),(1301,1121523316177813639),(1302,1126004373065261210),(1303,436900846605959197),(1304,1099005318040944813),(1305,6510272532),(1306,626468994877572400713564594212),(1307,9999482902),(1308,5839044627),(1309,69826371133505),(1310,8560320698775009263749),(1311,3689740663647176556573),(1312,563000534983155732),(1313,1139534415614607388),(1314,32040223973969267557703701),(1315,572010484829044787),(1316,106114952101928),(1317,69825498677313),(1318,8389484636),(1319,69827377766465),(1320,9371909852130196578344),(1321,9224480056518695886995),(1322,103912372445249),(1323,15369609380),(1324,9408965511654300860597),(1325,118761685827731),(1326,1117010915222388856),(1327,69826370846779),(1328,314470321470415540720478142508),(1329,1044958823105200264),(1330,1324083581899038729),(1331,896273507364388902),(1332,1144032512986611838),(1333,139100301033524),(1334,122106193731489567527477280),(1335,8523538517),(1336,572010483352510493),(1337,563003285574426644),(1338,9408852906269715611798),(1339,15100510272),(1340,123707944058944),(1343,69827377684545),(1344,9150233644881339097129),(1345,9335065929974743187604),(1346,1099005867797004493),(1347,8523620432),(1348,69827377872958),(1349,32040223973969267557703684),(1350,69827377684542),(1351,139653010940109),(1352,68725987065885),(1353,5111771402567281864138860839272596),(1354,1747442840008957956),(1355,4612172464368527310884),(1356,32039670540121858879045636),(1357,33551602663459632861003820),(1358,2150190453584585897409895756611588),(1359,64079746868077093224218708),(1360,22542136090629),(1361,53332488708128),(1362,3099395315890183536646),(1363,53332421550148),(1364,572010485097168925),(1365,572010485097603104),(1366,53332421550112),(1367,76170185763930494244798588),(1368,5704515603),(1369,77078171589914098054824056),(1370,67792777977970753722514664202713972768),(1371,52232507088949),(1372,995412629462950021),(1373,981897982156210240),(1374,307041168527758110209454997532),(1375,207993875794555023565875363844),(1376,14905446628855839596585),(1377,14647525534823797661748),(1378,8560329700476840444040),(1379,1044953874094424145),(1380,127558852821167),(1381,1040450275608494216),(1382,73752592536779443454517405),(1383,9335025395928627847325),(1384,139102651064525),(1385,6308945939),(1386,270245116848013317),(1387,1144034165945630846),(1388,7674638256169058181253),(1390,1787975785739788320),(1391,4501446957881608413234),(1392,9371972902526926135401),(1393,968383331761438748),(1395,563003285440167968),(1396,3837386685927398170694),(1397,262462633392378466706752110620),(1398,7859209291242790887558),(1399,563003286044188704),(1401,136354073288824),(1402,68725651243067),(1403,53332488609824),(1404,69827176046639),(1405,6174711875),(1406,69825296998447),(1407,4612172464368527114300),(1408,1026920227353051177),(1409,73752592523266994566897812),(1410,9999482888),(1411,37480722203628425615786028),(1412,1098981675319459988),(1413,1144052852139499615),(1414,15944260919304),(1415,1044953874766004359),(1416,121502545199136),(1418,140199813152820),(1419,32038895664264827462058000),(1420,1062977069368344687),(1421,32039854998555396720312336),(1422,66498779337645340180627590),(1423,119688342092277903713206338),(1424,572025878461669447),(1425,3099395315889445421062),(1426,572025877991931983),(1427,1108007568553975958),(1428,468430992672219143),(1429,3837377666631099293701),(1430,123156644495424),(1431,47834460635158),(1432,32038858743756181790359570),(1433,563003286044024861),(1434,468430990793400358),(1435,1135025313731870844),(1437,436900846203305999),(1438,1000287590675154024491852832804),(1439,959366236432547868),(1440,468430992873758767),(1441,68725651284027),(1442,46731995906053),(1443,486445391383175204),(1444,262473817100029646078455365636),(1446,3837386691975785865248),(1447,139652338819167),(1448,1139537160501665897),(1449,110621398517228527652814911),(1450,118211795656837),(1451,486445941273698372),(1452,47832312840211),(1454,4575283464424686755886),(1455,9297861653862831333392),(1456,1044953874766020741),(1457,8523702366),(1459,139654956302400),(1460,8523358268),(1461,14631444613),(1462,7969930297429825085575),(1463,122060287959175),(1464,69825297129531),(1465,72241878047170970334658756),(1466,140203236565207),(1467,110016824845891427021455428),(1468,68723839295520),(1469,138551418142844),(1470,8456732736),(1471,16979329088),(1472,140204711870528),(1473,69827377872990),(1474,140203236540631),(1475,468430992873545735),(1476,125356473090088),(1477,21103604058727170984022080847278866470),(1478,562985690569449504),(1479,4021863141561068068946),(1480,3837386693622905561120),(1481,4058752127206894723113),(1482,98531513050719486512644174),(1483,4021840609817492029444),(1484,269901155104287026273338302525),(1485,468430992672694351),(1486,9408902454111483855017),(1487,35738154803217),(1488,1148538315999994054),(1489,3837314625581896466439),(1490,55531511914501),(1492,436900846606229533),(1494,1035950524204638342),(1495,9187451443338951557268),(1496,127008090284179),(1497,122604070322238),(1498,122601385640006),(1499,2515276312909971341079932716826660),(1500,69827377766429),(1501,56631157776391),(1502,110016861721360227189096492),(1503,8117553797861740028052),(1504,53332488675408),(1505,9003056068993060610221),(1506,69826371084375),(1507,53332153073696),(1508,53332153073729),(1509,139103724937380),(1510,1121526065091354820),(1511,9076770979996407218326),(1512,6678478045741919027240),(1513,1946337300),(1514,20605244974835051226356791550004461634),(1515,8523726935),(1516,745559),(1517,3763487110841554223108),(1518,563003285842878496),(1519,563000535318634528),(1520,140203236565158),(1521,5704802357),(1522,2576128491667288936085707345477676),(1523,75566940623003906559590578),(1524,46733271195701),(1525,9003002018649834406021),(1526,9187469459386929922181),(1527,68725986992195),(1528,29139205857302),(1529,53332018757661),(1531,990910679572783237),(1532,135255434215631),(1533,544991084745760809),(1534,123151745286196),(1535,5839020054),(1536,436884902009708561),(1537,70126147096801536703266948),(1538,1031443076219551892),(1539,8560329705424709935237),(1540,9335178530960543547549),(1541,1062977070777933988),(1542,468429891080462377),(1543,9076770979996205965462),(1544,1022438075987951764),(1545,9002984002601856114836),(1546,139654956302432),(1547,1076417492459208774),(1548,4362256392),(1549,9076798002144061571207),(1550,53330676531248),(1551,1121518367436087431),(1552,8560262142083107987621),(1553,14314894102872073764880),(1554,1044953874698895496),(1555,9002997515050206584980),(1556,5839003656),(1558,53332622811168),(1559,35738289143837),(1561,1031448024491663508),(1562,9003002018649833898131),(1563,1031443076219043987),(1564,9003051565391419875492),(1565,69827377520690),(1566,1031445275242807444),(1567,1071984270166909094),(1569,62871706577752443885592712),(1570,64381498707634834069553192),(1571,1062977070777794597),(1572,436884902144081949),(1573,53332488675360),(1574,139100301295668),(1575,53330676531260),(1576,1107983376009314367),(1577,9076798003793396162710),(1578,1139536614303375508),(1579,6510272579),(1580,170158797597617918186886011465999340421166),(1581,968378385436033174),(1582,981897982155915292),(1583,2515281262251981731506388558430236),(1585,69823350874141),(1586,9335178535360133562461),(1587,2662693),(1588,9003056068993060544676),(1589,562985691710447648),(1591,88859885128367218314510342),(1592,1044949476048404489),(1593,8302034753247350751265),(1594,563003285440069692),(1595,123709689569415),(1596,3557007382),(1598,6308946002),(1599,1842018981268070406),(1600,29139474219027),(1601,139103723774005),(1602,1144037465621504206),(1603,9261364524271848161428),(1604,572010485164728352),(1605,15369674915),(1606,1099008066954502340),(1608,604184865318429943426855182458),(1609,127008962699430),(1610,1144050652847546431),(1611,69825498456124),(1612,69825498677335),(1613,262463237744553761983627837444),(1615,1121527164602867925),(1616,1071984268623061157),(1617,19948751844240868136501252),(1618,1008926177124515936),(1619,262470492037476332790507159556),(1620,122060287959187),(1621,454892702778335252),(1622,2150173130585465956269840052797468),(1623,5839003668),(1624,1787965337493454852),(1625,119687567288493311217205314),(1626,906210496653136089734894305340),(1627,9408965508355497230498),(1629,8117540287063663362181),(1630,8117526774614708363397),(1631,8523538514),(1632,9371909829592087273534),(1634,66498963746517840032841861),(1635,89618654216292),(1636,262474119405294048980687765580),(1637,1342316552),(1638,981897982156111924),(1639,2576175541549621358745259415650348),(1640,53332488618001),(1641,2751643665),(1642,1099008066820260036),(1643,46732801130504),(1644,69825498677328),(1645,69827377356839),(1646,2150185501824502583400235148558340),(1647,8523358256),(1648,68726724984883),(1649,69827377856604),(1650,1135026966690889852),(1651,604186074354943536044875022504),(1652,68010121102126211715580006),(1653,549493036447842323),(1654,121502545084448),(1655,572010484829167637),(1656,15089914069593136472110),(1657,2150190453584401461496005454520324),(1658,15503843494),(1659,563003285440045109),(1660,9999933505),(1661,69827377872961),(1662,562985691106279444),(1663,17593662578695),(1664,981897982156013608),(1665,563009333223759925),(1666,123156644495412),(1667,67623992074276),(1668,14905446628856040955950),(1669,1116971880478482441),(1670,6198808639032118452264),(1671,1008905279020638229),(1672,1148541614467727558),(1673,6862949995027451101320),(1674,140202765942880),(1675,5838905373),(1676,269902967459890680502558244892),(1677,490925348289396781),(1678,572024227247915055),(1679,9335016377178527531072),(1680,722987208043732520057752944644),(1681,69827176546391),(1682,2251617368972795316747496375877660),(1683,609136625549358421578226122914),(1684,9150598491985956544632),(1685,1026887242675462247),(1686,2150175607069896720337864199553028),(1687,9261310487120478986302),(1688,572013783364026447),(1689,1044961022799421573),(1690,9194627137),(1691,109407715909714),(1692,70125667413868634723508306),(1693,572013783364001814),(1694,9372062950879570616385),(1695,3136216737647807332357),(1696,1112516666678870180),(1697,2535563671855448907461402672087084),(1698,262463238002884740209226858500),(1699,262474421489161483201370275844),(1700,139104864895040),(1701,8560226112736332939399),(1702,722987208486467894123423760388),(1703,292768063793922065),(1704,22541934690321),(1705,307041168638452088749129244700),(1706,307041168638461097597651427356),(1708,53332153114677),(1709,53329065574417),(1710,1103503968993730758),(1711,9335151509363719110844),(1712,136351522816065),(1714,9335151509363181977757),(1715,139099496185896),(1716,436900846203306001),(1717,35736879530001),(1718,47831507533831),(1719,562979093835259945),(1720,9335151509363718848605),(1721,35736074240020),(1722,238718270792957957),(1723,609136625549358389136928161857),(1724,15503482966),(1725,756690505009790997),(1726,12886081569),(1727,8486511172590022500448),(1728,3689713644246086500356),(1729,47830903455763),(1730,9076694405056497369223),(1733,6510272594),(1734,9335047913926496256052),(1735,2150185501824687082370019671310342),(1736,1139529467276009619),(1737,136904230830144),(1739,70126147164368727669645445),(1740,122105418783588687511167017),(1741,4464598510126361813012),(1742,139102448779348),(1743,32989308690452),(1744,64381941429492603098791988),(1745,74961259836229473207877752),(1746,292763115857379348),(1747,1008911878170869847),(1748,1139528367697461300),(1749,1108009217821393103),(1750,252569087675446006927650267140),(1751,864790093025173556),(1752,69825498636355),(1753,51683154124822),(1754,9003002017000365596820),(1755,139100301541428),(1756,69825095983126),(1757,1044958823038181538),(1758,1139531116745236676),(1760,9335061429123894853728),(1762,810733704968315012),(1763,9335061429123893952540),(1764,65894242622850078675615876),(1765,122601385541654),(1766,1459226208289464324),(1767,571992889958408224),(1768,2150158271677774314969486728437766),(1769,968382232652865668),(1770,990909030104211589),(1771,8265123246852460290144),(1772,29139809861637),(1773,436900846740561952),(1774,17046528094),(1775,119688268305298858082418720),(1776,32040260876468462656159764),(1778,1010196854899879905402200621122),(1779,32039928803546090067722260),(1780,36573843430036157654892551),(1781,2150158271677774314969489882882095),(1782,118207835963539),(1783,609133602681357510002217107588),(1784,7896071221203576725568),(1786,76170148627219375484051509),(1787,76774611528019490816663605),(1788,1139533859148005463),(1789,1108013067185733795),(1790,9408843898519966613556),(1791,1139528365549494324),(1792,1013431426018992285),(1793,2211045119104011747347490360803356),(1794,1148540514956050595),(1795,2150170653798176453410861072367660),(1796,50583239294995),(1797,50583239565331),(1798,563000536660934676),(1799,9002970464309477908541),(1800,1837514832556367876),(1801,21441953300487),(1802,1824004582758588422),(1803,8117540287063797563573),(1804,527425932573040667241065750621),(1805,9187577547977010069700),(1806,74357239927539943622721671),(1807,4612140932571314167849),(1808,3800484196078147936288),(1809,53329870954518)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755209 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x31344b98a550dad 0x20fc66c43b78d6e 0xedc13784a989f2 0x313445f888f03ba) (w 0x3134254888e84df 0xc221dbc8bf03ba 0x6044e781571752 0x133c4478893110a)) (q (w 0x1b0c45f81dd189a 0x12ec5f54309876e 0x9bc184888912e6 0x1b6c44b8dff08de) (w 0x9be62684590d86 0x1464444825f101d 0x33346268db71b1a 0x2844370425f869e))) (q (q (w 0x123c1b58543065e 0xc2444489730976 0x11bc12f826f0c0e 0x7746ff834f199a) (w 0x225c6db88bf111e 0x29ac62686c30db6 0x1ba40ab889a84bf 0x36c04d8c7e82af)) (q (w 0xf0c1b58b770906 0x1f1c56185f30102 0x2c6c3b887a30e86 0x30b45178aab10a6) (w 0x1f8c47385710ae6 0x44c08a816b1112 0x12b425b84bb020a 0x1ba444d81570d3e)))) (q (q (q (w 0x7746ff8893110a 0x1b6c44b88bf111e 0x1044626808d0d86 0x63204dc25f0886) (w 0x33141e14157858e 0x17fa137c7e30102 0xa0432686190daa 0x2c140088ded025a)) (q (w 0x441c483c300da 0x17cc1da815704de 0x1e8c05187c71586 0x214c4078b1b0ee2) (w 0x12ec4448a2f1556 0x223c4188893110a 0xf8c1ec8569011a 0x15cc21984430822))) (q (q (w 0x7742b884ed185a 0x157c44d816b117e 0x225c298825f1bfe 0x4662686c30db6) (w 0x22245618aab0f45 0x1f8c5b08cbb0be6 0x13b40088a5b04da 0x22140b58571185a)) (q (w 0x110c208808d1126 0x26c2af889b0a62 0x1b6c44b825f1bfe 0x2d5a008cc4d0d86) (w 0x2041e1836b17aa 0xf5c3e383b50fc6 0x15f444988850ee2 0x1dcc3d683348137))))) (q (q (q (q (w 0x12040bf82d9017e 0x262c555865b0ade 0x28e35784ef0a6a 0x28c3d1809b1585) (w 0x2214374889b13be 0x104404681dd1126 0x2224238845b0886 0x225c6268dff08d2)) (q (w 0x22442be86c30db6 0x19ac12f867317f2 0x23645f888f0022 0x1044449888502dd) (w 0x17cc447845b13be 0x11a444481dd011a 0x224445f8c4d1bfe 0x19ac12f867317f2))) (q (q (w 0x1b0c36d88970022 0x223c2be845b0146 0x2fe444886e91136 0x22fc335825f0ce6) (w 0x37fc00884691112 0x1b0c36d8897189a 0x2362ea893c8023 0x2e0a04dcb530dc1)) (q (w 0x255c16986cb1a4a 0x18e2051c6a91272 0x1272096c64d0dea 0x125a0abc07d0736) (w 0x1a241be846d01ea 0x77627d886282df 0x97e25d846904d9 0x220a137c0fb1b41)))) (q (q (q (w 0x1b6c350879513b6 0x1c14525888c8503 0x13b435087951106 0xb66234867f0926) (w 0xd425c85f10791 0x9bc6e28beb0086 0xa0460f819105b2 0x1caa140c67f08d2)) (q (w 0x29a16cc4ed0a52 0xcd627683098a62 0x22342ab851b1999 0x235a19ac4df066a) (w 0xcd424885530aae 0x1b341208598869f 0x1c6427889750c16 0x5ac1988571129a))) (q (q (w 0x223449c8b8304c2 0x226444786a9069e 0x1244342868906d6 0x221429883350926) (w 0x225c0bc84691126 0xdfc6e943358502 0x124c248865d0962 0xd3e19a84691062)) (q (w 0x97c1bf8ca90fc5 0x5dc05143b5866a 0xede2a180a68147 0xed4248843389da) (w 0x1c2444143b5911a 0x2a0c44c895711b6 0xed4276851f08d2 0x13ac06783e6876b)))))) (q (q (q (q (q (w 0x1166234868f06fe 0x197c6ae84b11836 0xed424984910cba 0xcd619a84691062) (w 0x146c446854305b1 0x28a16cc335069e 0x221a051c5710302 0xcd636c84690d3e)) (q (w 0x316a1a7c1d10429 0x14c449c83250512 0x1994448838b0962 0x11242df88990cba) (w 0x5e4008896f12d2 0xf6419a86c7111e 0xa0444b83dd08d2 0x97c1374281826e))) (q (q (w 0xa0419ac80f0513 0x11144e5428185b2 0x4840af81670fda 0x354137805f00ca) (w 0x230a032c10507ba 0xf760ba83b585f6 0x226440787091106 0xa04063806510aa)) (q (w 0x140c051406585b2 0x22340b58120888b 0x354140810500ca 0xa2416c406585b2) (w 0x5e00b87388503 0x354090810509b5 0xa04407817705b2 0x12a600888988513)))) (q (q (q (w 0x203c1448531088a 0x3332140c8930502 0x2002144c5530aae 0x3540b08121020a) (w 0xa04446828905b2 0x19616c833500ca 0x192140c23d06a1 0xa262c380658976)) (q (w 0xb66144816b1119 0x226c28186ed1131 0x116219ac80f00ca 0x124c248865f06ee) (w 0x2c9c12f84ad04de 0x1a5c23488310976 0x1242222c0651136 0x97c25d837704de))) (q (q (w 0xcd42228dfd04bf 0x19444d8289111a 0x19fc70d426f89da 0x203c28188988513) (w 0x37f4276825f0022 0x19444d8559111a 0x61e0c3857884bf 0x111219ac977196d)) (q (w 0x2c5212fc4ed04be 0x19444d888d0a06 0x226c379825f101e 0x374c3b5425f80ca) (w 0x37a464d444586fe 0x1c4222cc57d1682 0x104c57444cf81ca 0x198432e89c689b7))))) (q (q (q (q (w 0x166607088188b0f 0x35122dfc02906e5 0x32c22ffc1070216 0xc9c38b4639820e) (w 0x2b445a46878656 0xe8439246c791aa 0x11cc37e46d58d3a 0x1a2c2c08bc28dfb)) (q (w 0x11cc4d047118bb2 0x2b2467282370e57 0x1ce634e886117f2 0x1ce238fc2bb0e3d) (w 0x1f5434582990c26 0x17642c086d51a66 0x99415f47118e22 0x1ce634e81e30f02))) (q (q (w 0x1d0e2178a85003d 0x11cc34585811176 0x101c5fc801e8ee7 0xabc203c5a70b46) (w 0x1a2c2c0869d01a2 0x11cc238846d0ce2 0xae43b985c481a3 0x3462c0869d01a2)) (q (w 0x1afc45d87430b89 0x160414c80d10cf2 0x101a157c68b0d3a 0x1afc157871f0562) (w 0x1a74068867905be 0x34634582990b02 0xabe45082fb102d 0x16040f18bc3046d)))) (q (q (q (w 0xb7e068801d0d16 0x1ce411b82b118d1 0x743458299018e 0xad2203c58101a2) (w 0x1a2c0e085a3049e 0xb7c2038d27049f 0x160434e801d01a2 0x160436a40d18532)) (q (w 0x1f2430d87dc85bf 0x34cc16180d105be 0x6645e544078b02 0x186e4c988b088e7) (w 0x218238fc9dd0fc1 0x34cc1b2447388e6 0x17142e1819b03ca 0x1ce606885810d3a))) (q (q (w 0x1b541b147438c5a 0x70412785a70086 0x34434582990b02 0x1f543548d228087) (w 0x34416f87dd0fb6 0x1d0c20387390c42 0xd8a127c5811a66 0xd940e285a7147a)) (q (w 0x16042e285c303ca 0x93c64580d10d16 0x131438f42df8d3a 0x184431e8711077e) (w 0x2741b287dd0b42 0x1b54699837d11ee 0x322c16f86210c5a 0x1a2c2c0824f08ee))))))) (q (q (q (q (q (q (w 0xe9c392424f81a2 0x18bc00a42df8d3a 0x338a1c2c363070a 0x1f5467487e1032e) (w 0xf6c1f0836f0c22 0x169c2d081c50c0e 0x10c11b8a01070a 0x171c2e18dfb03c6)) (q (w 0x1a2c14c869d0b5a 0x160412782df01a2 0x10e2ea824f073a 0x346437800310e1) (w 0x16820b6c16d0ff1 0x14445424f8706 0x93a1b7c889112e 0xc47c424f8d12))) (q (q (w 0xf4207438391d2 0x123c28b8016807b 0x13721c2c46b092a 0x2eba1d3c45f09ea) (w 0x21401a857f0ce6 0xefc1e284570c7e 0x28c2203c4c90bbe 0x25d224ac68906fa)) (q (w 0xd34369825707e6 0x13765ef8b4306a6 0x2c32169c2d31a31 0x35b4389463d81c2) (w 0xfec4b347119542 0x1aa44ab86cd196a 0x108435486cf09a2 0xaa38fca891272)))) (q (q (q (w 0x20c2015c66f0d7a 0xc3470786bd8d1a 0xbd435e4725989e 0x17a444a46bd9c1e) (w 0x1ce60cf81990c22 0x20c4345880b0569 0x67406a80e908fa 0x67e1b5819f0332)) (q (w 0x220a3a1c68917cd 0x305c37347739832 0x1b323bdc6a70c9e 0xd2e17c834b047e) (w 0x1eb649c82611705 0x163a400c51d1b81 0x13144b7458f8332 0x21562378e1c9017))) (q (q (w 0xe6214ac4bf0529 0x132407543998cfe 0x1d46224875081d7 0x2a6a169c5f705a5) (w 0x199c35c48878bf2 0x1ae61f58ce88ccf 0x2f1a0d2c5cf0349 0x364640489582d6)) (q (w 0x9cc10f8dea9177 0x9ce5268dde843f 0x137245fc5cd1bd1 0x173422c44dd949a) (w 0x235e07a897088b3 0x24f648f85cd1229 0x311a4b3c0e91131 0x11f468185470c0e))))) (q (q (q (q (w 0x295a23ec2f506d6 0x22c201ec613007a 0x172c22e87091aee 0xc2c0869d000a) (w 0xc54098833692df 0x293452241318d7e 0x25ba18ac47f0902 0x172c22e869d0f4a)) (q (w 0x253a19bc581000a 0x2a2c4c447a586f2 0x332205fc001017e 0x25be2a7894f9bba) (w 0x4fc11a8b991381 0x4fe22e83cf09ea 0x22ca097c29f025d 0x24cc3508709039e))) (q (q (w 0xcdc379889b0006 0x181c10143378086 0x16be2d78b82879f 0x22c20a0c1cf0281) (w 0x142a0e7c003058e 0x42408783f70052 0x35cc2408483024e 0x142e22e80e302ea)) (q (w 0x259a2a2c5450f55 0x34c43bc47ab8586 0x73c28585450f56 0x11742b486f31266) (w 0x21fc46a89270b0a 0x1419b891f0ba2 0xbe45cf41cf8006 0xcdc37989208a17)))) (q (q (q (w 0x5063508140866f 0x1bcc38488811166 0x73c00283370ba2 0x153c2d7894e866f) (w 0x1aa409f85f5164a 0x117400283370db2 0x211a0e7c1cf0b0a 0xcde0e78005058e)) (q (w 0x48c2a2c36b18e1 0xe2c00285cb1312 0x20c42545af965e 0x172c24f83c302fa) (w 0xf5a0bec38b108e 0x14463f8bdb1a56 0x13d42828169024a 0x36c0be836b08fe))) (q (q (w 0xd7420d85af01ce 0x114c22e8b2f1276 0x73c49e83370806 0x27020bec0050006) (w 0x13d411a813f0b1a 0x4340be413f800a 0xc545c78ce282fb 0x26541758774846b)) (q (w 0x260218ac6a90406 0x183411f82430646 0x196c05f83150d92 0x1dc43cf80070f8e) (w 0x8d4453890f124a 0x4fc59286a90bea 0x25ba003c00508ba 0x117409f8b251056)))))) (q (q (q (q (q (w 0x186c36c817d0b5a 0x1a05fc7090006 0x1c2405f89151182 0x5f42d681cf0006) (w 0xc0a08932800f 0x1457082c71166 0x1e00386f3039e 0x23423a83790d71)) (q (w 0x240205fc5ad052a 0x1b3a0a0c8ff10b6 0x228a0bec6ab09a2 0x73e45788a1000e) (w 0x29841308417110d 0x8d649c8b830ade 0x169a18ac30112b9 0x30d219bc5d90702))) (q (q (w 0x2b4471447581ea 0x106c590449f8006 0x105c20a8b8289a3 0x16be08a8c5a8b1b) (w 0x17d643f80ad10dd 0x186e12e82610b75 0x26a235cc2c50db5 0x147c5fb47758ad2)) (q (w 0x11ac287867a8ef3 0x212e0bf88048f57 0x1dd63ba8007125d 0x13e43898cb31a71) (w 0x424087806d0052 0xdac09081270902 0x117446a89271312 0x126c23b84cd0b96)))) (q (q (q (w 0x1dd4484892f000a 0x104c2778786899b 0x15cc49d857100b2 0x235449384a1185a) (w 0x39c3ba890908ba 0x24a46d681248f0f 0x14cc182845d0462 0x39c06d87870a72)) (q (w 0x117446a8927099a 0x24240b587751212 0xe2c4d640db8eea 0xb2406d4231920a) (w 0x1ae406d43059162 0x24244b3845481b7 0xc1406d82a10eea 0x1afc235874281b7))) (q (q (w 0x2fe411b8ce5053a 0x1604430869d1592 0xc1634487a5092a 0xf0222ac5171879) (w 0x15043cf44cd96d6 0x1afe2a087a28d73 0x30723bac5cd16ad 0x38543b18ac10656)) (q (w 0x22144498bdf1ada 0x2d0c22e84810302 0x222c6d4888901b6 0x4844b581268f0f) (w 0x253e37788969253 0x223c4a98b9110b1 0xe2c09080d5061e 0x25542568891020a))))) (q (q (q (q (w 0x15c4298841503e2 0x5e409c8bdf1686 0x12ec44d894f0d2e 0x224c12f846900ca) (w 0x4e644481810686 0x1036128840d0c3d 0x187e30589430405 0x1e7c3eb89530ef9)) (q (w 0x1b3c365824507e6 0x5e403288851126 0x216419d877a90b3 0x12b4448838b0a6e) (w 0x15d420a84bb03e2 0x11a413783090ae2 0x19444d869702f2 0x22620bcc79505b2))) (q (q (w 0xd320bcc1790e02 0x1dc454a426f864a 0xc262f1842485b3 0x109623b84fb0f0d) (w 0x167a2f1c18115cd 0x2b744c3459f95ba 0x13ec12f88888ee3 0x1e1e08684a684bf)) (q (w 0x1b6a42cc54112e9 0x97e382888d04be 0x1d7a4a9ca4b1135 0x25ae6e7895d95ba) (w 0x223412f86ef12a5 0x1a843ca88830e0a 0x254e582849084bf 0x3ae14480eb0679)))) (q (q (q (w 0x19cc6018037133d 0x1e7c1fe8938867b 0x224c4d884f10e32 0x30c29d894d110a) (w 0x1c1444681810d52 0x1b6c35087951106 0x226a4b7c25f1116 0x253e350896f129e)) (q (w 0x6041be8b1101d5 0x1bbc44d888b0a76 0x22244a7888f0bce 0x220c1658867084a) (w 0x1b6c12f86a10f2a 0xa32075c705111a 0x13ec525425f89f6 0x10961d28202851b))) (q (q (w 0x1f5c29d86a90135 0x221444987190f3e 0x13fc27886a90b5a 0x14ec2b881b71132) (w 0x338c16986ce836f 0x5ac0db42d38d52 0x236c61741b79136 0x36ba36dc883101e)) (q (w 0x6de44d81b70da2 0x19444484fb076d 0x296c5b7878a8f2b 0x1e5444684bf0ea2) (w 0x1d4452d878a8f2b 0x13ec0514751897e 0x260c0f28751111a 0x1e542988b830c42)))))))) (q (q (q (q (q (q (q (w 0x22241ce88930bbe 0x6dc254888b00ca 0x12e45ce40a39136 0x236c0c44145828a) (w 0x9341258249028a 0x7a444288930422 0x1dcc03682390bca 0x4444c802516f2)) (q (w 0x6de445888302d2 0x1fb44c3806f0e25 0x6dc134827f06a2 0x33c0b48773004a) (w 0x224c0828113018e 0x220c0ef80a3110a 0x33e05c8239058e 0x554052804b1945))) (q (q (w 0x92406a81450252 0x94090824d0496 0x1b413482110db6 0x222c086812506a2) (w 0x22642f281e9110a 0x220c0b483250022 0x12c1ce86e48097 0x2e414f80cf1222)) (q (w 0x179416381df0146 0x28c1d0874a8097 0x20468940a583be 0x12c05287e30372) (w 0x12e0ef88310452 0x12ac1c584a71115 0xac65b89850a62 0x17944288911020a)))) (q (q (q (w 0x20c4025833f03be 0xae051862d0146 0x3582025c025157d 0x1b9a015c02b01d6) (w 0x296338845b176a 0x28c01586f51105 0x8dc4f189d28057 0x16c442c89ae8147)) (q (w 0x33e0b88aad16f2 0x2e941b886c90ee9 0x9ac3af412988b2 0x19320dbcadd028b) (w 0x219c30385eb08a6 0x350c4478add19c6 0x188431181290ebe 0x1aa45448b7915f2))) (q (q (w 0x2ac411e80111132 0x5a44dc826916d2 0x224c379889b065e 0x225c0158891110a) (w 0x20bc58d412981d6 0x26bc06785e30a82 0x13ec5ef85b1155a 0x221444980111132)) (q (w 0x33e094888d02e2 0x95412d86030d95 0xcac5c883510c1a 0x1f2c5bc8bdf12ea) (w 0x29fc44541298f3e 0x22240328dff1132 0x19606780eb112e 0xe445698b330095))))) (q (q (q (q (w 0x251c29e810d195e 0x4e4445404b8302 0x4444c88850096 0x13742ba40119122) (w 0x4e628182fb0097 0x2234067802b0021 0x95412d85ba8023 0x42067c61b06a2)) (q (w 0x46032889b0de6 0xb6a032c0251a8d 0x5340a48a9d0d92 0x2d3425382150ade) (w 0x11941d98d4709b6 0x362c32c865108c6 0x2744304860b0356 0x223c2be88230eea))) (q (q (w 0x2214449836b06fa 0xdbc6ff88990a7a 0x225c01588910ba2 0x251a0a4c0eb0936) (w 0x6ae0158891071a 0x182c0e98d5b04f1 0x1dbc2ca81f903fa 0x2c8c16c80290062)) (q (w 0x221444983b30f3e 0x19642e880050022 0x208c23284630caa 0x19440d5802b1122) (w 0x225c24d8dff1132 0x210c2b741ab81d6 0x226429e81ab09fe 0x22442e8849b1bfe)))) (q (q (q (w 0x6ae07588970056 0x13fc2b783f30d95 0x125c06a8a328373 0x116c0d5888f0d12) (w 0x13b40a4849b06de 0xac44885d110c6 0x14f463e80eb112e 0x43456980648057)) (q (w 0x19629e816b128e 0x44441802b1491 0x115c041849c8057 0x526008854c81d7) (w 0x2b0c0b585b10f45 0x14dc0a488851126 0x222c0bc88890a82 0x52600888830056))) (q (q (w 0x5e444484fb014d 0x44441802b1116 0x220c36884a90292 0x15443f340118022) (w 0x4e2015c54902a2 0x94404b413982f6 0x52628f8186812f 0x1f1c4c587890e2d)) (q (w 0x15f4404860f160e 0x15cc11e860482a3 0x2bf44c588e7185a 0x5c41a888c31476) (w 0xfdc5024179865e 0x8e607b8aae8357 0x23aa124c15d157d 0x9f4468424b89fa)))))) (q (q (q (q (q (w 0x9f62af8ab284f3 0x23aa13fc4450789 0x4216dc8fb01b6 0x1dc58b436f858a) (w 0x13ec5d28b4886e3 0x125e0d58b228767 0x216a24ec0fb12b1 0x10fc58b44a986d6)) (q (w 0x12e629d8aee8957 0x1aec2ae89910845 0x13761768af489b7 0x12422a6c3f9172d) (w 0x179627686c9102a 0x181634b855d18a5 0xf0230dc51b12e1 0xe6c1df4651806e))) (q (q (w 0x1b6e57b8de08da3 0xc541808503134d 0x1440328bda862b 0x251c2b98c2d0826) (w 0x94092853d17ba 0x15046f346e582d6 0x3a427d8aef0b62 0x32cc6b4475182d6)) (q (w 0xb04008476f87ae 0x1e2e1498cea8ee7 0x1e562ef839d16c1 0x27e23ebc3010405) (w 0x1c47647e381d2 0xdac62347e791fa 0xefa407c6070fdb 0x4540898dd306ca)))) (q (q (q (w 0x7c1b183be902b 0x20540e4868f0036 0x208e34f84bf1b76 0x44c52d81c90d1d) (w 0x6a418c69f097e 0x12fc08a8855096a 0x131430d48438d3e 0xb3616680108c37)) (q (w 0x6e411a814b074d 0x150c49c86b10ae2 0x13ec67182450d52 0x214612182ac846b) (w 0x29ca42ac2ff0406 0x140c40b485999de 0x13b461e486789f6 0x29e5a780a69107))) (q (q (w 0x23ca442cc2d18bd 0x37e4477449f893e 0x222e06a80aa9113 0x20244e883f90b7d) (w 0x115c0c28ad8911b 0x1ff43ef888f8516 0xfe459147fd903e 0x22460d4880913a2)) (q (w 0x20743e2888f0ff5 0x27fc03887fd1122 0x13b45fb47fb81b2 0x21bc1db87fd8976) (w 0x1fec440880d0f86 0x388c0908125126e 0x1fe23fdc16b108e 0x31e4669881b111e))))) (q (q (q (q (w 0x44c3fd88730fc2 0x224208ac105022a 0x1fee06c81a9139a 0x238c1db84bb0bc9) (w 0xf7c65580d50ff6 0x127413687c4911f 0x223c40e88e10976 0x1fec655488f862a)) (q (w 0x224648f89150ff7 0x223c48b87fb1241 0x8d448b47fb9122 0x2f8c65582a9122a) (w 0x298211ac7fb01d2 0x2e0c3fdc8e70c3e 0x150c2be84ff09e2 0x21ac43b8875076e))) (q (q (w 0x211c11a888110fe 0x5040608496846b 0x196c4e68cab1442 0x240435481a90afa) (w 0x2424485887311fe 0x199433b829f046a 0xdc2060c847051e 0x27640fc88c715f2)) (q (w 0x240435481a9034a 0x2424485887311fe 0x1aa44f34235908e 0x5421b8c8c70152) (w 0x20241fd88e71c42 0xedc585816b034a 0x30342de8371123e 0x6a40fc807713b2)))) (q (q (q (w 0x2d0458b4151908e 0x24cc49088c70152 0x27640fc807702a2 0x2a642385bd0352) (w 0x298403b81a303f1 0x13c45c188e71636 0x150c54389b709fe 0x245c48686a9076e)) (q (w 0x8d405488c1122a 0x1fea054c8470b7a 0x15f41e684ff09e2 0x21dc43a83b70a86) (w 0x2a4440887f10d6 0x74442385bd046a 0xd0c08a80c1057e 0x1a7c3b987010e12))) (q (q (w 0x13fc11540a98936 0x4561738be88183 0x29b20a8c1810e1d 0x1c6c115cdcf1a12) (w 0xd8c2618bb0846b 0x160418286d505b6 0x168c02284730bae 0x15fc31d87150cfa)) (q (w 0x272182c5d70b02 0x86c1b8c5a3040a 0x175c2c080430022 0x1cac00f44738cfa) (w 0x125c1c08362892f 0x11cc30a8613046e 0x18bc564867d0d22 0x33dc2eb85810afe))))))) (q (q (q (q (q (q (w 0xafa239c0430022 0x794515806904de 0x60417a869108e6 0x2652137c0430022) (w 0x181c04e84738d52 0x86c1378bcd050a 0x10c0088cf70b02 0x8dc30a837084df)) (q (w 0x2b2410d826f053a 0x33dc33e85d70b02 0x2102137c0430022 0x4467b826f1916) (w 0x1b02137c3050086 0x18dc051430589ca 0x9be37c826e8147 0x1db414f84710e6d))) (q (q (w 0xdc62eb858105be 0x12ca24bc9dd1145 0xe7423786378576 0x125c34884c31926) (w 0x1be43d288b11576 0x86c164862f1166 0x16042bf86210cfa 0xc8a137c26f0bae)) (q (w 0x194c4ca432385ea 0x18ee53f890a892f 0x131c25e88a511de 0x26a42c0821b0592) (w 0x11cc48544c78df2 0xa9a239c011114a 0x44360c2f5092e 0x22cc53788a28e1f)))) (q (q (q (w 0x11cc260870f1142 0x2f3414286070342 0x160410d82c90086 0xa1626386f91352) (w 0x237c17a8d0f1319 0xa141b584cb114a 0xb240218011098e 0x20ea142c6f91352)) (q (w 0x1141b88dd3060a 0x8a430a87150b46 0x160410d85d70cfa 0xa745008ca48453) (w 0x8a467382370c26 0x2b240218691011a 0x212437c85810bae 0x23633e82850e0a))) (q (q (w 0x242c0468a7f11dd 0x1be44d48705114a 0x9bc2c082c90436 0x3542f2408d8596) (w 0x86e0d48a970fe6 0xaa2114c2f90ec9 0x13b470f426f892e 0x1b52182c951050b)) (q (w 0x7d41a943718ce6 0x7d617a8181060a 0x15cc27684390731 0x2c0400843998ae2) (w 0x1be467e89a888e7 0xc2224bc1a901d2 0x237c2228c9f0c7e 0x23447f8849092e))))) (q (q (q (q (w 0xc19180da892f 0x1bbc31d89a88647 0x364c24b88ef0df2 0x125c1658872892f) (w 0x144c00a449786de 0x1c1424b44c18a46 0x3a453988a2892f 0x4f431b44c799ee)) (q (w 0x260a265c4970d22 0xc22289c62f0746 0x2aec31f87cf06f6 0x11bc2bf82df17f2) (w 0x125c2ee86910ce6 0x130c1ce8a5b0e0e 0x18fc26589828613 0xc2413687cf16c2))) (q (q (w 0x1774261839d14b6 0x77445043098e0e 0x228c24b86f91162 0x2ae21bdc7070612) (w 0x12745fb867317f2 0x7960f285aa8997 0x11d220ec41d110d 0x5ac0f287cf1622)) (q (w 0x132454888110996 0x228c29d837b0cfe 0x125c2ee86910612 0xc2638386f91162) (w 0x125a1bdccf708e5 0x3e454f45d7840a 0x35b40c445e5902e 0x18be07280d90e36)))) (q (q (q (w 0x49c090804d1b1d 0xcb419483fd0c5e 0x23840c080c3061a 0x1aa446e88e5116a) (w 0x81416d462f85ea 0x175e2eb83088c6f 0x1dc56584571009 0x175c43f815100da)) (q (w 0xb2c26186f9092e 0x37d418482c50022 0xc2437c84970c6e 0x101a0a8c2c50022) (w 0xe743c68d79088a 0xb2c26484970936 0x125c10288fa8baf 0xb1400883090df2))) (q (q (w 0x7922ebc1510bae 0x79624b85d70bba 0x125c2eb85dd0b55 0xb8c12982368c6f) (w 0x3d406483210126 0x24c61380d28127 0x115c3258643003e 0xe62049c46d0886)) (q (w 0x175c29d83090302 0x1b45828151092e 0xd8c15e8093078e 0x101c1bf8377039a) (w 0x4f415c82bb056e 0x79431b819b03c6 0x1c1c37c808d0302 0xb2c26482c50612)))))) (q (q (q (q (q (w 0x125c29d85dd02a2 0x20544b440938bae 0xb6c263862e8193 0x1e546bc881481a7) (w 0x18fc069849b12d2 0x19fc351857f0022 0x24c33086630d02 0x125c2ee808d0612)) (q (w 0x49a049c7070df2 0x1c1c459818103ea 0x4450d82cb1102 0x23448b8497058a) (w 0x124a069c0930dde 0x22040468917050a 0xb1400882f50596 0x24c4598a1b0cfe))) (q (q (w 0x1f6a09ec7070dde 0x4f4339846d0daa 0x24c2ee80d301aa 0x140c70f40d38dde) (w 0x132c414413d85ea 0x34c1658881027a 0x125c67b88ed0cfe 0xb14008808d122e)) (q (w 0x24c4598a1b0d22 0x23635287070dde 0x24e0018a7301b5 0x34e14d80f70569) (w 0x123a09ec5331b65 0x54633f8469097a 0x26520f1c46b0615 0x14ac40c41e59392)))) (q (q (q (w 0x110463b87b883eb 0x546e442858892 0xae6686887e856f 0x113c0c342bb90d2) (w 0x228400188a2830f 0xade00d82b6857b 0xb160bb84fd0db5 0x2372171c6270dc5)) (q (w 0x346c366430999ee 0xdac4e2430b85fe 0xa8e1518ade8733 0x19ec1e4846d0509) (w 0x295a142c37d0f56 0x101e22583791842 0x2fda220c16910d1 0x1a9c4f9444f8a56))) (q (q (w 0x6141458c428927 0x14a425d88d6892f 0x14ce70c80108997 0x15fe569810d0dc9) (w 0x14f4376887f10f2 0x132c302868e8baf 0x2fdc3e1811314b6 0x20b423484bb04da)) (q (w 0xb043a880108bbb 0x177443782c190f2 0x145c4a58d008bbb 0x181623484bb0a52) (w 0xb062ee82c110de 0xb0616086ed10fd 0x1bb443f83150ee5 0x21c2160c2c1101a))))) (q (q (q (q (w 0xb0644082c10bae 0x321a2ebc85f0ec5 0x185409645dd8cbe 0xb043848872825b) (w 0x18be380887e8583 0x32231bc2c11272 0x10e405485df0f2a 0x20b431b8a87064a)) (q (w 0x150c164887d0db2 0x11a4160870910e6 0x21bc27681930976 0x1c241db88728153) (w 0x17d2054c0a90582 0x21e405488710afe 0x21cc2a182c910fa 0x25d2054c2c10e12))) (q (q (w 0xccc0a5858d074e 0x15c42b781b9048a 0x1aa467189390d9e 0x52e2a188e709f6) (w 0x18ba1d3c5df187d 0x21e443580a90296 0x2a6160870910e6 0x195c32a858b1441)) (q (w 0x10e4543456f81d2 0x5e62a181788b17 0x3112212c42507f9 0x14f42bf462f81f6) (w 0x16c410f85e28c6f 0x21ac423830f10de 0x10f413b463b90f2 0x33c38b89750ece)))) (q (q (q (w 0x21ac2a085370c76 0x2de443c863710e2 0x258a067c16910ee 0xe2c1d783ab1632) (w 0x18ee2088392875f 0x4231fc96d0021 0x293c44040fd81fa 0xb24434887f0dde)) (q (w 0x19ee50b8a148c97 0x21a2340c5031481 0xbd4520469185c2 0xa6e14d80108d47) (w 0x2202352c4f10ae1 0x2b447246d58dde 0x3846d246db924e 0x8ec68346e582ea))) (q (q (w 0xbc41d28353132a 0x339417d8aba8477 0xac410843a598ba 0x3340638a748ddb) (w 0xc5e18b80108e1f 0x40215ac2b50021 0xa8408141018542 0x1cae4a280108207)) (q (w 0x4207cc0f90021 0x3dc00840f381e6 0x3fe07f801081ef 0x42158c2b10021) (w 0x1a2c008468d8d1a 0xb0e16180108d17 0x4214cc2990021 0x70400841bd837a))))))))) (q (q (q (q (q (q (q (q (w 0x7160e280108383 0x71a167c2a1059d 0xa840e641c78542 0xc861508320839b) (w 0x42159c2b30021 0xa84505431b8636 0x1e3656780108e6f 0x4220cc4190021)) (q (w 0x256c00847b99612 0x20ee59f80108ff7 0x42447cb890021 0x2f4400840898112) (w 0x224e1508c029123 0x4244bcb550021 0x2bb40084899963a 0x235e65e80109137))) (q (q (w 0x339a46dc2a11a1d 0xa8430e49458542 0x253e69980108c3b 0x37120cbc1970021) (w 0x10ac00849518542 0x256670b80108857 0x424adca590021 0x2efc0084135826a)) (q (w 0x10e021801092d3 0xf24b3c2a112cd 0xa841c2403d8542 0x5e1508016870b) (w 0x4219ec2a10679 0x375400840d381a6 0x8e611c801092db 0x17b22f2c5e50021)))) (q (q (q (w 0x2b3400842a18542 0x4637680108bdb 0xa60148027143d 0x1bb6474808d11c5) (w 0x176430e8581066d 0xab219bcc390b02 0x103a077c0ef1a7e 0x2f4a048c09106f2)) (q (w 0x141c70645d981c6 0x25be0728d748c3b 0x1bb6376800311e5 0x2b124b8c2e50569) (w 0xbac1144973897e 0x2ae41cb8d5c8453 0x11a425d8bf7093a 0x26065fb8da292ef))) (q (q (w 0x261623484bb1295 0x360a09dc13b1ad5 0x1d7c6b6871310be 0x373c550832907fa) (w 0x217e0bd8c491386 0x1c424c4c0d71b05 0xf6a4c4c98911a2 0x204401d899181ea)) (q (w 0x290430384f7081e 0x13de06a88350406 0x29e24c8cbf71321 0xec20786070fae) (w 0x22c41bb89590892 0x20d44c8881115a2 0x12fc234826d0c36 0x13dc0e88b8a9343))))) (q (q (q (q (w 0xc94198860b057e 0x22a42e689390fae 0x14c41c5839d1166 0x32a442780c70e1e) (w 0x204418089a107b6 0x22bc41a88b11322 0x1a7c0c988a7113a 0x2b4422483ed04da)) (q (w 0xddc4ac82890c36 0x11a44058665097e 0x19965b4893089ef 0xd34192834f057d) (w 0x20a448b892102c6 0xa2441e866516d2 0x2b441bb84f70996 0xa7c2ac838b073a))) (q (q (w 0x32a452d81131062 0x11a425f801d0856 0x44e384869f0326 0x58c46686f31265) (w 0x9b44308991104e 0xddc4ac861b15a2 0x1c2427b8469097e 0x103c303826e82c7)) (q (w 0xbd406a87db0076 0xa26234837712b2 0xa241bb88ad12b1 0x1c2427b86f302c6) (w 0x9b408984490c36 0x2ca0b1c4bf08d2 0x15e41e4818b0c92 0x4cc11780a108a6)))) (q (q (q (w 0x154c27580350076 0xdfc00a865f0922 0x12fc136877917d6 0x1c24234869f1b56) (w 0x37ba01dc1630226 0x24e446185310d7a 0x1f52050c169065e 0x1bcc3ed80a10dfe)) (q (w 0x9b434f803b0f9e 0x44c38484bf08d2 0x2865b68bce8077 0x20c2059c6a9199d) (w 0x44e01d851b003a 0xe92099c46913f5 0x2b5c35486cf0e12 0x5467283651a22))) (q (q (w 0x44c099801b0a12 0x1474287851b0a3e 0xee234803b09da 0x295c6a081c90029) (w 0x12fc45b8381006e 0x1c4c61687a28227 0x58e07281190267 0x11ca06dc00301b5)) (q (w 0x2fc453418b8086 0x3241b887ce817f 0x177c25f879514b6 0x2aec2268835073a) (w 0x3352117c5570aa6 0x1f32144c3790c26 0xc1e30783070f06 0x23ea1a7c24d038d)))))) (q (q (q (q (q (w 0x7d617a82f303ea 0x26541b8c3fb0c19 0x25d21d2c2f50d9e 0x1c40fe440f8e32) (w 0x17bc0de85a48857 0x11362f489f68893 0x1a8c17a847d18e9 0x6a41b8447d89f6)) (q (w 0xdc610b88c707d2 0x13ae47d83151031 0x11a27bc6f51145 0x11e0e185a904a2) (w 0x14ba0e1c1f51145 0xc0434041f58802 0x5942ba4251925e 0x2134308824e8a1f))) (q (q (w 0x33443f2424f8a5e 0x183631e88048bdf 0x18f640d863d0ff1 0x17bc03683150c19) (w 0x110c12785150c7a 0x10e4200845308ae 0xdf41e283bf00da 0x1d0a200c4ed0bd2)) (q (w 0x1384602858f0d3a 0x23dc3d2852f08d6 0x126c056866d0752 0x13862b484010d12) (w 0x204421986f51051 0xdf44af8827138a 0xc3c06a87b70bd2 0x2b446de824e8bdf)))) (q (q (q (w 0x18363db85e906fa 0x17bc324c1771331 0x17a41be830f01aa 0x192440c45ef89da) (w 0xdf427085ef0b32 0x2222270c4ed0bd2 0x6842ce451d8a3a 0x19b41d488f70bdf)) (q (w 0x147420089091036 0x35f4093451d89c2 0x71c04187090c93 0x301401b824d01aa) (w 0x19a43358d410b42 0x1b42f4837d0d12 0x7c1b24665832a 0x160447b8bf9006e))) (q (q (w 0x83c0e346819916 0x20c324470f9942 0x15dc05a464980da 0x25c32480850c8a) (w 0x30dc06a870f0b4a 0x114c5b98c8b06ca 0x10c4384837d0bd2 0x146c33286810752)) (q (w 0x100428e81950f56 0xd419e8c04812f 0x25c05ac37d0102 0x25e2f4851d032a) (w 0x295a106c20d038d 0x10c626f852f0bde 0x322c05a83651952 0x206c30689090bd2))))) (q (q (q (q (w 0x138404b803b0802 0x146e32185a489c3 0x137c65483e70082 0x183427083c903ea) (w 0x322c04b830f0076 0xf2204bc5e906fa 0xdf401a80410a36 0xd92270c30f0bd2)) (q (w 0x138664584e11952 0x10c601d860d0861 0x1bbc2fe8407038d 0x2092203ca570bd2) (w 0xdc203892f0862 0x14bc0fa8a570792 0xe7430684e109be 0x10042f4837d0076))) (q (q (w 0x16744124407812e 0x10c604b892f0342 0x109c650820d0c99 0x320c5798041085e) (w 0x36f462a861109b2 0x10042f4837d0862 0x836203809711f2 0xc0407084ed1481)) (q (w 0x2094106892d125e 0x19b204bc09706fa 0x2341d487050df2 0x25e2008407012e) (w 0x1f414481950a5d 0x301462a82a10ce6 0x25c0078017070a 0x25e2f4837d0d12)))) (q (q (q (w 0x19cc2368d970201 0x1a2404b848f0922 0x6a04bc5e906fa 0xd9c144807d184a) (w 0x11d4339846b1126 0x1a24645848f0c02 0x65604b85e906fa 0x224c1b3844302ad)) (q (w 0xdf4645846d056e 0x110c36841578bd2 0x83c042420d8036 0xf141df899f08ae) (w 0x301407a836506d2 0x145c1068c8b02ae 0x17a404b81950a52 0x2d422642a186fa))) (q (q (w 0x25c0ca85170542 0xf8204bc5e906fa 0x19cc15b820d129e 0x3f44cb8c0503c6) (w 0x4d42f486891916 0x93a05ac37d012e 0xd9c1df895908a6 0x322c1b283db07c2)) (q (w 0xdf404b81350bd2 0x112c5874195816a 0x19cc3fd420d841a 0x8340ca424f929e) (w 0x17a404b824f06fa 0x1fe46a88872832b 0x2d421c850f1036 0x13b460280d50f56))))))) (q (q (q (q (q (q (w 0x93c1f38b0f08ae 0x256409a8c8b0bd2 0x654235837d012e 0x112432380108543) (w 0x2c3c031806b0542 0x4d4645824f07ce 0x25c0ca846b180a 0x1fe2031c37d0bd2)) (q (w 0x49c0b3c16702ca 0x2d403183c500da 0x11ac60280d50f56 0x6541f38b0f08ae) (w 0x25c09a8c8b049e 0x21f2031c37d0bd2 0x25e48388031ab6 0x13da05ac0fd08a9))) (q (q (w 0x14ec4034195912a 0x6545288d5b0fee 0x21fa0cac9c50ae6 0x654402824f831e) (w 0xdf42358c3d01aa 0x27c40b584ed0bd2 0x18c25d843908ae 0x267c1a785a0832b)) (q (w 0x1a240ca8b6b109a 0x110c22585e906fa 0x33941b38532832b 0x112c5b5801b003e) (w 0x63c40642a18886 0x63c281824e831f 0x25a406a80fd16be 0x13b40b581950542)))) (q (q (q (w 0x10e41be8c8b13e2 0x2c1461e418f88ae 0x19cc03b851502fe 0x168443880530fee) (w 0x1a240c78611015a 0x18c25d85e906fa 0x14e221844b08ae 0xb1c0c7c8ab0c6d)) (q (w 0x354441419589ee 0xbd44e2824f8a8e 0xdf42f481950543 0x6f40d080630976) (w 0x11dc2c5809d00a6 0xa861be82a0832b 0x146a127c24f0559 0x6561be85e9032a))) (q (q (w 0x212c056817f0fed 0x16840d08a34869f 0x1a24308892d0892 0x23ea200c5e906fa) (w 0x15cc27684010a7a 0xd3c02984390aea 0x18c25d8457032a 0x11b423582b680a7)) (q (w 0x30f428b881a832b 0x2cb21a7c0d501c2 0xdf4200c34f138a 0x22244848ca50bd2) (w 0x112c221819500a6 0xb0c03184c50976 0x2be0578bfc880f 0x2bc05ac0b51035))))) (q (q (q (q (w 0x242422b87f9194a 0x14c43984bb1112 0x13142258443032a 0xd3c66540af80c6) (w 0x32944398077015e 0x65402984570ff2 0x18c262844b0886 0x17a42004053880e)) (q (w 0xdf425d88891212 0x26fa057c063098a 0x1ac452801104d2 0x1f8403e83c3059a) (w 0xdf461e88d701ee 0x4603184c50bd2 0x122c035c9710da5 0x14c344801109da))) (q (q (w 0x131425d88891212 0xdf4224860700c6 0x2bc0de899f0cea 0x131405780b50bd2) (w 0x1314682401180c6 0x1f46a540af80c6 0x2cb2200c3e1016b 0x23bc2c2881b147e)) (q (w 0x7a403184c50976 0x3ec07a83e0880f 0x14c05a8c8b080e 0x32da05ac37d0bd2) (w 0x101e31983c3085a 0x340c218c6f51149 0x30f42768ce31216 0x16946528607016a)))) (q (q (q (w 0x24242f4837d14ae 0x2bc00884bb1112 0x93a008c063098a 0x68459680b585ea) (w 0x222448480af0022 0x4603184c50976 0xa2421481570379 0x44339846b133e)) (q (w 0x242a008c5e90d12 0x10bc65b84a10a9e 0x11c1e1838b085a 0x224c19e8289056e) (w 0x19cc236846b0912 0x1a24645867108b6 0x23bc02985e906fa 0x18c26280110976))) (q (q (w 0x2be37a890a808f 0x10461e84ed19c6 0x181c30a824f838e 0x440d080b5114a) (w 0x12ec4448909008e 0x193219ec063098a 0xdc1e1842f06ae 0x242a1abc5e906fa)) (q (w 0x3284310863317ae 0x17a419e8357038e 0x68405a88a500a6 0x222448480470022) (w 0x18c26284bb11de 0x14a42ce881a867b 0x2424029837d007a 0x131400884bb1112)))))) (q (q (q (q (q (w 0xa0c096403d80c6 0x30f407d81c7044e 0x17a42ce881b0a2e 0x4405a88a500a6) (w 0x12ec4448909008e 0x13140d0803d194a 0x93a01ec33d00c6 0xf464684950c0e)) (q (w 0x1a240d080b5114a 0x12ec444890906fa 0x11c03184c50022 0x196465f80ae807b) (w 0x23bc05a82ab114a 0xd3c25d88891212 0x2be03184c5008e 0x4b64778caf0861))) (q (q (w 0x2a7438980b10b6d 0x242c35483e90f16 0x2bc0d181a7025a 0x240c45e834f1196) (w 0x267c2bd8d7f008e 0x17a41be85a50c0e 0xf447b890111de 0x2224484801110e6)) (q (w 0x2be03184c50976 0xf0c030805f057d 0x3d43f0839b00c3 0x229461e833901f6) (w 0x338c4ca881b09da 0x14c64586a90fae 0x267c33a8d41008e 0xdf42d286150c0e)))) (q (q (q (w 0x12ec44489090bd2 0x18c26280af194a 0x2292023c03d14ae 0x10b437a83c31a6a) (w 0x242c319833f0dce 0x18540578ca5008e 0x295c4cf85a50cde 0xdf4645803d1a82)) (q (w 0x12ec47780530bd2 0x23ba01ec063098a 0x18c26284bb1a6a 0x1a60348d84808f) (w 0x1b9c44c866f1921 0x2eb4319877b014a 0xf0c1c580690752 0x24046bf88a5008e))) (q (q (w 0x10c3b98299067e 0x17a41be86891916 0x222448488ef00a6 0x18c26280110976) (w 0x7042d24011807a 0x1a6400840478c2a 0xdf42f4803d008e 0x23bc3b98da68023)) (q (w 0x44485803d0976 0x70a008c063098a 0x54a01ec8fb0e02 0x11ac0ab40a58cd2) (w 0xcd41908a2c815f 0x145c26f84e30dea 0x23f2058c33f0d76 0x28241db89330c6e))))) (q (q (q (q (w 0x4b600880630976 0x4b40a9c86309ed 0x13b400880630976 0xab2096c7010686) (w 0x14ac0d0803d0b32 0xdf4361892d015a 0x34b201ec0630976 0x15c420a8b1b00de)) (q (w 0x22ec2ba8125004a 0x14a42758a23027a 0x414319884d07da 0x2c41058a190c9a) (w 0x684504870b067e 0x1a2464585a10b4a 0x14c26284bb0bd2 0x9e41be81bb09da))) (q (q (w 0x13240968011007a 0x218c47d413d80c6 0x13b435386cb02af 0x339405a8aba8387) (w 0x145c41e8810816b 0xaac0708401016a 0x294c33c828f054e 0x70c2cd86891916)) (q (w 0x184c0df84870342 0xf4096813d0c0e 0x18c25d80530022 0x22c205ac37d0bd2) (w 0x27467188fb1362 0x12ec23b80b50d32 0x4401e806309da 0x2d609e8607025a)))) (q (q (q (w 0x32dc2988d7d0ae1 0x213420386330106 0x29c33784ed0162 0x2d44cf84ed0976) (w 0x4b401e813d0c26 0x17a41be8c8b0376 0xf6008805300c6 0x23f2053c4ed02a5)) (q (w 0x338c68180a710c6 0x13b425d815709da 0xdf449685a50c0e 0x29e03180110bd2) (w 0x11dc05384330139 0x1bd416740a78022 0x18c26480a70163 0xb94369403d807a))) (q (q (w 0x2d647a8178814f 0x24b40568d1f013a 0x11dc3b982790e16 0x4426284c90976) (w 0x4b61be803d00c6 0x2e540e9879904e5 0x15ec05286210b6e 0x1684249895a827b)) (q (w 0x15c420a8531027a 0x23cc2e881810aea 0x10c43884f711f6 0x11c19f82e1027b) (w 0x4b437482c31916 0x442768487007a 0xdf42f480630976 0x18dc45841538d12)))))))) (q (q (q (q (q (q (w 0x1dcc09e81531156 0xb0c6458047067e 0x121c01e812d0dd2 0x18c25d801109da) (w 0xf6344837d0bd2 0x4b65d686330149 0x13241be81bb0161 0x1a4030413d80c6)) (q (w 0x99c03383c280c3 0x18d413d81db00fa 0xa744cf8237038e 0x17a41be80610cea) (w 0x4f419f869900a6 0x163c15f40679916 0x71c10782010786 0x1a6402985e906fa))) (q (q (w 0x45c645813d067e 0x1a603184bb00ce 0x2c2096c12d0751 0xafc09683c30412) (w 0x45c034899f0cea 0x12ec2f4837d00ce 0x1a6402980630992 0x19e645813d067e)) (q (w 0xd44cf812d0785 0xdf4033800f0082 0x14c03184bb0bd2 0x19e645813d067e) (w 0x4f403385810145 0x12242f486891916 0x263c3f4406780c6 0x28e52382aa80d3)))) (q (q (q (w 0x49a058c4eb0716 0xf0c075806d02ca 0x35402980f50162 0x18440d080630976) (w 0x4423b8067013a 0xdf42d08615038e 0x1a242f4899f0082 0x3ac03680688163)) (q (w 0x322c05883650786 0x71c00880d500a6 0x1a241be85a10c2a 0x1a62f4899f0082) (w 0x23ec15082c71145 0x1f41e1838b0146 0x184430a81c700d2 0x16840d08041013a))) (q (q (w 0xdf43448477133e 0x35400880530bd2 0x18c25d80670912 0x1841928cc080d3) (w 0x13ac47d80f50fba 0x19d433480530bd2 0x11dc04e8a350082 0x18c25d80670022)) (q (w 0x166c01e837d0342 0x28640e340a380d2 0x188419281051942 0x14ec36e86e105ba) (w 0x17a415586530146 0x68403480d500a6 0x11dc033809d0082 0x3044ee40a38022))))) (q (q (q (q (w 0x20a440f8ce310aa 0x4ca058c31507d2 0x14ec0bb8aa91776 0x249c499891f104e) (w 0xea451c84110162 0x3ec1e184eb0716 0x3540078023006a 0x30b46e885728047)) (q (w 0x5dc55481270442 0x32fa075c53b15a6 0xda403083251282 0x2eec075882701ea) (w 0x249c499891f0a76 0x19d433480d511f6 0xce466088b281d7 0x2c42754117864a))) (q (q (w 0x45c030836901ea 0x9e401180eb138a 0x24b42d286070c2a 0x19a433a85810146) (w 0x322c06a806700d2 0x132425d85e906fa 0x8e008805300c6 0xf5c0608b930ec9)) (q (w 0x174427884ff05fe 0x21c41f48ce30406 0x26ac47a88fb11e6 0x10bc65b809d04f2) (w 0xdc1e1838b175a 0x18542088bf9001e 0x2bc0df86070c22 0x19ac338845b032a)))) (q (q (q (w 0x30f44cf85a10512 0x322c23b80231822 0x12ec2f4837d0d12 0x4402980630992) (w 0x4ec42f400f807a 0x22c440288270047 0x15c447d892710fe 0x50c31081651512)) (q (w 0x17404a818d086e 0x2745a7856300f6 0x9e4192833f0786 0x18441b380610736) (w 0x253c335846d032a 0xb0c4cf85a10512 0x11dc6088c3d12d2 0x131426486891916))) (q (q (w 0x11c01e801100a6 0xa643b9837d0bd2 0x17603184bb001e 0x24cc34c833f00c1) (w 0x23ec11c88b11326 0x14c03184bb1916 0x1dcc1be85e9008e 0x19e02e800f0532)) (q (w 0x24b42d082b31abd 0x17a41be86890c22 0xf602e800f007a 0x1a600782b100b9) (w 0x45c49c8b331051 0x184192833f169e 0x1a46a0899f06d2 0x3dc07f803d00ce)))))) (q (q (q (q (w 0x11c14c805d01fa 0x322c0298011001e 0x18c25d85e906fa 0xcfc6608930801f) (w 0x241c6458061064a 0xdf46a08047098a 0x18c26484bb001e 0x462f4899f0cea)) (q (w 0x14cc46980a701a5 0x3fc035403d8ce6 0x181c33a8689007a 0x241c00885330b4a) (w 0x18c26284c9001e 0x17a44cf867306fa 0xdf42f485a50c86 0xf63b988ae8023))) (q (q (w 0x30f2029c0d5012d 0x6540bf805319da 0x115c22584431006 0x3c26289070872) (w 0x440de80630992 0x176170896480a7 0x241c23b84ed0ee6 0x12ec26488f9098a)) (q (w 0x12ec17088f880cf 0x1314264800f120e 0xcfc69e406980c6 0x19ac23688d300c2) (w 0x140c41280fd187a 0xa64262890700d2 0x12ec47c805300ce 0x11c00881c50992)))) (w 0xdf42f48063001e 0x1324007803d1916 0x1180c6 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,16979255381),(2,66527433515093),(3,123703179010133),(6,4612176961917619044372),(7,15369674873),(8,125908376592436),(10,119860593524869),(11,85771907293237),(13,119860593524871),(15,119860593524883),(16,702641815212294172),(17,21103644608692004916113431087076843537),(18,2147663877),(20,382835106726879237),(21,314468810017970599256520122409),(25,1121517267924459668),(29,15101255893),(31,69826370871355),(33,15504023604),(37,2535541388632694783153534759567392),(42,8302034753247350333585),(43,140203236507863),(46,65591309804303224968765524),(48,74357498132406382861107335),(49,15369699541),(50,3911173667720398561356),(67,68725181653069),(68,990910129816969268),(69,59243416400319521383055493),(70,2040039),(72,71335072956955161271705745),(73,53332153114644),(76,74961592143371466978656376),(77,13503588686185123004494),(80,609131789255725618004038811783),(82,1148548762098712766),(84,12953387048),(85,1139531666433941652),(86,139102516093015),(87,8449568168491772575797),(89,314474552710721136029979852844),(90,7895778474032449994817),(93,1035953269560516713),(95,8523409190180356915264),(97,563017030409134125),(100,574474001664461021613124763780),(101,4990076945549871644891738849583251),(103,2564814392174846054756264559998522742244999208),(104,1139528367697362984),(109,8322211925),(111,69826371108911),(118,88859885128368867581952006),(119,46733271146501),(121,86321663205428),(124,86321663090740),(126,117108525670452),(128,702643465285042229),(129,954845044417790005),(136,8214690355266556165292224770646037),(137,70126147159862378591600773),(138,46733606740021),(148,170158797841039024103484407978871717634080),(151,986374640124461203),(152,8080543201828881580189),(154,972894630654926900),(156,37782510936674313209126941),(159,563016479982411861),(160,69521647351997886754103337),(162,119687567144357779625836585),(164,68010268680586249578455185),(165,4686036002956273950786),(167,572025876313808919),(168,1121517267924459716),(172,423372451980943379),(174,468396903785209861),(177,144295842370696156140246871918623695454214),(179,123155772473377),(182,1008885487811174433),(183,1031445275242373267),(185,1044958823105216708),(188,572015433302425665),(190,68725852823612),(195,68010268698602297154052241),(196,144294180267732053650733324581469654499332),(197,1040384846008320041),(199,864759854442143808),(200,1121518367436087446),(201,125908847091925),(202,117112150016204),(203,4361203381411245748106015319760948),(207,8449342941223417585685),(210,463926289976598566),(213,68727664648261),(215,3837377684773577949189),(216,14905203422929881440260),(217,10773348923201055662084),(218,10773348927599370608644),(219,2150145887743429941191824487292960),(220,563017030140936269),(222,125905424130100),(224,125905692565556),(226,125905155432500),(227,774711505958502453),(228,9076811514592278274198),(229,1026915284316102788),(230,1026913085091250229),(231,9150598488138068787264),(235,32038674249289998237229062),(236,1324114368627269641),(238,68725987008597),(241,9002997515050206601364),(242,37782916828106973918961700),(243,1035923583082487942),(248,127008492937429),(250,9298167940976811319452),(255,257511175171498902040569094152),(257,69827377856572),(258,572025878662881333),(259,53330676514864),(262,1044954974814503047),(266,544992186539229222),(269,4381527874628413211676686955225129),(270,140203034378340),(271,2150158271677774314969489882955825),(272,572010484829118496),(273,722988418703555085364703068164),(274,1806001728584532012),(276,15089999660526313381934),(277,122106193731489567057715232),(279,8523409194579947683904),(280,9408879935006385561682),(282,21103644531931258745191346492688875524),(283,102266259734690),(285,562985691106353184),(291,12396648917279309037584),(292,17281667831034415822194456043303616518),(293,9298113844446847803421),(296,76171476761267483099504660),(300,468429889805295621),(303,563003285574426692),(305,9076874549041592393878),(310,118761685926023),(311,4612172442925298786324),(313,14610384306913283522592),(316,16644776003),(318,9408956492909435781240),(319,574474001664461023261721116808),(320,292768064733552672),(322,574473397533615128922316619912),(324,134155788370125),(326,572025878663045185),(330,127008694264004),(331,6510272597),(332,1466420),(333,12013690932),(337,302086991699690587105714937893),(343,7822284264151601283133),(345,103914923008052),(346,9002857882567748780084),(347,981900731069595794),(348,9297915703653281800232),(349,9298023796647515365416),(350,1139528367697559616),(352,106114147401768),(353,1384500),(354,3911164660520807800852),(358,12953395252),(359,136352328122421),(361,314474552304838721562902642716),(364,262470492258846274375257702404),(365,138552828133500),(366,51682885394454),(367,1044962122311327879),(368,53332488675393),(369,572008835024666671),(375,68725651234845),(386,534854476883333206077973372969),(387,307042075775552169938994429980),(388,64685353331873199203819573),(389,563017027187785773),(390,563003284097843253),(391,125908511531156),(392,1139514621251829917),(393,1008898681883779112),(394,68725986730013),(395,103915459944500),(396,69827377741889),(397,139100905775156),(398,1842008535035191302),(399,53332622835777),(401,391859901187924004),(411,76473561142190686720000053),(412,106115691282594),(415,140200551743650),(421,563017027993190445),(428,80273342496835),(432,626471413061253009550160543838),(433,887298196832829572),(434,896305396087570564),(435,950348591616016516),(436,124804368744580),(439,2039860),(440,13429792686745225437225),(441,1459212463857246212),(442,1459221259950268420),(445,68913383840948738905874473),(449,1139547059529613432),(450,73752555643291295095513141),(451,8560329674632410701911),(452,1026937276964839556),(455,46733808074805),(457,1468220762757849094),(458,1468229558850871302),(460,70126146709422142042578964),(466,110016861820443816769265708),(467,130857387614374),(471,71333966048710348304605285),(473,309517050082244055185573969926),(474,572025876515127325),(475,8523620444),(476,7969952820925654245509),(486,544996034964398118),(487,130300651741244),(491,15053020595190753755202),(493,923326993851793540),(494,69827377504285),(495,454896551270432809),(496,932334193106534532),(498,454899300049461268),(499,986377388634980484),(500,68726724976693),(501,119860593524899),(506,544992186538844167),(510,14905541226988472623148),(511,9003056068993060839629),(513,8486529200182671515712),(517,436895897461628957),(518,138554371768461),(519,172883715272948064964789656042571206852640),(524,134698496589876),(526,4095636590562067726380),(527,38387453479846891496267846),(529,968383332164452484),(530,1000293939749523462321034723360),(531,70126184012817578937352326),(532,1031448573777354885),(533,468400752277356551),(536,140202765713472),(537,14832099425),(538,76473118312215738227761288),(542,563003284902903825),(543,29140346839060),(544,105564390883361),(546,1040449725718372514),(551,1139529467276009605),(556,164714279950016639465063052577125869699076),(563,572025876515348512),(569,1026874047126208553),(570,9003002018649833971859),(572,9408956488511254487160),(573,140204376555640),(574,70126146709437536547643445),(584,990910679573102740),(586,127008962683053),(587,7674768878700193783944),(588,9261364524272049627284),(590,9002984002601855721605),(591,1139537163924217958),(596,887265758219247657),(597,262462633281675482617090310160),(599,999917878962077846),(602,123709488226454),(604,4686035998007800537120),(608,1013431426018943109),(611,7896071223402130219061),(613,968391031631618195),(614,8043753302521682133125),(615,1769950940997263366),(616,69827377619015),(618,441403896880578610),(619,1040455223477846212),(620,9335169515514951745656),(621,631415919036265032420110344324),(622,68725651234869),(628,130857387729111),(633,436899197472735261),(635,140202094542912),(644,1013431426489106595),(645,68723839180817),(649,1044962121573064870),(659,1044962122512515238),(674,1044949476047364105),(678,490947339595644932),(688,4362584112),(691,563007134804648013),(694,1040450275138650308),(695,55531981676597),(703,563008234047914071),(705,15436906723),(707,140204176105638),(708,32040297616812779986280454),(710,69827377635407),(718,68723033800733),(719,262468980437430407245248929824),(722,1062977070777794724),(725,8560329672983143260247),(727,968378385436033159),(728,563003285440143392),(734,876630),(735,1459212463857246217),(736,67626274054214),(740,1148545463832068262),(747,262463237744553761984366157830),(748,5704491030),(750,1130524467044843668),(753,563003285440168001),(754,7822090597270244720668),(758,73752592536779443454320692),(762,6198664521646495924264),(765,414377898989232148),(766,9371990951015598104741),(767,32038969482774016138862596),(769,554003234286264358),(770,77077175429704218657923112),(775,1639378441399271468),(781,123709353992340),(782,562996686692261908),(783,4686036001857030864941),(788,1648378493358686254),(789,1648386740299874350),(791,7859069666459330330664),(795,68726591070295),(796,218257487486980),(797,1468287283748200454),(798,8264843985735029006344),(799,1013428127953821748),(805,1135044006570106920),(808,7969930297429825200261),(819,9335183032362355490978),(829,563000536660934685),(835,1751958533525987372),(837,16443547700),(838,16443416628),(839,981902929958592674),(840,7084306382374354739240),(849,563000535318700052),(850,563003286044237856),(854,127558852305022),(856,69825297096763),(857,2150175606465360032561454028734468),(858,1148557007630540963),(860,122407650382626227061620802),(862,959356339216719933),(863,119687567288493311418531906),(864,563009331411722276),(866,37782953708079925550268453),(867,558512880086581315),(874,136900472979496),(877,558512881428783188),(882,35737685041181),(886,9335088446873300566118),(894,74357940935342691024519315),(902,1751936540138848260),(904,119989097627480888594112530),(905,1787965337157812228),(906,9187541525778134745284),(907,1751958533056086060),(908,572024229395554336),(909,1823994134176776196),(910,1842008532686258180),(911,314474552821518694062750154812),(912,37782953708079374922121269),(913,3252489),(914,7859047130865517207614),(915,2150175604047360819385106782486544),(916,47834460594229),(917,1103494072113332276),(918,292768064599228445),(919,468400752277233669),(920,8486529217774857560160),(921,3318031),(923,58034638010511503456116776),(924,16980418723),(925,3318037),(927,68725651152941),(928,3318043),(931,3219749),(932,3252517),(933,140203236311206),(935,292763115857453076),(936,563008234047840309),(938,3252519),(940,3350823),(941,1769972931565568044),(942,1787960941393371154),(943,1783483730447679532),(944,120897083408414749952999442),(945,1819512527466643500),(946,1842030525603495980),(949,127008023158934),(950,108312969494662),(951,67798659881706363680014104443079622673),(952,262468980437430415491586138144),(953,1581108),(954,544994935452770372),(955,14499618272979467206722),(956,1013428677709635717),(958,269902968788186869195566759980),(959,307041168638452088749129302044),(960,1071984270167023791),(962,1044943978355630216),(963,6308945990),(964,468430992672546863),(966,9335025395928627650612),(967,3252549),(968,3318085),(973,3318087),(975,14942340130748496445506),(976,2150158273189152981948456065581074),(977,14610298737421724516418),(979,562985691710226461),(980,3837377684775725506565),(982,69827377741871),(984,3318097),(985,1837513183423201296),(986,3318109),(988,1098981674178478132),(989,35737349513248),(990,98531217871284160153518086),(991,80273342496875),(993,756685010740740136),(994,1026900988382969956),(996,954843394345042004),(999,864771401797632064),(1002,1134987379439861884),(1005,1143994578694602878),(1006,963850593599782998),(1007,1035908187637710950),(1008,1008886589873487968),(1009,50583239565348),(1011,9371959417022582866041),(1012,657604719426961424),(1014,1062977070776754213),(1016,105561505751093),(1017,3984965149811403989012),(1021,972894631594336308),(1022,968391028410196061),(1023,1107976772160757789),(1024,1139532216055480416),(1028,544994935452770340),(1031,1044961014946766885),(1034,70125667499476614626074756),(1041,70125999540869944216666244),(1045,68726255427661),(1047,4362461201),(1049,1013406683718885509),(1051,35738288988177),(1052,3837377668281373466665),(1053,959348643239198748),(1055,468429892288651341),(1057,123709488201863),(1058,127558852304982),(1059,1035953269896061033),(1064,490925348289355796),(1065,123314344747336099095494722),(1066,572025875709927444),(1067,2150098844208105591415719610859524),(1068,572025878663061589),(1069,463926291520200745),(1071,2576128492271751800856476037488669),(1075,954848891298914397),(1078,2150098844208105591415721020260358),(1085,436884902143926289),(1090,168797668231356120405593561662920270807068),(1091,4095636594410358423596),(1092,1139533865389334624),(1093,1139531666433941525),(1094,802221719300356454291347898377),(1095,125351036878888),(1096,6198813155830515793960),(1097,70126147096801535897665589),(1098,6510272592),(1099,118211795263540),(1100,66498779337645338905329716),(1101,7859209280796557885492),(1103,1117012568181407864),(1110,69827377504309),(1117,3557064723),(1119,4464575992131244785671),(1121,69823350931488),(1123,68723436593188),(1125,47831507435527),(1127,257522056647699677509469937670),(1129,1116972980930379896),(1133,1008859098793811989),(1139,8523595835),(1154,140203236565190),(1160,1148522370530853014),(1165,247613700556247612757293187076),(1170,119688268305299409180672066),(1172,15089828501748629897236),(1174,139103590449316),(1178,463924093772251215),(1179,46732801212438),(1180,69827377741886),(1181,51682885672982),(1182,9298194966416557285481),(1183,4464575992129231691817),(1184,69825297276990),(1185,468429893160902701),(1186,604186074354943536044338118709),(1187,6510272582),(1188,46733271146546),(1189,1148536666665402575),(1190,563003286044123168),(1192,702644564997996597),(1193,8117540287062856695816),(1194,9408839395470833500310),(1195,69827377725500),(1196,8117540287063797563444),(1197,9408965511654300860468),(1198,262468980437398880948345708576),(1200,122106193731507160049205289),(1201,495453140528439366),(1202,977386680309416000),(1203,1134975281522974741),(1204,8117553797861739757620),(1205,2576128488644199574254043720392736),(1206,990909030103818292),(1207,29140413915141),(1209,8560329705424642769032),(1210,262470492037476332793191841836),(1211,999917329071710341),(1212,21103644601263457654040081686669410348),(1213,9335025395928627650708),(1214,454896551270359060),(1215,972894631258988691),(1216,614084758375580213839393767544),(1217,1071984270166769830),(1218,140202162692303),(1219,1783483730917580844),(1220,119995037722292292319182877),(1221,69825498669118),(1222,382843355748802580),(1225,8523538497),(1226,563017030878896181),(1227,972894631258988692),(1229,136903559659584),(1230,9002984003701568995476),(1231,1044961022799683748),(1233,1044953874564677768),(1234,1044953875101622408),(1236,138555176222816),(1237,572010484829143110),(1239,563003286044188737),(1240,572010485164728385),(1241,563000536660975669),(1242,274854729019115366590001463342),(1243,572024229798355023),(1244,69823350833184),(1245,69825498456112),(1247,68723839205405),(1249,292758717542432797),(1250,70126147029208501911461908),(1254,468430988847120391),(1256,468430992873914404),(1258,9076897086833690337467),(1259,32947139744644019507281964),(1260,3837377660034230853670),(1261,122604070346817),(1262,572025879535558743),(1264,572025878327337013),(1266,562985691106377760),(1268,5838733320),(1269,136903425425472),(1270,10133700616),(1271,9335178535360335151292),(1274,67626139820052),(1276,414377898519330836),(1278,69825498677280),(1279,53329065590801),(1281,571992890025566240),(1283,81919790981188),(1286,69827176357953),(1287,563009333223923732),(1289,906210194384828244073138995238),(1290,68725181661213),(1293,16711139452),(1294,1139538264443338916),(1295,382843355278901268),(1296,46732801359908),(1298,69825297104947),(1299,122601385639958),(1300,9999933472),(1303,436900846605959197),(1307,9999482902),(1308,5839044627),(1309,69826371133505),(1313,1139534415614607388),(1325,118761685827731),(1326,1117010915222388856),(1327,69826370846779),(1328,314470321470415540720478142508),(1329,1044958823105200264),(1330,1324083581899038729),(1331,896273507364388902),(1332,1144032512986611838),(1335,8523538517),(1336,572010483352510493),(1339,15100510272),(1340,123707944058944),(1343,69827377684545),(1344,9150233644881339097129),(1345,9335065929974743187604),(1347,8523620432),(1348,69827377872958),(1349,32040223973969267557703684),(1350,69827377684542),(1351,139653010940109),(1353,5111771402567281864138860839272596),(1356,32039670540121858879045636),(1358,2150190453584585897409895756611588),(1360,22542136090629),(1361,53332488708128),(1362,3099395315890183536646),(1363,53332421550148),(1365,572010485097603104),(1366,53332421550112),(1368,5704515603),(1370,67792777977970753722514664202713972768),(1371,52232507088949),(1372,995412629462950021),(1374,307041168527758110209454997532),(1375,207993875794555023565875363844),(1376,14905446628855839596585),(1379,1044953874094424145),(1381,1040450275608494216),(1384,139102651064525),(1385,6308945939),(1386,270245116848013317),(1390,1787975785739788320),(1393,968383331761438748),(1395,563003285440167968),(1397,262462633392378466706752110620),(1399,563003286044188704),(1401,136354073288824),(1404,69827176046639),(1405,6174711875),(1406,69825296998447),(1407,4612172464368527114300),(1409,73752592523266994566897812),(1410,9999482888),(1411,37480722203628425615786028),(1413,1144052852139499615),(1416,121502545199136),(1419,32038895664264827462058000),(1421,32039854998555396720312336),(1423,119688342092277903713206338),(1425,3099395315889445421062),(1426,572025877991931983),(1427,1108007568553975958),(1428,468430992672219143),(1429,3837377666631099293701),(1432,32038858743756181790359570),(1433,563003286044024861),(1434,468430990793400358),(1435,1135025313731870844),(1437,436900846203305999),(1438,1000287590675154024491852832804),(1441,68725651284027),(1442,46731995906053),(1443,486445391383175204),(1446,3837386691975785865248),(1448,1139537160501665897),(1451,486445941273698372),(1452,47832312840211),(1454,4575283464424686755886),(1457,8523702366),(1459,139654956302400),(1460,8523358268),(1463,122060287959175),(1464,69825297129531),(1466,140203236565207),(1468,68723839295520),(1469,138551418142844),(1470,8456732736),(1471,16979329088),(1472,140204711870528),(1473,69827377872990),(1474,140203236540631),(1475,468430992873545735),(1478,562985690569449504),(1480,3837386693622905561120),(1485,468430992672694351),(1487,35738154803217),(1488,1148538315999994054),(1489,3837314625581896466439),(1492,436900846606229533),(1497,122604070322238),(1499,2515276312909971341079932716826660),(1500,69827377766429),(1501,56631157776391),(1502,110016861721360227189096492),(1504,53332488675408),(1506,69826371084375),(1508,53332153073729),(1511,9076770979996407218326),(1515,8523726935),(1516,745559),(1518,563003285842878496),(1520,140203236565158),(1521,5704802357),(1522,2576128491667288936085707345477676),(1524,46733271195701),(1525,9003002018649834406021),(1526,9187469459386929922181),(1527,68725986992195),(1528,29139205857302),(1529,53332018757661),(1531,990910679572783237),(1532,135255434215631),(1533,544991084745760809),(1535,5839020054),(1536,436884902009708561),(1538,1031443076219551892),(1539,8560329705424709935237),(1540,9335178530960543547549),(1541,1062977070777933988),(1543,9076770979996205965462),(1544,1022438075987951764),(1545,9002984002601856114836),(1546,139654956302432),(1549,9076798002144061571207),(1550,53330676531248),(1553,14314894102872073764880),(1556,5839003656),(1558,53332622811168),(1561,1031448024491663508),(1565,69827377520690),(1566,1031445275242807444),(1573,53332488675360),(1575,53330676531260),(1576,1107983376009314367),(1579,6510272579),(1580,170158797597617918186886011465999340421166),(1581,968378385436033174),(1585,69823350874141),(1586,9335178535360133562461),(1587,2662693),(1589,562985691710447648),(1591,88859885128367218314510342),(1593,8302034753247350751265),(1594,563003285440069692),(1596,3557007382),(1599,1842018981268070406),(1601,139103723774005),(1602,1144037465621504206),(1604,572010485164728352),(1605,15369674915),(1610,1144050652847546431),(1611,69825498456124),(1612,69825498677335),(1616,1071984268623061157),(1617,19948751844240868136501252),(1618,1008926177124515936),(1619,262470492037476332790507159556),(1620,122060287959187),(1621,454892702778335252),(1622,2150173130585465956269840052797468),(1623,5839003668),(1631,8523538514),(1635,89618654216292),(1641,2751643665),(1643,46732801130504),(1645,69827377356839),(1646,2150185501824502583400235148558340),(1647,8523358256),(1648,68726724984883),(1649,69827377856604),(1656,15089914069593136472110),(1657,2150190453584401461496005454520324),(1658,15503843494),(1659,563003285440045109),(1660,9999933505),(1661,69827377872961),(1663,17593662578695),(1664,981897982156013608),(1665,563009333223759925),(1668,14905446628856040955950),(1669,1116971880478482441),(1674,140202765942880),(1675,5838905373),(1678,572024227247915055),(1680,722987208043732520057752944644),(1684,9150598491985956544632),(1687,9261310487120478986302),(1688,572013783364026447),(1691,109407715909714),(1693,572013783364001814),(1696,1112516666678870180),(1697,2535563671855448907461402672087084),(1699,262474421489161483201370275844),(1700,139104864895040),(1702,722987208486467894123423760388),(1703,292768063793922065),(1705,307041168638452088749129244700),(1706,307041168638461097597651427356),(1708,53332153114677),(1709,53329065574417),(1710,1103503968993730758),(1714,9335151509363181977757),(1715,139099496185896),(1718,47831507533831),(1719,562979093835259945),(1720,9335151509363718848605),(1721,35736074240020),(1724,15503482966),(1725,756690505009790997),(1728,3689713644246086500356),(1735,2150185501824687082370019671310342),(1736,1139529467276009619),(1740,122105418783588687511167017),(1741,4464598510126361813012),(1742,139102448779348),(1743,32989308690452),(1746,292763115857379348),(1747,1008911878170869847),(1752,69825498636355),(1754,9003002017000365596820),(1756,69825095983126),(1757,1044958823038181538),(1758,1139531116745236676),(1763,9335061429123893952540),(1765,122601385541654),(1766,1459226208289464324),(1767,571992889958408224),(1769,968382232652865668),(1771,8265123246852460290144),(1772,29139809861637),(1773,436900846740561952),(1776,32040260876468462656159764),(1778,1010196854899879905402200621122),(1779,32039928803546090067722260),(1782,118207835963539),(1784,7896071221203576725568),(1787,76774611528019490816663605),(1788,1139533859148005463),(1792,1013431426018992285),(1793,2211045119104011747347490360803356),(1794,1148540514956050595),(1795,2150170653798176453410861072367660),(1796,50583239294995),(1797,50583239565331),(1800,1837514832556367876),(1801,21441953300487),(1802,1824004582758588422),(1807,4612140932571314167849),(1808,3800484196078147936288),(1809,53329870954518)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2755209 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b5a01ec53d11f1 0x11e3448c3d0566 0x1ba40bb8c891261 0x11c276852b104a) (w 0x24b42d0866f0ce6 0x1a24008892f0c22 0x131448385e906fa 0x12ec264800f11f2)) (q (w 0x3264498401180c6 0x342c093404789da 0x241c37a804680a7 0x3c25d88f9098a) (w 0x13b402e80630992 0x23e4262890708ee 0x18c25d84c9001e 0x30441448194808f))) (q (q (w 0x11c1be8689187a 0x2bc21482ce80bb 0x28a461e8c110512 0x12ec47c837d0d12) (w 0x13244838181008e 0x11dc4b28011098a 0xb1c033c063001e 0x18421c889480d3)) (q (w 0x2a34498406b86aa 0x234a03dc3250676 0x19d4334816f00d6 0x1a40e386150b42) (w 0x1a241be85e9008e 0x12ec47c801100ce 0x132400784c5120e 0x79c15f406b80c6)))) (q (q (q (w 0x1ec035801712a2 0x18542d086690cea 0x71c61e8227092a 0x24bc25d88f91126) (w 0x17a402380670e02 0x1a4008868906fa 0x5e00780630992 0xe2c37a89ab1261)) (q (w 0x17422d84430786 0x5c0208037187a 0x241c2f4837d00ce 0x132400788f9098a) (w 0x5e02380630976 0x106030845700a5 0x1324007816b120d 0x24c2029c063098a))) (q (q (w 0x140c644805d8dea 0x1a607a8061904a 0x102030c06111f1 0x18407d88d30672) (w 0x21f406a88f900d2 0x13144838c8b00a6 0x24b44978d410976 0x30442d286150cea)) (q (w 0xdf42f48017133e 0x3c03184c9008e 0x14e17a826e8083 0x4423b804112ca) (w 0x1324007892d125e 0x3542d2860700c6 0x17a400b899f1822 0x19c163804706fa))))) (q (q (q (q (w 0x24a46b6831c801f 0x5e5ec80648023 0x1060f68cf30555 0x17d2023c4c500a9) (w 0x10941a6406181b6 0x196054886880c7 0x1bcc44040679326 0x2a4434899300d3)) (q (w 0x21a203dc87100d7 0x18435480a9141a 0x256034803b10e2 0x18443c85390afd) (w 0x1c7204bc09510e6 0x129c012812500a2 0x30b427883d7021a 0x21ac43c8ad30ae2))) (q (q (w 0xb04434818100c2 0x25c04a887300ce 0x19e0e082b480c3 0x254439853d00c1) (w 0x25e21d827680c3 0x27604a831510e5 0x21d2051cb7910d1 0x9460280b908b2)) (q (w 0x21dc082862f0f86 0x7c44bb8b271836 0x12ec234886b10f2 0x87a053c06110e2) (w 0x1a942b98c2d012e 0x1c5c3b380a70a62 0xd4c12b823b0146 0x2744068181061a)))) (q (q (q (w 0xb0434b886905ea 0x21cc43588791102 0x25e0308871012a 0x13c411f8467081d) (w 0x60468e835309fe 0x1aa417a8957132a 0x28e29a86a4813b 0x21cc04b809d00c9)) (q (w 0x25e43c886b012a 0x1dca053c54311cd 0x181404440af812e 0x21ac43c81791102) (w 0x21cc04b806110e2 0x1860578869012a 0x15d409c84151665 0x22628186cf0d56))) (q (q (w 0x604030880d0576 0x21cc43580af10d2 0x5e2030c6c3012a 0x21fa04bc86b10f2) (w 0x18603080af8dd2 0x21a404a809710e5 0x18603088810152 0x1c1443940959ace)) (q (w 0x18443e80950c96 0x16e02d81d680c3 0x21fa04ac2e71b3d 0x252418d40b18632) (w 0x1b741b0865305ca 0x34e37f88728183 0x2c603280b1012e 0x220437489af10fd)))))) (q (q (q (q (q (w 0x21bc05882c110d2 0x7143dc40eb80c2 0x210c65487c31122 0x2c403440f7897e) (w 0xe3a034c0eb10e6 0x2c617a80e90732 0x2202075c47d0085 0x3ac43740ff8c5a)) (q (w 0x45e434887f00c2 0x1a408b85430581 0x4b62a18068822f 0x45c09686e91101) (w 0x1e044ea8236822f 0x184c680869b0b02 0x170c1d1882d0c2a 0x2512096c69b0b02))) (q (q (w 0x168c1d580431942 0x16042e1812d0b42 0x343f1412d8d36 0x1c24434400d81d2) (w 0x21fc08b88730162 0x21bc096868b0d06 0x3fe07f80b180c2 0x1a407f8ab71511)) (q (w 0x2c4310806110de 0xdac0d08a1e8163 0x3fe07485a10b46 0x21cc05886ff10fd) (w 0x2c62ea8043022e 0xf5a08bc2810699 0x180a096c5490aa2 0x21a2099caf904aa)))) (q (q (q (w 0x3da09cc87f19f6 0xbd41eb868b07da 0x21e417282290576 0x230c43f886910d6) (w 0x15e40af81390c4a 0x21cc25f86ff08a6 0x14c42a185490aa2 0x21a4058887700d2)) (q (w 0xffc34740f78152 0x169c01b83c50792 0xe0423786730cc6 0xd9a09cc82d0bd2) (w 0x20b4238813916de 0x21ca09cc0690a62 0x2e7c43f86f3019e 0xb9418d87eb06a6))) (q (q (w 0x1a2c0e287b90116 0x203406a80e900da 0x11042ec8121024a 0xb04434888100d2) (w 0x2c4030886f01ee 0xe04256838b020a 0x306c4aa8ca90f86 0x1a5c03485310272)) (q (w 0x21f2058c0f71102 0x2c607b80b10daa 0x2204067c5e3015d 0xb04434806110de) (w 0x2c425f887301ee 0x4ee04380ae8273 0x18e4092806f1635 0x1e8c6f380e718fe))))) (q (q (q (q (w 0x15ac09d813d87ae 0x21ac43c85370272 0x21cc0c0888100d2 0x3dc1608869097e) (w 0x4e6058806110de 0x21bc4408415019d 0x3dc160886900c2 0x1a405884bf10e6)) (q (w 0x5c409440b18272 0x1a40038312819f 0x18443780b110e2 0x192c378887281ef) (w 0x2c406880f710fa 0x153c44040d180c2 0x1a4058887101a2 0x2c60e282b480d3))) (q (q (w 0x33e29b8541019d 0x12041f780e71515 0x1be432540d188fe 0x21e429b813c81ef) (w 0x21bc03484ed10d6 0xad2094c41500c2 0x16c40944139940e 0x15c42ba86e910fe)) (q (w 0x220403484ed02e2 0x194030886f012e 0x194035887280cb 0x1304291882280d7) (w 0x114c4ab8dbb0576 0x13b441685e90152 0x21c4032887300d2 0x176204bc6c300d6)))) (q (q (q (w 0x203468084b5020a 0x21fc29285210a22 0x1a4030886f012e 0x194439806b10e2) (w 0x181c6bd8a0e812f 0x17a46dd85a50982 0x32a43e18381038a 0x1564374887f16de)) (q (w 0x21bc41680971102 0x12fc03484ed00c2 0x194439806b10e2 0x203415c867a812f) (w 0x4a6361806110de 0x148428884b51a01 0x4a46b9887f020a 0x20346bd80a910d2))) (q (q (w 0x184437806909da 0x194439806b10e2 0x21fc054873680d7 0x13b4030886f0a4a) (w 0x25c032887300d2 0x1c8463a406580d6 0x1a627d82f51a06 0x15d441f8b9b0e4d)) (q (w 0x21bc4358879108e 0x21d443b857d00c2 0x10f4067406b80ca 0x15c43b806b108e) (w 0x19427d8aef0a62 0x21f40bc88810302 0x21bc054886901ee 0x2bc43c886b00c2))))))) (q (q (q (q (q (q (w 0x21ac43c81791102 0x34c02bc0a910d2 0x1b84114812c80d7 0x2a2412d882b069a) (w 0xcbc0b486a91372 0x21d44358879012f 0x21a4030886f00ca 0x2204035887f0152)) (q (w 0x15e02b88730de6 0x6c2032c0d50569 0x1212035c0e71c2a 0x15c03d40af8d92) (w 0x13ec054869080f7 0x21c406d807b10e6 0x15e030886f00ae 0x8d2030c71d1c21))) (q (q (w 0x152c20f407b9bb2 0x2672054c58d0c46 0x12fc02a4035806a 0x3de161805681a7) (w 0x209a094c4fb141d 0x23f2096c8670496 0x49a001c8ed0006 0x273403d413b80ea)) (q (w 0x50e1658056827b 0x18c1148af91405 0x10f4051879f07ae 0x23f2031c6a90306) (w 0xa1c02b415389ee 0x5960de805682af 0x120b7c25f01b5 0x60e3e287c90ba6)))) (q (q (q (w 0x120c6c53d11bd 0x6a40f241b18ba2 0xaac32b89428377 0xe9a0decd530efe) (w 0x108444341bf8c62 0x1b9412b88568387 0x4841a9804d069a 0x76e07082f3024e)) (q (w 0x1de20f2c0e30c39 0x5c40b641e7898a 0x18240d5877482db 0x4140e88c5a8403) (w 0x2c607c80b08413 0x82e2a9855707d5 0x83e62d86f30681 0x1f6a113c6ff10c1))) (q (q (w 0x1efc2ac8097812e 0x1bcc04b422986b2 0x1c2441a86ff0faa 0x1f243e283590f7e) (w 0x168a04bc3630076 0x338c4d986070e56 0xcbc28580b2846b 0x57c02a84670fd2)) (q (w 0x141c28285790042 0x1c2441a823509da 0x1f5410586f30fb6 0x25c39c83790bd2) (w 0x12fc22987df0f92 0xd641b48d790076 0x25e24d83630eda 0x20d404b8a7f0fb9))))) (q (q (q (q (w 0x1f6c11383630e12 0x1f6a04bc3630de6 0x1be437787d5051a 0x1f841b182c9106a) (w 0x11ca105c7c9012e 0x1ac1d9422790b6 0x6045a688bf160e 0x90c2be82cd106a)) (q (w 0x2d34583406b80ae 0x12140a384fb02be 0xe3c08180e905ca 0x84121822700d6) (w 0x2fcc55389d116ae 0x35e43ef80bb0afa 0xd8c1b583590f7e 0x102420283ed0f8a))) (q (q (w 0x1f8410588d30712 0x5ba035c7c9012e 0x1f2404b87e106d6 0x2dc438b406b80d6) (w 0x183c58387c70a6a 0xfcc1fd85748207 0x6045c88b4d0206 0xd643df8701106a)) (q (w 0x1dd44e882430afa 0xd8c430836b0fbe 0x25c3f087db0f8a 0x21843ee806b0d6a) (w 0x40e1b18d7906c6 0x40c2e5884516a1 0x2ea081c36310c2 0xd8a0a3c5cb108a)))) (q (q (q (w 0x5f4352415f9af2 0x9dc3b487770417 0x6045c886bd06a6 0x1a5c70284ac846b) (w 0x9a403183af10ca 0x1af45a68353046a 0x12ec16388350302 0x15c303860906ee)) (q (w 0x27441138b570486 0x51c0af87df0afa 0xdac1ac87bf0206 0x1f1404b87e106c6) (w 0x18e03587dd08d2 0xdac165822700ad 0x1f7c3e280970fc2 0xd8c031885d011a))) (q (q (w 0x1c64051897880c7 0x1f52051c6a90a76 0x18c3df80ad0c6e 0x40e04b87e100d6) (w 0x2343ef885b06dd 0xd8c1b5810310ba 0xb1c02b41038f8a 0x2442113c10302bf)) (q (w 0x8d60cd819d020a 0x49403685f30421 0x18240518865046a 0xc94134823f04ae) (w 0x1af4392820715fe 0x1f5411388350302 0xdac1ac87bf015a 0x1f141b1819b0eda)))))) (q (q (q (q (q (w 0x18c04b87e100d6 0x50a035c10300ae 0x1ac42e80a38206 0x1bbc42e406b86c6) (w 0x172c43286ad0176 0x8461c380568207 0x28c46980bb0ba6 0x18c03585cb0206)) (q (w 0x25c3f083630f8a 0x1214074868a80c7 0x1214172806480d7 0x1212032c4fb18ea) (w 0x67427d806501d2 0x18c39c886080cb 0x1ac03240a386c6 0xdac3e480a309f6))) (q (q (w 0x18c04b87e10eda 0x1a7c628406b86c6 0xd8c645806a812f 0x1bfc3f0406380c6) (w 0x1c040bc87ce80d7 0x28e3ea83590f7e 0x15a05dc6e90fa9 0x28c03541038be6)) (q (w 0x1ae05d87db0faa 0x1b6a051c0db0d8d 0x7c15b40bb81b6 0x89e41d85e4833b) (w 0x4c211ac49f0dd9 0x1a342f641318466 0x61e29181868473 0x11a11fc451092d)))) (q (q (q (w 0x2bbc06d40478a3e 0x93e2fb89d68497 0x65a12ac683066d 0x334065419780c6) (w 0x33609f80da8197 0x1df209fc5f91369 0xd6c16c425f8bee 0x9be645828484cf)) (q (w 0x44a099c25b0265 0x91418341138bd2 0xa0625c80da84f7 0x2a2141c6a91a39) (w 0x216406d40a9871a 0xa60738028850b 0xc12073c57d117d 0x17ac02b421b8436))) (q (q (w 0xa262ed8056850f 0x15a146c5e100ad 0x1f402b40838106 0x7860f0805680fb) (w 0x15a0efc1df00ad 0x7a40e540578102 0x71e0f481c68103 0x2120e5c1e90399)) (q (w 0x7a4167408583d2 0x7a60c08988839b 0x1f3a14ec0e30589 0x13c455142a18ee6) (w 0x5ce25f81728563 0x59634581650b4d 0xace2618643077d 0x1c542d3824d038d))))) (q (q (q (q (w 0x77c2e341c78cfa 0x174406787ce849b 0x5943b985b115de 0x1f6c48287df0ea2) (w 0x32940a584fb02d6 0x1efc00781730f92 0x1ac031836906b2 0xf841f383db06ca)) (q (w 0xacc38a40cf8bd2 0xd942f488d306d2 0x2672067c0cf00c6 0x27b425942b3960a) (w 0x2b9c3e482b30cba 0x1ac1b3836500c6 0xd9c4f684b68567 0x2bbc298869f06ca))) (q (q (w 0xefc03684bb0f92 0x1ac2ba84390786 0xf841f38173194a 0x18c1b2810307b6) (w 0x40c0418784856f 0x1b421c82b28573 0x1f2425d83c5077e 0x1fa40bf82b709f6)) (q (w 0x40c0b98ca50572 0xf6c1b2806b00c6 0x169a0bfc3e107ce 0x1f72159c2870d12) (w 0x3c0e5817f0c6e 0x1ac3f081990f7e 0x174c00787c48397 0x5961438164856f)))) (q (q (q (w 0xae64828ce30fb5 0x2022126c69d0499 0x1f3c16488d3001a 0x1ac0d482ad05ea) (w 0x1c243f042bb81d2 0x1f3c03587bf0ea2 0x71e2f381c68583 0xb04161c3430399)) (q (w 0x18c15d87c5038e 0xf3c2d241c786d2 0x33c2ea8199198e 0x1f7c031806b0b0a) (w 0x174c00687f28577 0x3a403582c58352 0x71c3ef808d11a6 0xaec17a82c0858f))) (q (q (w 0x1ac0e382c70f8a 0x271438487ce838f 0x181c50784fb0fc2 0x6642d2806b01d2) (w 0x71c1438063019e 0x126c0a3817e8577 0x1ab41b285c2828f 0xb063ed83690c5a)) (q (w 0x342c880af071d 0xa8c101400d81d2 0x1bcc3ed86a919c6 0x16542c981290fc2) (w 0x1ac0a3856f001a 0xaec3e281c701d2 0x234c0e38142815f 0x255c03540af815e)))))))) (q (q (q (q (q (q (q (w 0x1f6c38387cf05ea 0x544276806b0dde 0x71e05787c900c6 0x1e3c03b87af048d) (w 0x24fc4e68373154a 0x15c429881f10fbe 0x86c0d486090d92 0x3c25d87c5060a)) (q (w 0x2bc3e482b71bb2 0xa8e0e388d300d6 0xade3e7816b02be 0x329a15dc28d0581) (w 0x363c02580d909fe 0x15f40738b4d035e 0x95c10582bb0fbe 0x1f140a38353189e))) (q (q (w 0x1f6c34b81cb0566 0x60417a82a3013a 0x1efc1ac8569056e 0x1f24035836900c6) (w 0x2760e388d3015e 0x1f2404e803b0fc1 0x13b4351409d815e 0x404010849101c2)) (q (w 0x1c243e7806300d6 0x147c67c8490815f 0x18c38487cf015e 0x2be262809d0fba) (w 0xa9c46786591745 0x1ac3df8636828f 0x2bc3f0809d0fba 0x2b041b88272815f)))) (q (q (q (w 0x21b406c871b0e26 0x446b68dd90f9a 0x13fc3b741af85ea 0x1c743b4827304ee) (w 0x39406c84cf0e26 0x60417a820b1b1e 0xaea0e5c30d04ae 0x35643f042738d2a)) (q (w 0x1f2404e87dd000e 0x1c143f0409d815e 0x234c16487cf19ee 0x1ac05787c9013a) (w 0x2741b788d2813b 0xa8e0b487ce815f 0x66c1168233041d 0x1c2404e829906ca))) (q (q (w 0x17a411487c48337 0x4140cd8173095e 0x1c243e487cf024a 0x1ac031803b097e) (w 0x66e04e80f682e7 0x26fc0108e0100a9 0x7bc38487cf0452 0x1f143f4857d0b72)) (q (w 0x172c08185e900ee 0xf241c58365072e 0x12fc1e087c90fbe 0x18c01d829508a6) (w 0x860b9806d00d6 0x84151809d0ee5 0x10540be804a8043 0x11cc07b40558aea))))) (q (q (q (q (w 0x1f2424d86bd019e 0x27403580210fc2 0x1f6c4ad86a70d9e 0x1ac0cb836913fa) (w 0x1f24234809d0d1a 0xa8401087e102d6 0x67c0944173813a 0x66403285a90c0e)) (q (w 0x3dc239868b019e 0x126c04e836900c6 0x5cc01087e100d6 0x1f7c1b282b88043) (w 0x16842e881990c0e 0x18c34581650b4e 0x142e5809d06d2 0x2bc00387e109f6))) (q (q (w 0x19603580210fba 0x1f7c14282730fb5 0x1943e281830b9a 0x11dc00280070fc2) (w 0x19601087dd015e 0x1efc37986370fc1 0x1f6c01087dd00d6 0x118c5698760819f)) (q (w 0x2a4100879f17ca 0x8943b186a90afa 0x1b4284895282cb 0x131426b8a6306ca) (w 0x177c03287c900c6 0x14ec110809a80c7 0x1a745fc80630fc2 0x1d943ec81650fbe)))) (q (q (q (w 0x5a46e784670186 0x1efc1ac87730f9e 0x843ee809d06d2 0x1ac354819b015e) (w 0x1f22031c7c5019e 0x18e0318065001e 0x173c035c8bb0279 0x50c00789150352)) (q (w 0x22c4377893306de 0x126c16d892711aa 0x23448f89a902d6 0x9c15540cf8592) (w 0x246a0b2c0e50246 0xfdc1ba41738cb2 0x25ca0c1c48302fb 0x5e4484419788a6))) (q (q (w 0x23540af88b1032e 0xe9c3168933124e 0x5b4093419985b6 0x3dc25f88b112ce) (w 0x20c0108a5b02be 0xe740cc806d00ae 0x335a010c8eb05b6 0xad20b6c3f5009e)) (q (w 0x2b540ed41998d1a 0x5d40cdc0e105e6 0x67e46a892702eb 0x76e70a8e090e35) (w 0x7be25b83ad0961 0x2602107c4fb1a05 0x14ac25d897b04da 0x2b411a422588d2)))))) (q (q (q (q (q (w 0x6ca114c49b1906 0xa4446382a9005a 0xb63a3875b05da 0x3ee07d80f500c5) (w 0x1862e9825900c1 0x16602880590245 0x1f8426f80c70921 0x110c03e8057194a)) (q (w 0x31e1df83c50896 0x1f82116cba11949 0x37b2119c897026a 0x13942738679091a) (w 0x2f3c2c1829f0d1e 0x374c22281ef0fc2 0x1a7c424837f06ee 0x2fda0f7c46904da))) (q (q (w 0x78c65242599572 0x78e34680fd132e 0x9645d0851709b5 0xbd41824273930a) (w 0x237a150c5d3052b 0xa8e06a80e9061e 0xc041798b811211 0xe840f089828567)) (q (w 0xa341ce827e83c3 0x25640fa83c084ff 0x2e846528ad106ee 0x1bf215bc98508d2) (w 0xa6c549839d0b06 0x108c44d800f1002 0x1fec15b839f1132 0x11a434b88490d1a)))) (q (q (q (w 0x375c06342b7930a 0x1a5c5d08bcf095a 0x31e081898508d2 0x26141bb83b10459) (w 0x3c4be88fe845b 0x2f3a159c0e10566 0x17e119839f00be 0xae634b822d0566)) (q (w 0x206c15c82b3056d 0xae65f589508567 0x1a5c15b822d00bd 0x8b60f7823280bf) (w 0x8ce1bc85e91345 0x11a4136800f0459 0xade1c2820c845b 0x276201ac0390069))) (q (q (w 0xbb46cf40398ba6 0x129420d84a28577 0xa9e59a82a68583 0x174447f80431201) (w 0xfec12742c78ba6 0x77c14485268597 0xb3632786cc8513 0x258c5c187891c0d)) (q (w 0x1aa42be8a610dbe 0x182c0d68594859f 0xc06218890a85b3 0x782183c00f0e61) (w 0x24520f0c1030c5a 0x32aa187c8eb001e 0x24f2189cb5d0522 0x1c0c4504319801e))))) (q (q (q (q (w 0x6c00a80628643 0x156c2aa8015803e 0x7e6f888a08037 0x135219ac0550ae1) (w 0xabc19a433789a6 0x121219ac8b510ce 0x3a43f18129101e 0x67c413412989f6)) (q (w 0xce60148638833f 0x18e4651882f0ebd 0xcee0148ab10216 0x45449b81271b4a) (w 0x2f8c24d85bd01d2 0x1b645be433d82d2 0x4a400688a68683 0x3a41a084fb141e))) (q (q (w 0x1532094c103067a 0xe3c156800d0486 0x345417a805301de 0x3609488a511b6) (w 0x369408a8be30675 0x3a4093812101d2 0x6ca19dc1690253 0x90c2c8837518ce)) (q (w 0x3bc156898d0a0a 0x3a417a89b300a6 0x36379800c8487 0x484013810b00f1) (w 0xa9a03cc127055a 0x4940d98a6500a2 0x39438d863908b2 0x1d243aa807901b2)))) (q (q (q (w 0xc9c4c387630e46 0x9c31c405184ae 0xaec15681210ebe 0x33fc3894027824e) (w 0x3944c380510bfe 0x8ec12b802701b2 0x23ac17a830d13ca 0x23940c088b50dd2)) (q (w 0x93c02940279142 0x6cc36040518576 0x2de44c3824f0e92 0x10f402880e50476) (w 0x95c016876904ee 0x60411d8207069a 0x1ba4475802d85ea 0x9c2e688df11ca))) (q (q (w 0x3447188a111be 0x1ba416d400d8de6 0x144778cf7004f 0x23c423e802680a7) (w 0x92c27d805480f3 0x5c45f1807901b6 0x1e617a802680ab 0x15603c810300a9)) (q (w 0x1e644482431211 0x243202ac5cd00a9 0x8d448f806908fa 0x40c029807900aa) (w 0x23d419d4053801a 0x14e0068053000e 0xbc54580871781 0x3340b78093126a))))))) (q (q (q (q (q (q (w 0xb6c27d845d1156 0xaf445188a50b9a 0x14c45481cf003e 0x22a017c00d0d42) (w 0x5ec19a40538702 0x5a02ac8a1102e 0x238c5e482e107e2 0x1a646f88dd11ca)) (q (w 0x21e1a68b9f130d 0x1a1c12b843b1845 0x27945bc834d043e 0x2f2461686a50476) (w 0x22d4472818d02e2 0x1ba447582f511be 0xbc37988a111ba 0xe4c637400d801a))) (q (q (w 0x3da017c57d01ce 0x19d409c400d801a 0x1a2c2d285a306d6 0x4c00c80648117) (w 0x13fc0254065803a 0x15602a88ea8097 0x5e0b58c2d002d 0x2102006c15f0019)) (q (w 0x77c1d3406580ca 0x1e2049c00d0c5a 0x1e6049802719ee 0x1e44528d591145) (w 0x3dc37a86f30126 0x2940878dca80f3 0xd3411d83250396 0x60447589e505ea)))) (q (q (q (w 0x171464188e10716 0x77c4508be10b92 0x22d447286950dea 0x34146862d11be) (w 0x1bcc03c809311ba 0x36641a6400d81ee 0x5a42cf407986a2 0xaac3f684848127)) (q (w 0x1c4c26e875e819b 0x1e209ccbe31c16 0x1c4c38d8da5130e 0x49c083810b00ea) (w 0x19a083c16b0242 0x14a033c68b062e 0x1c4a029c1c500fe 0x3640ff807f80e2))) (q (q (w 0x376460e8107130e 0x5be10382f10302 0x120c65584f906e9 0x3742308e0b0526) (w 0xdd424140018002 0x342e9821c81bb 0x34545f1816e831b 0x1ba448f416f801a)) (q (w 0x17440c6802716ea 0x36c2de816f031b 0x13f457d416f801a 0xd4c0498abd117a) (w 0x2c459b41cb82d2 0x209c34b8299057e 0x2c634586e905b6 0x74405884731a29))))) (q (q (q (q (w 0x72c4e1824103ee 0x36c2de835305ca 0x6340b78169001a 0xc9400683270656) (w 0x2dd447f416f8682 0x26bc15886b8831b 0xbe43b18bef0b62 0xb842de817106a6)) (q (w 0x5bc27d83270656 0xd4c17c80928397 0x5a448188bd03ff 0x72e0b7800d0396) (w 0x8d637a8b75114d 0x2bbc2d882b10d7d 0x345f7816b15ba 0xa9e24d82438b7a))) (q (q (w 0x27640fe825d03b1 0xa9c0b741d98352 0x24ec0a6824a82df 0x72c0b784f70a7a) (w 0x93a0b7c1cb0862 0x2ef463a41cb87f2 0x1414127425d89f6 0x5ba15ec6cf0d9a)) (q (w 0x1c24458416f8de6 0xb860b78560857f 0xb841a082a71149 0x1412143178dea) (w 0x23ba19ac4310487 0x5bc18b84f7183a 0x8720b7c6f3000a 0xc5e00685d316ea)))) (q (q (q (w 0x22a43b987510681 0x126c18085bd046a 0x342e985d10db2 0x22a46ac8772846b) (w 0x13dc00685d11202 0x8c4453433b846a 0x342e986f5114a 0xcec11a84f708ba)) (q (w 0x1bcc0b782e10463 0x16f41a3877082df 0x257211acbe304e2 0x8d40b8834d05ce) (w 0x2f8c00285bd1a2a 0x340b7826b04e2 0x31d45a181ca846b 0x72e17a84fb041e))) (q (q (w 0x236c4d9850500a1 0x9c413585850396 0x146006816f046a 0x72e46a82710ee1) (w 0x56e2a08b3b02b5 0x16dc2ba865501a1 0x56c3d1862b09f2 0xba416b80b103a2)) (q (w 0x2ab456e87d30ebe 0x313c17285850db2 0x247c46a81690396 0x9ac00285bd0dd2) (w 0x3454028816f04e2 0x4b404540b1801a 0x201412985e9011e 0x185437481c105ca)))))) (q (q (q (q (q (w 0xc940b4833f069a 0x9a40328d150162 0x144006816f04ea 0xd242d8824680a3) (w 0x1c5c3d887c704ba 0x2c627d8b430ec6 0x22f4068cb7912b9 0x9ac13880b1025b)) (q (w 0x5bc00682750b0a 0x142de805102d2 0x144153834080a3 0x2eda028c0510862) (w 0x20e432b829106da 0x1e7a0e5c1a907be 0x2ab4095815b156a 0x5c4000c0010e82))) (q (q (w 0xb9c1a28be30816 0x72c67887931a12 0x16f40b7800d04d6 0x3454239821d000a) (w 0x83e0288005001a 0x34210ec00506f5 0x3445e827104d6 0x83c10e816902de)) (q (w 0x14400285bd001a 0x14419a834080a3 0x2c42c2837a80a3 0x9d41358271004e) (w 0x16f402884f711de 0x1460b7800d000a 0x9c437480b1123d 0x240448c827504d6)))) (q (q (q (w 0x1442e885d30676 0x2c2028c16f001a 0x13ec39f827504d6 0x9c5ba80508163) (w 0xd145f1800081a3 0x1e4467882e70692 0x1ba448a81cb1a12 0x142de80d10816)) (q (w 0x11cc0b7800d04d6 0x34540688005001a 0x34612180018682 0x9c413589030259) (w 0x34000816f02d2 0x606886d90602 0x40288317004d 0x172c0758050804f))) (q (q (w 0x2c2068c0270002 0x42e980d1121e 0x8c4013800d02de 0xc8c16340278002) (w 0x1bd40c688a511de 0x42e981f3004e 0x1bcc0b7800d00a2 0x9e06a80668003)) (q (w 0x17fc4c3807f0249 0x1a840e6405181b2 0x17fa033c00d0686 0x1fe093812100ea) (w 0x7dc03181d10b5d 0x3c40da81c50172 0xd4c172872f056a 0x3542c282990d16))))) (q (q (q (q (w 0x93c1668b4c8163 0xf2c02540b992ea 0x1fc05883450172 0x161434387350e8a) (w 0xac4193849b08e6 0x22d4472832b0302 0x2e341a18055026e 0x437488eb0302)) (q (w 0x1d431c404b801a 0x27a03fc1270242 0x56405e81550a82 0x9204fc0f10c72) (w 0x273404f815d0412 0x1fc06a82b50342 0xa6424d84730d16 0xb943af87330e76))) (q (q (w 0x313c635826b1582 0x19c025835110f6 0x15409b88b511ca 0x23ac0c08b8d0686) (w 0x12e00680010dd2 0xa643af802700fd 0xc34635826b08e6 0x12c192833f0ac2)) (q (w 0x23ac02a8181171a 0x22d447280650dd2 0x126c47188df0686 0x142013c00d0002) (w 0x9ac0d7404b9bb2 0x4013806880a3 0xc940528b84804f 0x23ac17a862d069a)))) (q (q (q (w 0x5c400080270dd2 0x23740c5800111be 0x400688df004e 0x1960d4814680ab) (w 0x23ac033c8e50c6d 0x15400088df0dd2 0x193430381ba80ab 0x9a45ba85df11c2)) (q (w 0x5c400a835308a2 0x9c316855f0aba 0x237c17a8c010fea 0xe92034c001001a) (w 0x1943e384130b82 0x15cc5bc868712ea 0x9ac17a820b185a 0x239411d834d06a6))) (q (q (w 0x3417a8531116a 0x1a446e81710002 0x15446f86e911d6 0x62c00640558002) (w 0x15400088df00ce 0x401386e911d6 0x8ec02840278de6 0xbd4028c181040e)) (q (w 0x239402186e911d6 0x23845ba88dd116a 0x9c2e888e30ba6 0x1bcc46f8001001a) (w 0x1bd4450400d8002 0x2282000c001001a 0xbec044400d8e12 0x4c00c8062804f))))))))) (q (q (q (q (q (q (q (q (w 0x388c4134013803a 0x760bd80268033 0x1a3a013ccad18b1 0x964139842312fe) (w 0x15600989850976 0x226414d86fd1525 0x160c211889b00aa 0x3c44b8c1b095a)) (q (w 0x1ba423486970976 0x22c2033c0130d1a 0x97c1f4406982be 0x64484407f842e) (w 0x13b451b84908033 0x22621c80010aea 0x22f4452819b1035 0x115c0b3815f0112))) (q (q (w 0x1541bf80570792 0x12b46548105013a 0x40c25d8b271836 0x16f400084690d2e) (w 0x401d80f70936 0x41c138804a8113 0xbd40c08207189e 0x207415088108097)) (q (w 0x6437a809d862a 0x2c9c256810500aa 0x11a434b84bb001e 0x6600086e90112) (w 0x23fc37a82a11149 0x242425d800f013f 0x22400086e90032 0x40f880668033)))) (q (q (q (w 0x66000803b0032 0x49406c810b02c5 0x15b2033c16b024e 0x77c2e44089873a) (w 0x1b408183c8814b 0x10e424880d5024e 0x14c42b8857309da 0x157400a83770976)) (q (w 0x2c600080190abe 0x15404e819f1161 0x35409081050966 0x15c427681930922) (w 0x12ec29884690d2e 0x54058837715a2 0x400c855f0aba 0x20747108b1a813b))) (q (q (w 0x13c4409882115c6 0x12cc02a8341062a 0x3540908d5b020a 0x15cc27681930922) (w 0x14c423486970ae2 0x2c404e834307da 0x157400a83770976 0x27600080190abe)) (q (w 0x7d421180a100c5 0x304c4ac813501fa 0x12ec44b8ad106ee 0x1a5c0b5809d0d1a) (w 0x542ac800108d2 0x4c00c855f0aba 0x1b4041863c813b 0x40c06389a500aa))))) (q (q (q (q (w 0x542ac809d0976 0x400c855f0aba 0x64c29482b280ab 0x242425d809f0976) (w 0x157400a800115a2 0x642ac809d0abe 0x78c02f405580aa 0x157c04e84bb00aa)) (q (w 0x6600080190ab2 0x228202ac8e502f1 0x1ac45f4405f82be 0x126c2de81788107) (w 0x15645a8054813b 0x25e14780971449 0x27e53080df12e9 0x93a050c52d0029))) (q (q (w 0xaaa058cd6f07be 0x2a2a05cc2a91aaa 0x14fc17140bd8062 0x14fc31186e2818f) (w 0xab41f280bc81a3 0x1ba464a40bd931a 0x33c405e40eb8286 0x13e4277885312ea)) (q (w 0x9dc4dd40bd812a 0x1d6c3b4831f0876 0x2f429f834d05e2 0x1ba449888d11246) (w 0x5c407480eb012a 0x87c4dd40bd8286 0x13e42778543063e 0x1ba449888d11246)))) (q (q (q (w 0x2f406380e9012a 0x50c374893101d6 0x31e12d8886817b 0x50c05e822511d1) (w 0x1ba45388930817b 0x2f60a180bd104a 0x32e00a85830195 0x4046078ad10326)) (q (w 0x227a075c46912a2 0x252c1398981132e 0x4c23484bb08f2 0x23a4276893101e3) (w 0x24bc281882509f6 0x2f44978205017a 0x9b403140bd8286 0x11a4102882901ea))) (q (q (w 0x11a40198bed0dde 0x1bbc47641078986 0x13b42818107040a 0x41e05e82c309f6) (w 0x42e28687b512c1 0xf2c37180c71375 0x31c51d412d865e 0x41c23d40c79376)) (q (w 0x42c1e980c6826b 0x325c17882e7025a 0x41c09a89310a86 0x31e05e84771246) (w 0xcbc068898b1109 0x4d449885430302 0x11dc08388d11246 0xae43b540c7818e)))))) (q (q (q (q (q (w 0x1a1423480ab0976 0x12a424740d1826e 0x247400784bb1226 0x11a434280c701a2) (w 0x41c49780bd09da 0x175430880fe818f 0x151409340d18b02 0x3a40c089410906)) (q (w 0x20dc4018457065e 0x24c42ef839d065e 0x24c42a1891d0dd2 0x24bc06388e90dd2) (w 0x28ea085c0bd020e 0x325c17882e714c2 0x23443748931025b 0x13e42778107125e))) (q (q (w 0x31e08580c711d2 0x23408386f9123d 0x12a40a8410b818e 0x1be4187413591d6) (w 0x51c37c8134828f 0x31c08380bd09da 0x13bc09640bd8216 0x286c37c88d509f2)) (q (w 0x41c063810b017a 0x31e37f8900817b 0x22b438286ef1215 0x41e05e86f91352) (w 0x303c0c983770195 0x2fb433f89510202 0x11a40a884bd0066 0x24ba019c693011a)))) (q (q (q (w 0x1bfc48340cb915a 0x41c0658107017a 0x32c37989308197 0x2f608380bd120e) (w 0xcc23a826d038d 0x11a42768bed0cfe 0x22c2019c0bd13d6 0xcc16488a509f6)) (q (w 0xce26180bd0df2 0x123c5f5844501d5 0x1a1423484bb0156 0x22ba065c0130d3e) (w 0xcc6a440eb82be 0x12ec5fb4101817a 0x13ec3fe88e8820f 0x42e4978503104a))) (q (q (w 0x23a40858a5d164d 0x24bc483869f09f6 0x1a3a085c0330202 0x2604211812d825e) (w 0x297425d84b304da 0x1a7c0858a8f020e 0x11a4281882509da 0x24bc36c84fb11d2)) (q (w 0x4c01989070202 0x140c0788824820f 0x13ec47481071262 0x13b44838101125e) (w 0x1c2445740338066 0x1c1401980bd0203 0x139c44f40338066 0x5205ecc0f0962))))) (q (q (q (q (w 0x1d7a083c5290a2e 0x52085c2ed05fe 0x3c44c282730a52 0x262078c0130976) (w 0x11a41ec8a8f04b2 0xf8c1cb84cc8133 0x4be12c805706fe 0x9f209ac033076d)) (q (w 0x4140368b27134a 0x29c44988d73024e 0x38445781810976 0x17ec47441478d3e) (w 0x22bc1798033028e 0x4b20a3c10301c2 0x18c25980f50996 0x4bc34f826d14ba))) (q (q (w 0x51c41284690976 0x27f449840f58026 0x4b667b892f0dd2 0x60401980f511d2) (w 0x3d60af8907115e 0x1a7c0658c0f09b1 0x51e25d8469020a 0x1a3c60783b914b9)) (q (w 0x1a7c065851509b2 0x47c03b880308ae 0x5dc23480f5028e 0x2b4425d80e1120e) (w 0x3841288013104a 0x2ba0a3c907104a 0x321412c89811bda 0x1a7c5938c0f017a)))) (q (q (q (w 0x11a425d826d0132 0xf04036811e8133 0x9641bf83970886 0x5ac04c810514ba) (w 0x51c48384bb01e2 0x231c54e81f8815f 0x1b448e857d05b2 0xefc26680890b96)) (q (w 0xdfc1f183970886 0x6a404c8a5d04b2 0x3c41128913125e 0x2344491800f0976) (w 0x51c05780d901ca 0x1ba4498408981ea 0x19644b7854c8133 0x3a424084850d96))) (q (q (w 0x172057c0e913ea 0x241c01988af076e 0x1740c0812c80bb 0x241c019808911d2) (w 0x12d40e4801480bb 0x4c11b4089897e 0x3c60098310817b 0x36ea07ac0130ccd)) (q (w 0x4c222411f8026 0x51e0098814825b 0x208a064c0130191 0x4c21141518026) (w 0x566009827e82ab 0x172009c01302fd 0x1bfc02e415d8202 0x58c4f0892e82c7))))))) (q (q (q (q (q (q (w 0x57401986f31262 0x4cc0fd405d80ba 0xb2402e415d83a6 0x58c09a88b282c7) (w 0x4d438288a4826b 0x15c209ac05d0592 0x37da0b1c1811616 0x15920b1c16319ee)) (q (w 0x303c23a829f0dfa 0x127459b80630322 0x1a4c4998a71104e 0x130c136867f0ad2) (w 0x387c48b416788d2 0x160c0b382f5040a 0x50c37c808d001e 0x242a0b1c6f902c6))) (q (q (w 0x26a417a803b12ae 0x26cc46f41678df2 0x58c4d481670e0a 0x17437c8033026a) (w 0x1262019c05d0dde 0x4c405e405d8cbe 0x34ec4a683d68263 0x4437a8bdd1262)) (q (w 0x234448e8701125e 0x5ac08688af1246 0x3ac01988f90a7a 0x19343188130826b) (w 0x2dc44f808f081a 0xa2c0c2823f0822 0x1b440183d708ae 0x25340928cd30022)))) (q (q (q (w 0x2f744748825001e 0x1bd449882811772 0x4d464185df125e 0x23440b5853d01d6) (w 0x23e408688af1246 0x1c24483408f8066 0x482047c8af011e 0x380c36640b78302)) (q (w 0x23e2075c6a912ae 0x241a098c0330a9e 0xcc01e41358de6 0xf60988931026a) (w 0x1c6c3af83fd1a9d 0x23a098c0730e26 0x58e01988f9195e 0x4c2048c6130121))) (q (q (w 0x173c09e413180de 0x4f60c080d90352 0xb9c0988bbb1945 0x43464b812505e2) (w 0x2344641891d027a 0x364072803d1246 0x3a4474800f1226 0xcc47c893102c6)) (q (w 0x24ba092c08f0302 0x24c4092813194fe 0x49601988f9011e 0x49448386ff0261) (w 0x23c01988f91262 0x3042098c6e9024b 0x161c2e286731606 0x1a6431681df0e96))))) (q (q (q (q (w 0x25346a3413d8206 0x248c1c580a5123a 0x39408184a70d4a 0x60401e812501b2) (w 0x4c4497810d02c6 0x29601988f9011e 0x13fc0088ddb07ad 0x60435280a50ae2)) (q (w 0xcc47c892311a2 0x23c098892f007a 0x92a01ec125026a 0x23ea047c1710a7a) (w 0x22142b840a58df2 0x15c03e8062824b 0x58e18488ee8263 0x81401e80331335))) (q (q (w 0x59e019803d014a 0x23f20a1c1430079 0xcc01e81670dde 0x59c38288ee82cf) (w 0x29fc0b3c033007a 0x3646a384a682df 0x13fc35280b701ca 0x245a05bc53b1912)) (q (w 0x29fc48f4171801e 0x23416488a90df2 0x1ea0bdc167007a 0x21b2087c109021e) (w 0x1b44f4417f8506 0x165c1b582b7084e 0x259433f808d0066 0x173c0d485f108ee)))) (q (q (q (w 0x3c453857d0286 0x59c01e82c902f6 0xb2438288a502d6 0x43c05b4185807a) (w 0x1be401e40b78302 0xf405b80cf021f 0x6140b3817b0286 0x59c29d8db116c6)) (q (w 0x26a40b78184816f 0x2de01e80b7021e 0xcc45084c701b5 0xf41648167016e) (w 0x22d4472807a819f 0x2dc1258d6d16b2 0x50c29d80cf0302 0x29bc45040cf82ce))) (q (q (w 0x2dc0b3803d0592 0x5be53f80da821f 0x237c37d8a7f05b5 0x2dc01e81670066) (w 0x59c0b7810f019e 0x1bbc4594033821e 0x2de019803d0592 0x23604686ef1241)) (q (w 0x1be42e782951265 0x50c47681710992 0x2dc01e8033011a 0x59c394803d0dde) (w 0x127c48f4033816e 0x209c0568818807b 0x2de5f188b4811b 0x16da067c32111d5)))))) (q (q (q (q (q (w 0x24ca02dc5b500b6 0x43e24d87e7015a 0x53a0a1cce10551 0x4443e5414d829a) (w 0x53e1f4837107f6 0x536093814d0245 0x23ca0b3cd9100c5 0x3420b7c9210032)) (q (w 0x6447d40d18d06 0x84401e41719266 0x4fa0bdc0330936 0x24e4278858d04c2) (w 0xedc54381b91706 0x1b1209fc6a90a86 0x182c10141858f42 0x2c7c04d418b85fe))) (q (q (w 0x81444e418d8fa6 0x240a0c8c13f02be 0x22f20c9c5f913ba 0x64451419b9b62) (w 0x6e60af81af9166 0x71e47780191215 0x1fa0e5c15f1149 0xfa426e84f1030a)) (q (w 0x2a2203fc291118e 0x2da20c2c6250666 0x6449541e385e2 0x6446c41f391ea) (w 0x37e448441f59172 0xbfc428814283f7 0x82621f877e8287 0xe2105c2df00c5)))) (q (q (q (w 0x1aa40198af919b6 0x23fc3818914841f 0x31e063891e8423 0x49a06fc54301bd) (w 0x3845f88217809a 0x85e10b8120843b 0x4c2055c52b0155 0x8bc25683c708e2)) (q (w 0xa3434d84bf08a6 0x64478421f873a 0x5a43dd4225922e 0x247c38088a8845f) (w 0x8d638088a28463 0x48411bc4ed1115 0x1dac082816b076e 0x1a402f8231046a))) (q (q (w 0x382c0188d8080bf 0x2fcc10e89f90aea 0x3a40bb829d09fa 0x49c19c875e8063) (w 0x3a40b580a70242 0x189c01486b282ef 0x2ac406f8127042e 0x3a40bb816b076e)) (q (w 0x29dc0e5405f80be 0x17e01981b900be 0x2820bbc2370ae1 0x1984050c9ef0a32) (w 0x93428983a71a5e 0xb9437f881b03be 0xe741468b69065e 0x77c03e8020843b))))) (q (q (q (q (w 0x874484803b032e 0x23ba010c28d02ea 0x8447d807d8dfe 0x65e02f8179018e) (w 0x198441480f10141 0x144c0df83a70cde 0xe740ef824d0ffe 0x5bc14680190d36)) (q (w 0x1ba447e40a18066 0x65c0b880a101e3 0x17e2de803300be 0x2f8c09881591169) (w 0x9e445c839d14b6 0x28601986a1118a 0x65e1188179018d 0x5ac0bbc1770241))) (q (q (w 0x1dac0f881050a62 0x87638088a0837f 0x17a11bc4fd076d 0x14c40bb405f8142) (w 0x5de3b581f1020a 0x7ea0f8c28911c1 0xf4146817b057e 0x5ee4c980330936)) (q (w 0xcc02f822900d1 0x41c07d813c847f 0x3ee0ef8cf503c2 0x24cc11f8175011a) (w 0x8a401e82db02f6 0x17c24d80bb0146 0x2ac40f405f8066 0x35407480e111c6)))) (q (q (q (w 0xbc410380c68157 0x247c055843f0462 0x48c03681588157 0x31e3b581050976) (w 0x31c06a812d1339 0x229a063c4bb0d0a 0x26341b582550422 0x6840d681f1046e)) (q (w 0x1b8a09ec2fd055a 0x260c04b86210172 0x150c090810503be 0xa3410c821302d6) (w 0x25e055839d027a 0x25c0af821f1149 0x3a410e40978156 0x2ac06381e3012e))) (q (q (w 0x15c534409780be 0x15e3b584bb02b2 0x15c47680e91b49 0x25c0af81af02d2) (w 0x2ac01980190936 0x28ec010409780be 0x260c310815f1162 0x5c4146839d03be)) (q (w 0x126c05080ab012e 0x8602f82190066 0x3c464181e30469 0x8401e805f1906) (w 0x3ec0cf405f8066 0x5ec499815f1162 0xf402f88fb05b6 0x65a010c0330042)))))))) (q (q (q (q (q (q (w 0x17e24d85bd118a 0x5a4558821700f5 0x25e6e3848e80f7 0x4140df812d18f2) (w 0x1dac01d84bb0d0a 0x37c3af40a188d2 0x2b746168b1b082e 0x29c5438543155a)) (q (w 0x22840748d5b02d6 0x2dc24d85bd0e02 0x5da055c0a116fe 0x4b404b40b98302) (w 0x1a1405c88bd02ea 0x16f4234803b0976 0x2dc04e40978936 0x17c01080ab012e))) (q (q (w 0x2e60b4896a813b 0x126c2de80951b3a 0x3672063c097016e 0x27406380df81d2) (w 0x8402f80ab012e 0xcc00c8b66813b 0xd46de84cc8157 0x12ec342812d14d2)) (q (w 0xe7401980190ed6 0x27416180aa806b 0x27601980210d42 0x366c055c701114d) (w 0x3a406882ad048a 0x68c01980a1043a 0x25c10380de8143 0x28417882710e9e)))) (q (q (q (w 0x17e04e802100be 0xd447680e90e9d 0x17c0b78701035e 0x27401980190936) (w 0x10e41dc40358042 0x24244ff8a87100a 0xec25d8105166e 0x126c0b8839d0ed6)) (q (w 0xccc0ad405f8066 0x1cf43af87a30256 0x2b740538aad185a 0x8dc585816b1562) (w 0x5c449388d50032 0xcc24d805f11d6 0x2763848908812f 0x22c4010891f012e))) (q (q (w 0x2c2c36e4097806a 0x366c48a84e90c42 0x1c2432982451212 0x25c0d182ab055a) (w 0x3a40b880191162 0xcc24d805f11d6 0x1ec01a8021123e 0x5c402f88eb01d2)) (q (w 0xd446a8927123e 0xd601080330936 0xd401e8c830469 0x22e405a405f8066) (w 0xf4641805f00fa 0x3c202fc033006a 0xd401e805f1906 0x95c255405f8066))))) (q (q (q (q (w 0x32ac01c8291144a 0x3c2d5891503a2 0xb6c4938d5b0bbe 0xe647d853b0066) (w 0x15c461687c10a19 0x46c08e831d1b72 0x6a42e981f900e2 0x3c2d5891503a2)) (q (w 0x14ec01c80e10bbe 0xb6c46a803d0042 0xcc01a88fb01b6 0x1c240fd403980be) (w 0x17c47d88b10072 0x23ec4c98033006a 0x2dec01cc03500be 0x2cf201ec05f1162))) (q (q (w 0x1d5c03c81d9068a 0x6a42e988bb0e36 0x35b46ec800f122a 0x249c46a80210302) (w 0xd402f88fb05b6 0x11a03cc03d0066 0x354402861b0036 0x7ec0868caf19a6)) (q (w 0xf40ba808d00f2 0x23ec16d80391266 0xd402f88d5124e 0x32a00dc0330042) (w 0x2b1c54340218866 0x3644097813102aa 0xd625d81030042 0xd401cc701035d)))) (q (q (q (w 0xb9463240358066 0x19bc07482a9019a 0x3ba01ec68301fe 0x13bc54586d705ca) (w 0x120c24083f709da 0xf43298659136e 0x1a0c30880ff0cde 0xba01ec0e90156)) (q (w 0x214c3bb87590f2e 0x2aac5a68de109f2 0xf4023c57d0b7a 0x17e07485bd0066) (w 0x33407f82e51ae1 0x5cc34186110552 0x13402f85cd0806 0x5ac49b81270052))) (q (q (w 0x87408180e90e02 0x6c01a80b70b5a 0x8d401980390066 0x36c056821c806b) (w 0x2c5a01ac033006a 0x356c65581330522 0x233c59180611286 0x273445d8b4707f2)) (q (w 0x2fec0d4885b0afa 0x11dc2e8800f0156 0x2b400d80350b7a 0xcc05680390066) (w 0xf42f480aa80bf 0xdb4148827a807b 0x216c65587f3055a 0x3a4018803d0352)))))) (q (q (q (w 0x174424d85bd043a 0x6c01a805f0066 0xf605d85bc8063 0xcc24d80310071) (w 0xc4380801e8063 0xcc01a85d100be 0x2d34017401f8036 0x113c0b3402f8afa)) (q (w 0x5e413c826d0042 0x7c01e86a108d2 0x2dc0bc40218066 0x7c01e80210063) (w 0x364400940218066 0x11a425d849d04da 0x4a447640138d0a 0x7d40ba88290026))) (q (q (w 0x126c00c803d0042 0x4e00f81810066 0xcc05688b902f1 0xf4009801f0062) (w 0x2ec47a40218066 0xcc05680f08063 0xe0008002806b 0xcc0098021006a)) (q (w 0xcc2e8806a8027 0xd0c0e680128043 0x4e01986a1003e 0x3a40b98d211441) (w 0x76c0628182803f 0x1d143a6870d0f22 0xfc0e9003e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,17114497145),(1,1139528367697019001),(2,66527433515093),(3,123703179010133),(6,123709285892160),(7,1876181),(8,15089828501749435277344),(9,139096543207477),(10,14631420108),(11,477438191860432983),(12,17114521721),(13,8322334773),(14,563003284164976669),(15,247613699965951796351474909188),(16,2576128494084365762517126026133536),(17,21103644608692004916113431087076843537),(18,2147663877),(19,11419163611826585588001287747065067605505090109468),(20,46732801024005),(21,314468810017970599256520122409),(22,37782843023114081548017704),(23,54172004156271720790790981161050243104),(24,117656066662507),(25,983093),(29,15101255893),(30,8322490475),(31,69826370871355),(32,17614360195763416514307347751828004868),(33,15504023604),(35,1416262034054337587190124413421619502018461716),(37,37782843009586240235675689),(40,2535563673064448460008581535014953),(41,8449315932274064138292),(42,954832946501156929),(43,9371986439170170011688),(44,4764893191),(45,2231327531125884027896671372673064),(46,1130524467246309524),(48,20106622167613720132847410734847639558),(49,9798992004),(50,257522056758416179545309093929),(51,262472608248019525745343111176),(52,138546787123240),(61,314468809648950143341222502420),(63,170158797699020064498292641982169727016978),(64,1026915284114505769),(65,572008835427295285),(66,648593671881523241),(67,14610298723676620849169),(68,1108009217821343894),(69,584377824689692690899568074804),(71,53332153114689),(72,8449599692039964041361),(73,32039670463553516509429801),(74,35738087759892),(76,139104864944248),(77,13503588686185123004494),(78,138551418126432),(79,21103644623547587729727411729937678380),(81,68177841807427),(82,136903559970902),(83,8523620411),(84,572025879065714767),(86,139102516093015),(87,37782621626149802139287593),(88,2535571094356827459098052686889001),(89,314474552710721136029979852844),(91,14227628085),(92,314468809648950143341558071337),(94,12483674284),(95,8523409190180356915264),(96,5132053815797784514623326726635605),(97,563017030409134125),(100,70126220906306277052383364),(103,1013426472713093184),(105,8302034753247283224721),(109,8322211925),(110,97926681120450758465191940),(115,544992186538917895),(117,21104029996758301810114578388970078236),(118,88859885128368867581952006),(119,46733271146501),(121,86321663205428),(122,1139548710005170348),(123,426024),(124,86321663090740),(125,1148544912867958824),(126,117108525670452),(128,136354542321728),(129,1908776),(131,121510330744989),(133,14610384314609596538926),(135,9371959368638165622871),(136,8214690355266556165292224770646037),(137,8449622213886458642565),(138,46733606740021),(139,35738289020960),(143,127558450077903),(146,20605184110272963805990943480818696220),(152,9799016488),(153,572014334193311791),(154,140204376522848),(156,2535563671553217339956758638018564),(157,22542136016901),(159,572025878998687810),(160,69521647351997886754103337),(161,68723033874452),(162,119687567144357779625836585),(163,8560262145932203843716),(164,68010268680586249578455185),(165,4686036002956273950786),(166,69827377135624),(167,21104029971998594219280722237323550741),(168,8560302678328850612356),(169,117656200593472),(171,12953460776),(174,4685941425711475925000),(175,1581096),(177,67707742059714627722813493),(178,29140413759493),(182,36573806527532011868184583),(183,1035897191648772182),(184,1134976383652405334),(185,30226281675577079130800132),(186,477417848747499549),(188,572015433302425665),(190,1459221261091119108),(191,172884213733369724469429574436891945762822),(194,69827377815599),(195,8302034751047588880529),(196,144294180267732053650733324581469654499332),(197,572025878931218477),(198,8032148676692188641883245681147970),(199,864759854442143808),(200,4686036000757250433064),(201,1008876143908839511),(202,117112150016204),(204,7859159749997756579892),(205,123153825849411),(206,119860929085644),(207,1134992876326363189),(210,463926289976598566),(213,68727664648261),(215,864760405808562240),(216,544992185599828009),(217,10773348923201055662084),(218,10773348927599370608644),(219,2150145887743429941191824487292960),(220,567520079274049576),(221,37782916828106973918961705),(222,168797668373350310025923029484727397744660),(224,125905692565556),(225,4095636603756207259692),(226,125905155432500),(227,1008875593884500054),(228,9076811514592278274198),(229,123151745286184),(230,136352327180329),(231,9150598488138068787264),(235,32038674249289998237229062),(237,14942277077604128309252),(238,68725987008597),(242,68725181480989),(243,123709353599109),(244,982999349021063519966001963037),(247,68917036832274616145191008),(249,69277353599062),(250,69277353427011),(253,1008874494372872279),(255,309517049491808622241290461216),(256,4612235524109293625421),(257,69827377856572),(258,572025878662881333),(259,53330676514864),(260,20605184028558946394412776396664569876),(261,8560329705974398075012),(262,1044954974814503047),(263,4686036000204541780009),(266,544992186539229222),(267,2147647495),(269,534854476883351222128501760041),(271,8523409190180356620328),(272,572010484829118496),(273,722988418703555085364703068164),(274,1026889992394014806),(275,671110017394835484),(277,122106193731489567057715232),(278,8265114240753186111540),(279,4362469423),(281,125908578574472),(283,69825498619933),(284,8117540287063797243956),(285,562985691106353184),(292,17281667831034415822194456043303616518),(303,32946918338680239438708780),(305,9076874549041592393878),(307,32039855012066195602448388),(311,70126147159865128042274952),(321,572025876515356719),(322,69825498636373),(323,15638241320),(331,6510272597),(332,1466420),(336,534854476883409767271974215721),(337,8449617710279448502293),(343,7822284264151601283133),(344,68725987041312),(346,9002857882567748780084),(349,68723436593172),(350,309521885748574968614087933996),(351,138553565610048),(352,47834259382294),(354,37783396429933294586765332),(355,8264686338307594289193),(357,4021840619162602684460),(359,172884213733463819398723349341585698930732),(361,314474552304838721562902642716),(365,138552828133500),(366,51682885394454),(375,68725651234845),(384,123153758814272),(386,534854476883333206077973372969),(387,8486511197329034125408),(389,563017027187785773),(390,563003284097843253),(393,2515288692309552434555699054583828),(394,68725986730013),(396,9298194958170220077161),(397,139100905775156),(398,1842008535035191302),(411,53882311630898),(421,563017027993190445),(439,2039860),(441,1459212463857246212),(449,1139547059529613432),(455,46733808074805),(457,1468220762757849094),(458,1468229558850871302),(474,572025876515127325),(475,8523620444),(486,544996034964398118),(491,15053020595190753755202),(494,69827377504285),(498,454899300049461268),(500,68726724976693),(524,134698496589876),(526,4095636590562067726380),(533,468400752277356551),(538,76473118312215738227761288),(543,29140346839060),(551,1139529467276009605),(563,572025876515348512),(569,1026874047126208553),(573,140204376555640),(584,990910679573102740),(596,887265758219247657),(615,1769950940997263366),(616,69827377619015),(622,68725651234869),(628,130857387729111),(633,436899197472735261),(678,490947339595644932),(691,563007134804648013),(708,32040297616812779986280454),(710,69827377635407),(718,68723033800733),(734,876630),(735,1459212463857246217),(747,262463237744553761984366157830),(750,1130524467044843668),(765,414377898989232148),(766,9371990951015598104741),(767,32038969482774016138862596),(769,554003234286264358),(783,4686036001857030864941),(788,1648378493358686254),(795,68726591070295),(796,218257487486980),(797,1468287283748200454),(799,1013428127953821748),(808,7969930297429825200261),(837,16443547700),(904,119989097627480888594112530),(905,1787965337157812228),(907,1751958533056086060),(908,572024229395554336),(909,1823994134176776196),(910,1842008532686258180),(911,314474552821518694062750154812),(918,292768064599228445),(932,3252517),(936,563008234047840309),(938,3252519),(941,1769972931565568044),(942,1787960941393371154),(943,1783483730447679532),(945,1819512527466643500),(946,1842030525603495980),(952,262468980437430415491586138144),(953,1581108),(959,307041168638452088749129302044),(963,6308945990),(966,9335025395928627650612),(967,3252549),(968,3318085),(973,3318087),(977,14610298737421724516418),(979,562985691710226461),(980,3837377684775725506565),(982,69827377741871),(985,1837513183423201296),(990,98531217871284160153518086),(1016,105561505751093),(1049,1013406683718885509),(1051,35738288988177),(1066,572025875709927444),(1069,463926291520200745),(1071,2576128492271751800856476037488669),(1091,4095636594410358423596),(1092,1139533865389334624),(1094,802221719300356454291347898377),(1095,125351036878888),(1110,69827377504309),(1117,3557064723),(1121,69823350931488),(1123,68723436593188),(1125,47831507435527),(1139,8523595835),(1170,119688268305299409180672066),(1179,46732801212438),(1180,69827377741886),(1183,4464575992129231691817),(1187,6510272582),(1195,69827377725500),(1204,8117553797861739757620),(1206,990909030103818292),(1207,29140413915141),(1210,262470492037476332793191841836),(1219,1783483730917580844),(1221,69825498669118),(1225,8523538497),(1226,563017030878896181),(1227,972894631258988692),(1230,9002984003701568995476),(1236,138555176222816),(1240,572010485164728385),(1243,572024229798355023),(1244,69823350833184),(1245,69825498456112),(1247,68723839205405),(1249,292758717542432797),(1254,468430988847120391),(1256,468430992873914404),(1261,122604070346817),(1279,53329065590801),(1287,563009333223923732),(1289,906210194384828244073138995238),(1290,68725181661213),(1294,1139538264443338916),(1295,382843355278901268),(1296,46732801359908),(1299,122601385639958),(1303,436900846605959197),(1308,5839044627),(1313,1139534415614607388),(1325,118761685827731),(1327,69826370846779),(1328,314470321470415540720478142508),(1329,1044958823105200264),(1330,1324083581899038729),(1331,896273507364388902),(1332,1144032512986611838),(1339,15100510272),(1340,123707944058944),(1343,69827377684545),(1344,9150233644881339097129),(1345,9335065929974743187604),(1347,8523620432),(1348,69827377872958),(1350,69827377684542),(1356,32039670540121858879045636),(1360,22542136090629),(1365,572010485097603104),(1368,5704515603),(1374,307041168527758110209454997532),(1375,207993875794555023565875363844),(1376,14905446628855839596585),(1381,1040450275608494216),(1385,6308945939),(1390,1787975785739788320),(1397,262462633392378466706752110620),(1399,563003286044188704),(1401,136354073288824),(1404,69827176046639),(1406,69825296998447),(1413,1144052852139499615),(1416,121502545199136),(1421,32039854998555396720312336),(1425,3099395315889445421062),(1426,572025877991931983),(1428,468430992672219143),(1429,3837377666631099293701),(1432,32038858743756181790359570),(1441,68725651284027),(1442,46731995906053),(1443,486445391383175204),(1446,3837386691975785865248),(1457,8523702366),(1460,8523358268),(1463,122060287959175),(1464,69825297129531),(1468,68723839295520),(1471,16979329088),(1473,69827377872990),(1475,468430992873545735),(1478,562985690569449504),(1480,3837386693622905561120),(1492,436900846606229533),(1497,122604070322238),(1506,69826371084375),(1515,8523726935),(1516,745559),(1521,5704802357),(1532,135255434215631),(1533,544991084745760809),(1535,5839020054),(1539,8560329705424709935237),(1540,9335178530960543547549),(1541,1062977070777933988),(1544,1022438075987951764),(1546,139654956302432),(1550,53330676531248),(1556,5839003656),(1558,53332622811168),(1561,1031448024491663508),(1565,69827377520690),(1573,53332488675360),(1575,53330676531260),(1579,6510272579),(1581,968378385436033174),(1585,69823350874141),(1586,9335178535360133562461),(1589,562985691710447648),(1591,88859885128367218314510342),(1593,8302034753247350751265),(1617,19948751844240868136501252),(1618,1008926177124515936),(1620,122060287959187),(1621,454892702778335252),(1623,5839003668),(1631,8523538514),(1641,2751643665),(1646,2150185501824502583400235148558340),(1647,8523358256),(1649,69827377856604),(1659,563003285440045109),(1668,14905446628856040955950),(1675,5838905373),(1684,9150598491985956544632),(1688,572013783364026447),(1691,109407715909714),(1697,2535563671855448907461402672087084),(1702,722987208486467894123423760388),(1708,53332153114677),(1710,1103503968993730758),(1714,9335151509363181977757),(1718,47831507533831),(1719,562979093835259945),(1736,1139529467276009619),(1747,1008911878170869847),(1754,9003002017000365596820),(1756,69825095983126),(1766,1459226208289464324),(1767,571992889958408224),(1772,29139809861637),(1778,1010196854899879905402200621122),(1801,21441953300487),(1802,1824004582758588422),(1807,4612140932571314167849)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2755209 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x3a402c816d0429 0xa4410440358066 0x25bc077815d03fa 0x3a42e88075034e) (w 0x1e440be40398066 0x1dfc3b185fb071e 0x5cc510405f81d2 0xcc07485d1139a)) (q (w 0x1cc13b8cde80d7 0x188c1c94073824e 0x1ca02dc05b18de 0x2543ad876902d2) (w 0x384c2dc40738b7a 0xa4c38d80591652 0x1d140398d4d0cae 0x2542de87630e2e))) (q (q (w 0x1cc21f8cde80e7 0x1d8c3cd805a80e7 0x1ca02dc75b0ea6 0x23fa03ccb7f0936) (w 0x1e603c86ff0546 0x164091804f0429 0x2541f2805b170e 0xcc5bf849b0b7a)) (q (w 0x37342ca404f8afa 0x3424152879113a2 0x3945b480598afa 0x126c2de8079009e) (w 0x13e00d801316fe 0x16a03cc13319bd 0x15f401a805b87ca 0x3a4039c11500e6)))) (q (q (q (w 0x126c2de8079009e 0x13e00d801316fe 0x1f6262828704dd 0x16e2be809500b5) (w 0x1e5c0ca863b01d9 0x133c54189970ea6 0x1f4478805b01aa 0x79c09880630092)) (q (w 0x206452184c51b22 0x22240188c6311ba 0x2dfc4c98b7f0066 0x1ca024cb7f00f2) (w 0x1c02dc0e900f2 0x13c01888890092 0x6c0098b7f0066 0x1bfc18388de8063))) (q (q (w 0xcc01880130b5a 0x13400f40498036 0x3a409081270052 0x124026c169003f) (w 0xc42e6801316fe 0x22d2018c01b0066 0x2f8c45e88b90076 0xc2024c0330146)) (q (w 0x2dfc1a186a1039a 0xc601980130092 0x64485803b11d9 0x2b437588fc8093) (w 0xcc02480031112 0x11dc0008c148007 0xcc00980310006 0x5e2009c0690007))))) (q (q (q (q (w 0x13e493803191aa 0x18459181330625 0x273445d8b4707f2 0x3c48a81a910b6) (w 0x235402780130ba2 0xc47580330036 0x5e49380168027 0x5ac00f85cd008d)) (q (w 0xcc00d828501d2 0x7e00188d50026 0x18940e986030db9 0x1ac0d1805e808f) (w 0xd40de8cdc809f 0x2c2c0418047009e 0x174411b86d90072 0xcc07488d5124e))) (q (q (w 0x13e406280dc806b 0x1e440ed871b0352 0x2d141158021042e 0x7c01a8181126e) (w 0x235400d801301d2 0x22c2009c003124e 0x23ec4c9801f813a 0x4c47589090076)) (q (w 0x173402640218006 0x249c46a801f00b6 0xafa00fc03301b6 0x84074801f00f6) (w 0x235400d80131212 0x5a009c003124e 0x4c0b880178a7a 0x7e019801b0006)))) (q (q (q (w 0x8648486f71161 0x16438980871945 0x1f448a80e71722 0x32bc012806d01b2) (w 0x147c0868c2902d2 0x24240108175104e 0x36c49388d5003e 0x16b449980010632)) (q (w 0x6c001801302e2 0x12a448a40358066 0x32bc06a8c330922 0x84262819f0a3e) (w 0x401a801f1212 0xc00981711266 0x644001c0330036 0x20a400c88188027))) (q (q (w 0xcc00981b88037 0x58c07d88fc803f 0x6402b88ec8043 0x6c00f8cf70042) (w 0xc18a856902de 0x23b2009c0130066 0x57c3f840198002 0x4c001801f8c6e)) (q (w 0x861438c0a8027 0x2c6c42a806f0639 0x13fc04f806707ae 0x150c54380a70562) (w 0x85201ac16b076e 0xd7400488c103ae 0x55c3264009813e 0x62c10188a70c0e)))))) (q (q (q (q (q (w 0x40c007800905fe 0x13fc5c184390c42 0x150c54380a70562 0x16f40b583b7030a) (w 0x4c3548033136e 0x2dc01a40098006 0x16f435489b70012 0xcc0dc80030026)) (q (w 0x15f45a6807e8013 0x181c01082250b9a 0xfa406c84ff0342 0x7d415d84dd118e) (w 0xba010c0330032 0x1e6c3a9802d0b9a 0x81401087630eb6 0x1fc4103823b04ae))) (q (q (w 0xbd40c08cf7061a 0x4c00180090686 0x13fc6f240098066 0x8616e81648027) (w 0x26001801f0011 0x23bc00fc7091145 0x22a410f88a2805b 0x240e5802f8e12)) (q (w 0x228c01d88a0806b 0x8540d940398e12 0xf1c1b5838b143e 0x1b40148a6514c6) (w 0xcc07484530206 0x1d7c3a48755029a 0xb40c284bf0576 0x72c01c80e90286)))) (q (q (q (w 0xa60048003006a 0xa40d78709038d 0xa62de80090066 0x1f6438d83910135) (w 0xd63b2876309a2 0x2d8c3c380210616 0xd7c23283310666 0x32fc546854f0cb2)) (q (w 0x29e2023c10d0d52 0x11c0e5804d8e12 0xa600480030052 0x43411d8bff0311) (w 0x1fc417a816916f2 0xa406c80e50686 0x11e0148caf0006 0x124027c6f311f9))) (q (q (w 0xa4456800280af 0x24019805700b3 0x71a02bc0e9008e 0xc0198057115a) (w 0x15e02380290012 0xd32027c03b009d 0x4840a180ef0bfe 0x4476816905ea)) (q (w 0x7d40e3804f00b7 0x11c02b805903e6 0xc01980090052 0xa645680388013) (w 0x17442e980bf1151 0x134431185ba808f 0x61402081391a86 0x1d40388acb1152))))) (q (q (q (q (w 0x12fc023814d00da 0x3a415d814317c6 0x16f438484530066 0x24456801f0052) (w 0x16fc2cb40298006 0x6a4655814d0cae 0x502020c0330ba6 0xdcc330810717f2)) (q (w 0x354072899d0922 0x182440d878f0082 0xc1410d859d0216 0x7bc0d485d3041e) (w 0x12ec23b800f11fe 0x16f447780330d3e 0x2fec49f813e8083 0x1dc03340478066))) (q (q (w 0x11c460804f9636 0x13c41338543001e 0xedc27f816b1bb2 0x104543858d08ee) (w 0xb1401940418b7a 0x13a4480404781d2 0x2e0a02bc62114c2 0x141402b8a890056)) (q (w 0xaec47f80af09ea 0x237c07480470286 0x1042de80b711de 0x13c42c6804e8057) (w 0xedc2a18a8709fe 0x2dc2de802b008f 0xc01480090082 0xae17a817e8053)))) (q (q (q (w 0xcc5fd800f1181 0x1e1c6b780348083 0x1194198833316c6 0x2a342a7802105ba) (w 0x1aa4020810d197e 0x232c0a1802a8043 0x36e459280ea8057 0x8ac05881190cb2)) (q (w 0xfec0158111029e 0x255c4ca828302ea 0x15a4354800d05ea 0xcc00388e5016e) (w 0xa400480030042 0x6ac42d88fe801b 0x1344013800f110e 0xcc419988df1ade))) (q (q (w 0x2f5c16e84a708ba 0x153c68b804717b2 0x1aa40868cbf151a 0xa4006819b0326) (w 0xc12006c0090006 0x131400782250ba6 0xbd402d80218066 0x9e01981f503e6)) (q (w 0xcc0138709035d 0x54c17a8020804f 0x9c07480490032 0xcc00680090006) (w 0x18e44ff40218ad2 0x15d42a087a31636 0x86c36486090ae2 0x12c0a984bb060a))))))) (q (q (q (q (q (q (w 0x8942e98dd90562 0xcc0fa81f3001e 0x1d44476402782d6 0xcc0f980270002) (w 0xc0198021038e 0x132010c00d0012 0x1c00c84c50542 0x1bcc48b40278066)) (q (w 0xcc0038019001e 0xfec0324027804e 0xa014c1bb1c3e 0x340108009004e) (w 0xcc2e98028804f 0x2304028402985ea 0xa400782f511fe 0x9c01080090006))) (q (q (w 0x18dc180402988ee 0x9c00680030052 0x443d940038042 0x240c29e816b0ae6) (w 0xc1ea83d11192 0x84004810d19a6 0x35644854003804e 0xc019800111da)) (q (w 0xe0068021004e 0x26001831b1811 0x662006c00301ed 0x3f418d878d0cee) (w 0xc3b940118006 0x14ac02e80088043 0x7a427987a2804f 0xa60c088d11246)))) (q (q (q (w 0x9e00180fd004d 0x97a015c00306dd 0xc124403387e6 0x10622d8a26806b) (w 0xc25d803b0459 0x255c1658202808f 0x32bc5bc85d68093 0x1364df826b0097)) (q (w 0x13e001851f0471 0xc3458c650115 0x1441728c4e80a3 0x1463088a1d0cde) (w 0x15c42ba85350065 0xc02940338e32 0x15e06d80a480a7 0x3f202cc0030569))) (q (q (w 0xc345405b8006 0x186001829880bf 0x702032c0030369 0xc0e240678006) (w 0x1ae001831a80d3 0x1062036c0030eb9 0xc598406f8006 0x1d60018abc80e7)) (q (w 0x11ca03cc003157d 0xc447407b8006 0x1fe001822280fb 0x18fa041c00315d5) (w 0xc4b440878006 0x10e00180428117 0x25b2046c00305a5 0xc11340958006))))) (q (q (q (q (w 0x26e00180f2812f 0x66204ec00301f1 0xc16340a18006 0xbac17c81c28007) (w 0x28e38f89391512 0x2e2052c09d00c5 0xcbc0b4834b16f2 0x26a449740ab8d52)) (q (w 0xb6c02b8382815f 0x6600c88e880af 0x23f2058c1c7120d 0x22ba05ac8f90002) (w 0x77448340b7835e 0x16f40bc88de8177 0x1ba447688b50936 0x3c47586ff001e))) (q (q (w 0x4c0198ce2817f 0x237c4db8b8d0eca 0x373c35488b50b0a 0x10c00788e308ce) (w 0x1fd2009c00d02d2 0x20dc04b806300a6 0x12fc5b78ca9065e 0x2e3402482af05f6)) (q (w 0xd0c2c2801313b6 0x119c6e7849b0b7a 0x340b480bf0032 0x2422009c02b001e) (w 0x2ea403a40318062 0x1932019c543014e 0xfb465284470bd2 0x240431187a28093)))) (q (q (q (w 0x18842a48d650092 0xba401f8b711036 0x1fe456e80b90c22 0x9c40188033117a) (w 0x337c41b82e504d2 0x16f402f832f1186 0x4c0218dcf0936 0x372018c00d02d2)) (q (w 0x76c38d84f908c2 0x1fa01fc7911c2a 0x1d7c01f874900e2 0x342c282711582) (w 0x126009849b0b7a 0x2b0402481d5007d 0x126c2de800d0b0a 0x994131403f8026))) (q (q (w 0x1a432680bd14d2 0xb44028845700ce 0x9d401f8987100e 0x184134826b04e2) (w 0x126c2de869f001a 0xfe2f486110026 0x316c534809d00a5 0x7dc03b81d1100e)) (q (w 0xbdc120801b03fa 0x30741a98093064a 0x16f40308add007e 0x126c0b785d103ea) (w 0x3c0008043168a 0x5c40b4800d0026 0x6e24d80310162 0x6c01fc099125d)))))) (q (q (q (q (q (w 0x20cc0a8401b8062 0xba42988827030e 0x9a405c880516e2 0x26e44618117106e) (w 0x126c2de8169065e 0x12fc009800d11aa 0x6c37f84530bd2 0x126c37f81708063)) (q (w 0xc401f80310036 0x118428280dc8037 0x161470a871b03b6 0x10ac1a280a28063) (w 0x1e3c3b18031139a 0x16f43af874900ca 0x161415e8b450936 0x373c2338b8d0d52))) (q (q (w 0xc600681690026 0x2e005806d1875 0x2e346e7875f0062 0x16f4006816908ce) (w 0x231456e40318936 0x373c3af80310ba2 0x4c2338043171a 0x126c2de800d02d2)) (q (w 0xfe0a283508063 0x2e343b88add16f2 0x16f400981f50093 0xc400681690936) (w 0x31ac05940318036 0x10c48e88d102d2 0x141400682710062 0x32028c0130036)))) (q (q (q (w 0x255c175875f15ba 0x5a4135827100a2 0x2344009849b0b7a 0x146018800d0036) (w 0xd42032cadd1249 0x146197816900a2 0x13ec5a18271036d 0x234424d85bd02d2)) (q (w 0xc4006801b120e 0x5a400681ff0026 0x4c00d849b0b7a 0x24c4379803111a2) (w 0x4e015803100a2 0x10c49081b11261 0x6e0078019001a 0x22e437f817911dd))) (q (q (w 0xb6c1c1803d1326 0x2aa018c013001e 0x237201ec00d0b7a 0x22e401e40519326) (w 0x29fc007801300a2 0xa5c09a40318062 0x6405a801b0002 0xac009800f0062)) (q (w 0x3c01088a08027 0x188c06040318026 0x13b456e88110f46 0x2aac3088a2f185a) (w 0x22c42a183b702d6 0x4c02f889d114a 0x4c02188a9001a 0x229201ec5bd0042))))) (q (q (q (q (w 0xf4010889d0296 0x22ba01ec5bd0026 0xf401840518042 0x2441068084807b) (w 0x72429183790466 0x17a425f84530112 0x47c089869f001a 0x14c3f7405f8bd2)) (q (w 0x4140a38cd3013a 0x17a4006801300be 0x1532029c453097e 0x141c50784850606) (w 0x38c0f281611542 0x1bfc45880531022 0x3400985850042 0x17e1988a5e80a7))) (q (q (w 0xf40098053003d 0x84454401f8062 0x10c01880050ba2 0x15a018c013001a) (w 0x3c01888e90176 0x73a018c01f0936 0x7c24d80310042 0x2da00fc013001e)) (q (w 0xc600f80130042 0xc400d800100a1 0xac009800f003e 0x4e03d800c801f) (w 0x11c477401b801e 0x229200dc01b11be 0x8f4019401f8026 0x2bbc4dd8b6915fa)))) (q (q (q (w 0x6c2de854302d2 0xcbc08b80b88063 0x22f401ecb710067 0xe4c10a404382d2) (w 0x165c38e81eb0f3a 0x18a41b6857d01ce 0x15243e987a300be 0x2ac456e80330aa2)) (q (w 0xce6e78b4519be 0x22f447f85bd0086 0xc40b4800d0006 0x3c00f800f0036) (w 0x6c00989068037 0x292009c021001e 0xac009401b8136 0x4430c80808027))) (q (q (w 0x46007844f004e 0x12842d981a500e5 0x118c4c58bc5066e 0x1e8a00fc57d0a76) (w 0x30b406d81250e22 0x2cac38940278302 0x2f1400f818d110e 0x26c461680270d5e)) (q (w 0x35b45698b710442 0x249c46a85d31b9e 0x60429d892f122a 0x2a041a8401f801e) (w 0x542ee83bd086a 0x18642fe8d650012 0x44295806b0db2 0x2bcc69b83c2804f)))))))) (q (q (q (q (q (q (w 0xdc04a808b08b6 0x14ec0138081008a 0xcbc007852b015a 0x6042d680db00de) (w 0x9e030806b0142 0x19041dd85dd0011 0x462958011004e 0x200a013c2e510bd)) (q (w 0x541de8023086a 0x1adc2ee805d0ae2 0x1b6430c85fd0dae 0x248c29d80270302) (w 0x15c2011c0ad11a2 0x116c69880290a02 0x14ec0118081012a 0x3c05685ad0302))) (q (q (w 0x17741dd805c8047 0xa432086d68053 0xc60c089c28053 0x248c01380290045) (w 0x60458880ad11a2 0xca43af40238a76 0x8c0504029865a 0x1bc0088825004e)) (q (w 0x2b449188d101b6 0xba401f401180c2 0xa4018818110be 0x16c41281e90062) (w 0x2b449188d10022 0x185c5fc819c8023 0x2540048c110116 0x1a7404080f5008a)))) (q (q (q (w 0x1ac050852b0bbe 0x52011c00f00c2 0x19bc3388bf91b6a 0x8c30c8d650012) (w 0x2634e806b0a56 0x6043968dcf0ebd 0x7a401880290062 0x2448e40159246)) (q (w 0x16c06d806f0022 0x4c0568015104a 0x22c2004c013003e 0x24008c8af015a) (w 0x2282004c00d0026 0x4c06d800900aa 0xcbc29d89388013 0x24009818f0026))) (q (q (w 0x4c6d380210056 0x28e416083948013 0x4e6b6810908ca 0x1bfc004c0210011) (w 0x7e007807c802b 0x8e00780151229 0x7e47080ab003d 0x2072013c021114d)) (q (w 0x3c004808707ba 0x23c448788c1003e 0x3c013800f0046 0x7e00780271326) (w 0x1524051820112e9 0x2a2449c8af90842 0x30c233832f1372 0x23aa011c01f0d52))))) (q (q (q (q (w 0x9e004803b0dfe 0xa60b480330079 0x34014801511a9 0x9e00f85bd004e) (w 0x7c01385d30019 0x2be4005875e804f 0x5a466f8b790046 0x2e00f86a90186)) (q (w 0x32452d86730415 0x12fc2ef8c07073a 0x16f4005402388a6 0xe40044027804e) (w 0x29dc0044029804e 0xce38480088063 0x192018c0270061 0x239c311853118e6))) (q (q (w 0x13b427a82cf00be 0x15f430f85670012 0x12b40ea8a66806f 0x188c298845b1532) (w 0xb5454489390cb6 0xdc367808d0106 0x187c2b386a9030a 0x22742de857d0f52)) (q (w 0xde00484bf0d3e 0x2854177845f059d 0x15f430f80370a0e 0x2422980231152) (w 0x3444e85670b7a 0xa400f8031004e 0x174c01740238066 0x2401380230b9a)))) (q (q (q (w 0x5447d4023803e 0x23d400540158046 0x2e01188a3002a 0x8c00583430059) (w 0x2ba005c0090ad2 0x2c00485690dfe 0x8e41b8802802b 0x357402c80450ca1)) (q (w 0x34a44ab839705ca 0x9e00484bf09da 0x18c01380d30045 0x1845b78ca90036) (w 0x2ecc1978009097e 0x114c08086a9065e 0x2c00a800d0012 0x5841da80508037))) (q (q (w 0x54005801b104a 0xac47c40158056 0x42005c0150016 0x1e00380cf0042) (w 0x153c5ec88e7013d 0xd7c65f40158016 0x8e2fc8bd68037 0x804054861f0029)) (q (w 0x8c00d86a90afa 0x107200ac00b003e 0x2f5c3c388e70f5a 0x187a00dc00b0a9e) (w 0x5465f801b0caa 0x2a00ac01f0016 0xd409d401b9326 0x16243ce80130e26)))))) (q (q (q (q (q (w 0x4e6b687650ebe 0x6c00580070011 0x7c2e98014800f 0x22ba003c00d000e) (w 0x2c00380211326 0x284c1e640078056 0x1040a44009800e 0x18dc499400b809e)) (q (w 0x1c03d892b015a 0x24c200ac00f001a 0x1c00a801b8056 0x334c0058806802b) (w 0x23f422984c5021a 0x2e00680070076 0x1e9c4df82570095 0x2e346b6800b1052))) (q (q (w 0x43c38488b302d2 0xec47e88d91256 0x242c00d800d000e 0x42005c007002a) (w 0x1ef44a34011831e 0x346b6853d002e 0x5606b871d0f3a 0x1e200bc6ef120d)) (q (w 0x14f4657802515a6 0x6046b6810d0037 0x4dc03d801f801a 0x1ec62b800d001e) (w 0x22011c00f001a 0x2600685d31722 0x3c006810d00f5 0x240f6888c804b)))) (q (q (q (w 0x482004c00d0ba6 0x209c5508025002a 0x1ec05681811ada 0x56007800d0046) (w 0x3403d801d003d 0x1ec62b8015001e 0x1a84008800f001a 0x3c006807b0042)) (q (w 0x1f443c980088023 0x265c8875b0eca 0x24009826b045d 0x345c68c2916f2) (w 0x7ec45e8903026e 0x22940b488ff0006 0x3400881c70042 0x206a001c00f000e))) (q (q (w 0x2e346b68003009a 0x71c0fd88a502d2 0x840088903117a 0x11ea001c00d000e) (w 0x35b400d40098dde 0x2c37788d10302 0x3c006807b021a 0x140c6254011826e)) (q (w 0x6043778011104a 0x34005800900f6 0x142004c003001e 0x2400b40118dde) (w 0xe00580030022 0xe00186f30015 0x1c001802b0031 0x1c03d80b08007))))) (q (q (w 0xa004c00d001e 0x14004400b88ee 0xc49889170ba6 0x16007800d000e) (w 0x24ac37f80491265 0xc006816911b2 0x1c4598005000e 0x22bc0478002800b)) (q (w 0x1400089070012 0x1bcc00240018016 0x10802b0002 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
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
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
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
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  intro h12 h15 h28 h44 h58 h59 h64 h91 h92 h100 h120 h128 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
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
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2755209 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3913,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u92 Z1017 92),(R u101 Z1933 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u100 Z183 100),Z4033,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u120 Z1221 120),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z2976 121)⟩,⟨⟨(R Z506 u76 76),Z4134,(R Z506 u76 76),(R Z506 u76 76)⟩,Z1519,Z2344,(R u128 (R u120 Z3305 120) 128)⟩,⟨(R u12 Z796 12),(R u100 Z1754 100),(R u121 Z2516 121),Z3603⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3955,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1053 21),(R u37 Z1972 37),Z2806⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4068,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,Z1288,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3052⟩,⟨⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),Z4153,(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140)⟩,Z1549,Z2369,Z3351⟩,⟨Z883,(R u100 Z1801 100),Z2588,Z3663⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3996,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1081 21),(R u100 Z2042 100),(R u128 (R u120 Z2896 120) 128)⟩,⟨⟨(R u1 Z415 1),Z4087,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u92 (R u91 Z1421 91) 92),Z2255,Z3155⟩,⟨Z718,(R Z1603 u79 79),(R u15 Z2391 15),Z3447⟩,⟨Z927,(R u100 Z1866 100),Z2636,Z3749⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4014,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1144 21),(R u57 Z2074 57),(R u121 Z2932 121)⟩,⟨⟨(R u12 Z471 12),Z4116,(R u12 Z471 12),(R u12 Z471 12)⟩,(R u85 Z1493 85),(R u101 Z2310 101),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u15 (R u12 Z778 12) 15),(R u37 (R u1 Z1678 1) 37),(R Z2430 u79 79),Z3522⟩,⟨Z972,(R u101 Z1894 101),(R u120 Z2680 120),Z3871⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3941,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u92 Z1023 92),(R u101 Z1938 101),Z2770⟩,⟨⟨(R Z272 u5 5),Z4039,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u120 Z1227 120),Z2147,(R u121 Z2980 121)⟩,⟨⟨(R u12 Z516 12),Z4139,(R u12 Z516 12),(R u12 Z516 12)⟩,Z1525,Z2351,(R u128 (R u120 Z3310 120) 128)⟩,⟨Z819,Z1763,Z2548,Z3613⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3960,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1062 85),(R u101 Z1986 101),(R Z2829 u56 56)⟩,⟨⟨(R Z375 u136 136),Z4072,(R Z375 u136 136),(R Z375 u136 136)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2201,(R u57 Z3106 57)⟩,⟨⟨Z618,Z4159,Z618,Z618⟩,Z1557,Z2373,Z3376⟩,⟨Z898,Z1817,Z2592,Z3670⟩⟩,⟨⟨⟨Z88,Z4000,Z88,Z88⟩,(R u85 Z1107 85),(R u100 Z2048 100),(R u128 (R u120 Z2903 120) 128)⟩,⟨⟨(R u65 Z437 65),Z4091,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u92 (R u91 Z1427 91) 92),(R u100 Z2263 100),Z3178⟩,⟨(R u15 Z725 15),Z1620,(R u15 Z2398 15),Z3491⟩,⟨Z931,(R u100 Z1870 100),Z2645,Z3811⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4019,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1182,(R u121 Z2093 121),(R u121 Z2936 121)⟩,⟨⟨(R u12 Z475 12),Z4121,(R u12 Z475 12),(R u12 Z475 12)⟩,Z1503,(R u101 Z2320 101),(R u128 (R u120 Z3292 120) 128)⟩,⟨(R u15 (R u12 Z783 12) 15),(R u101 (R u65 Z1704 65) 101),Z2435,Z3546⟩,⟨Z989,(R u101 Z1901 101),(R u120 (R u100 Z2685 100) 120),Z3899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3946,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1038,Z1958,(R u120 Z2790 120)⟩,⟨⟨Z288,Z4043,Z288,Z288⟩,(R u57 Z1242 57),Z2165,(R u121 Z3027 121)⟩,⟨⟨(R u15 Z530 15),Z4143,(R u15 Z530 15),(R u15 Z530 15)⟩,Z1536,Z2358,Z3319⟩,⟨(R u21 (R u1 Z836 1) 21),Z1785,Z2560,Z3639⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3984,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1068 85),(R u101 Z1997 101),(R u120 Z2839 120)⟩,⟨⟨Z401,Z4077,Z401,Z401⟩,(R u92 Z1328 92),Z2219,(R u57 Z3118 57)⟩,⟨⟨Z654,Z4166,Z654,Z654⟩,(R u15 Z1569 15),Z2382,Z3386⟩,⟨Z904,(R u100 Z1848 100),Z2610,Z3694⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4004,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1112 85),(R u120 Z2053 120),(R u57 Z2924 57)⟩,⟨⟨(R u65 Z450 65),Z4097,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1447,(R u37 Z2278 37),(R (R Z3183 u58 58) u190 190)⟩,⟨(R u15 Z734 15),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u15 Z2402 15),Z3498⟩,⟨Z936,(R u37 Z1876 37),Z2656,Z3820⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4024,(R u12 Z149 12),(R u12 Z149 12)⟩,Z1193,(R u121 Z2106 121),(R u121 Z2940 121)⟩,⟨⟨Z484,Z4125,Z484,Z484⟩,Z1511,Z2332,(R u128 Z3296 128)⟩,⟨(R u15 Z787 15),Z1732,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3553⟩,⟨Z1001,(R u37 Z1907 37),(R u120 (R u100 Z2690 100) 120),Z3904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3951,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1048 21),(R u37 Z1962 37),(R u120 Z2794 120)⟩,⟨⟨Z300,Z4048,Z300,Z300⟩,(R u121 (R u91 Z1265 91) 121),Z2169,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u12 Z566 12),Z4148,(R u12 Z566 12),(R u12 Z566 12)⟩,Z1544,Z2365,Z3324⟩,⟨(R u85 (R u65 Z862 65) 85),(R u100 Z1797 100),(R (R Z2567 u58 58) u178 178),Z3645⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3990,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1076,Z2011,Z2858⟩,⟨⟨Z406,Z4083,Z406,Z406⟩,(R u92 (R u91 Z1372 91) 92),Z2250,(R u121 Z3138 121)⟩,⟨Z687,(R u91 Z1584 91),Z2387,Z3417⟩,⟨Z921,(R u100 Z1855 100),(R (R Z2618 u59 59) u179 179),Z3742⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4008,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1132 21),(R u120 Z2057 120),(R u57 Z2928 57)⟩,⟨⟨(R u12 Z462 12),Z4101,(R u12 Z462 12),(R u12 Z462 12)⟩,(R u21 Z1458 21),(R u37 Z2290 37),Z3211⟩,⟨(R (R u15 Z747 15) u143 143),Z1659,Z2414,Z3506⟩,⟨(R Z962 u27 27),(R u101 Z1889 101),(R u100 Z2676 100),Z3825⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4028,(R Z164 u36 36),(R Z164 u36 36)⟩,(R Z1206 u56 56),Z2122,(R u121 Z2945 121)⟩,⟨⟨Z502,Z4130,Z502,Z502⟩,Z1515,Z2340,(R u128 (R u120 Z3301 120) 128)⟩,⟨Z792,(R u100 Z1750 100),Z2483,Z3560⟩,⟨(R (R Z1013 u28 28) u148 148),(R u37 Z1911 37),(R u37 (R u21 Z2716 21) 37),Z3909⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3915,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u92 Z1020 92),(R u101 Z1934 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u100 Z186 100),Z4035,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u120 Z1223 120),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z2977 121)⟩,⟨⟨(R Z509 u76 76),Z4135,(R Z509 u76 76),(R Z509 u76 76)⟩,Z1520,Z2345,(R u128 Z3306 128)⟩,⟨Z797,Z1755,Z2537,Z3604⟩⟩,⟨⟨⟨Z35,Z3956,Z35,Z35⟩,(R u21 Z1057 21),(R u37 Z1974 37),Z2823⟩,⟨⟨Z353,Z4069,Z353,Z353⟩,Z1293,(R (R (R Z2193 u44 44) u59 59) u171 171),(R u128 Z3090 128)⟩,⟨⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z4156,(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140)⟩,Z1552,Z2370,Z3353⟩,⟨Z894,Z1808,Z2589,Z3665⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3997,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1083 21),(R u120 (R u100 Z2043 100) 120),(R u128 (R u120 Z2899 120) 128)⟩,⟨⟨(R u1 Z420 1),Z4088,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u92 (R u91 Z1422 91) 92),(R u100 Z2257 100),Z3158⟩,⟨Z719,Z1606,(R u15 Z2392 15),Z3449⟩,⟨Z928,(R u100 Z1867 100),Z2641,Z3756⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4015,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1168 85),(R u57 Z2076 57),(R u121 Z2933 121)⟩,⟨⟨(R u12 Z472 12),Z4117,(R u12 Z472 12),(R u12 Z472 12)⟩,Z1496,(R u101 Z2311 101),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u15 Z780 15),(R u101 (R u65 Z1692 65) 101),(R Z2431 u79 79),Z3524⟩,⟨(R u91 Z980 91),(R u101 Z1895 101),(R u100 Z2681 100),Z3872⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3942,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u92 Z1026 92),(R u101 Z1939 101),Z2771⟩,⟨⟨Z284,Z4040,Z284,Z284⟩,(R u120 Z1228 120),Z2156,(R u121 Z2981 121)⟩,⟨⟨(R u15 (R u12 Z517 12) 15),Z4140,(R u15 (R u12 Z517 12) 15),(R u15 (R u12 Z517 12) 15)⟩,Z1529,Z2353,(R u128 Z3313 128)⟩,⟨(R (R Z824 u76 76) u79 79),Z1765,Z2551,Z3632⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3981,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u85 Z1064 85),(R u101 Z1988 101),(R Z2830 u56 56)⟩,⟨⟨(R Z378 u136 136),Z4073,(R Z378 u136 136),(R Z378 u136 136)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2214,(R u57 Z3111 57)⟩,⟨⟨(R Z643 u5 5),Z4160,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u15 Z1561 15),Z2374,Z3382⟩,⟨Z899,(R u100 Z1845 100),Z2593,Z3689⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4001,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u85 Z1108 85),(R u120 (R u100 Z2049 100) 120),(R u128 (R u120 Z2905 120) 128)⟩,⟨⟨(R u65 Z440 65),Z4092,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u92 (R u91 Z1429 91) 92),(R u100 Z2266 100),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u15 Z727 15),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2399,Z3493⟩,⟨Z932,(R u37 Z1873 37),Z2647,Z3816⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4020,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1187,(R u121 Z2096 121),(R u121 Z2937 121)⟩,⟨⟨Z477,Z4122,Z477,Z477⟩,Z1504,Z2325,(R u128 Z3293 128)⟩,⟨(R u15 (R u12 Z784 12) 15),Z1712,Z2437,Z3547⟩,⟨Z990,(R u101 (R Z1904 u69 69) 101),(R u120 Z2686 120),Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3947,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1044 21),(R u37 Z1959 37),(R u120 Z2791 120)⟩,⟨⟨(R Z295 u69 69),Z4044,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u57 Z1245 57),Z2166,(R u121 Z3028 121)⟩,⟨⟨(R u91 Z554 91),Z4145,(R u91 Z554 91),(R u91 Z554 91)⟩,Z1539,Z2359,Z3321⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1787 u36 36),(R (R Z2562 u58 58) u178 178),Z3641⟩⟩,⟨⟨⟨(R Z61 u130 130),Z3987,(R Z61 u130 130),(R Z61 u130 130)⟩,(R u85 Z1069 85),(R u101 Z1998 101),(R u120 Z2840 120)⟩,⟨⟨Z402,Z4078,Z402,Z402⟩,Z1331,Z2220,Z3129⟩,⟨⟨(R (R Z665 u69 69) u79 79),Z4167,(R (R Z665 u69 69) u79 79),(R (R Z665 u69 69) u79 79)⟩,(R u15 Z1573 15),Z2383,Z3388⟩,⟨Z906,(R u100 Z1851 100),Z2613,Z3696⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4005,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1128,(R u120 (R u100 Z2054 100) 120),(R u57 Z2925 57)⟩,⟨⟨Z455,Z4098,Z455,Z455⟩,(R u21 Z1449 21),(R u37 Z2281 37),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u15 Z743 15),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2409,Z3500⟩,⟨Z943,(R u37 Z1879 37),Z2662,Z3821⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4025,(R u12 Z152 12),(R u12 Z152 12)⟩,Z1196,(R u121 Z2109 121),(R u121 Z2942 121)⟩,⟨⟨Z491,Z4126,Z491,Z491⟩,Z1512,Z2333,(R u128 (R u120 Z3298 120) 128)⟩,⟨(R u12 Z788 12),(R Z1734 u36 36),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3555⟩,⟨Z1002,(R u37 Z1908 37),(R u120 (R u100 Z2692 100) 120),Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3952,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1049 21),(R u37 Z1969 37),Z2796⟩,⟨⟨(R u15 Z305 15),Z4049,(R u15 Z305 15),(R u15 Z305 15)⟩,(R u121 Z1271 121),Z2170,(R u121 Z3039 121)⟩,⟨⟨(R u12 Z567 12),Z4149,(R u12 Z567 12),(R u12 Z567 12)⟩,Z1545,Z2366,Z3325⟩,⟨(R u85 (R u65 Z868 65) 85),(R u100 Z1798 100),Z2574,Z3649⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3991,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1077 21),Z2020,(R u128 (R u120 Z2887 120) 128)⟩,⟨⟨(R u1 Z408 1),Z4084,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u92 (R u91 Z1375 91) 92),(R u100 Z2251 100),(R u121 Z3143 121)⟩,⟨Z690,(R u91 Z1586 91),Z2388,Z3418⟩,⟨Z922,(R u100 Z1858 100),(R (R Z2619 u59 59) u179 179),Z3745⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4011,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1133 21),Z2064,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R u12 Z463 12),Z4102,(R u12 Z463 12),(R u12 Z463 12)⟩,(R Z1470 u157 157),(R u37 Z2291 37),Z3231⟩,⟨(R (R u15 Z748 15) u143 143),(R u37 (R u1 Z1666 1) 37),Z2416,Z3517⟩,⟨(R u91 Z967 91),(R u101 Z1890 101),Z2677,Z3854⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4029,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u120 Z1215 120),Z2124,(R u121 Z2973 121)⟩,⟨⟨Z503,Z4131,Z503,Z503⟩,Z1516,Z2341,(R u128 Z3302 128)⟩,⟨Z793,(R u100 Z1751 100),Z2488,Z3598⟩,⟨(R (R Z1014 u28 28) u148 148),(R u37 Z1913 37),(R u37 (R u21 Z2719 21) 37),Z3910⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3916,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1021,(R u101 Z1936 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R Z188 u76 76),Z4036,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u120 Z1224 120),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z2978 121)⟩,⟨⟨Z512,Z4136,Z512,Z512⟩,Z1521,Z2346,(R u128 (R u120 Z3307 120) 128)⟩,⟨Z817,Z1757,Z2541,Z3609⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3958,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 (R Z1059 u5 5) 21),(R Z1983 u167 167),Z2824⟩,⟨⟨Z359,Z4070,Z359,Z359⟩,Z1305,(R (R (R Z2194 u44 44) u59 59) u171 171),(R u128 (R u92 Z3097 92) 128)⟩,⟨⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),Z4157,(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140)⟩,Z1553,Z2371,Z3359⟩,⟨Z896,Z1809,Z2590,Z3666⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3998,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1085 21),Z2046,(R u128 (R u120 Z2900 120) 128)⟩,⟨⟨(R u1 Z421 1),Z4089,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u92 (R u91 Z1424 91) 92),(R u100 Z2260 100),Z3166⟩,⟨Z722,Z1608,Z2394,Z3488⟩,⟨Z929,(R u100 Z1868 100),Z2642,Z3769⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4016,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1170 85),(R u57 Z2080 57),(R u121 Z2934 121)⟩,⟨⟨(R u12 Z473 12),Z4118,(R u12 Z473 12),(R u12 Z473 12)⟩,Z1500,(R u101 Z2316 101),Z3257⟩,⟨(R u15 Z781 15),(R u101 (R u65 Z1698 65) 101),(R Z2432 u79 79),Z3525⟩,⟨(R u91 Z982 91),(R u101 Z1896 101),(R u100 Z2683 100),Z3896⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3943,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1027,(R u101 Z1941 101),(R Z2776 u56 56)⟩,⟨⟨Z286,Z4041,Z286,Z286⟩,Z1229,Z2163,(R u121 Z2982 121)⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z4141,(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,Z1532,Z2354,Z3317⟩,⟨(R (R Z828 u76 76) u79 79),Z1782,Z2553,Z3633⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3982,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1065 85),(R u101 Z1995 101),(R u120 Z2837 120)⟩,⟨⟨(R Z379 u136 136),Z4074,(R Z379 u136 136),(R Z379 u136 136)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2217,(R u57 Z3112 57)⟩,⟨⟨Z650,Z4161,Z650,Z650⟩,Z1562,Z2375,Z3384⟩,⟨Z901,(R u100 Z1846 100),Z2594,Z3690⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4002,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1109 85),(R u120 Z2051 120),(R u120 Z2908 120)⟩,⟨⟨(R u65 Z441 65),Z4093,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u92 Z1431 92),(R Z2272 u76 76),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u15 Z730 15),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u15 Z2400 15),Z3495⟩,⟨Z933,(R u37 Z1874 37),Z2649,Z3817⟩⟩,⟨⟨⟨Z141,Z4021,Z141,Z141⟩,Z1188,(R u121 Z2100 121),(R u121 Z2938 121)⟩,⟨⟨Z478,Z4123,Z478,Z478⟩,Z1507,Z2329,(R u128 Z3294 128)⟩,⟨(R u15 Z785 15),Z1729,Z2439,Z3548⟩,⟨Z992,Z1905,(R u100 Z2687 100),Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3948,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1045 21),(R u37 Z1960 37),(R u120 Z2792 120)⟩,⟨⟨(R Z296 u69 69),Z4045,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u57 Z1254 57),Z2167,(R u121 Z3036 121)⟩,⟨⟨(R u91 Z558 91),Z4146,(R u91 Z558 91),(R u91 Z558 91)⟩,Z1540,Z2361,Z3322⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1788 u36 36),(R (R Z2563 u58 58) u178 178),Z3642⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3988,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1073 85),(R u101 Z2000 101),(R u120 Z2841 120)⟩,⟨⟨Z403,Z4081,Z403,Z403⟩,Z1339,Z2221,(R u121 Z3132 121)⟩,⟨(R (R Z670 u69 69) u79 79),(R Z1575 u27 27),Z2385,Z3412⟩,⟨Z908,(R u100 Z1852 100),(R (R Z2615 u59 59) u179 179),Z3697⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4006,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u21 Z1130 21),(R u100 Z2055 100),(R u57 Z2926 57)⟩,⟨⟨Z459,Z4099,Z459,Z459⟩,(R u21 Z1452 21),(R u37 Z2284 37),(R u128 Z3199 128)⟩,⟨(R (R u15 Z745 15) u143 143),(R u128 (R u92 Z1639 92) 128),Z2411,Z3501⟩,⟨Z946,(R u37 Z1880 37),(R u120 Z2674 120),Z3823⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4026,(R u12 Z155 12),(R u12 Z155 12)⟩,Z1199,Z2112,(R u121 Z2943 121)⟩,⟨⟨Z492,Z4127,Z492,Z492⟩,Z1513,Z2335,(R u128 (R u120 Z3299 120) 128)⟩,⟨(R u12 Z789 12),(R Z1735 u36 36),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3557⟩,⟨Z1008,(R u37 Z1909 37),Z2700,Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3953,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1050 21),(R u37 Z1970 37),Z2797⟩,⟨⟨(R u15 Z309 15),Z4065,(R u15 Z309 15),(R u15 Z309 15)⟩,(R u121 (R u91 Z1274 91) 121),Z2181,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u12 Z576 12),Z4151,(R u12 Z576 12),(R u12 Z576 12)⟩,Z1546,Z2367,Z3327⟩,⟨(R u85 (R u65 Z873 65) 85),(R u100 Z1799 100),Z2583,Z3651⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3992,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1078 21),Z2026,(R u120 Z2888 120)⟩,⟨⟨(R u1 Z411 1),Z4085,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u91 Z1384 91),Z2252,(R u121 Z3144 121)⟩,⟨(R Z694 u142 142),(R u91 Z1592 91),(R u15 Z2389 15),Z3445⟩,⟨Z924,(R u100 Z1859 100),(R (R Z2620 u59 59) u179 179),Z3746⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4012,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1140 21),(R u57 Z2067 57),(R u121 Z2930 121)⟩,⟨⟨Z469,Z4114,Z469,Z469⟩,(R u85 Z1481 85),(R Z2299 u173 173),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R (R u15 Z749 15) u143 143),(R u37 (R u1 Z1672 1) 37),Z2420,Z3519⟩,⟨Z969,(R u101 Z1891 101),(R u120 Z2678 120),Z3866⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4031,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u120 Z1218 120),Z2135,(R u121 Z2974 121)⟩,⟨⟨Z504,Z4132,Z504,Z504⟩,Z1517,Z2342,(R u128 Z3303 128)⟩,⟨(R u12 Z794 12),(R u100 Z1752 100),(R u57 Z2490 57),Z3599⟩,⟨(R (R Z1015 u28 28) u148 148),(R u37 Z1914 37),(R u37 (R u21 Z2720 21) 37),Z3911⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3917,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1022,(R u101 Z1937 101),Z2753⟩,⟨⟨(R Z270 u5 5),Z4037,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u120 Z1226 120),Z2144,(R u121 Z2979 121)⟩,⟨⟨(R u15 (R u12 Z513 12) 15),Z4138,(R u15 (R u12 Z513 12) 15),(R u15 (R u12 Z513 12) 15)⟩,Z1524,Z2348,(R u128 (R u120 Z3308 120) 128)⟩,⟨Z818,Z1758,Z2547,Z3610⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3959,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1060 85),(R u101 Z1985 101),Z2826⟩,⟨⟨Z369,Z4071,Z369,Z369⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3105⟩,⟨⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),Z4158,(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140)⟩,(R u15 Z1556 15),Z2372,Z3373⟩,⟨Z897,Z1811,Z2591,Z3668⟩⟩,⟨⟨⟨Z87,Z3999,Z87,Z87⟩,(R u85 Z1103 85),(R u120 Z2047 120),(R u120 Z2901 120)⟩,⟨⟨(R u65 Z434 65),Z4090,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u92 (R u91 Z1425 91) 92),Z2261,Z3168⟩,⟨Z723,Z1614,(R u15 Z2395 15),Z3489⟩,⟨Z930,(R u100 Z1869 100),Z2644,Z3810⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4017,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1180,Z2086,(R u121 Z2935 121)⟩,⟨⟨(R u12 Z474 12),Z4119,(R u12 Z474 12),(R u12 Z474 12)⟩,Z1501,(R u101 Z2317 101),Z3263⟩,⟨(R u15 (R u12 Z782 12) 15),(R u101 (R u65 Z1703 65) 101),(R Z2433 u79 79),Z3545⟩,⟨Z985,(R u101 Z1898 101),(R u120 Z2684 120),Z3898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3944,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u92 Z1029 92),Z1957,(R Z2777 u56 56)⟩,⟨⟨Z287,Z4042,Z287,Z287⟩,Z1235,Z2164,(R u121 Z3026 121)⟩,⟨⟨(R u12 Z521 12),Z4142,(R u12 Z521 12),(R u12 Z521 12)⟩,Z1533,Z2356,Z3318⟩,⟨Z830,Z1784,Z2557,Z3635⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3983,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1066 85),(R u101 Z1996 101),(R u120 Z2838 120)⟩,⟨⟨Z400,Z4076,Z400,Z400⟩,(R u92 Z1325 92),Z2218,(R u57 Z3117 57)⟩,⟨⟨Z651,Z4165,Z651,Z651⟩,(R u15 Z1563 15),Z2379,Z3385⟩,⟨Z903,(R u100 Z1847 100),Z2600,Z3691⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4003,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1111 85),Z2052,(R u57 Z2923 57)⟩,⟨⟨(R u65 Z443 65),Z4094,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u92 (R Z1446 u76 76) 92),Z2276,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u15 Z731 15),(R (R Z1630 u64 64) u160 160),(R u15 Z2401 15),Z3496⟩,⟨Z934,(R u37 Z1875 37),Z2651,Z3818⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4023,(R u12 Z146 12),(R u12 Z146 12)⟩,Z1190,(R u121 Z2102 121),(R u121 Z2939 121)⟩,⟨⟨Z479,Z4124,Z479,Z479⟩,Z1510,Z2330,(R u128 (R u120 Z3295 120) 128)⟩,⟨(R u15 Z786 15),Z1730,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3550⟩,⟨Z995,(R u37 Z1906 37),(R u100 Z2689 100),Z3903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3950,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1046 21),(R u37 Z1961 37),(R u120 Z2793 120)⟩,⟨⟨(R Z298 u69 69),Z4047,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1256 u27 27),Z2168,(R u121 Z3037 121)⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z4147,(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,Z1543,Z2362,Z3323⟩,⟨(R u21 (R u1 Z849 1) 21),(R u100 Z1796 100),(R (R Z2565 u58 58) u178 178),Z3644⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3989,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 (R Z1075 u69 69) 85),Z2009,Z2850⟩,⟨⟨Z405,Z4082,Z405,Z405⟩,(R u92 (R u91 Z1369 91) 92),Z2222,(R u121 Z3137 121)⟩,⟨Z671,(R u91 Z1580 91),(R u15 Z2386 15),Z3413⟩,⟨Z920,(R u100 Z1854 100),(R (R Z2616 u59 59) u179 179),Z3703⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4007,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1131 21),(R u120 (R u100 Z2056 100) 120),(R u57 Z2927 57)⟩,⟨⟨(R u12 Z460 12),Z4100,(R u12 Z460 12),(R u12 Z460 12)⟩,(R u21 Z1455 21),(R u37 Z2287 37),Z3209⟩,⟨(R (R u15 Z746 15) u143 143),(R u128 (R u92 Z1650 92) 128),Z2413,Z3505⟩,⟨(R Z957 u27 27),(R u37 (R Z1888 u5 5) 37),Z2675,Z3824⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4027,(R u12 Z158 12),(R u12 Z158 12)⟩,(R Z1205 u56 56),Z2117,(R u121 Z2944 121)⟩,⟨⟨Z495,Z4128,Z495,Z495⟩,Z1514,Z2339,(R u128 Z3300 128)⟩,⟨(R u12 Z790 12),(R u100 Z1749 100),(R u128 Z2477 128),Z3559⟩,⟨(R (R Z1011 u28 28) u148 148),(R u37 Z1910 37),(R u37 (R u21 Z2710 21) 37),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3954,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1052 21),(R u37 Z1971 37),Z2804⟩,⟨⟨(R Z323 u5 5),Z4066,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u121 (R u91 Z1277 91) 121),Z2188,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R (R (R u12 Z586 12) u28 28) u140 140),Z4152,(R (R (R u12 Z586 12) u28 28) u140 140),(R (R (R u12 Z586 12) u28 28) u140 140)⟩,Z1548,Z2368,Z3328⟩,⟨(R u85 (R u65 Z875 65) 85),(R u100 Z1800 100),Z2586,Z3661⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3995,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1080 21),(R (R Z2034 u36 36) u56 56),(R u128 (R u120 Z2893 120) 128)⟩,⟨⟨(R u1 Z414 1),Z4086,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u91 Z1393 91),(R u100 Z2254 100),(R u121 Z3150 121)⟩,⟨(R Z697 u142 142),(R u91 Z1597 91),Z2390,Z3446⟩,⟨Z925,(R u100 Z1865 100),Z2630,Z3747⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4013,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1142 21),(R u57 Z2070 57),(R u121 Z2931 121)⟩,⟨⟨(R u12 Z470 12),Z4115,(R u12 Z470 12),(R u12 Z470 12)⟩,(R u85 Z1490 85),(R u101 Z2304 101),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z777,(R u37 (R u1 Z1677 1) 37),Z2425,Z3521⟩,⟨(R u91 Z971 91),(R u101 Z1892 101),(R u120 (R u100 Z2679 100) 120),Z3868⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4032,(R u100 Z180 100),(R u100 Z180 100)⟩,Z1220,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2975 121)⟩,⟨⟨Z505,Z4133,Z505,Z505⟩,Z1518,Z2343,(R u128 (R u120 Z3304 120) 128)⟩,⟨(R u12 Z795 12),(R u100 Z1753 100),Z2511,Z3602⟩,⟨Z1016,(R u101 Z1932 101),(R u101 (R u85 Z2736 85) 101),Z3912⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
